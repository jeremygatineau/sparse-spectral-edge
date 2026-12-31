module

public import SparseEdge.Balance.Means

@[expose] public section


/-! # The conditional means of the bilinear forms

The off-diagonal numbers e and v of the vertex are linear in the outgoing list x, with coefficients from the incoming
list y:

  e = x₀+∑ xₖaₖ, v = ∑ xₖaₖ, a = (E y)|out with E = -G or E = -iηG²,

where G is the resolvent of the minor. The Ward identity bounds both kernels E, once for the column E y and once for
the constant row 1*E (`kernel_ward`). The bits have a mean μ ≠ 0, so e and v have a mean m(y) over x. The main
result `mix_moments` bounds E|m|² by `meanSq`, a multiple of the charge, and the second moment of e and v by
O(ν²/T). It implies that e and v are uncorrelated with every function of y (`mix_linear`). -/
noncomputable section
open MeasureTheory Matrix Finset
open scoped NNReal ComplexConjugate
namespace SparseEdge.MicroLaw.Balance.Site
open Drift Signed Signed.NoisyClose SingularValues Green Green.Micro Resolvent

section kernel
variable {n : ℕ} {H : Matrix (Copy n) (Copy n) ℂ} {η : ℝ}

/-- The kernels of e and v. -/
def kernel (H : Matrix (Copy n) (Copy n) ℂ) (η : ℝ) : Fin 2 → Matrix (Copy n) (Copy n) ℂ :=
  ![-G H η, (-(η:ℂ)*Complex.I) • (G H η*G H η)]

/-- The coefficients of the outgoing list are a column of the kernel. -/
lemma coef_kernel (f : Bool → ℝ) (y : Fin n → Bool) (i : Fin 2) (j : Fin n) :
    Deletion.coef f H η y i j = (kernel H η i*Deletion.column f y) (.inr j) () := by
  fin_cases i <;> simp [Deletion.coef, kernel, Matrix.smul_mul]

/-- The Ward identity for a column of each kernel, and for the row of its sums over the outgoing copy. The row is a
column of the resolvent of -H. -/
lemma kernel_ward (h : H.IsHermitian) (he : 0 < η) (i : Fin 2) (J : Matrix (Copy n) Unit ℂ) :
    η*(1+∑ j : Fin n, ‖(kernel H η i*J) (.inr j) ()‖^2) ≤ schurInput H η J () ∧
    η*(∑ l : Fin n, ‖∑ j, kernel H η i (.inr j) (.inl l)‖^2) ≤ ∑ j, ∑ l, imagBlock H η Sum.inr j l := by
  obtain ⟨a, a'⟩ := ward_subset h he J () (a := (Sum.inr : Fin n → Copy n)) Sum.inr_injective
  let O : Matrix (Copy n) Unit ℂ := of fun j _ => Sum.elim (fun _ => 0) (fun _ => 1) j
  obtain ⟨c, c'⟩ := ward_subset h.neg he O () (a := (Sum.inl : Fin n → Copy n)) Sum.inl_injective
  have col (D : Matrix (Copy n) (Copy n) ℂ) (l : Copy n) : (Dᴴ*O) l () = conj (∑ j, D (.inr j) l) := by
    simp [Matrix.mul_apply, Fintype.sum_sum_type, O, map_sum]
  have total : schurInput (-H) η O ()-η = ∑ j, ∑ l, imagBlock H η Sum.inr j l := by
    rw [schurInput, add_sub_cancel_left, G_neg h he, Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.neg_apply, Matrix.mul_apply]
    simp only [col]
    simp [Fintype.sum_sum_type, O, imagBlock, Complex.im_sum]
    exact sum_comm
  have sq : G (-H) η*G (-H) η*O = (G H η*G H η)ᴴ*O := by rw [G_neg h he, neg_mul_neg, conjTranspose_mul]
  rw [total, sq] at c'
  rw [total, G_neg h he, Matrix.neg_mul] at c
  simp only [Matrix.neg_apply, col, norm_neg, norm_mul, Complex.norm_conj] at a a' c c'
  fin_cases i
  · simp only [kernel, Matrix.neg_mul, Matrix.neg_apply, sum_neg_distrib, norm_neg, Fin.zero_eta, cons_val_zero]
    exact ⟨by linarith, c⟩
  · simp only [kernel, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, ← mul_sum, norm_mul, norm_neg,
      Fin.mk_one, cons_val_one, cons_val_fin_one]
    exact ⟨by linarith, c'⟩

end kernel

variable {Γ : Type*} [Fintype Γ] {n : ℕ} (S : Site Γ n)

/-- The mean and the second moment of a linear form in the loop and the outgoing list. -/
lemma linear_moments (c : ℂ) (a : Fin n → ℂ) : let m := (S.μ:ℂ)*(c+∑ k, a k)
    let L := fun x : Bool × (Fin n → Bool) => (S.val x.1:ℂ)*c+∑ k, (S.val (x.2 k):ℂ)*a k
    ∫ x, L x ∂Green.Micro.fresh n S.p = m ∧
    ∫ x, ‖L x‖^2 ∂Green.Micro.fresh n S.p ≤ 2*bitVar S.d S.p*(‖c‖^2+∑ k, ‖a k‖^2)+2*‖m‖^2 := by
  intro m L
  have e (x) : L x = withLoop S.d S.p c a x+m := by
    simp only [L, withLoop, val, Complex.ofReal_add, add_mul, sum_add_distrib, m, mul_add, mul_sum, Green.Micro.coord]
    ring
  simp only [e]
  constructor
  · mean_simp [withLoop_mean, integral_const, probReal_univ, one_smul, zero_add]
  · refine (FiniteMean.mono (g := fun x => 2*‖withLoop S.d S.p c a x‖^2+2*‖m‖^2) fun x => ?_).trans_eq ?_
    · have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (withLoop S.d S.p c a x) m) 2
      nlinarith [sq_nonneg (‖withLoop S.d S.p c a x‖-‖m‖)]
    · mean_simp [withLoop_second]; ring

/-- The bound for the squared mean of e and v given the incoming list. -/
def meanSq (α : Idx Γ) (b : Sample n) : ℝ := 2*(S.d*S.ν^8)+16*(S.d*(S.ν/S.T)*S.charge α b)

/-- **The bilinear forms.** Their mean over the outgoing list and two second moments. -/
theorem mix_moments (i : Fin 2) (α : Idx Γ) (b : Sample n) : ∃ m : (Fin n → Bool) → ℂ,
    (∀ y, ∫ x, S.mix i α b y x ∂Green.Micro.fresh n S.p = m y) ∧
    ∫ y, ‖m y‖^2 ∂bitLaw (Fin n) S.p ≤ S.meanSq α b ∧
    ∫ y, ∫ x, ‖S.mix i α b y x‖^2 ∂Green.Micro.fresh n S.p ∂bitLaw (Fin n) S.p ≤
      4*(S.ν/S.T)*(∫ y, S.c α b y ∂bitLaw (Fin n) S.p)+2*S.meanSq α b := by
  have p := S.νp; have t := S.Tp; have dp := S.dp; have he := S.ηp α; have d1 := S.deg
  have eta := (S.η_bounds α).2.1
  let H := herm (S.Q α b)
  have W (J) := kernel_ward (herm_isHermitian (S.Q α b)) he i J
  obtain ⟨V0, V1, spike⟩ := S.var_le
  have c1 : ‖(![1, 0] : Fin 2 → ℂ) i‖^2 ≤ 1 := by fin_cases i <;> simp
  let co (y : Fin n → Bool) := Deletion.coef S.val H (S.η α) y i
  let m (y : Fin n → Bool) := (S.μ:ℂ)*(![1, 0] i+∑ j, co y j)
  -- the row of the kernel, paired with the incoming list
  let s (l : Fin n) := ∑ j, kernel H (S.η α) i (.inr j) (.inl l)
  have swap (y) : ∑ j, co y j = ∑ l, (S.val (y l):ℂ)*s l := by
    simp only [co, coef_kernel, Matrix.mul_apply, Fintype.sum_sum_type, Deletion.column, of_apply, Sum.elim_inl,
      Sum.elim_inr, mul_zero, sum_const_zero, add_zero, s, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
  have l0 := (S.line_le α b Sum.inl_injective).1
  have l1 := (S.line_le α b Sum.inr_injective).1
  have M2 : ∫ y, ‖m y‖^2 ∂bitLaw (Fin n) S.p ≤ S.meanSq α b := by
    have L : ∫ y, ‖∑ l, (S.val (y l):ℂ)*s l‖^2 ∂bitLaw (Fin n) S.p ≤ 2*(S.ν^4+S.d*S.ν^4)*∑ l, ‖s l‖^2 := by
      have e : ∫ y, ‖∑ l, (S.val (y l):ℂ)*s l‖^2 ∂bitLaw (Fin n) S.p =
          ∫ x : Bool × (Fin n → Bool), ‖(S.val x.1:ℂ)*0+∑ k, (S.val (x.2 k):ℂ)*s k‖^2 ∂Green.Micro.fresh n S.p := by
        rw [Green.Micro.fresh, integral_prod _ Integrable.of_finite]; simp
      have cs : ‖∑ l, s l‖^2 ≤ n*∑ l, ‖s l‖^2 := by
        refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
        simpa using sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n))) (f := fun l => ‖s l‖)
      rw [e]
      refine (S.linear_moments 0 s).2.trans ?_
      simp only [norm_zero, zero_add, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
      have s0 : 0 ≤ ∑ l, ‖s l‖^2 := by positivity
      have := mul_le_mul_of_nonneg_right V1 s0
      have := mul_le_mul_of_nonneg_right spike s0
      nlinarith [mul_le_mul_of_nonneg_left cs (sq_nonneg S.μ)]
    have R := (le_div_iff₀' he).mpr (W 0).2
    change _ ≤ S.line α b Sum.inr/S.η α at R
    have pt (y) : ‖m y‖^2 ≤ 2*S.μ^2*‖∑ l, (S.val (y l):ℂ)*s l‖^2+2*S.μ^2 := by
      have a := (pow_le_pow_left₀ (norm_nonneg _)
        (norm_add_le (![1, 0] i : ℂ) (∑ l, (S.val (y l):ℂ)*s l)) 2).trans add_sq_le
      simp only [m, swap, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg S.μ, mul_le_mul_of_nonneg_left (a.trans (mul_le_mul_of_nonneg_left
        (add_le_add c1 le_rfl) zero_le_two)) (sq_nonneg S.μ)]
    integrate pt
    calc _ ≤ 2*S.μ^2*(2*(S.ν^4+S.d*S.ν^4)*(S.line α b Sum.inr/(S.T*S.ν^3/2)))+2*S.μ^2 := by
          gcongr
          exact L.trans (mul_le_mul_of_nonneg_left (R.trans (by gcongr)) (by positivity))
      _ = 8*(1+S.d)*(S.ν/S.T)*(S.μ^2*(0+S.line α b Sum.inr))+2*(S.d*S.ν^8) := by
          rw [← S.μ_sq]; field_simp; ring
      _ ≤ 8*(S.d+S.d)*(S.ν/S.T)*(S.μ^2*(S.line α b Sum.inl+S.line α b Sum.inr))+2*(S.d*S.ν^8) := by gcongr
      _ = _ := by unfold meanSq charge; ring
  refine ⟨m, fun y => (S.linear_moments _ _).1, M2, ?_⟩
  have pt (y) : ∫ x, ‖S.mix i α b y x‖^2 ∂Green.Micro.fresh n S.p ≤ 4*(S.ν/S.T)*S.c α b y+2*‖m y‖^2 := by
    refine (S.linear_moments _ _).2.trans (add_le_add ?_ le_rfl)
    have C : S.c α b y = schurInput H (S.η α) (Deletion.column S.val y) () := (Deletion.column_input _ _ _ _).symm
    have w := (W (Deletion.column S.val y)).1
    rw [← C] at w
    simp only [← coef_kernel] at w
    have C0 : 0 ≤ S.c α b y := S.form_nonneg y
    calc _ ≤ 2*S.ν^4*(S.c α b y/S.η α) := by
          gcongr
          rw [le_div_iff₀' he]
          exact (mul_le_mul_of_nonneg_left (add_le_add c1 le_rfl) he.le).trans w
      _ ≤ 2*S.ν^4*(S.c α b y/(S.T*S.ν^3/2)) := by gcongr
      _ = _ := by field_simp; ring
  integrate pt
  linarith

/-- The linear term of e or v, multiplied by a function of the incoming list. -/
lemma mix_linear (i : Fin 2) (α : Idx Γ) (b : Sample n) (C : (Fin n → Bool) → ℝ) {l : ℝ} (hl : 0 < l) :
    |∫ y, ∫ x, C y*(conj (S.z α.1)*S.mix i α b y x).re ∂Green.Micro.fresh n S.p ∂bitLaw (Fin n) S.p| ≤
      l*(∫ y, C y^2 ∂bitLaw (Fin n) S.p)+S.meanSq α b/l := by
  obtain ⟨m, hm, sq, -⟩ := S.mix_moments i α b
  have e (y) : ∫ x, C y*(conj (S.z α.1)*S.mix i α b y x).re ∂Green.Micro.fresh n S.p = C y*(conj (S.z α.1)*m y).re := by
    refine (integral_const_mul _ _).trans (congrArg (C y*·) ?_)
    rw [← hm, ← integral_const_mul]
    exact Complex.reCLM.integral_comp_comm (φ := fun x => conj (S.z α.1)*S.mix i α b y x) .of_finite
  simp only [e]
  have pt (y) : |C y*(conj (S.z α.1)*m y).re| ≤ l*C y^2+‖m y‖^2/l := by
    have a : |(conj (S.z α.1)*m y).re| ≤ 2*‖m y‖ := (re_conj_le _ _).trans (by gcongr; exact S.shift_le _)
    refine (Size.mul le_rfl a).trans ?_
    rw [← sub_nonneg, show l*C y^2+‖m y‖^2/l-|C y| *(2*‖m y‖) = (l*|C y|-‖m y‖)^2/l by
      rw [← sq_abs (C y)]; field_simp; ring]
    positivity
  integrate pt
  gcongr

end SparseEdge.MicroLaw.Balance.Site
