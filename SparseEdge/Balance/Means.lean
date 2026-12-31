module

public import SparseEdge.Balance.Exact
public import SparseEdge.TraceLaw.Window

@[expose] public section


/-! # The conditional means of the quadratic forms

Fix a good minor. The forms A and C of the vertex are quadratic in one list of independent bits with the variance
αν⁴ and the mean μ, where α = 1-Tν²+O(T²ν⁴). Let B be the trace per vertex of the minor. Then

  E A = η+αB+s, E C = η+αB+s', with 0 ≤ s, s' ≤ `charge`,

where `charge` = μ²·(the sums over all entries of both kernels) comes from the mean of the bits (`mean_form`). The
Ward identity gives charge ≤ 4dν/T for every minor. Its mean over the minors is much smaller, by the direction
estimate (`mean_charge` in `Balance/Close`). The other results are the product of two forms (`mean_mul`), the
correlation with the sum of the list (`mean_total`), and the change of the mean under halving of the width
(`mean_half`). -/
noncomputable section
open MeasureTheory Matrix Finset Real
open scoped NNReal ComplexConjugate
namespace SparseEdge.MicroLaw.Balance.Site
open Drift Signed Signed.NoisyClose SingularValues Green Green.Micro Resolvent
open Balance.Site.Data (imagBlock_form)
variable {Γ : Type*} [Fintype Γ] {n : ℕ} (S : Site Γ n)

/-- The sum over all entries of a kernel. -/
def line (α : Idx Γ) (b : Sample n) (u : Fin n → Copy n) : ℝ := ∑ j, ∑ k, S.K α b u j k
/-- The cost of the mean μ of the bits. -/
def charge (α : Idx Γ) (b : Sample n) : ℝ := S.μ^2*(S.line α b Sum.inl+S.line α b Sum.inr)
/-- The normalized variance of a bit. -/
def α : ℝ := alpha n S.d S.p

/-! ### The bits -/

/-- The square of the mean of a bit. -/
lemma μ_sq : S.μ^2 = S.d*S.ν^8 := by rw [μ, mul_pow, sq_sqrt S.dp.le]; ring
/-- The variance of a bit. -/
lemma var : bitVar S.d S.p = S.α*S.ν^4 := by
  have := size_pos n
  rw [α, alpha, mul_right_comm, S.size_eq, one_mul]

/-- **The effect of the tilt on the variance.** -/
lemma α_err : 0 ≤ S.α ∧ S.α ≤ 1 ∧ |S.α-1+S.T*S.ν^2| ≤ 3*(S.T^2*S.ν^4) ∧ 1-S.α ≤ 4*(S.T*S.ν^2) := by
  obtain ⟨p, m, d1, dm, r, s⟩ := S.facts
  have t := S.Tp
  obtain ⟨a, b, c, -⟩ := TraceLaw.coeffs S.deg S.d_le_size t.le
  rw [S.root_size, S.size_inv, div_div_eq_mul_div, div_one, div_div_eq_mul_div, div_one] at c
  have w : (S.d:ℝ)*S.ν^4 ≤ S.T^2*S.ν^4 := by scale
  have w' : S.T^2*S.ν^4 ≤ S.T*S.ν^2 := by scale
  have c' : |S.α-1+S.T*S.ν^2| ≤ 3*(S.T^2*S.ν^4) := by
    rw [show S.α-1+S.T*S.ν^2 = S.α-(1-S.T*S.ν^2) by ring]; exact c.trans (by linarith)
  exact ⟨a, b, c', by linarith [(abs_le.1 c').1]⟩

/-- The variance of a bit, and n times the square of its mean. -/
lemma var_le : 0 ≤ bitVar S.d S.p ∧ bitVar S.d S.p ≤ S.ν^4 ∧ n*S.μ^2 ≤ S.d*S.ν^4 := by
  have := S.νp; have := S.dp
  refine ⟨bitVar_nonneg _ _, by rw [S.var]; exact mul_le_of_le_one_left (by positivity) S.α_err.2.1, ?_⟩
  calc _ ≤ size n*(S.d*S.ν^8) := by rw [S.μ_sq]; gcongr; exact le_size n
    _ = _ := by linear_combination S.d*S.ν^4*S.size_eq

/-- The skewness of a bit. -/
lemma slope : |bitSlope S.d S.p| ≤ 1 ∧ |S.α*bitSlope S.d S.p-1/√S.d| ≤ 8*(S.T*S.ν^2) ∧
    |S.α*bitSlope S.d S.p^2-1/S.d| ≤ 8*(S.T*S.ν^2) := by
  obtain ⟨p, m, d1, dm, r, s⟩ := S.facts
  have t := S.Tp; have dp := S.dp
  obtain ⟨-, -, -, g0, g1, g2⟩ := TraceLaw.coeffs S.deg S.d_le_size t.le
  obtain ⟨a0, a1, -, a2⟩ := S.α_err
  have q0 := S.p.2.1; have q1 := S.p.2.2
  have rd : 1 ≤ √S.d := one_le_sqrt.2 d1
  have pl : S.p.val ≤ S.T*S.ν^2 := (tilt_le dp S.d_le_size t.le).trans (by
    change (S.d:ℝ)/size n ≤ _
    rw [S.size_inv, div_div_eq_mul_div, div_one]; scale)
  have e : TraceLaw.gamma n S.d S.p = S.α*bitSlope S.d S.p^2 := by unfold TraceLaw.gamma α alpha; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [bitSlope, abs_div, abs_of_pos (by linarith : 0 < √S.d), div_le_one (by linarith)]
    exact (abs_le.2 ⟨by linarith, by linarith⟩ : |1-2*S.p.val| ≤ 1).trans rd
  · rw [bitSlope, ← mul_div_assoc, ← sub_div, abs_div, abs_of_pos (by linarith : 0 < √S.d)]
    refine (div_le_self (abs_nonneg _) rd).trans (abs_le.2 ⟨by nlinarith, by nlinarith⟩)
  · change _ ≤ TraceLaw.gamma n S.d S.p at g0
    change TraceLaw.gamma n S.d S.p ≤ _ at g1
    change _-TraceLaw.gamma n S.d S.p ≤ _ at g2
    rw [e] at g1 g2
    rw [S.root_size, S.size_inv, div_div_eq_mul_div, div_one, div_div_eq_mul_div, div_one, add_div,
      show 5*(S.d:ℝ)*S.ν^4/S.d = 5*S.ν^4 by field_simp] at g2
    have w : 5*S.ν^4 ≤ S.T*S.ν^2 := by scale
    have := div_le_self (by positivity : 0 ≤ S.T*S.ν^2) d1
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith [show 0 ≤ S.T*S.ν^2 by positivity]

/-! ### The constant direction -/

/-- The Ward identity for the constant list and Cauchy–Schwarz. -/
lemma line_le (α : Idx Γ) (b : Sample n) {u : Fin n → Copy n} (hu : Function.Injective u) :
    0 ≤ S.line α b u ∧ S.line α b u ≤ 2/(S.T*S.ν^7) := by
  have p := S.νp; have t := S.Tp; have h := S.ηp α
  let f := fun j => ∑ k, (S.K α b u j k+S.K α b u k j)
  have a : S.η α*(∑ j, f j^2) ≤ 4*S.line α b u := imagBlock_constant (herm_isHermitian (S.Q α b)) h hu
  have s0 : 0 ≤ S.line α b u := by linarith [mul_nonneg h.le (sum_nonneg (s := univ) fun j _ => sq_nonneg (f j))]
  have c := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) f
  have e : ∑ j, f j = 2*S.line α b u := by
    simp only [f, sum_add_distrib, line]
    rw [sum_comm (f := fun i j => S.K _ b u j i)]; ring
  simp only [one_mul, e, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at c
  refine ⟨s0, ?_⟩
  rcases s0.eq_or_lt with z|z
  · rw [← z]; positivity
  have ns : (n:ℝ) ≤ 1/S.ν^4 := by rw [← S.size_inv]; exact le_size n
  have q : S.line α b u*S.η α ≤ 1/S.ν^4 := by
    refine le_of_mul_le_mul_left ?_ z
    linarith [mul_le_mul_of_nonneg_left c h.le, mul_le_mul_of_nonneg_left a (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_right ns s0]
  have l := (S.η_bounds α).2.1
  scale [q, l, p, t]

/-- The bound for the charge at every minor. -/
lemma charge_le (α : Idx Γ) (b : Sample n) : 0 ≤ S.charge α b ∧ S.charge α b ≤ 4*(S.d*(S.ν/S.T)) := by
  have p := S.νp; have t := S.Tp; have dp := S.dp
  obtain ⟨a, a'⟩ := S.line_le α b Sum.inl_injective
  obtain ⟨c, c'⟩ := S.line_le α b Sum.inr_injective
  refine ⟨by unfold charge; positivity, ?_⟩
  rw [charge, μ_sq]
  calc _ ≤ S.d*S.ν^8*(2/(S.T*S.ν^7)+2/(S.T*S.ν^7)) := by gcongr
    _ = _ := by field_simp; ring

/-! ### The mean of a form -/

variable {b : Sample n}

/-- Both conditional means, with the cost of the mean of the bits as only error. -/
lemma mean_form (α : Idx Γ) (b : Sample n) : ∃ s s' : ℝ, 0 ≤ s ∧ s ≤ S.charge α b ∧ 0 ≤ s' ∧ s' ≤ S.charge α b ∧
    ∫ y, S.a α b y ∂bitLaw (Fin n) S.p = S.η α+S.α*S.tr α b+s ∧
    ∫ y, S.c α b y ∂bitLaw (Fin n) S.p = S.η α+S.α*S.tr α b+s' := by
  have a := (S.line_le α b Sum.inl_injective).1
  have c := (S.line_le α b Sum.inr_injective).1
  have m := sq_nonneg S.μ
  have eq {u : Fin n → Copy n} (hu : ∑ k, S.K α b u k k = S.tr α b*size n) :
      ∫ y, Deletion.form S.val (S.η α) (S.K α b u) y ∂bitLaw (Fin n) S.p = S.η α+S.α*S.tr α b+S.μ^2*S.line α b u := by
    refine (shiftForm_mean S.d S.p S.μ (S.η α) (S.K α b u)).trans ?_
    rw [shiftMean, hu, S.var, line]
    linear_combination S.α*S.tr α b*S.size_eq
  exact ⟨_, _, by positivity, by unfold charge; nlinarith, by positivity, by unfold charge; nlinarith,
    eq (S.K_trace α b).2, eq (S.K_trace α b).1⟩

/-- The conditional mean m of a form: its expansion around the trace, its distance from the trace, two crude bounds. -/
def Near (α : Idx Γ) (b : Sample n) (m : ℝ) : Prop :=
  |m-S.tr α b-S.η α+S.T*S.ν^2*S.tr α b| ≤ S.ν^3/S.T+S.charge α b ∧
  |m-S.tr α b| ≤ 42*(S.T*S.ν^3)+S.charge α b ∧ |m-S.tr α b| ≤ 5*(S.d*(S.ν/S.T)) ∧ 0 ≤ m ∧ m ≤ 11*S.ν

/-- Both conditional means are close to the trace. -/
lemma mean_near (h : S.Good b) (α : Idx Γ) :
    S.Near α b (∫ y, S.a α b y ∂bitLaw (Fin n) S.p) ∧ S.Near α b (∫ y, S.c α b y ∂bitLaw (Fin n) S.p) := by
  obtain ⟨p, m, d1, dm, r, s⟩ := S.facts
  have t := S.Tp; have dp := S.dp; have dM := S.M_large.2.1
  obtain ⟨B0, B1⟩ := S.big_tr h.1 α
  obtain ⟨c0, c1⟩ := S.charge_le α b
  obtain ⟨a0, a1, a2, a3⟩ := S.α_err
  obtain ⟨h0, -, h1⟩ := S.η_bounds α
  have w1 : 3*(S.T^2*S.ν^4)*(10*S.ν) ≤ S.ν^3/S.T := by scale
  have w2 : 42*(S.T*S.ν^3) ≤ S.d*(S.ν/S.T) := by scale
  have w3 : 5*(S.d*(S.ν/S.T)) ≤ S.ν := by scale
  have one {m s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ S.charge α b) (e : m = S.η α+S.α*S.tr α b+s) : S.Near α b m := by
    have two : |m-S.tr α b| ≤ 42*(S.T*S.ν^3)+S.charge α b := by
      rw [e, show S.η α+S.α*S.tr α b+s-S.tr α b = S.η α-(1-S.α)*S.tr α b+s by ring]
      have : (1-S.α)*S.tr α b ≤ 4*(S.T*S.ν^2)*(10*S.ν) := by gcongr
      have : 0 ≤ (1-S.α)*S.tr α b := mul_nonneg (by linarith) B0
      have : 0 < S.T*S.ν^3 := by positivity
      exact abs_le.2 ⟨by linarith, by linarith⟩
    refine ⟨?_, two, by linarith, by rw [e]; positivity, by linarith [(abs_le.1 two).2]⟩
    rw [e, show S.η α+S.α*S.tr α b+s-S.tr α b-S.η α+S.T*S.ν^2*S.tr α b = (S.α-1+S.T*S.ν^2)*S.tr α b+s by ring]
    size [a2, (abs_of_nonneg B0).trans_le B1, (abs_of_nonneg s0).trans_le s1]
    linarith
  obtain ⟨s, s', s0, s1, s2, s3, e, e'⟩ := S.mean_form α b
  exact ⟨one s0 s1 e, one s2 s3 e'⟩

/-! ### The product of two forms -/

/-- **The product of two incoming forms.** The product of the means is BB' up to the error, and the fluctuation of the
diagonal contributes the overlap over d. -/
lemma mean_mul (h : S.Good b) (α β : Idx Γ) : let m := ∫ y, S.c α b y*S.c β b y ∂bitLaw (Fin n) S.p
    |m-S.tr α b*S.tr β b-S.overlap α β b/S.d| ≤ S.M^2*(S.ν^2/S.T) ∧ |m| ≤ S.M^2*S.ν^2 := by
  obtain ⟨p, m, d1, dm, r, s⟩ := S.facts
  have t := S.Tp; have dp := S.dp; have M0 : 0 < S.M := by linarith
  have dM := S.M_large.2.1
  obtain ⟨s1, -, s2⟩ := S.slope
  obtain ⟨V0, V, -⟩ := S.var_le
  have sm : |bitSlope S.d S.p*S.μ| ≤ S.d*S.ν^4 := by
    rw [μ]
    size [s1]
    rw [one_mul]; gcongr; exact sqrt_le_self_iff.2 (.inr d1)
  have nn (α k) : 0 ≤ S.K α b Sum.inl k k := S.diag_nonneg α b (.inl k)
  -- the sum of the products of the diagonals
  have ov (α β) : ∑ k, S.K α b Sum.inl k k*S.K β b Sum.inl k k = S.overlap α β b/S.ν^4 := by
    have : S.overlap α β b = (∑ k, S.K α b Sum.inl k k*S.K β b Sum.inl k k)/size n := rfl
    rw [this, S.size_inv]; field_simp
  have ob (α β) : 0 ≤ S.overlap α β b ∧ S.overlap α β b ≤ 10*(S.M*S.ν^2) := by
    refine ⟨(S.overlap_le (Nat.le_succ n) (fun α k => h.2.1 α (.inl k)) α β).1, (div_le_iff₀ (size_pos n)).2 ?_⟩
    calc _ ≤ ∑ k, S.M*S.ν*S.K β b Sum.inl k k := sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_right (h.2.1 α (.inl k)) (nn β k)
      _ = S.M*S.ν*(S.tr β b*size n) := by rw [← mul_sum, (S.K_trace β b).1]
      _ ≤ S.M*S.ν*(10*S.ν*size n) := by gcongr; exacts [(size_pos n).le, (S.big_tr h.1 β).2]
      _ = _ := by ring
  have line (α) : 0 ≤ S.line α b Sum.inl/S.η α ∧ S.line α b Sum.inl/S.η α ≤ 4/(S.T^2*S.ν^10) := by
    obtain ⟨a, c⟩ := S.line_le α b Sum.inl_injective
    refine ⟨div_nonneg a (S.ηp α).le, ?_⟩
    calc _ ≤ 2/(S.T*S.ν^7)/(S.T*S.ν^3/2) := by gcongr; exact (S.η_bounds α).2.1
      _ = _ := by field_simp; norm_num
  have tr (α) : 0 ≤ (∑ k, S.K α b Sum.inl k k)/S.η α ∧ (∑ k, S.K α b Sum.inl k k)/S.η α ≤ 20/(S.T*S.ν^6) := by
    obtain ⟨a, c⟩ := S.big_tr h.1 α
    rw [(S.K_trace α b).1, S.size_inv]
    refine ⟨div_nonneg (by positivity) (S.ηp α).le, ?_⟩
    calc _ ≤ 10*S.ν*(1/S.ν^4)/(S.T*S.ν^3/2) := by gcongr; exact (S.η_bounds α).2.1
      _ = _ := by field_simp; norm_num
  have root (α β) : √((∑ k, S.K α b Sum.inl k k^2)*(S.line β b Sum.inl/S.η β)) ≤ 7*S.M/(S.T*S.ν^6) := by
    simp_rw [sq, ov α α]
    calc _ ≤ √(10*(S.M*S.ν^2)/S.ν^4*(4/(S.T^2*S.ν^10))) := sqrt_le_sqrt (mul_le_mul
          (div_le_div_of_nonneg_right (ob α α).2 (by positivity)) (line β).2 (line β).1 (by positivity))
      _ ≤ _ := by scale [p, m, t]
  have geo {x y X : ℝ} (hx : 0 ≤ x ∧ x ≤ X) (hy : 0 ≤ y ∧ y ≤ X) : √(x*y) ≤ X := by
    have X0 := hx.1.trans hx.2
    rw [sqrt_le_left X0, sq]
    exact mul_le_mul hx.2 hy.2 hy.1 X0
  have E : |(∫ y, S.c α b y*S.c β b y ∂bitLaw (Fin n) S.p)-(shiftMean S.d S.p S.μ (S.η α) (S.K α b Sum.inl)*
      shiftMean S.d S.p S.μ (S.η β) (S.K β b Sum.inl)+bitVar S.d S.p*bitSlope S.d S.p^2*
      ∑ k, S.K α b Sum.inl k k*S.K β b Sum.inl k k)| ≤ S.M^2*(S.ν^2/S.T)/4 := by
    refine (shiftForm_product (herm_isHermitian (S.Q α b)) (herm_isHermitian (S.Q β b)) (S.ηp α) (S.ηp β)
      Sum.inl_injective Sum.inl_injective S.d S.p S.μ).trans ?_
    have a₁ : S.ν^4*(2*(S.d*S.ν^4)*(7*S.M/(S.T*S.ν^6)+7*S.M/(S.T*S.ν^6))) ≤ S.M^2*(S.ν^2/S.T)/16 := by
      rw [← two_mul]; scale
    have a₂ : S.ν^4*(4*(S.d*S.ν^8)*(4/(S.T^2*S.ν^10))) ≤ S.M^2*(S.ν^2/S.T)/16 := by scale
    have a₃ : 2*(S.ν^4)^2*(20/(S.T*S.ν^6)) ≤ S.M^2*(S.ν^2/S.T)/16 := by scale
    calc _ ≤ S.ν^4*(2*(S.d*S.ν^4)*(7*S.M/(S.T*S.ν^6)+7*S.M/(S.T*S.ν^6))+4*(S.d*S.ν^8)*(4/(S.T^2*S.ν^10)))+
          2*(S.ν^4)^2*(20/(S.T*S.ν^6)) := by
          rw [← S.μ_sq]
          gcongr
          exacts [root α β, root β α, geo (line α) (line β), geo (tr α) (tr β)]
      _ ≤ _ := by rw [mul_add]; linarith [show 0 ≤ S.M^2*(S.ν^2/S.T) by positivity]
  obtain ⟨-, -, a1, a2, -⟩ := (S.mean_near h α).2
  obtain ⟨-, -, b1, b2, b3⟩ := (S.mean_near h β).2
  have e (α) : shiftMean S.d S.p S.μ (S.η α) (S.K α b Sum.inl) = ∫ y, S.c α b y ∂bitLaw (Fin n) S.p :=
    (shiftForm_mean _ _ _ _ _).symm
  obtain ⟨o0, o1⟩ := ob α β
  obtain ⟨A0, A1⟩ := S.big_tr h.1 α
  obtain ⟨B0, B1⟩ := S.big_tr h.1 β
  rw [e, e, ov, S.var] at E
  dsimp only
  generalize ∫ y, S.c α b y*S.c β b y ∂bitLaw (Fin n) S.p = m at *
  generalize ∫ y, S.c α b y ∂bitLaw (Fin n) S.p = x at *
  generalize ∫ y, S.c β b y ∂bitLaw (Fin n) S.p = y at *
  have o2 := (abs_of_nonneg o0).trans_le o1
  have main : |m-S.tr α b*S.tr β b-S.overlap α β b/S.d| ≤ S.M^2*(S.ν^2/S.T) := by
    rw [show m-S.tr α b*S.tr β b-S.overlap α β b/S.d =
      (m-(x*y+S.α*S.ν^4*bitSlope S.d S.p^2*(S.overlap α β b/S.ν^4)))+
      ((x-S.tr α b)*y+S.tr α b*(y-S.tr β b))+(S.α*bitSlope S.d S.p^2-1/S.d)*S.overlap α β b by field_simp; ring]
    size [E, s2, (abs_of_nonneg b2).trans_le b3, (abs_of_nonneg A0).trans_le A1]
    have a₁ : 105*(S.d*(S.ν^2/S.T)) ≤ S.M^2*(S.ν^2/S.T)/4 := by scale
    have a₂ : 8*(S.T*S.ν^2)*(10*(S.M*S.ν^2)) ≤ S.M^2*(S.ν^2/S.T)/4 := by scale
    linarith [show 5*(S.d*(S.ν/S.T))*(11*S.ν)+10*S.ν*(5*(S.d*(S.ν/S.T))) = 105*(S.d*(S.ν^2/S.T)) by ring,
      show 0 ≤ S.M^2*(S.ν^2/S.T) by positivity]
  refine ⟨main, ?_⟩
  rw [show m = (m-S.tr α b*S.tr β b-S.overlap α β b/S.d)+S.tr α b*S.tr β b+S.overlap α β b/S.d by ring]
  have a₁ : S.M^2*(S.ν^2/S.T) ≤ S.M^2*S.ν^2/4 := by scale
  have a₂ : 10*S.ν*(10*S.ν) ≤ S.M^2*S.ν^2/4 := by scale
  have a₃ : 10*(S.M*S.ν^2)/S.d ≤ S.M^2*S.ν^2/4 := by scale
  size [main, (abs_of_nonneg A0).trans_le A1, (abs_of_nonneg B0).trans_le B1]
  linarith [show 0 ≤ S.M^2*S.ν^2 by positivity]

/-! ### The sum of the list, and the half width -/

/-- The sum of the list is correlated with C through the skewness of one bit. -/
lemma mean_total (h : S.Good b) (α : Idx Γ) :
    |S.ν^2*∫ y, S.total y*S.c α b y ∂bitLaw (Fin n) S.p-S.ν^2*S.tr α b/√S.d| ≤ S.M*(S.ν^3/S.T) := by
  obtain ⟨p, m, d1, dm, r, s⟩ := S.facts
  have t := S.Tp; have dp := S.dp; have dM := S.M_large.2.1
  have r0 : 0 < √S.d := sqrt_pos.2 dp
  obtain ⟨S0, S1⟩ := S.line_le α b Sum.inl_injective
  obtain ⟨B0, B1⟩ := S.big_tr h.1 α
  obtain ⟨a0, a1, -⟩ := S.α_err
  have e : ∫ y, S.total y*S.c α b y ∂bitLaw (Fin n) S.p = _ := shiftForm_score S.d S.p S.μ (S.η α) (S.K α b Sum.inl)
  have q : S.ν^2*(∫ y, S.total y*S.c α b y ∂bitLaw (Fin n) S.p)-S.ν^2*S.tr α b/√S.d =
      (S.α*bitSlope S.d S.p-1/√S.d)*S.tr α b*S.ν^2+S.α*S.ν^4*(2*S.μ*S.line α b Sum.inl)*S.ν^2 := by
    rw [e, (S.K_trace α b).1, S.var, S.size_inv]
    unfold line
    field_simp; ring
  obtain ⟨M0, M1⟩ := S.μ_le
  rw [q]
  size [S.slope.2.1, (abs_of_nonneg a0).trans_le a1, (abs_of_nonneg B0).trans_le B1, (abs_of_nonneg S0).trans_le S1,
    (abs_of_nonneg M0).trans_le M1]
  have a₁ : 8*(S.T*S.ν^2)*(10*S.ν)*S.ν^2 ≤ S.M*(S.ν^3/S.T)/2 := by scale
  have a₂ : 1*S.ν^4*(2*(S.d*S.ν^4)*(2/(S.T*S.ν^7)))*S.ν^2 ≤ S.M*(S.ν^3/S.T)/2 := by scale
  linarith

/-- **The mean at the half width**, without an additive error. The forms are compared through the positive kernel
`defectKernel`, whose form at a list is at most n times its trace. -/
lemma mean_half {α : Idx Γ} (hα : prim α) (b : Sample n) :
    √2*∫ y, S.a (aux α) b y ∂bitLaw (Fin n) S.p-∫ y, S.a α b y ∂bitLaw (Fin n) S.p ≤
      2*S.d*(√2*S.tr (aux α) b-S.tr α b) ∧
    √2*∫ y, S.c (aux α) b y ∂bitLaw (Fin n) S.p-∫ y, S.c α b y ∂bitLaw (Fin n) S.p ≤
      2*S.d*(√2*S.tr (aux α) b-S.tr α b) := by
  have p := S.νp; have dp := S.dp; have h := S.ηp α; have s0 : 0 < √2 := by positivity
  have hw : S.η (aux α) = S.η α/√2 := S.η_aux hα
  have hK (u) : S.K (aux α) b u = imagBlock (herm (S.Q α b)) (S.η α/√2) u := by rw [← hw]; rfl
  have one {u : Fin n → Copy n} (e : ∑ k, S.K (aux α) b u k k = S.tr (aux α) b*size n)
      (e' : ∑ k, S.K α b u k k = S.tr α b*size n) :
      √2*∫ y, Deletion.form S.val (S.η (aux α)) (S.K (aux α) b u) y ∂bitLaw (Fin n) S.p-
        ∫ y, Deletion.form S.val (S.η α) (S.K α b u) y ∂bitLaw (Fin n) S.p ≤ 2*S.d*(√2*S.tr (aux α) b-S.tr α b) := by
    let D := defectKernel (herm (S.Q α b)) (S.η α) u
    have pos (y : Fin n → ℝ) : 0 ≤ ∑ j, ∑ k, y j*y k*D j k := by
      rw [defectKernel_form]
      obtain ⟨l, r⟩ := half_form (herm_isHermitian (S.Q α b)) (spread u y) h
      exact l.trans r
    have q := positive_mean S.d S.p S.μ D pos
    have t : ∑ j, D j j = 4*((√2*S.tr (aux α) b-S.tr α b)*size n) := by
      simp only [D, defectKernel, of_apply, ← mul_sum, sum_sub_distrib]
      rw [← hK, e]
      change 4*(_-∑ k, S.K α b u k k) = _
      rw [e']; ring
    have f : √2*∫ y, Deletion.form S.val (S.η (aux α)) (S.K (aux α) b u) y ∂bitLaw (Fin n) S.p-
        ∫ y, Deletion.form S.val (S.η α) (S.K α b u) y ∂bitLaw (Fin n) S.p =
        (∫ y, ∑ j, ∑ k, S.val (y j)*S.val (y k)*D j k ∂bitLaw (Fin n) S.p)/4 := by
      rw [← integral_const_mul, ← FiniteMean.sub, ← integral_div]
      congr 1; funext y
      rw [Deletion.form, Deletion.form, hK, hw, mul_add, mul_div_cancel₀ _ s0.ne', add_sub_add_left_eq_sub,
        eq_div_iff four_ne_zero, mul_sum, ← sum_sub_distrib, sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum, ← sum_sub_distrib, sum_mul]
      exact sum_congr rfl fun k _ => by simp only [D, defectKernel, of_apply, K]; ring
    have v : (bitVar S.d S.p+n*S.μ^2)*size n ≤ 2*S.d := by
      obtain ⟨-, v, w⟩ := S.var_le
      calc _ ≤ (S.ν^4+S.d*S.ν^4)*size n := mul_le_mul_of_nonneg_right (add_le_add v w) (size_pos n).le
        _ = 1+S.d := by linear_combination (1+(S.d:ℝ))*S.size_eq
        _ ≤ _ := by linarith [S.deg]
    have g : 0 ≤ √2*S.tr (aux α) b-S.tr α b := by
      have : 0 ≤ ∑ j, D j j := sum_nonneg fun j _ => by simpa [Pi.single_apply] using pos (Pi.single j 1)
      rw [t] at this
      nlinarith [size_pos n]
    rw [f, div_le_iff₀ four_pos]
    calc _ ≤ (bitVar S.d S.p+n*S.μ^2)*∑ j, D j j := q
      _ = 4*((bitVar S.d S.p+n*S.μ^2)*size n)*(√2*S.tr (aux α) b-S.tr α b) := by rw [t]; ring
      _ ≤ 4*(2*S.d)*(√2*S.tr (aux α) b-S.tr α b) := by gcongr
      _ = _ := by ring
  exact ⟨one (S.K_trace _ b).2 (S.K_trace _ b).2, one (S.K_trace _ b).1 (S.K_trace _ b).1⟩

end SparseEdge.MicroLaw.Balance.Site
