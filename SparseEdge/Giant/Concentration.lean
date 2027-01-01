module

public import SparseEdge.Giant.Fresh
public import SparseEdge.Giant.Form
public import SparseEdge.Tools.Subpower

@[expose] public section


/-! # Concentration of a random Gram matrix in operator norm

Let Z be the matrix of the centered entries and N = WZS, where ‖W‖ ≤ 1, all columns of W are short and S has few entries
in every row and column. Then NNᴴ is close to its mean v‖S‖²WWᴴ in operator norm (`gram_operator`). The matrix NNᴴ is
the sum of the squares Yⱼ = uⱼuⱼᴴ of the columns uⱼ of N.

* **Moments.** Suppose that the Yⱼ depend on disjoint sets of entries, Yⱼ² ≤ rYⱼ and ∑ E Yⱼ ≤ K. Let Q be the deviation
  of the sum from its mean. Replace the entries of Yⱼ by an independent copy. This exchange preserves the law of the
  pair of samples (`swap_law`) and changes Q by Dⱼ = Yⱼ-Yⱼ'. So E Tr (Yⱼ-E Yⱼ)Q^(m+1) is half the mean of
  Tr Dⱼ(Q^(m+1)-Q'^(m+1)), which is at most (m+1)/2 Tr Dⱼ²(Q^m+Q'^m) for even m (`tr_powers_sub`). As
  Dⱼ² ≤ 2r(Yⱼ+Yⱼ'), this gives E Tr Q^(m+2) ≤ (m+1)²(1+4K)r E Tr Q^m (`Pieces.step`).
* **Colors.** The columns uⱼ and uₖ use a common column of Z for few k. So a greedy coloring splits the sum into
  few sums with disjoint sets of entries (`exists_colors`).
* **Truncation.** Yⱼ is replaced by zero if a column of Z which it uses has more than D entries (`piece`). This has a
  small probability (`load_likely`) and changes the mean by little. The other columns uⱼ are short (`column_le`).

A fixed moment suffices, since r is at most a negative power of n (`gram_finite`). -/
open Finset Matrix Real MeasureTheory Filter Topology
open scoped NNReal ComplexOrder
noncomputable section
namespace SparseEdge.Giant
open SingularValues Green.Micro
variable {n : ℕ}

/-- Bounded entries, and few of them in every row and column. -/
structure Sparse {n : ℕ} (L : ℝ) (S : Matrix (Fin n) (Fin n) ℂ) : Prop where
  entry : ∀ i j, ‖S i j‖ ≤ L
  row : ∀ i, (#{j | S i j ≠ 0} : ℝ) ≤ L
  col : ∀ j, (#{i | S i j ≠ 0} : ℝ) ≤ L

namespace Gram

/-! ### Traces of Hermitian matrices -/

/-- The real part of the trace. -/
def tr : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ := Complex.reLm ∘ₗ (traceLinearMap (Fin n) ℝ ℂ)

lemma tr_comm (X Y : Matrix (Fin n) (Fin n) ℂ) : tr (X*Y) = tr (Y*X) := congrArg Complex.re (trace_mul_comm X Y)

/-- The traces of all products of powers of two Hermitian matrices, in terms of the eigenvalues. -/
lemma tr_powers {U V : Matrix (Fin n) (Fin n) ℂ} (hU : U.IsHermitian) (hV : V.IsHermitian) :
    ∃ (w : Fin n → Fin n → ℝ) (x y : Fin n → ℝ), (∀ s t, 0 ≤ w s t) ∧ (∀ s, ∑ t, w s t = 1) ∧
      (V.PosSemidef → ∀ t, 0 ≤ y t) ∧ ∀ a b, tr (U^a*V^b) = ∑ s, ∑ t, w s t*(x s^a*y t^b) := by
  have pow {U : Matrix (Fin n) (Fin n) ℂ} (hU : U.IsHermitian) (a : ℕ) : U^a = (hU.eigenvectorUnitary : Matrix _ _ ℂ)*
      diagonal (fun s => ((hU.eigenvalues s^a : ℝ) : ℂ))*(hU.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ := by
    conv_lhs => rw [hU.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply, diagonal_pow]
    congr 3; ext s; simp
  set P := (hU.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  set R := (hV.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  refine ⟨fun s t => ‖(Pᴴ*R) s t‖^2, hU.eigenvalues, hV.eigenvalues, fun _ _ => sq_nonneg _, fun s => ?_,
    fun h => h.eigenvalues_nonneg, fun a b => ?_⟩
  · have e : Pᴴ*R*(Pᴴ*R)ᴴ = 1 := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc R,
        show R*Rᴴ = 1 from Unitary.coe_mul_star_self _, Matrix.one_mul]
      exact Unitary.coe_star_mul_self _
    have := congrArg Complex.re (congrFun₂ e s s)
    rw [Matrix.mul_apply, Complex.re_sum, one_apply_eq, Complex.one_re] at this
    rw [← this]
    refine sum_congr rfl fun t _ => ?_
    rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  set D := diagonal (fun s => ((hU.eigenvalues s^a : ℝ) : ℂ))
  set E := diagonal (fun s => ((hV.eigenvalues s^b : ℝ) : ℂ))
  have e : tr (U^a*V^b) = tr (D*(Pᴴ*R)*(E*(Pᴴ*R)ᴴ)) := by
    rw [pow hU, pow hV, Matrix.mul_assoc, Matrix.mul_assoc, tr_comm]
    exact congrArg tr (by simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]; rfl)
  rw [e]
  change (∑ s, (D*(Pᴴ*R)*(E*(Pᴴ*R)ᴴ)) s s).re = _
  rw [Complex.re_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [Matrix.mul_apply, Complex.re_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [diagonal_mul, diagonal_mul, conjTranspose_apply]
  have : ((hU.eigenvalues s^a : ℝ) : ℂ)*(Pᴴ*R) s t*(((hV.eigenvalues t^b : ℝ) : ℂ)*star ((Pᴴ*R) s t)) =
      ((‖(Pᴴ*R) s t‖^2*(hU.eigenvalues s^a*hV.eigenvalues t^b) : ℝ) : ℂ) := by
    push_cast; rw [← Complex.mul_conj', Complex.star_def]; ring
  rw [this, Complex.ofReal_re]

/-- The scalar inequality behind `tr_powers_sub`. -/
lemma powers_sub (x y : ℝ) {m : ℕ} (hm : Even m) :
    (x-y)*(x^(m+1)-y^(m+1)) ≤ (m+1)/2*((x-y)^2*(x^m+y^m)) := by
  have one (i) (hi : i ∈ range (m+1)) : x^i*y^(m-i)+x^(m-i)*y^i ≤ x^m+y^m := by
    have hi : i ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hi)
    have e (z : ℝ) : z^m = |z|^i*|z|^(m-i) := by rw [← pow_add, Nat.add_sub_cancel' hi, hm.pow_abs]
    have k : 0 ≤ (|x|^i-|y|^i)*(|x|^(m-i)-|y|^(m-i)) := by
      rcases le_total |x| |y| with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (by gcongr)) (sub_nonpos.2 (by gcongr))
      · exact mul_nonneg (sub_nonneg.2 (by gcongr)) (sub_nonneg.2 (by gcongr))
    have a := le_abs_self (x^i*y^(m-i))
    have b := le_abs_self (x^(m-i)*y^i)
    rw [abs_mul, abs_pow, abs_pow] at a b
    rw [e x, e y]; linarith
  have g := geom_sum₂_mul x y (m+1)
  simp only [Nat.add_sub_cancel] at g
  have r : 2*∑ i ∈ range (m+1), x^i*y^(m-i) ≤ (m+1)*(x^m+y^m) := by
    have := sum_le_sum one
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at this
    have rev := sum_range_reflect (fun i => x^i*y^(m-i)) (m+1)
    rw [two_mul]; nth_rw 2 [← rev]
    refine le_trans (le_of_eq ?_) (this.trans_eq (by push_cast; ring))
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hi : i ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hi)
    rw [show m+1-1-i = m-i by omega, show m-(m-i) = i by omega]
  rw [← g]
  nlinarith [mul_le_mul_of_nonneg_right r (sq_nonneg (x-y))]

/-- **The difference of two odd powers.** -/
lemma tr_powers_sub {U V : Matrix (Fin n) (Fin n) ℂ} (hU : U.IsHermitian) (hV : V.IsHermitian) {m : ℕ} (hm : Even m) :
    tr ((U-V)*(U^(m+1)-V^(m+1))) ≤ (m+1)/2*tr ((U-V)*(U-V)*(U^m+V^m)) := by
  obtain ⟨w, x, y, w0, -, -, h⟩ := tr_powers hU hV
  have move (a b c : ℕ) : tr (V^b*U^a*V^c) = tr (U^a*V^(b+c)) := by
    rw [Matrix.mul_assoc, tr_comm, Matrix.mul_assoc, ← pow_add, add_comm c]
  have move' (a b c : ℕ) : tr (U^a*V^b*U^c) = tr (U^(a+c)*V^b) := by
    rw [tr_comm, ← Matrix.mul_assoc, ← pow_add, add_comm c]
  have l : tr ((U-V)*(U^(m+1)-V^(m+1))) = tr (U^(m+2)*V^0)-tr (U^1*V^(m+1))-tr (U^(m+1)*V^1)+tr (U^0*V^(m+2)) := by
    have e : (U-V)*(U^(m+1)-V^(m+1)) = U^(m+2)*V^0-U^1*V^(m+1)-V^1*U^(m+1)*V^0+U^0*V^(m+2) := by
      simp only [pow_succ', pow_zero, one_mul, mul_one]; noncomm_ring
    rw [e]; simp only [map_add, map_sub, move, add_zero]
  have r : tr ((U-V)*(U-V)*(U^m+V^m)) = tr (U^(m+2)*V^0)-tr (U^(1+m)*V^1)-tr (U^(m+1)*V^1)+tr (U^m*V^2)
      +tr (U^2*V^m)-tr (U^1*V^(m+1))-tr (U^1*V^(1+m))+tr (U^0*V^(m+2)) := by
    have e : (U-V)*(U-V)*(U^m+V^m) = U^(m+2)*V^0-U^1*V^1*U^m-V^1*U^(m+1)*V^0+V^2*U^m*V^0+U^2*V^m-U^1*V^(m+1)
        -V^1*U^1*V^m+U^0*V^(m+2) := by
      simp only [pow_succ', pow_zero, one_mul, mul_one]; noncomm_ring
    rw [e]; simp only [map_add, map_sub, move, move', add_zero]
  rw [l, r]; simp only [h, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun s _ => sum_le_sum fun t _ => ?_
  have := mul_le_mul_of_nonneg_left (powers_sub (x s) (y t) hm) (w0 s t)
  refine le_trans (le_of_eq ?_) (this.trans_eq ?_) <;> ring

/-- Interpolation between even powers. -/
lemma tr_odd {U : Matrix (Fin n) (Fin n) ℂ} (hU : U.IsHermitian) {m : ℕ} (hm : Even m) (c : ℝ) :
    c*tr (U^(m+1)) ≤ tr (U^(m+2))/2+c^2/2*tr (U^m) := by
  obtain ⟨w, x, y, w0, -, -, h⟩ := tr_powers hU hU
  have h (a) : tr (U^a) = ∑ s, ∑ t, w s t*x s^a := by simpa using h a 0
  simp only [h, mul_sum, sum_div, ← sum_add_distrib]
  refine sum_le_sum fun s _ => sum_le_sum fun t _ => ?_
  have := mul_nonneg (mul_nonneg (w0 s t) (hm.pow_nonneg (x s))) (sq_nonneg (x s-c))
  have e : w s t*x s^(m+2)/2+c^2/2*(w s t*x s^m)-c*(w s t*x s^(m+1)) = w s t*x s^m*(x s-c)^2/2 := by ring
  linarith

/-- The trace against an even power is monotone. -/
lemma tr_even {U X : Matrix (Fin n) (Fin n) ℂ} (hU : U.IsHermitian) (hX : X.PosSemidef) {m : ℕ} (hm : Even m) :
    0 ≤ tr (X*U^m) := by
  obtain ⟨k, rfl⟩ := hm
  rw [pow_add, ← Matrix.mul_assoc, tr_comm, ← Matrix.mul_assoc]
  have := (hX.conjTranspose_mul_mul_same (U^k)).trace_nonneg
  rw [(hU.pow k).eq] at this
  exact (Complex.le_def.1 this).1

/-- The matrix of the form |⟨y,·⟩|². -/
def proj (y : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := vecMulVec y (star y)

lemma tr_proj (X : Matrix (Fin n) (Fin n) ℂ) (y : Fin n → ℂ) : tr (X*proj y) = (star y ⬝ᵥ X *ᵥ y).re := by
  rw [proj, mul_vecMulVec, dotProduct_comm, ← trace_vecMulVec]; rfl

lemma tr_proj_one (y : Fin n → ℂ) : tr (proj y) = ∑ i, ‖y i‖^2 := by
  have := tr_proj 1 y
  rw [Matrix.one_mul, one_mulVec, dotProduct, Complex.re_sum] at this
  rw [this]
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- **The trace of an even power bounds the quadratic form.** -/
lemma tr_form {U : Matrix (Fin n) (Fin n) ℂ} (hU : U.IsHermitian) {m : ℕ} (hm : Even m) (m0 : m ≠ 0) {θ : ℝ}
    (hθ : 0 ≤ θ) (h : tr (U^m) ≤ θ^m) (y : Fin n → ℂ) : |tr (U*proj y)| ≤ θ*∑ i, ‖y i‖^2 := by
  have hP : (proj y).PosSemidef := posSemidef_vecMulVec_self_star y
  obtain ⟨w, x, z, w0, w1, z0, e⟩ := tr_powers hU hP.isHermitian
  have x1 (s) : |x s| ≤ θ := by
    refine le_of_pow_le_pow_left₀ m0 hθ (le_trans ?_ h)
    have := e m 0
    simp only [pow_zero, mul_one, ← sum_mul, w1, one_mul] at this
    rw [this, hm.pow_abs]
    exact single_le_sum (f := fun s => x s^m) (fun i _ => hm.pow_nonneg _) (mem_univ s)
  have a := e 1 1
  have b := e 0 1
  simp only [pow_zero, pow_one, one_mul] at a b
  rw [← tr_proj_one, a, b, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg (w0 s t), abs_of_nonneg (z0 hP t)]
  have := mul_le_mul_of_nonneg_right (x1 s) (mul_nonneg (w0 s t) (z0 hP t))
  linarith

/-! ### Exchangeable pairs -/

/-- A map of pairs of pairs in each coordinate. -/
private lemma pi_swap {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {f : ι → Ω × Ω → Ω × Ω} (h : ∀ i, MeasurePreserving (f i) (ρ.prod ρ) (ρ.prod ρ)) :
    MeasurePreserving (fun x : (ι → Ω) × (ι → Ω) => (fun i => (f i (x.1 i, x.2 i)).1, fun i => (f i (x.1 i, x.2 i)).2))
      ((Measure.pi fun _ => ρ).prod (Measure.pi fun _ => ρ)) ((Measure.pi fun _ => ρ).prod (Measure.pi fun _ => ρ)) :=
  (measurePreserving_arrowProdEquivProdArrow Ω Ω ι (fun _ => ρ) fun _ => ρ).comp ((measurePreserving_pi _ _ h).comp
    ((measurePreserving_arrowProdEquivProdArrow Ω Ω ι (fun _ => ρ) fun _ => ρ).symm _))

/-- **The exchange of the entries on T preserves the law of two independent samples.** -/
theorem swap_law {p : unitInterval} (T : Fin n → Fin n → Bool) :
    MeasurePreserving (fun x : Sample n × Sample n => (mix T x.1 x.2, mix T x.2 x.1))
      ((bernoulliMatrix n p).prod (bernoulliMatrix n p)) ((bernoulliMatrix n p).prod (bernoulliMatrix n p)) := by
  refine pi_swap (f := fun i (x : (Fin n → Bool) × (Fin n → Bool)) => (fun j => if T i j then x.2 j else x.1 j,
    fun j => if T i j then x.1 j else x.2 j)) fun i => pi_swap (f := fun j (x : Bool × Bool) =>
      (if T i j then x.2 else x.1, if T i j then x.1 else x.2)) fun j => ?_
  cases T i j
  · exact MeasurePreserving.id _
  · exact Measure.measurePreserving_swap

/-- Positive semidefinite random matrices that depend on disjoint sets of entries, with Y² ≤ rY, and their means. -/
structure Pieces (p : unitInterval) (s : Finset (Fin n)) (T : Fin n → Fin n → Fin n → Bool)
    (Y : Fin n → Sample n → Matrix (Fin n) (Fin n) ℂ) (M : Fin n → Matrix (Fin n) (Fin n) ℂ) (K r : ℝ) : Prop where
  disj : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∀ i a, T j i a → T k i a = false
  loc : ∀ j A B, (∀ i a, T j i a → A i a = B i a) → Y j A = Y j B
  pos : ∀ j A, (Y j A).PosSemidef
  sq : ∀ j A, (r • Y j A-Y j A*Y j A).PosSemidef
  mean : ∀ j P, ∫ A, tr (Y j A*P) ∂bernoulliMatrix n p = tr (M j*P)
  le : (K • 1-∑ j ∈ s, M j).PosSemidef

/-- The deviation of the sum from its mean. -/
def dev (s : Finset (Fin n)) (Y : Fin n → Sample n → Matrix (Fin n) (Fin n) ℂ) (M : Fin n → Matrix (Fin n) (Fin n) ℂ)
    (A : Sample n) : Matrix (Fin n) (Fin n) ℂ := ∑ j ∈ s, Y j A-∑ j ∈ s, M j

namespace Pieces
variable {p : unitInterval} {s : Finset (Fin n)} {T : Fin n → Fin n → Fin n → Bool}
  {Y : Fin n → Sample n → Matrix (Fin n) (Fin n) ℂ} {M : Fin n → Matrix (Fin n) (Fin n) ℂ} {K r : ℝ}

lemma herm (h : Pieces p s T Y M K r) (A : Sample n) : (dev s Y M A).IsHermitian := by
  have a : (K • (1 : Matrix (Fin n) (Fin n) ℂ)).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, conjTranspose_one, star_trivial]
  have b := a.sub h.le.isHermitian
  rw [sub_sub_cancel] at b
  exact (posSemidef_sum s fun j _ => h.pos j A).isHermitian.sub b

/-- The exchange on T changes one summand only. -/
lemma dev_mix (h : Pieces p s T Y M K r) {j : Fin n} (hj : j ∈ s) (A B : Sample n) :
    dev s Y M A-dev s Y M (mix (T j) A B) = Y j A-Y j B := by
  rw [dev, dev, sub_sub_sub_cancel_right, ← sum_sub_distrib, sum_eq_single_of_mem j hj fun k hk ne => ?_]
  · rw [h.loc j (mix (T j) A B) B fun i a t => by simp [mix, t]]
  · rw [h.loc k (mix (T j) A B) A fun i a t => by simp [mix, h.disj k hk j hj ne i a t], sub_self]

/-- **One summand against an odd power of the deviation.** -/
lemma pair (h : Pieces p s T Y M K r) {m : ℕ} (hm : Even m) {j : Fin n} (hj : j ∈ s) :
    ∫ A, tr ((Y j A-M j)*dev s Y M A^(m+1)) ∂bernoulliMatrix n p ≤
      (m+1)*r*(∫ A, tr (Y j A*dev s Y M A^m) ∂bernoulliMatrix n p+
        ∫ A, tr (M j*dev s Y M A^m) ∂bernoulliMatrix n p) := by
  set P := bernoulliMatrix n p
  let Q := dev s Y M
  let D (x : Sample n × Sample n) := Y j x.1-Y j x.2
  let σ (x : Sample n × Sample n) := (mix (T j) x.1 x.2, mix (T j) x.2 x.1)
  have swap (F : Sample n × Sample n → ℝ) : ∫ x, F (σ x) ∂P.prod P = ∫ x, F x ∂P.prod P := by
    have := integral_map (μ := P.prod P) (φ := σ) (f := F) (measurable_of_finite _).aemeasurable
      (measurable_of_finite _).aestronglyMeasurable
    rwa [(swap_law (T j)).map_eq, eq_comm] at this
  have Dσ (x) : D (σ x) = -D x := by
    simp only [D, σ]
    rw [h.loc j (mix (T j) x.1 x.2) x.2 fun i a t => by simp [mix, t],
      h.loc j (mix (T j) x.2 x.1) x.1 fun i a t => by simp [mix, t], neg_sub]
  have mean (X) : ∫ A, tr (Y j A*X) ∂P = tr (M j*X) := h.mean j X
  have split (k : ℕ) (c : ℝ) : ∫ x, tr (Y j x.1*Q x.1^k)+c*tr (Y j x.2*Q x.1^k) ∂P.prod P =
      ∫ A, tr (Y j A*Q A^k) ∂P+c*∫ A, tr (M j*Q A^k) ∂P := by
    rw [integral_prod _ .of_finite]
    mean_simp [mean]
  have a : ∫ A, tr ((Y j A-M j)*Q A^(m+1)) ∂P = ∫ x, tr (D x*Q x.1^(m+1)) ∂P.prod P := by
    have := split (m+1) (-1)
    simp only [neg_one_mul, ← sub_eq_add_neg] at this
    simp only [D, sub_mul, map_sub, this]
    mean_simp
  have b : 2*∫ x, tr (D x*Q x.1^(m+1)) ∂P.prod P = ∫ x, tr (D x*(Q x.1^(m+1)-Q (σ x).1^(m+1))) ∂P.prod P := by
    have := swap fun x => tr (D x*Q x.1^(m+1))
    simp only [Dσ, neg_mul, map_neg] at this
    simp only [mul_sub, map_sub]
    mean_simp at this ⊢
    linarith
  have c : ∫ x, tr (D x*D x*(Q x.1^m+Q (σ x).1^m)) ∂P.prod P = 2*∫ x, tr (D x*D x*Q x.1^m) ∂P.prod P := by
    have := swap fun x => tr (D x*D x*Q x.1^m)
    simp only [Dσ, neg_mul_neg] at this
    simp only [mul_add, map_add]
    mean_simp [this]
    ring
  have e (x) : tr (D x*(Q x.1^(m+1)-Q (σ x).1^(m+1))) ≤ (m+1)/2*tr (D x*D x*(Q x.1^m+Q (σ x).1^m)) := by
    have := tr_powers_sub (h.herm x.1) (h.herm (σ x).1) hm
    rwa [h.dev_mix hj] at this
  have f (x) : tr (D x*D x*Q x.1^m) ≤ 2*r*(tr (Y j x.1*Q x.1^m)+1*tr (Y j x.2*Q x.1^m)) := by
    have c := posSemidef_conjTranspose_mul_self (Y j x.1+Y j x.2)
    rw [((h.pos j x.1).add (h.pos j x.2)).isHermitian.eq] at c
    have q := (((h.sq j x.1).add (h.sq j x.2)).add ((h.sq j x.1).add (h.sq j x.2))).add c
    have t := tr_even (h.herm x.1) q hm
    have e : r • Y j x.1-Y j x.1*Y j x.1+(r • Y j x.2-Y j x.2*Y j x.2)+(r • Y j x.1-Y j x.1*Y j x.1+
        (r • Y j x.2-Y j x.2*Y j x.2))+(Y j x.1+Y j x.2)*(Y j x.1+Y j x.2) =
        (2*r) • (Y j x.1+Y j x.2)-D x*D x := by
      simp only [D, two_mul, add_smul, smul_add]; noncomm_ring
    rw [e, sub_mul, smul_mul_assoc, add_mul, map_sub, map_smul, map_add, smul_eq_mul] at t
    simp only [Q]; linarith
  have g := FiniteMean.mono (P := P.prod P) e
  have k := FiniteMean.mono (P := P.prod P) f
  rw [integral_const_mul] at g k
  rw [split, one_mul] at k
  rw [c] at g
  change ∫ A, tr ((Y j A-M j)*Q A^(m+1)) ∂P ≤ _
  rw [a]
  have := mul_le_mul_of_nonneg_left k (show (0:ℝ) ≤ m+1 by positivity)
  linarith

/-- **The recursion of the moments.** -/
lemma step (h : Pieces p s T Y M K r) (r0 : 0 ≤ r) (r1 : r ≤ 1) (K0 : 0 ≤ K) {m : ℕ} (hm : Even m) :
    ∫ A, tr (dev s Y M A^(m+2)) ∂bernoulliMatrix n p ≤
      (m+1)^2*(1+4*K)*r*∫ A, tr (dev s Y M A^m) ∂bernoulliMatrix n p := by
  set P := bernoulliMatrix n p
  let Q := dev s Y M
  have a : ∫ A, tr (Q A^(m+2)) ∂P = ∑ j ∈ s, ∫ A, tr ((Y j A-M j)*Q A^(m+1)) ∂P := by
    rw [← FiniteMean.sum]
    refine congrArg _ (funext fun A => ?_)
    rw [← map_sum, ← sum_mul, sum_sub_distrib, pow_succ']; rfl
  have b := sum_le_sum fun j (hj : j ∈ s) => h.pair hm hj
  rw [← mul_sum, sum_add_distrib, ← FiniteMean.sum, ← FiniteMean.sum] at b
  have c (A) : ∑ j ∈ s, tr (M j*Q A^m) ≤ K*tr (Q A^m) := by
    have := tr_even (h.herm A) h.le hm
    rw [sub_mul, smul_mul_assoc, one_mul, map_sub, map_smul, sum_mul, map_sum, smul_eq_mul] at this
    simp only [Q]; linarith
  have e (A) : ∑ j ∈ s, tr (Y j A*Q A^m) = tr (Q A^(m+1))+∑ j ∈ s, tr (M j*Q A^m) := by
    simp only [← map_sum, ← sum_mul, ← map_add, pow_succ', ← add_mul]
    simp only [Q, dev, sub_add_cancel]
  have f (A) : (m+1)*r*(∑ j ∈ s, tr (Y j A*Q A^m)+∑ j ∈ s, tr (M j*Q A^m)) ≤
      1/2*tr (Q A^(m+2))+1/2*((m+1)^2*(1+4*K)*r)*tr (Q A^m) := by
    have o := tr_odd (h.herm A) hm ((m+1)*r)
    have t0 : 0 ≤ tr (Q A^m) := by simpa using tr_even (h.herm A) PosSemidef.one hm
    have k := mul_le_mul_of_nonneg_left (c A) (show 0 ≤ 2*((m+1)*r) by positivity)
    have x : ((m+1)*r)^2/2*tr (Q A^m) ≤ (m+1)^2*r/2*tr (Q A^m) := by
      gcongr; rw [mul_pow]; gcongr; nlinarith
    have y : 2*((m+1)*r)*(K*tr (Q A^m)) ≤ 2*((m+1)^2*r)*(K*tr (Q A^m)) := by
      gcongr; nlinarith [show (0:ℝ) ≤ m by positivity]
    rw [e]; change (m+1)*r*tr (Q A^(m+1)) ≤ _ at o
    change _ ≤ tr (Q A^(m+2))/2+_ at o
    linarith
  have g := FiniteMean.mono (P := P) f
  mean_simp at g b
  change ∫ A, tr (Q A^(m+2)) ∂P ≤ _*∫ A, tr (Q A^m) ∂P
  rw [← a] at b
  linarith

/-- **The even moments.** -/
theorem moment (h : Pieces p s T Y M K r) (r0 : 0 ≤ r) (r1 : r ≤ 1) (K0 : 0 ≤ K) (q : ℕ) :
    ∀ k ≤ q, ∫ A, tr (dev s Y M A^(2*k)) ∂bernoulliMatrix n p ≤ ((2*q)^2*(1+4*K)*r)^k*n := by
  intro k
  induction k with
  | zero => simp [tr]
  | succ k ih =>
    intro hk
    refine (h.step r0 r1 K0 (even_two_mul k)).trans ?_
    rw [pow_succ' (_*r), mul_assoc _ _ (n:ℝ)]
    have x : ((2*k:ℕ):ℝ)+1 ≤ 2*q := by exact_mod_cast (by omega : 2*k+1 ≤ 2*q)
    have nn : 0 ≤ ((2*q)^2*(1+4*K)*r)^k*n := by positivity
    exact (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)).trans (by gcongr)

/-- **The deviation is small as a quadratic form.** -/
theorem small (h : Pieces p s T Y M K r) (r0 : 0 ≤ r) (r1 : r ≤ 1) (K0 : 0 ≤ K) {q : ℕ} (hq : q ≠ 0) {θ : ℝ}
    (hθ : 0 < θ) : (bernoulliMatrix n p).real {A | ¬∀ y, |tr (dev s Y M A*proj y)| ≤ θ*∑ i, ‖y i‖^2} ≤
      ((2*q)^2*(1+4*K)*r/θ^2)^q*n := by
  have t := (h.moment r0 r1 K0 q q le_rfl)
  have nn (A) : 0 ≤ tr (dev s Y M A^(2*q)) := by simpa using tr_even (h.herm A) PosSemidef.one (even_two_mul q)
  have m := mul_meas_ge_le_integral_of_nonneg (.of_forall nn) (.of_finite (μ := bernoulliMatrix n p)) (θ^(2*q))
  rw [div_pow, ← pow_mul, div_mul_eq_mul_div, le_div_iff₀' (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun A hA => ?_) (by positivity)) (m.trans t)
  by_contra c
  exact hA (tr_form (h.herm A) (even_two_mul q) (by omega) hθ.le (not_le.1 c).le)

end Pieces

/-! ### A greedy coloring -/

/-- If every index is related to fewer than k indices, then k colors separate all related indices. -/
lemma exists_colors {R : Fin n → Fin n → Prop} [DecidableRel R] (symm : ∀ i j, R i j → R j i) {k : ℕ}
    (hk : ∀ i, #{j | R i j} < k) : ∃ f : Fin n → ℕ, (∀ i, f i < k) ∧ ∀ i j, i ≠ j → R i j → f i ≠ f j := by
  suffices ∀ s : Finset (Fin n), ∃ f : Fin n → ℕ, (∀ i, f i < k) ∧ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → R i j → f i ≠ f j by
    simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, fun i => (Nat.zero_le _).trans_lt (hk i), by simp⟩
  | insert a s ha ih =>
    obtain ⟨f, f1, f2⟩ := ih
    obtain ⟨c, c1, c2⟩ := exists_mem_notMem_of_card_lt_card
      ((card_image_le (s := {j | R a j}) (f := f)).trans_lt ((hk a).trans_eq (card_range k).symm))
    have ne (j) (h : R a j) : c ≠ f j := fun e => c2 (mem_image.2 ⟨j, by simpa using h, e.symm⟩)
    refine ⟨Function.update f a c, fun i => ?_, fun i hi j hj ij r => ?_⟩
    · by_cases h : i = a
      · subst h; simpa using c1
      · simpa [h] using f1 i
    · by_cases h : i = a <;> by_cases h' : j = a
      · exact absurd (h.trans h'.symm) ij
      · subst h; simpa [h'] using ne j r
      · subst h'; simpa [h] using (ne i (symm _ _ r)).symm
      · simpa [h, h'] using f2 i (mem_of_mem_insert_of_ne hi h) j (mem_of_mem_insert_of_ne hj h') ij r

/-! ### The columns of WZS -/

/-- A Hermitian matrix with a nonnegative form is positive semidefinite. -/
lemma pos_of_tr {X : Matrix (Fin n) (Fin n) ℂ} (hX : X.IsHermitian) (h : ∀ y, 0 ≤ tr (X*proj y)) : X.PosSemidef :=
  .of_dotProduct_mulVec_nonneg hX fun y => Complex.le_def.2
    ⟨(h y).trans_eq (tr_proj X y), (hX.im_star_dotProduct_mulVec_self y).symm⟩

lemma tr_proj_proj (u y : Fin n → ℂ) : tr (proj u*proj y) = ‖star y ⬝ᵥ u‖^2 := by
  have : star y ⬝ᵥ proj u *ᵥ y = ((‖star y ⬝ᵥ u‖^2 : ℝ) : ℂ) := by
    rw [proj, vecMulVec_mulVec, dotProduct_smul, Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def,
      star_dotProduct]
    rfl
  rw [tr_proj, this, Complex.ofReal_re]

/-- The number of the entries in a column. -/
def load (A : Sample n) (a : Fin n) : ℝ := ∑ i, if A i a then 1 else 0

/-- The columns of the noise that enter column j of the product have at most D entries. -/
def Tame (S : Matrix (Fin n) (Fin n) ℂ) (D : ℝ) (j : Fin n) (A : Sample n) : Prop := ∀ a, S a j ≠ 0 → load A a ≤ D

variable (d : ℝ≥0) (p : unitInterval) (W S : Matrix (Fin n) (Fin n) ℂ) (D : ℝ)

/-- Column j of WZS. -/
def column (j : Fin n) (A : Sample n) : Fin n → ℂ := fun k => (W*noise d p A*S) k j

open Classical in
/-- The truncated square of column j. -/
def piece (j : Fin n) (A : Sample n) : Matrix (Fin n) (Fin n) ℂ := if Tame S D j A then proj (column d p W S j A) else 0

/-- Its mean. -/
def center (j : Fin n) : Matrix (Fin n) (Fin n) ℂ := of fun a b => ∫ A, piece d p W S D j A a b ∂bernoulliMatrix n p

variable {d p W S D} {L K w : ℝ}

lemma center_tr (j : Fin n) (X : Matrix (Fin n) (Fin n) ℂ) :
    ∫ A, tr (piece d p W S D j A*X) ∂bernoulliMatrix n p = tr (center d p W S D j*X) := by
  have e (Y : Matrix (Fin n) (Fin n) ℂ) : tr (Y*X) = ∑ a, ∑ b, (Y a b*X b a).re := by
    change (∑ a, (Y*X) a a).re = _
    simp only [Complex.re_sum, Matrix.mul_apply]
  mean_simp [e]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [center, of_apply, ← integral_mul_const]
  exact Complex.reCLM.integral_comp_comm (φ := fun A => piece d p W S D j A a b*X b a) .of_finite

lemma mean_nonneg : 0 ≤ bitVar d p*frob S :=
  mul_nonneg (bitVar_nonneg d p) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

/-- **The second moment of a column.** -/
lemma column_second (j : Fin n) (y : EuclideanSpace ℂ (Fin n)) :
    ∫ A, tr (proj (column d p W S j A)*proj y.ofLp) ∂bernoulliMatrix n p = bitVar d p*(colSq S j*‖lift Wᴴ y‖^2) := by
  have h := apply_second d p (of fun g i => if g = j then ∑ k, star (y k)*W k i else 0) fun a => S a j
  have e : frob (of fun g i => if g = j then ∑ k, star (y k)*W k i else 0) = ‖lift Wᴴ y‖^2 := by
    rw [norm_lift, frob, sum_eq_single_of_mem j (mem_univ j) fun g _ ne => by simp [ne]]
    refine sum_congr rfl fun i _ => ?_
    rw [← norm_star]; simp [star_sum, mul_comm]
  rw [e, mul_comm (‖lift Wᴴ y‖^2)] at h
  refine Eq.trans ?_ h
  refine integral_congr_ae (.of_forall fun A => ?_)
  dsimp only
  rw [sum_eq_single_of_mem j (mem_univ j) fun g _ ne => by simp [mulVec, dotProduct, ne], tr_proj_proj]
  refine congrArg (‖·‖^2) ?_
  have : column d p W S j A = W *ᵥ noise d p A *ᵥ fun a => S a j := by
    rw [mulVec_mulVec]; rfl
  rw [this, dotProduct_mulVec]
  simp [mulVec, vecMul, dotProduct]

/-- The columns are short if the columns of the noise have a small sum. -/
lemma column_le (hS : Sparse L S) (w0 : 0 ≤ w) (hW : ∀ i, colSq W i ≤ w) {A : Sample n} {j : Fin n} {R : ℝ}
    (R0 : 0 ≤ R) (hR : ∀ a, S a j ≠ 0 → ∑ i, ‖noise d p A i a‖ ≤ R) :
    ∑ k, ‖column d p W S j A k‖^2 ≤ (L*(L*R))^2*w := by
  let b (i : Fin n) : ℂ := ∑ a, noise d p A i a*S a j
  have L0 : 0 ≤ L := (norm_nonneg _).trans (hS.entry j j)
  have hb : ∑ i, ‖b i‖ ≤ L*(L*R) := by
    calc ∑ i, ‖b i‖ ≤ ∑ i, ∑ a, ‖S a j‖*‖noise d p A i a‖ :=
          sum_le_sum fun i _ => (norm_sum_le _ _).trans_eq (sum_congr rfl fun a _ => by rw [norm_mul, mul_comm])
      _ = ∑ a, ‖S a j‖*∑ i, ‖noise d p A i a‖ := by rw [sum_comm]; simp only [mul_sum]
      _ ≤ ∑ a, if S a j ≠ 0 then L*R else 0 := sum_le_sum fun a _ => by
          split_ifs with h
          · gcongr
            · exact hS.entry a j
            · exact hR a h
          · simp [not_not.1 h]
      _ = #{a | S a j ≠ 0}*(L*R) := by rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ _ := by gcongr; exact hS.col j
  have one (k) : ‖column d p W S j A k‖^2 ≤ (∑ i, ‖b i‖)*∑ i, ‖b i‖*‖W k i‖^2 := by
    have e : column d p W S j A k = ∑ i, W k i*b i := by rw [column, Matrix.mul_assoc]; rfl
    rw [e]
    calc _ ≤ (∑ i, ‖W k i‖*‖b i‖)^2 := by
          gcongr; exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun i _ => norm_mul _ _)
      _ ≤ _ := sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => norm_nonneg _) (fun i _ => by positivity)
          fun i _ => by rw [mul_pow, sq ‖b i‖]; exact le_of_eq (by ring)
  calc _ ≤ (∑ i, ‖b i‖)*∑ i, ‖b i‖*colSq W i := by
        refine (sum_le_sum fun k _ => one k).trans_eq ?_
        rw [← mul_sum, sum_comm]; simp only [colSq, mul_sum]
    _ ≤ (∑ i, ‖b i‖)*∑ i, ‖b i‖*w := by gcongr with i; exact hW i
    _ = (∑ i, ‖b i‖)^2*w := by rw [← sum_mul]; ring
    _ ≤ _ := by gcongr

/-- The sum of a column of the noise. -/
lemma noise_col (hd : 1 ≤ d) (A : Sample n) (a : Fin n) : ∑ i, ‖noise d p A i a‖ ≤ load A a+n*p := by
  have one (i) : ‖noise d p A i a‖ ≤ (if A i a then 1 else 0)+p := by
    have s : 1 ≤ √(d:ℝ) := one_le_sqrt.2 (by exact_mod_cast hd)
    have p0 := p.2.1
    rw [noise, of_apply, Complex.norm_real, centerBit, norm_div, Real.norm_of_nonneg (sqrt_nonneg _)]
    refine (div_le_self (norm_nonneg _) s).trans ((norm_sub_le _ _).trans ?_)
    rw [Real.norm_of_nonneg p0]
    split_ifs <;> simp
  refine (sum_le_sum fun i _ => one i).trans_eq ?_
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl

lemma load_le (A : Sample n) (a : Fin n) : load A a ≤ n := by
  refine (sum_le_sum fun i _ => show (if A i a then (1:ℝ) else 0) ≤ 1 by split_ifs <;> norm_num).trans_eq ?_
  simp

/-- **The truncated squares of the columns satisfy the conditions of the moment bound**, if they use disjoint columns
of the noise. -/
theorem pieces (hd : 1 ≤ d) (hp : n*(p:ℝ) ≤ d) (hS : Sparse L S) (w0 : 0 ≤ w) (hW : ∀ i, colSq W i ≤ w)
    (hW' : ∀ u, ‖lift Wᴴ u‖ ≤ ‖u‖) (hK : bitVar d p*frob S ≤ K) (D0 : 0 ≤ D) {s : Finset (Fin n)}
    (hs : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∀ a, S a j ≠ 0 → S a k = 0) :
    Pieces p s (fun j _ a => decide (S a j ≠ 0)) (piece d p W S D) (center d p W S D) K ((L*(L*(D+d)))^2*w) := by
  classical
  have pos (j A) : (piece d p W S D j A).PosSemidef := by
    unfold piece; split_ifs
    · exact posSemidef_vecMulVec_self_star _
    · exact .zero
  have herm (j) : (center d p W S D j).IsHermitian := by
    ext a b
    rw [conjTranspose_apply, center, of_apply, of_apply, Complex.star_def, ← integral_conj]
    exact congrArg _ (funext fun A => (pos j A).isHermitian.apply a b)
  refine ⟨fun j hj k hk ne i a h => by simpa using hs j hj k hk ne a (by simpa using h), fun j A B h => ?_, pos,
    fun j A => ?_, center_tr, ?_⟩
  · have e (a) (ha : S a j ≠ 0) (i) : A i a = B i a := h i a (by simpa using ha)
    have t : Tame S D j A ↔ Tame S D j B := forall_congr' fun a => imp_congr_right fun ha => by simp only [load, e a ha]
    have c : column d p W S j A = column d p W S j B := by
      funext k
      rw [column, column, Matrix.mul_apply, Matrix.mul_apply]
      refine sum_congr rfl fun a _ => ?_
      by_cases ha : S a j = 0
      · simp [ha]
      · simp only [Matrix.mul_apply, noise, of_apply, e a ha]
    simp only [piece, t, c]
  · unfold piece; split_ifs with t
    · set u := column d p W S j A
      have b : ∑ k, ‖u k‖^2 ≤ (L*(L*(D+d)))^2*w := column_le hS w0 hW (by positivity) fun a ha =>
        (noise_col hd A a).trans (add_le_add (t a ha) hp)
      have e : proj u*proj u = (∑ k, ‖u k‖^2) • proj u := by
        have : star u ⬝ᵥ u = ((∑ k, ‖u k‖^2 : ℝ) : ℂ) := by
          push_cast; exact sum_congr rfl fun k _ => Complex.conj_mul' _
        rw [proj, vecMulVec_mul_vecMulVec, this]
        ext a b; simp [vecMulVec_apply]; ring
      rw [e, ← sub_smul]
      exact (posSemidef_vecMulVec_self_star u).smul (sub_nonneg.2 b)
    · simpa using PosSemidef.zero
  · refine pos_of_tr ?_ fun y => ?_
    · refine IsHermitian.sub (by rw [IsHermitian, conjTranspose_smul, conjTranspose_one, star_trivial]) ?_
      rw [IsHermitian, conjTranspose_sum]; exact sum_congr rfl fun j _ => herm j
    have n1 : tr (proj y) = ‖WithLp.toLp 2 y‖^2 := by
      have := tr_proj_one y; rwa [EuclideanSpace.norm_sq_eq]
    rw [sub_mul, smul_mul_assoc, one_mul, map_sub, map_smul, sum_mul, map_sum, n1, smul_eq_mul, sub_nonneg]
    have one (j) : tr (center d p W S D j*proj y) ≤ bitVar d p*(colSq S j*‖lift Wᴴ (WithLp.toLp 2 y)‖^2) := by
      rw [← center_tr, ← column_second]
      refine FiniteMean.mono fun A => ?_
      unfold piece; split_ifs
      · rfl
      · rw [Matrix.zero_mul, map_zero, tr_proj_proj]; positivity
    calc _ ≤ ∑ j, bitVar d p*(colSq S j*‖lift Wᴴ (WithLp.toLp 2 y)‖^2) := by
          refine (sum_le_sum fun j _ => one j).trans (sum_le_univ_sum_of_nonneg fun j => ?_)
          have := bitVar_nonneg d p
          have : 0 ≤ colSq S j := sum_nonneg fun _ _ => by positivity
          positivity
      _ = bitVar d p*frob S*‖lift Wᴴ (WithLp.toLp 2 y)‖^2 := by rw [← mul_sum, ← sum_mul, ← frob_col, mul_assoc]
      _ ≤ K*‖WithLp.toLp 2 y‖^2 := by
          have := hW' (WithLp.toLp 2 y)
          have := (mean_nonneg (d := d) (p := p) (S := S)).trans hK
          gcongr

/-- **The bound for a fixed n.** -/
theorem gram_finite (hd : 1 ≤ d) (hp : n*(p:ℝ) ≤ d) (hS : Sparse L S) (w0 : 0 ≤ w) (hW : ∀ i, colSq W i ≤ w)
    (hW' : ∀ u, ‖lift Wᴴ u‖ ≤ ‖u‖) (hK : bitVar d p*frob S ≤ K) (D0 : 0 ≤ D) {δ θ : ℝ} (hθ : 0 < θ)
    (hδ : (bernoulliMatrix n p).real {A | ¬∀ a, load A a ≤ D} ≤ δ) (hr : (L*(L*(D+d)))^2*w ≤ 1)
    (small : δ*(n*((L*(L*(n+d)))^2*w)) ≤ θ/2) {k : ℕ} (hk : L*L < k) {q : ℕ} (hq : q ≠ 0) :
    (bernoulliMatrix n p).real {A | ¬∀ y, |‖lift (W*noise d p A*S)ᴴ y‖^2-bitVar d p*frob S*‖lift Wᴴ y‖^2| ≤ θ*‖y‖^2} ≤
      δ+k*(((2*q)^2*(1+4*K)*((L*(L*(D+d)))^2*w)/(θ/(2*k))^2)^q*n) := by
  classical
  set P := bernoulliMatrix n p
  have K0 : 0 ≤ K := mean_nonneg.trans hK
  have k0 : (0:ℝ) < k := (mul_self_nonneg L).trans_lt hk
  -- the colors
  obtain ⟨f, f1, f2⟩ := exists_colors (n := n) (R := fun i j => ∃ a, S a i ≠ 0 ∧ S a j ≠ 0)
    (fun i j ⟨a, h, h'⟩ => ⟨a, h', h⟩) (k := k) fun i => by
      have L0 : 0 ≤ L := (norm_nonneg _).trans (hS.entry i i)
      have b : ({j | ∃ a, S a i ≠ 0 ∧ S a j ≠ 0} : Finset (Fin n)) ⊆
          ({a | S a i ≠ 0} : Finset (Fin n)).biUnion fun a => {j | S a j ≠ 0} := fun j hj => by simpa using hj
      have : (#{j | ∃ a, S a i ≠ 0 ∧ S a j ≠ 0} : ℝ) ≤ L*L := by
        calc _ ≤ ∑ a with S a i ≠ 0, (#{j | S a j ≠ 0} : ℝ) := by exact_mod_cast (card_le_card b).trans card_biUnion_le
          _ ≤ ∑ a with S a i ≠ 0, L := sum_le_sum fun a _ => hS.row a
          _ = #{a | S a i ≠ 0}*L := by rw [sum_const, nsmul_eq_mul]
          _ ≤ L*L := by gcongr; exact hS.col i
      exact_mod_cast this.trans_lt hk
  let s (c : ℕ) : Finset (Fin n) := {j | f j = c}
  have H (c) := pieces (D := D) hd hp hS w0 hW hW' hK D0 (s := s c) fun i hi j hj ne a h => by
    by_contra h'
    exact f2 i j ne ⟨a, h, h'⟩ ((mem_filter.1 hi).2.trans (mem_filter.1 hj).2.symm)
  let Q (c : ℕ) := dev (s c) (piece d p W S D) (center d p W S D)
  let E (c : ℕ) : Set (Sample n) := {A | ¬∀ y, |tr (Q c A*proj y)| ≤ θ/(2*k)*∑ i, ‖y i‖^2}
  -- the error in the means
  have mean (y : EuclideanSpace ℂ (Fin n)) : |∑ j, tr (center d p W S D j*proj y.ofLp)-
      bitVar d p*frob S*‖lift Wᴴ y‖^2| ≤ θ/2*‖y‖^2 := by
    let B : Set (Sample n) := {A | ¬∀ a, load A a ≤ D}
    let m := (L*(L*(n+d)))^2*w
    have one (j A) : |tr (piece d p W S D j A*proj y.ofLp)-tr (proj (column d p W S j A)*proj y.ofLp)| ≤
        B.indicator 1 A*(m*‖y‖^2) := by
      unfold piece; split_ifs with t
      · rw [sub_self, abs_zero]
        exact mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (by positivity)
      · have hA : A ∈ B := fun h => t fun a _ => h a
        rw [Matrix.zero_mul, map_zero, zero_sub, abs_neg, tr_proj_proj, abs_of_nonneg (by positivity),
          Set.indicator_of_mem hA, Pi.one_apply, one_mul]
        have c : ∑ k, ‖column d p W S j A k‖^2 ≤ m := column_le hS w0 hW (by positivity) fun a _ =>
          (noise_col hd A a).trans (add_le_add (load_le A a) hp)
        calc _ ≤ (∑ i, ‖y i‖*‖column d p W S j A i‖)^2 := by
              gcongr; exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun i _ => by simp)
          _ ≤ (∑ i, ‖y i‖^2)*∑ i, ‖column d p W S j A i‖^2 := sum_mul_sq_le_sq_mul_sq _ _ _
          _ ≤ _ := by rw [← EuclideanSpace.norm_sq_eq, mul_comm]; gcongr
    have e (j) : |tr (center d p W S D j*proj y.ofLp)-bitVar d p*(colSq S j*‖lift Wᴴ y‖^2)| ≤ δ*(m*‖y‖^2) := by
      have : ∫ A, B.indicator (1 : Sample n → ℝ) A ∂P ≤ δ :=
        (integral_indicator_one B.toFinite.measurableSet).trans_le hδ
      rw [← center_tr, ← column_second, ← FiniteMean.sub]
      integrate one j
      gcongr
    rw [frob_col, mul_sum, sum_mul, ← sum_sub_distrib]
    calc _ ≤ ∑ j : Fin n, δ*(m*‖y‖^2) := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => by
          rw [mul_assoc]; exact e j)
      _ = δ*(n*m)*‖y‖^2 := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ _ := by gcongr
  -- outside the exceptional sets
  have sub : {A | ¬∀ y, |‖lift (W*noise d p A*S)ᴴ y‖^2-bitVar d p*frob S*‖lift Wᴴ y‖^2| ≤ θ*‖y‖^2} ⊆
      {A | ¬∀ a, load A a ≤ D} ∪ ⋃ c ∈ range k, E c := by
    intro A hA
    by_contra h
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists, E, Set.mem_ofPred_eq, not_not] at h
    refine hA fun y => ?_
    have a : ‖lift (W*noise d p A*S)ᴴ y‖^2 = ∑ j, tr (piece d p W S D j A*proj y.ofLp) := by
      rw [norm_lift]
      refine sum_congr rfl fun j _ => ?_
      rw [piece, ite_eq_left (show Tame S D j A from fun a _ => h.1 a), tr_proj_proj, ← norm_star]
      simp [star_sum, dotProduct, column, mul_comm]
    have b : ∑ c ∈ range k, tr (Q c A*proj y.ofLp) =
        ∑ j, tr (piece d p W S D j A*proj y.ofLp)-∑ j, tr (center d p W S D j*proj y.ofLp) := by
      simp only [Q, dev, sub_mul, map_sub, sum_mul, map_sum, sum_sub_distrib, s]
      have m : ∀ j ∈ (univ : Finset (Fin n)), f j ∈ range k := fun j _ => mem_range.2 (f1 j)
      rw [sum_fiberwise_of_maps_to m, sum_fiberwise_of_maps_to m]
    have c : |∑ c ∈ range k, tr (Q c A*proj y.ofLp)| ≤ θ/2*‖y‖^2 := by
      calc _ ≤ ∑ c ∈ range k, θ/(2*k)*‖y‖^2 := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c hc => by
            rw [EuclideanSpace.norm_sq_eq]; exact h.2 c hc y.ofLp)
        _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; field_simp
    have e := mean y
    rw [b, ← a] at c
    calc _ = |(‖lift (W*noise d p A*S)ᴴ y‖^2-∑ j, tr (center d p W S D j*proj y.ofLp))+
          (∑ j, tr (center d p W S D j*proj y.ofLp)-bitVar d p*frob S*‖lift Wᴴ y‖^2)| := by rw [sub_add_sub_cancel]
      _ ≤ θ/2*‖y‖^2+θ/2*‖y‖^2 := (abs_add_le _ _).trans (add_le_add c e)
      _ = _ := by ring
  refine (measureReal_mono sub (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans (add_le_add hδ ?_))
  refine (measureReal_biUnion_finset_le _ _).trans ((sum_le_sum fun c _ =>
    (H c).small (by positivity) hr K0 hq (by positivity)).trans_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul]

/-- **The columns of the noise have few entries.** -/
lemma load_likely (hp : n*(p:ℝ) ≤ d) (hn : 0 < n) :
    (bernoulliMatrix n p).real {A | ¬∀ a, load A a ≤ 2*d+6*log n} ≤ ((n:ℝ)^5)⁻¹ := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have one (a : Fin n) : (bernoulliMatrix n p).real {A | ¬load A a ≤ 2*d+6*log n} ≤ ((n:ℝ)^6)⁻¹ := by
    have t := (Green.Micro.freshBits_matrix (ι := Fin n) (κ := Fin n) p).count_tail (univ ×ˢ {a}) (6*log n)
    have e : exp (-(6*log n)) = ((n:ℝ)^6)⁻¹ := by
      rw [exp_neg, show 6*log n = ((6:ℕ):ℝ)*log n by norm_num, exp_nat_mul, exp_log n0]
    rw [e] at t
    refine (measureReal_mono (fun A hA => ?_) (measure_ne_top _ _)).trans t
    have x : exp 1-1 ≤ 2 := by linarith [exp_one_lt_three]
    have x0 : 0 ≤ exp 1-1 := by linarith [add_one_le_exp (1:ℝ)]
    have y : (exp 1-1)*(n*(p:ℝ)) ≤ 2*d := mul_le_mul x hp (mul_nonneg n0.le p.2.1) (by norm_num)
    have hA := not_le.1 hA
    simp only [Set.mem_ofPred_eq, card_product, card_univ, Fintype.card_fin, card_singleton, mul_one, sum_product,
      sum_singleton]
    change _ ≤ load A a
    linarith
  calc _ ≤ (bernoulliMatrix n p).real (⋃ a ∈ (univ : Finset (Fin n)), {A | ¬load A a ≤ 2*d+6*log n}) := by
        refine measureReal_mono (fun A hA => ?_) (measure_ne_top _ _)
        obtain ⟨a, ha⟩ := not_forall.1 hA
        exact Set.mem_biUnion (mem_coe.2 (mem_univ a)) ha
    _ ≤ ∑ a : Fin n, ((n:ℝ)^6)⁻¹ := (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun a _ => one a)
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

end Gram
open Gram

/-- **The matrix (WZS)(WZS)ᴴ is close to its mean in operator norm.** -/
theorem gram_operator {d γ C θ : ℝ} (hd : 1 < d) (hγ : 0 < γ) (hC : 0 < C) (hθ : 0 < θ) :
    ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop, ∀ W S : Matrix (Fin n) (Fin n) ℂ,
      (∀ u, ‖lift Wᴴ u‖ ≤ ‖u‖) → (∀ j, colSq W j ≤ (n:ℝ)^(-γ)) → Sparse (C*log n) S →
      bitVar d.toNNReal (edgeProb d.toNNReal n)*frob S ≤ C →
      (bernoulliMatrix n (edgeProb d.toNNReal n)).real {A | ¬∀ y,
        |‖lift (W*noise d.toNNReal (edgeProb d.toNNReal n) A*S)ᴴ y‖^2-
          bitVar d.toNNReal (edgeProb d.toNNReal n)*frob S*‖lift Wᴴ y‖^2| ≤ θ*‖y‖^2} ≤ t n := by
  have d0 : 0 < d := by linarith
  have dd : (d.toNNReal : ℝ) = d := Real.coe_toNNReal d d0.le
  let L (n : ℕ) := C*log n
  let D (n : ℕ) := 2*d+6*log n
  let k (n : ℕ) := ⌊L n*L n⌋₊+1
  obtain ⟨q, hq⟩ := exists_nat_gt (1/γ)
  rw [div_lt_iff₀ hγ] at hq
  have q0 : q ≠ 0 := by rintro rfl; norm_num at hq
  -- the orders of magnitude
  have sL : Subpower L := (sp_const C).mul sp_log
  have sX : Subpower fun n => (L n*(L n*(D n+d)))^2 :=
    (sL.mul (sL.mul (((sp_const (2*d)).add ((sp_const 6).mul sp_log)).add (sp_const d)))).pow 2
  have sk : Subpower fun n => (k n : ℝ) := ((sL.mul sL).add (sp_const 1)).bound (.of_forall fun n =>
    ⟨by positivity, by simpa [k] using Nat.floor_le (mul_self_nonneg (L n))⟩)
  have s1 : Subpower fun n => ((n:ℝ)+d)/n := (sp_const (1+d)).bound (by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by linarith)]; nlinarith)
  have hr := sX γ hγ
  have he := ((sL.mul (sL.mul s1)).pow 2) (2+γ) (by positivity)
  have ht := (sk.mul ((((sp_const ((2*q)^2*(1+4*C))).mul sX).mul ((sk.pow 2).mul (sp_const (4/θ^2)))).pow q)) (q*γ-1)
    (by linarith)
  have h5 : Tendsto (fun n : ℕ => ((n:ℝ)^5)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)
  refine ⟨_, by simpa using h5.add ht, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hr.eventually_le_const zero_lt_one,
    he.eventually_le_const (half_pos hθ)] with n hn r1 e1 W S hW' hW hS hK
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have l0 : 0 ≤ log n := log_natCast_nonneg n
  have hp : n*(edgeProb d.toNNReal n : ℝ) ≤ d.toNNReal := by
    refine (mul_le_mul_of_nonneg_left (min_le_left _ _) n0.le).trans_eq ?_
    field_simp
  have e2 : (n:ℝ)^(-γ) = ((n:ℝ)^γ)⁻¹ := rpow_neg n0.le γ
  have load := load_likely hp hn
  rw [dd] at load
  have key := gram_finite (k := k n) (Real.one_le_toNNReal.2 hd.le) hp hS (by positivity) hW hW' hK
    (by positivity) hθ load (by rw [dd, e2, ← div_eq_mul_inv]; exact r1) ?_
    (by simpa [k] using Nat.lt_floor_add_one _) q0
  · refine key.trans_eq (congrArg _ ?_)
    have e3 : (n:ℝ)^(q*γ-1) = ((n:ℝ)^γ)^q/n := by
      rw [rpow_sub n0, rpow_one, mul_comm, rpow_mul n0.le, rpow_natCast]
    have k0 : (0:ℝ) < k n := by positivity
    have b (X Y : ℝ) : Y*(X*((n:ℝ)^γ)⁻¹)/(θ/(2*k n))^2 = Y*X*(k n^2*(4/θ^2))/(n:ℝ)^γ := by field_simp; norm_num
    rw [dd, e2, e3, b, div_pow, div_div_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc', ← mul_assoc]
  · refine le_trans (le_of_eq ?_) e1
    rw [dd, e2, rpow_add n0, rpow_two]
    simp only [L]; field_simp

end SparseEdge.Giant
