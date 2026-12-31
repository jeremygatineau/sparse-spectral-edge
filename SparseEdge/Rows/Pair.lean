module

public import SparseEdge.Noise.Hessian
public import SparseEdge.Rows.Activity

@[expose] public section


/-! # The resolvents at two shifts when one row changes

Let S be the product of the lower rows of the resolvents G₁ and G₂ at two slots (`SS`), and let b₁ and b₂
be the parts of the forms y₁ G₁ and y₂ G₂ on the lower columns. By the Ward identity

    b₁ b₂ᵀ = -κ₁ κ₂ (y₁ G₁) S̄ (y₂ G₂)ᵀ      (`dot`).

Hence every pair of forms on the lower columns has the factor S, also against the upper row i of the
resolvent (`up_dot`), and the product of the lower blocks is -κ₁ κ₂ ‖S‖² (`mass_eq`).

The test of the row y is t⁶ b₁ b₂ᵀ with t⁻² = 1 + count₁ + count₂ (`Slot.pairTest`). When the row i changes, each
term which is linear in the change of one slot keeps the factor S of the new sample. Only the product of both
changes has no such factor, and it is of second order. `Slot.pair_change` states this in terms of the activities. -/
open MeasureTheory ProbabilityTheory Matrix Finset Function
open scoped Matrix.Norms.Frobenius ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.MicroLaw.Replace.Decor
open Green Resolvent

section algebra
variable {n : Type} [Fintype n] [DecidableEq n] {κ₁ κ₂ : ℝ}

/-- The product S of the lower rows at two slots. -/
def SS (κ₁ κ₂ : ℝ) (P₁ P₂ : Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ := (lower κ₁ P₁)ᵀ*lower κ₂ P₂

/-- The restriction to the lower columns. -/
def right (n : Type*) [DecidableEq n] : Matrix (n ⊕ n) n ℂ := of fun a j => if a = .inr j then 1 else 0

/-- The entries of a restriction to the lower columns. -/
lemma mul_right_apply {ι : Type*} (X : Matrix ι (n ⊕ n) ℂ) (a : ι) (j : n) : (X*right n) a j = X a (.inr j) := by
  simp [Matrix.mul_apply, right]

/-- The product of two rows over the lower columns. -/
lemma right_dot (X Y : Matrix Unit (n ⊕ n) ℂ) : (X*right n*(Y*right n)ᵀ) () () = ∑ j, X () (.inr j)*Y () (.inr j) := by
  rw [Matrix.mul_apply]; simp only [mul_right_apply, transpose_apply]

/-- The restriction to the lower columns does not increase the norm. -/
lemma right_le {ι : Type*} [Fintype ι] (X : Matrix ι (n ⊕ n) ℂ) : ‖X*right n‖ ≤ ‖X‖ := by
  have e : X*right n = X.submatrix id Sum.inr := by ext a j; exact mul_right_apply X a j
  rw [e]; exact norm_block_le X injective_id Sum.inr_injective

variable (h₁ : 0 < κ₁) (h₂ : 0 < κ₂) (P₁ P₂ : Matrix n n ℂ)

lemma SS_swap : SS κ₂ κ₁ P₂ P₁ = (SS κ₁ κ₂ P₁ P₂)ᵀ := by rw [SS, SS, transpose_mul, transpose_transpose]

include h₁ in
/-- Ward's identity on the lower block. -/
lemma lower_right : lower κ₁ P₁*right n = ((κ₁:ℂ)*Complex.I) • (lower κ₁ P₁*(lower κ₁ P₁)ᴴ) := by
  have e : lower κ₁ P₁ = (right n)ᴴ*res κ₁ P₁ := by ext i a; simp [lower, right, Matrix.mul_apply, apply_ite]
  have z (B : Matrix n n ℂ) : (right n)ᴴ*herm B*right n = 0 := by
    ext i j; simp [right, herm, Matrix.mul_apply]
  rw [e]
  conv_lhs => rw [res_decompose h₁ P₁]
  simp only [Matrix.mul_add, Matrix.add_mul, z, add_zero, Matrix.mul_smul, Matrix.smul_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.mul_assoc]

include h₁ h₂ in
/-- **The lower blocks** of two resolvents see only the product S of the lower rows. -/
lemma block_dot : lower κ₁ P₁*right n*(lower κ₂ P₂*right n)ᵀ =
    (-(κ₁*κ₂ : ℂ)) • (lower κ₁ P₁*(SS κ₁ κ₂ P₁ P₂).map conj*(lower κ₂ P₂)ᵀ) := by
  have : (SS κ₁ κ₂ P₁ P₂).map conj = (lower κ₁ P₁)ᴴ*((lower κ₂ P₂)ᴴ)ᵀ := by rw [SS, Matrix.map_mul]; rfl
  rw [lower_right h₁, lower_right h₂, this, transpose_smul, transpose_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simp only [Matrix.mul_assoc]
  congr 1
  linear_combination (κ₁*κ₂ : ℂ)*Complex.I_mul_I

lemma low_lower (u : n → ℂ) : low u*res κ₁ P₁ = replicateRow Unit u*lower κ₁ P₁ := by
  ext a b; simp [low, lower, Matrix.mul_apply, Fintype.sum_sum_type]

include h₁ h₂ in
/-- **Two forms on the lower columns.** -/
lemma dot (u y : n → ℂ) : low u*res κ₁ P₁*right n*(low y*res κ₂ P₂*right n)ᵀ =
    (-(κ₁*κ₂ : ℂ)) • (low u*res κ₁ P₁*(SS κ₁ κ₂ P₁ P₂).map conj*(low y*res κ₂ P₂)ᵀ) := by
  have := congrArg (replicateRow Unit u*·*(replicateRow Unit y)ᵀ) (block_dot h₁ h₂ P₁ P₂)
  simpa only [low_lower, transpose_mul, Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul] using this

/-- Conjugation of all entries preserves the norm. -/
lemma norm_conj_map {ι τ : Type*} [Fintype ι] [Fintype τ] (X : Matrix ι τ ℂ) : ‖X.map conj‖ = ‖X‖ := by
  simp [Matrix.frobenius_norm_def]

include h₁ h₂ in
lemma dot_le (u y : n → ℂ) : ‖low u*res κ₁ P₁*right n*(low y*res κ₂ P₂*right n)ᵀ‖ ≤
    κ₁*κ₂*(‖low u*res κ₁ P₁‖*‖SS κ₁ κ₂ P₁ P₂‖*‖low y*res κ₂ P₂‖) := by
  rw [dot h₁ h₂, norm_smul, norm_neg, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h₁.le,
    Real.norm_of_nonneg h₂.le]
  refine mul_le_mul_of_nonneg_left ((Matrix.frobenius_norm_mul _ _).trans ?_) (by positivity)
  rw [frobenius_norm_transpose]
  refine mul_le_mul_of_nonneg_right ((Matrix.frobenius_norm_mul _ _).trans_eq ?_) (norm_nonneg _)
  rw [norm_conj_map]

include h₁ h₂ in
/-- **The upper row i against a form.** By the row equation it is a multiple of the form of the row i of P₁. -/
lemma up_dot (i : n) (y : n → ℂ) : rowAt (res κ₁ P₁*right n) (.inl i)*(low y*res κ₂ P₂*right n)ᵀ = ((κ₂:ℂ)*Complex.I) •
    ((up i+((κ₁:ℂ)*Complex.I) • rowAt (res κ₁ P₁) (.inl i))*(SS κ₁ κ₂ P₁ P₂).map conj*(low y*res κ₂ P₂)ᵀ) := by
  have z : up i*right n = 0 := by ext u j; simp [mul_right_apply, up]
  have d := dot h₁ h₂ P₁ P₂ (P₁ i) y
  rw [own_row h₁, Matrix.add_mul, z, zero_add, Matrix.smul_mul, ← rowAt_mul, Matrix.smul_mul] at d
  refine smul_right_injective _ (mul_ne_zero (Complex.ofReal_ne_zero.2 h₁.ne') Complex.I_ne_zero) (d.trans ?_)
  change _ = (_ : ℂ) • ((_ : ℂ) • _)
  rw [smul_smul]; congr 1
  linear_combination -(κ₁*κ₂ : ℂ)*Complex.I_mul_I

include h₁ h₂ in
lemma up_dot_le (i : n) (y : n → ℂ) : ‖rowAt (res κ₁ P₁*right n) (.inl i)*(low y*res κ₂ P₂*right n)ᵀ‖ ≤
    κ₂*((‖rowAt (SS κ₁ κ₂ P₁ P₂) (.inl i)‖+κ₁*(‖rowAt (res κ₁ P₁*(SS κ₁ κ₂ P₁ P₂).map conj) (.inl i)‖))*‖low y*res κ₂ P₂‖) := by
  have k {κ : ℝ} (h : 0 < κ) : ‖((κ:ℂ)*Complex.I)‖ = κ := by simp [abs_of_pos h]
  have e : up i*(SS κ₁ κ₂ P₁ P₂).map conj = (rowAt (SS κ₁ κ₂ P₁ P₂) (.inl i)).map conj := by
    ext u b; simp [up, rowAt, Matrix.mul_apply, Pi.single_apply]
  rw [up_dot h₁ h₂, norm_smul, k h₂, Matrix.add_mul, e, Matrix.smul_mul]
  refine mul_le_mul_of_nonneg_left ((Matrix.frobenius_norm_mul _ _).trans ?_) h₂.le
  rw [frobenius_norm_transpose]
  refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (add_le_add (norm_conj_map _).le ?_)) (norm_nonneg _)
  rw [norm_smul, k h₁, rowAt_mul]

/-- The product of the two lower blocks. -/
def mass (κ₁ κ₂ : ℝ) (P₁ P₂ : Matrix n n ℂ) : ℂ := ∑ i, ∑ j, res κ₁ P₁ (.inr i) (.inr j)*res κ₂ P₂ (.inr i) (.inr j)

include h₁ h₂ in
/-- **The product of the lower blocks** is the mass of S. -/
lemma mass_eq : mass κ₁ κ₂ P₁ P₂ = -((κ₁*κ₂*‖SS κ₁ κ₂ P₁ P₂‖^2 : ℝ) : ℂ) := by
  have e : mass κ₁ κ₂ P₁ P₂ = (lower κ₁ P₁*right n*(lower κ₂ P₂*right n)ᵀ).trace := by
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact sum_congr rfl fun j _ => by rw [transpose_apply, mul_right_apply, mul_right_apply]; rfl
  have f : ((SS κ₁ κ₂ P₁ P₂).map conj*(SS κ₁ κ₂ P₁ P₂)ᵀ).trace = ((‖SS κ₁ κ₂ P₁ P₂‖^2 : ℝ) : ℂ) := by
    rw [frobenius_sq]; simp [Matrix.trace, Matrix.mul_apply (N := (_)ᵀ), Complex.conj_mul']
  rw [e, block_dot h₁ h₂, Matrix.trace_smul, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [show (lower κ₂ P₂)ᵀ*lower κ₁ P₁ = (SS κ₁ κ₂ P₁ P₂)ᵀ from SS_swap P₁ P₂, f]
  push_cast; simp

/-- The change of a weighted product of two rows. -/
lemma product_change (B₁ B₁' B₂ B₂' : Matrix Unit n ℂ) (c' c : ℝ) :
    ‖((c' : ℝ) : ℂ) • (B₁'*B₂'ᵀ)-((c^2 : ℝ) : ℂ) • (B₁*B₂ᵀ)‖ ≤
    |c'-c^2| *‖B₁'*B₂'ᵀ‖+c^2*‖(B₁'-B₁)*B₂'ᵀ‖+c^2*‖(B₂'-B₂)*B₁'ᵀ‖
      +c*‖B₁'-B₁‖*(c*‖B₂'-B₂‖) := by
  have e : ((c' : ℝ) : ℂ) • (B₁'*B₂'ᵀ)-((c^2 : ℝ) : ℂ) • (B₁*B₂ᵀ) =
    ((c'-c^2 : ℝ) : ℂ) • (B₁'*B₂'ᵀ)+((c^2 : ℝ) : ℂ) • ((B₁'-B₁)*B₂'ᵀ)
      +((c^2 : ℝ) : ℂ) • ((B₂'-B₂)*B₁'ᵀ)ᵀ-((c^2 : ℝ) : ℂ) • ((B₁'-B₁)*(B₂'-B₂)ᵀ) := by
    simp only [transpose_mul, transpose_transpose, transpose_sub, Matrix.mul_sub, Matrix.sub_mul, Complex.ofReal_sub,
      sub_smul, smul_sub]
    abel
  rw [e]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add₃_le).trans (add_le_add_three ?_ ?_ ?_)) ?_)
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  · rw [weight_norm (sq_nonneg _)]
  · rw [weight_norm (sq_nonneg _), frobenius_norm_transpose]
  · rw [weight_norm (sq_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul _ _) (sq_nonneg c)).trans (le_of_eq ?_)
    rw [frobenius_norm_transpose]; ring
end algebra

namespace Slot
variable {U : ℝ}
variable {n : Type} {Ω : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace Ω] {ρ : Measure Ω} {D ν : ℝ}

/-- The common weight of two slots. -/
def pairRoot (a b : Slot n Ω) (ω : n → Ω) : ℝ := (√(1+a.count ω+b.count ω))⁻¹
/-- The product of the lower rows of two slots. -/
def cross (a b : Slot n Ω) (ω : n → Ω) : Matrix (n ⊕ n) (n ⊕ n) ℂ := SS a.κ b.κ (a.P ω) (b.P ω)
/-- The size of this product with the weight t¹². -/
def mix (a b : Slot n Ω) (ω : n → Ω) : ℝ := a.pairRoot b ω^12*‖a.cross b ω‖

/-- The size of this product with the weight t³. -/
def overlap (a b : Slot n Ω) (ω : n → Ω) : ℝ := a.pairRoot b ω^3*‖a.cross b ω‖
/-- The test of a row y: its forms at the two slots, on the lower columns, against each other. -/
def pairTest (a b : Slot n Ω) (ω : n → Ω) (y : Ω) : ℂ :=
  (((a.pairRoot b ω^6 : ℝ) : ℂ) • (low (a.x y)*a.G ω*right n*(low (b.x y)*b.G ω*right n)ᵀ)) () ()
/-- Keep the resolvent on the mixed product until summing over rows. Ward contraction
then uses no extra factor of the square root of the count. -/
def propagated (a b : Slot n Ω) (ω : n → Ω) := a.G ω*(a.cross b ω).map conj

/-- The part of the activity of the first slot after the change which has the factor S. -/
def mixed (a b : Slot n Ω) (ν : ℝ) (i : n) (ω : (n → Ω) × (n → Ω)) : ℝ :=
  a.κ*a.after ν (fun ω => a.overlap b ω*a.pairRoot b ω) a.G i ω
    +(a.pairRoot b (renew i ω)^3*‖rowAt (a.cross b (renew i ω)) (.inl i)‖
      +a.κ*(a.pairRoot b (renew i ω)^3*‖rowAt (a.propagated b (renew i ω)) (.inl i)‖))

variable {a b : Slot n Ω}

/-- The weight is symmetric in the slots. -/
lemma pairRoot_comm : b.pairRoot a = a.pairRoot b := funext fun ω => by unfold pairRoot; rw [add_right_comm]
lemma cross_comm (ω : n → Ω) : b.cross a ω = (a.cross b ω)ᵀ := SS_swap _ _
/-- The size of the mixed product is symmetric in the slots. -/
lemma mix_comm : b.overlap a = a.overlap b := funext fun ω => by
  rw [overlap, overlap, pairRoot_comm, cross_comm, frobenius_norm_transpose]

variable (A : a.Ok ρ D ν U) (B : b.Ok ρ D ν U)
include A B

/-- The common weight of both slots is a weight for the first one. -/
lemma pairRoot_weight : a.Weight (a.pairRoot b) :=
  weight_of ((((measurable_reg A.P_meas).const_add 1)).add (measurable_reg B.P_meas)) A.hk fun ω =>
    le_add_of_nonneg_right (B.count_nonneg ω)

/-- The size of the mixed product is not negative. -/
lemma mix_nonneg (ω : n → Ω) : 0 ≤ a.overlap b ω :=
  mul_nonneg (pow_nonneg ((pairRoot_weight A B).pos ω).le _) (norm_nonneg _)

omit B in
lemma row_nonneg (i : n) (ω : n → Ω) : 0 ≤ a.pairRoot b ω^3*‖rowAt (a.cross b ω) (.inl i)‖
    +a.κ*(a.pairRoot b ω^3*‖rowAt (a.propagated b ω) (.inl i)‖) := by
  have := A.hk
  exact add_nonneg (mul_nonneg (by unfold pairRoot; positivity) (norm_nonneg _)) (by unfold pairRoot; positivity)

/-- The mixed activity is not negative. -/
lemma mixed_nonneg (i : n) (ω : (n → Ω) × (n → Ω)) : 0 ≤ a.mixed b ν i ω :=
  add_nonneg (mul_nonneg A.hk.le (after_nonneg A.hν.le (mul_nonneg (mix_nonneg A B _) ((pairRoot_weight A B).pos _).le) _))
    (row_nonneg A i _)

/-- The forms of the row i with the factor S. -/
lemma mixed_forms (i : n) (ω : (n → Ω) × (n → Ω)) : a.κ*(ν^3*(a.overlap b (renew i ω)*(a.pairRoot b (renew i ω)*
    (‖low (a.x (ω.2 i))*a.G (renew i ω)‖+‖low (a.x (ω.1 i))*a.G (renew i ω)‖)))) ≤ a.mixed b ν i ω := by
  rw [← mul_assoc (a.overlap b _)]
  exact (mul_le_mul_of_nonneg_left (after_forms (v := fun ω => a.overlap b ω*a.pairRoot b ω) A.hν.le
    (mul_nonneg (mix_nonneg A B _) ((pairRoot_weight A B).pos _).le) a.G) A.hk.le).trans
    (le_add_of_nonneg_right (row_nonneg A i _))

/-- The upper row i with the factor S. -/
lemma mixed_row (i : n) (ω : (n → Ω) × (n → Ω)) :
    a.pairRoot b (renew i ω)^3*(‖rowAt (a.cross b (renew i ω)) (.inl i)‖
      +a.κ*‖rowAt (a.propagated b (renew i ω)) (.inl i)‖) ≤ a.mixed b ν i ω := by
  rw [mul_add, mul_left_comm _ a.κ]
  exact le_add_of_nonneg_left (mul_nonneg A.hk.le (after_nonneg A.hν.le
    (mul_nonneg (mix_nonneg A B _) ((pairRoot_weight A B).pos _).le) _))

/-- Two forms of one sample on the lower columns. -/
lemma forms_le (ω : n → Ω) (y z : Ω) : ‖low (a.x y)*a.G ω*right n*(low (b.x z)*b.G ω*right n)ᵀ‖ ≤
    a.κ*b.κ*(‖low (a.x y)*a.G ω‖*‖a.cross b ω‖*‖low (b.x z)*b.G ω‖) := dot_le A.hk B.hk _ _ _ _

/-- The upper row i against a form of the same sample. -/
lemma up_form (ω : n → Ω) (i : n) (y : Ω) : ‖rowAt (a.G ω*right n) (.inl i)*(low (b.x y)*b.G ω*right n)ᵀ‖ ≤
    b.κ*((‖rowAt (a.cross b ω) (.inl i)‖+a.κ*(‖rowAt (a.propagated b ω) (.inl i)‖))*‖low (b.x y)*b.G ω‖) :=
  up_dot_le A.hk B.hk _ _ i _

variable (ha : a.κ*U ≤ D) (hb : b.κ*U ≤ D) {i : n} {ω : (n → Ω) × (n → Ω)} (C : Calm (a.excess D ν) i ω)
  (C' : Calm (b.excess D ν) i ω)
include C C'

/-- The common weight changes by a factor of order ν. -/
lemma pairRoot_near : a.pairRoot b ω.1 ≤ 2*a.pairRoot b (renew i ω) ∧
    |a.pairRoot b (renew i ω)^6-a.pairRoot b ω.1^6| ≤ 2^21*D^4*ν*U*a.pairRoot b (renew i ω)^6 := by
  have hU := A.u_pos; have hν := A.hν; have D2 := A.D2
  have c := A.count_nonneg ω.1; have c' := A.count_nonneg (renew i ω)
  have d := B.count_nonneg ω.1; have d' := B.count_nonneg (renew i ω)
  obtain ⟨near, dt⟩ := weight_near 3 (H := 1+a.count ω.1+b.count ω.1)
    (H' := 1+a.count (renew i ω)+b.count (renew i ω)) (by linarith) (by linarith) (ε := 8*D^4*ν*U) (by
      rw [show ∀ c c' d d' : ℝ, 1+c'+d'-(1+c+d) = (c'-c)+(d'-d) from fun _ _ _ _ => by ring]
      calc _ ≤ 4*D^4*ν*U*((1+a.count ω.1)+(1+a.count (renew i ω)))
            +4*D^4*ν*U*((1+b.count ω.1)+(1+b.count (renew i ω))) := (abs_add_le _ _).trans (add_le_add
          ((count_near A C).trans (mul_le_mul_of_nonneg_right A.rate (by linarith)))
          ((count_near B C').trans (mul_le_mul_of_nonneg_right B.rate (by linarith))))
        _ = 4*D^4*ν*U*((2+a.count ω.1+b.count ω.1)+(2+a.count (renew i ω)+b.count (renew i ω))) := by ring
        _ ≤ 4*D^4*ν*U*(2*(1+a.count ω.1+b.count ω.1)+2*(1+a.count (renew i ω)+b.count (renew i ω))) := by
          gcongr <;> linarith
        _ = _ := by ring) (by linarith [A.rate_small])
  refine ⟨near, dt.trans ?_⟩
  have := (pairRoot_weight A B).pos (renew i ω)
  calc _ = 576*D^4*ν*U*a.pairRoot b (renew i ω)^6 := by push_cast; unfold pairRoot; ring
    _ ≤ _ := by gcongr; norm_num

include ha hb

omit A B C C' ha hb in
/-- The numbers in `side_change`: d is the change, V the form at the second slot, F the mixed part and E the
activity. -/
lemma side_numbers {κ₁ κ₂ t t' x Y Z V e s S d E F : ℝ} (d0 : 0 ≤ d) (F0 : 0 ≤ F)
    (h₁ : 0 < κ₁) (h₂ : 0 < κ₂) (ratio : κ₂/κ₁ ≤ D^2)
    (hν : 0 < ν) (D2 : 2 ≤ D) (t0 : 0 ≤ t) (t0' : 0 ≤ t') (near : t ≤ 2*t')
    (x0 : 0 ≤ x) (Y0 : 0 ≤ Y) (Z0 : 0 ≤ Z) (V0 : 0 ≤ V) (e0 : 0 ≤ e) (s0 : 0 ≤ s) (S0 : 0 ≤ S) (p : t'*V ≤ 4*D^2/(ν*κ₂))
    (w : t^2*d ≤ 2*x*(t'*(κ₁*κ₂*(Y*S*V)+κ₁*κ₂*(Z*S*V)))+32*D^4/(ν^2*κ₁)*(κ₂*((s+κ₁*e)*V)))
    (F₁ : κ₁*(ν^3*(t'^3*S*(t'*(Y+Z)))) ≤ F) (F₂ : t'^3*(s+κ₁*e) ≤ F) (E₁ : ν*x ≤ E) (E₂ : ν^3*(t'*V) ≤ E) :
    t^6*d ≤ 2^20*D^6/ν^5*(F*E) := by
  have D0 : 0 < D := by linarith
  have E0 : 0 ≤ E := (mul_nonneg hν.le x0).trans E₁
  have p1 : t^4 ≤ 2^14*t'^4 := by
    calc t^4 ≤ (2*t')^4 := by gcongr
      _ = 2^4*t'^4 := by ring
      _ ≤ _ := by gcongr <;> norm_num
  have a₁ : (ν*x)*(κ₁*(ν^3*(t'^3*S*(t'*(Y+Z)))))*(κ₂*(t'*V)) ≤ E*F*(D*(4*D^2/ν)) := by
    refine mul_le_mul (mul_le_mul E₁ F₁ (by positivity) E0) ?_ (by positivity) (by positivity)
    calc κ₂*(t'*V) ≤ κ₂*(4*D^2/(ν*κ₂)) := by gcongr
      _ = 4*D^2/ν := by field_simp
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by linarith)
  have a₂ : κ₂/κ₁*(t'^3*(s+κ₁*e))*(ν^3*(t'*V)) ≤ D*(D*F)*E := by
    rw [← mul_assoc D D, ← sq]
    gcongr
  calc t^6*d = t^4*(t^2*d) := by ring
    _ ≤ 2^14*t'^4*(2*x*(t'*(κ₁*κ₂*(Y*S*V)+κ₁*κ₂*(Z*S*V)))+32*D^4/(ν^2*κ₁)*(κ₂*((s+κ₁*e)*V))) :=
      mul_le_mul p1 w (by positivity) (by positivity)
    _ = 2^15/ν^4*((ν*x)*(κ₁*(ν^3*(t'^3*S*(t'*(Y+Z)))))*(κ₂*(t'*V)))
        +2^19*D^4/ν^5*(κ₂/κ₁*(t'^3*(s+κ₁*e))*(ν^3*(t'*V))) := by field_simp; ring
    _ ≤ 2^15/ν^4*(E*F*(D*(4*D^2/ν)))+2^19*D^4/ν^5*(D*(D*F)*E) := by gcongr
    _ = (2^17*D^3+2^19*D^6)/ν^5*(F*E) := by field_simp; ring
    _ ≤ (2^17*D^6+2^19*D^6)/ν^5*(F*E) := by
      gcongr
      · linarith
      · norm_num
    _ ≤ _ := by rw [← add_mul]; gcongr; norm_num

/-- **The change of the first slot against the second** has the factor S. -/
lemma side_change : a.pairRoot b ω.1^6*‖(low (a.x (ω.2 i))*a.G (renew i ω)*right n-low (a.x (ω.2 i))*a.G ω.1*right n)
      *(low (b.x (ω.2 i))*b.G (renew i ω)*right n)ᵀ‖ ≤
    2^20*D^6/ν^5*(a.mixed b ν i ω*(a.act ν (a.pairRoot b) i ω+b.act ν (a.pairRoot b) i ω)) := by
  have W := pairRoot_weight A B; have W' : b.Weight (a.pairRoot b) := pairRoot_comm (a := a) ▸ pairRoot_weight B A
  have h₁ := A.hk; have h₂ := B.hk; have hU := A.u_pos; have hν := A.hν; have D2 := A.D2
  have ch := weighted_change A C W (right n*(low (b.x (ω.2 i))*b.G (renew i ω)*right n)ᵀ) (pairRoot_near A B C C').1
  simp only [← Matrix.mul_assoc, ← Matrix.sub_mul] at ch
  have y := forms_le A B (renew i ω) (ω.2 i) (ω.2 i)
  have z := forms_le A B (renew i ω) (ω.1 i) (ω.2 i)
  have u := up_form A B (renew i ω) i (ω.2 i)
  rw [← rowAt_mul] at u
  have p := W'.calm B C'.own'
  have t0 := W.pos ω.1; have t1 := W.one A ω.1; have t0' := W.pos (renew i ω); have t1' := W.one A (renew i ω)
  have near := (pairRoot_near A B C C').1
  have w := ch.trans (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add y z) t0'.le)
    (by positivity)) (mul_le_mul_of_nonneg_left u (by have := A.D2; positivity)))
  clear ch y z u
  have x₂0 := mul_nonneg t0.le (norm_nonneg (low (b.x (ω.2 i))*colAt (b.G ω.1) (.inl i)))
  have x0 := mul_nonneg t0.le (norm_nonneg (low (a.x (ω.2 i))*colAt (a.G ω.1) (.inl i)))
  rw [← Matrix.sub_mul]
  have ratio : b.κ/a.κ ≤ D^2 := by
    calc _ = b.κ*(1/a.κ) := by ring
      _ ≤ b.κ*(D*U) := mul_le_mul_of_nonneg_left A.lower h₂.le
      _ = D*(b.κ*U) := by ring
      _ ≤ D^2 := by rw [sq]; gcongr
  exact side_numbers (norm_nonneg _) (mixed_nonneg A B i ω) h₁ h₂ ratio hν D2 t0.le t0'.le near x0
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) p w
    (mixed_forms A B i ω) (mixed_row A B i ω)
    ((act_new hν.le W.pos).trans (le_add_of_nonneg_right (act_nonneg hν.le W.pos)))
    ((act_form hν.le W.pos).trans (le_add_of_nonneg_left (act_nonneg hν.le W.pos)))

/-- The change of one slot alone. -/
lemma lone_change : a.pairRoot b ω.1^3*‖low (a.x (ω.2 i))*a.G (renew i ω)*right n-low (a.x (ω.2 i))*a.G ω.1*right n‖ ≤
    2^7*D^5*U/ν^2*a.act ν (a.pairRoot b) i ω := by
  have W := pairRoot_weight A B
  have hk := A.hk; have hU := A.u_pos; have hν := A.hν; have D2 := A.D2
  have t0 := W.pos ω.1; have t1 := W.one A ω.1; have t0' := W.pos (renew i ω)
  have near := (pairRoot_near A B C C').1
  have ch := weighted_change A C W (right n) near
  simp only [← Matrix.mul_assoc, rowAt_mul] at ch
  have y := mul_le_mul_of_nonneg_left (right_le (low (a.x (ω.2 i))*a.G (renew i ω))) t0'.le |>.trans (W.calm A C.own')
  have z := mul_le_mul_of_nonneg_left (right_le (low (a.x (ω.1 i))*a.G (renew i ω))) t0'.le |>.trans (W.calm A C.new')
  have u := right_le (rowAt (a.G (renew i ω)) (.inl i))
  have x0 := mul_nonneg t0.le (norm_nonneg (low (a.x (ω.2 i))*colAt (a.G ω.1) (.inl i)))
  have act : ν*(a.pairRoot b ω.1*‖low (a.x (ω.2 i))*colAt (a.G ω.1) (.inl i)‖)
      +a.pairRoot b (renew i ω)*‖rowAt (a.G (renew i ω)) (.inl i)‖ ≤ a.act ν (a.pairRoot b) i ω :=
    add_le_add_right (after_row hν.le t0'.le a.G) _
  generalize a.pairRoot b ω.1*‖low (a.x (ω.2 i))*colAt (a.G ω.1) (.inl i)‖ = x at *
  have inv := A.lower; have hU := A.u_pos
  have tOne : a.pairRoot b ω.1^1 ≤ 2*a.pairRoot b (renew i ω) := (pow_le_of_le_one t0.le t1 (by norm_num)).trans near
  have tOne' := pow_le_one₀ t0.le t1 (n := 1)
  calc _ = a.pairRoot b ω.1^1*(a.pairRoot b ω.1^2*_) := by rw [← mul_assoc, ← pow_add]
    _ ≤ a.pairRoot b ω.1^1*_ := mul_le_mul_of_nonneg_left ch (by positivity)
    _ ≤ 1*(2*x*(4*D^2/(ν*a.κ)+4*D^2/(ν*a.κ)))
        +2*a.pairRoot b (renew i ω)*(32*D^4/(ν^2*a.κ)*‖rowAt (a.G (renew i ω)) (.inl i)‖) := by
      rw [mul_add]
      refine add_le_add (mul_le_mul tOne' (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity) zero_le_one)
        (mul_le_mul tOne (mul_le_mul_of_nonneg_left u (by positivity)) (by positivity) (by positivity))
      rw [mul_add]; exact add_le_add y z
    _ = 1/ν^2*(1/a.κ)*(16*D^2*(ν*x)+64*D^4*(a.pairRoot b (renew i ω)*‖rowAt (a.G (renew i ω)) (.inl i)‖)) := by
      field_simp; ring
    _ ≤ 1/ν^2*(D*U)*(2^7*D^4*(ν*x)+2^7*D^4*(a.pairRoot b (renew i ω)*‖rowAt (a.G (renew i ω)) (.inl i)‖)) := by
      have : D^2 ≤ D^4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      gcongr <;> linarith
    _ = 2^7*D^5*U/ν^2*(ν*x+a.pairRoot b (renew i ω)*‖rowAt (a.G (renew i ω)) (.inl i)‖) := by ring
    _ ≤ _ := by gcongr

/-- **One row at two shifts.** All factors of the bound are small on average, and all but the last product contain
the product S of the lower rows. -/
theorem pair_change : ‖a.pairTest b (renew i ω) (ω.2 i)-a.pairTest b ω.1 (ω.2 i)‖ ≤
    (a.act ν (a.pairRoot b) i ω+b.act ν (a.pairRoot b) i ω)*(D^28/ν^5*(a.mixed b ν i ω+b.mixed a ν i ω)
      +D^24*U^2/ν^4*(a.act ν (a.pairRoot b) i ω+b.act ν (a.pairRoot b) i ω)) := by
  have W := pairRoot_weight A B; have W' : b.Weight (a.pairRoot b) := pairRoot_comm (a := a) ▸ pairRoot_weight B A
  have hU := A.u_pos; have hν := A.hν; have D2 := A.D2; have k₁ := A.hk; have k₂ := B.hk
  have s₁ := side_change A B ha hb C C'
  have s₂ := side_change B A hb ha C' C
  have d₁ := lone_change A B ha hb C C'
  have d₂ := lone_change B A hb ha C' C
  rw [pairRoot_comm] at s₂ d₂
  have dt := (pairRoot_near A B C C').2
  have dd := forms_le A B (renew i ω) (ω.2 i) (ω.2 i)
  have t0 := W.pos (renew i ω); have t1 := W.one A (renew i ω)
  have main := product_change (low (a.x (ω.2 i))*a.G ω.1*right n) (low (a.x (ω.2 i))*a.G (renew i ω)*right n)
    (low (b.x (ω.2 i))*b.G ω.1*right n) (low (b.x (ω.2 i))*b.G (renew i ω)*right n)
    (a.pairRoot b (renew i ω)^6) (a.pairRoot b ω.1^3)
  rw [← pow_mul] at main
  have E₁ := act_nonneg (a := a) (i := i) (ω := ω) hν.le W.pos
  have E₂ := act_nonneg (a := b) (i := i) (ω := ω) hν.le W.pos
  have w : |a.pairRoot b (renew i ω)^6-a.pairRoot b ω.1^6|
      *‖low (a.x (ω.2 i))*a.G (renew i ω)*right n*(low (b.x (ω.2 i))*b.G (renew i ω)*right n)ᵀ‖ ≤
      2^21*D^6/ν^5*(a.mixed b ν i ω*(a.act ν (a.pairRoot b) i ω+b.act ν (a.pairRoot b) i ω)) := by
    have f := mixed_forms A B i ω
    have g := act_form (a := b) (i := i) (ω := ω) hν.le W.pos
    have m0 := mix_nonneg A B (renew i ω); have F0 := mixed_nonneg A B i ω
    calc _ ≤ 2^21*D^4*ν*U*a.pairRoot b (renew i ω)^6*_ := mul_le_mul dt dd (norm_nonneg _) (by positivity)
      _ = 2^21*D^4/ν^5*(b.κ*U)*
          (a.κ*(ν^3*(a.overlap b (renew i ω)*(a.pairRoot b (renew i ω)*‖low (a.x (ω.2 i))*a.G (renew i ω)‖)))
          *(ν^3*(a.pairRoot b (renew i ω)*‖low (b.x (ω.2 i))*b.G (renew i ω)‖)))*a.pairRoot b (renew i ω)^1 := by
        unfold overlap; field_simp
      _ ≤ 2^21*D^4/ν^5*(D*D)*(a.mixed b ν i ω*(a.act ν (a.pairRoot b) i ω+b.act ν (a.pairRoot b) i ω))*1 := by
        have bigger : b.κ*U ≤ D*D := hb.trans (le_mul_of_one_le_left (by linarith) (by linarith))
        gcongr
        · exact le_trans (by gcongr; exact le_add_of_nonneg_right (norm_nonneg _)) f
        · exact g.trans (le_add_of_nonneg_left E₁)
        · exact pow_le_one₀ t0.le t1
      _ = _ := by ring
  have all := add_le_add (add_le_add_three w s₁ s₂)
    (mul_le_mul d₁ d₂ (by have := W.pos ω.1; positivity) (by positivity))
  refine (entry_le_norm (_-_) () ()).trans (main.trans (all.trans ?_))
  have F₁ := mixed_nonneg A B i ω; have F₂ := mixed_nonneg B A i ω
  have two : ∀ k, (2:ℝ)^k ≤ D^k := fun k => pow_le_pow_left₀ zero_le_two D2 k
  generalize a.act ν (a.pairRoot b) i ω = x at *
  generalize b.act ν (a.pairRoot b) i ω = y at *
  calc _ = 2^20*D^6*(3*(x+y)*a.mixed b ν i ω+(x+y)*b.mixed a ν i ω)/ν^5+2^14*D^10*U^2/ν^4*(x*y) := by ring
    _ ≤ 2^20*D^6*(4*(x+y)*a.mixed b ν i ω+4*(x+y)*b.mixed a ν i ω)/ν^5+2^14*D^10*U^2/ν^4*((x+y)*(x+y)) := by
      gcongr <;> nlinarith
    _ = (x+y)*(2^22*D^6/ν^5*(a.mixed b ν i ω+b.mixed a ν i ω)+2^14*D^10*U^2/ν^4*(x+y)) := by ring
    _ ≤ (x+y)*(D^22*D^6/ν^5*(a.mixed b ν i ω+b.mixed a ν i ω)+D^14*D^10*U^2/ν^4*(x+y)) := by
      gcongr
    _ = _ := by ring
end Slot
end SparseEdge.MicroLaw.Replace.Decor
