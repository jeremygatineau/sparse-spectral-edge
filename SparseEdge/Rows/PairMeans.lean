module

public import SparseEdge.Rows.Pair

@[expose] public section


/-! # The two exact sums of the test at two shifts

The test of a row y is t²⁴ (y₁ G₁)(y₂ G₂)ᵀ on the lower columns, and `Slot.pairMass` is t²⁴ times the product of the
lower blocks of G₁ and G₂, that is -κ₁ κ₂ times the square of `Slot.overlap`.

* A new row has uncorrelated entries with E y₁ⱼ y₂ₖ = β δⱼₖ. So the mean of the test is β times the mass (`new_mean`).
* By the row equations an own row is ζ times the row i of the lower block, plus a rest with the width κ and with the
  column sums. So the sum of the test over the own rows is ζ₁ ζ₂ times the mass, up to the weighted column sums
  (`own_mass`). The product of the two large terms ζ and m n meets the column sums of both slots. -/
open MeasureTheory ProbabilityTheory Matrix Finset Function
open scoped Matrix.Norms.Frobenius
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.MicroLaw.Replace.Decor
open Green Resolvent

variable {U : ℝ}
variable {n : Type} {Ω : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace Ω] {ρ : Measure Ω} {D ν : ℝ}
namespace Slot

/-- The weighted product of the lower blocks. -/
def pairMass (a b : Slot n Ω) (ω : n → Ω) : ℂ := ((a.pairRoot b ω^6 : ℝ) : ℂ)*mass a.κ b.κ (a.P ω) (b.P ω)
/-- The lower block of the resolvent. -/
def block (c : Slot n Ω) (ω : n → Ω) : Matrix n n ℂ := (c.G ω).submatrix .inr .inr
/-- The own rows without the shift, on the lower columns. -/
def rest (c : Slot n Ω) (ω : n → Ω) : Matrix n n ℂ := of fun i j =>
  c.κ*Complex.I*c.G ω (.inl i) (.inr j)-c.m*(flatRow n*c.G ω*right n) () j

variable {a b c : Slot n Ω}

/-- The mass is -κ₁ κ₂ times the square of `Slot.overlap`. -/
lemma pairMass_eq (h₁ : 0 < a.κ) (h₂ : 0 < b.κ) (ω : n → Ω) : a.pairMass b ω = ((-(a.κ*b.κ*a.overlap b ω^2) : ℝ) : ℂ) := by
  rw [pairMass, mass_eq h₁ h₂, overlap, cross, mul_pow, ← pow_mul]; push_cast; ring

/-! ### The own rows -/

section own
variable (hk : 0 < c.κ) (ω : n → Ω)
include hk

lemma own_split (i j : n) :
    (low (c.x (ω i))*c.G ω*right n) () j = c.ζ*c.block ω i j+c.rest ω i j := by
  have z : up i*right n = 0 := by ext u j; simp [mul_right_apply, up]
  rw [Matrix.mul_assoc, own_mul c hk, z]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, rowAt, Matrix.zero_apply,
    submatrix_apply, id, block, rest, of_apply, mul_right_apply, ← Matrix.mul_assoc]
  ring

lemma rest_le : ‖c.rest ω‖ ≤ c.κ*‖c.G ω‖+‖c.m‖*(√(Fintype.card n)*‖flatRow n*c.G ω‖) := by
  have e : c.rest ω = ((c.κ:ℂ)*Complex.I) • (c.G ω).submatrix Sum.inl Sum.inr
      -c.m • (of fun _ j => (flatRow n*c.G ω*right n) () j : Matrix n n ℂ) := by ext i j; simp [rest]
  rw [e]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hk.le]
    exact mul_le_mul_of_nonneg_left (norm_block_le _ Sum.inl_injective Sum.inr_injective) hk.le
  · rw [norm_smul]
    refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left (right_le _) (Real.sqrt_nonneg _))) (norm_nonneg _)
    refine (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), frobenius_sq, frobenius_sq]
    simp

/-- The lower block of one slot against the rest of the other. The constant term sees the column sums of both. -/
lemma block_rest (a : Slot n Ω) : ‖∑ i, ∑ j, a.block ω i j*c.rest ω i j‖ ≤
    c.κ*(‖a.G ω‖*‖c.G ω‖)+‖c.m‖*(‖flatRow n*a.G ω‖*‖flatRow n*c.G ω‖) := by
  have f : ∀ j, (flatRow n*a.G ω*right n) () j = ∑ i, a.block ω i j := fun j => by
    rw [mul_right_apply]; simp [flatRow, low, Matrix.mul_apply, block]
  have e : ∑ i, ∑ j, a.block ω i j*c.rest ω i j =
      (c.κ:ℂ)*Complex.I*∑ i, ∑ j, a.block ω i j*(c.G ω).submatrix Sum.inl Sum.inr i j
      -c.m*∑ u : Unit, ∑ j, (flatRow n*a.G ω*right n) u j*(flatRow n*c.G ω*right n) u j := by
    have g : ∑ j, (flatRow n*a.G ω*right n) () j*(flatRow n*c.G ω*right n) () j =
      ∑ i, ∑ j, a.block ω i j*(flatRow n*c.G ω*right n) () j := by
      simp only [f, sum_mul]; exact sum_comm
    simp only [univ_unique, sum_singleton, PUnit.default_eq_unit]
    rw [g]
    simp only [mul_sum, ← sum_sub_distrib, rest, of_apply, submatrix_apply]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [e]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hk.le]
    exact mul_le_mul_of_nonneg_left ((pair_le _ _).trans (mul_le_mul
      (norm_block_le _ Sum.inr_injective Sum.inr_injective) (norm_block_le _ Sum.inl_injective Sum.inr_injective)
      (norm_nonneg _) (norm_nonneg _))) hk.le
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      ((pair_le _ _).trans (mul_le_mul (right_le _) (right_le _) (norm_nonneg _) (norm_nonneg _))) (norm_nonneg _)
end own

section numbers
variable {t : ℝ} (p : 0 ≤ t) (q : t ≤ 1) (hν : 0 < ν)
include p q hν

lemma rest_side {z m : ℂ} {κ G G' F F' Y Y' : ℝ} (hz : ‖z‖*ν^3 ≤ D) (hm : ‖m‖ ≤ D*ν) (k0 : 0 < κ) (hk : κ ≤ D)
    (hG : 0 ≤ G) (hG' : 0 ≤ G') (hF : 0 ≤ F) (hF' : 0 ≤ F') (hY : 0 ≤ Y) (i₁ : t*G ≤ D^2*U) (i₂ : t*G' ≤ D^2*U)
    (i₃ : t^2*F ≤ Y) (i₄ : t^2*F' ≤ Y') : t^4*(‖z‖*(κ*(G*G')+‖m‖*(F*F'))) ≤ D^6*U^2/ν^3+D^2/ν^2*(Y*Y') := by
  have D0 := k0.le.trans hk
  have u0 : 0 ≤ D^2*U := (mul_nonneg p hG).trans i₁
  rw [← le_div_iff₀ (by positivity)] at hz
  calc _ = ‖z‖*(κ*(t^2*((t*G)*(t*G')))+‖m‖*((t^2*F)*(t^2*F'))) := by ring
    _ ≤ D/ν^3*(D*(1*(D^2*U*(D^2*U)))+D*ν*(Y*Y')) := by gcongr; exact pow_le_one₀ p q
    _ = _ := by field_simp

lemma rest_half {N : ℝ} (nn : √N ≤ 1/ν^2) {m : ℂ} {κ G F Y : ℝ} (hm : ‖m‖ ≤ D*ν) (k0 : 0 < κ) (hk : κ ≤ D)
    (hG : 0 ≤ G) (hF : 0 ≤ F) (i₁ : t*G ≤ D^2*U) (i₂ : t^2*F ≤ Y) : t^2*(κ*G+‖m‖*(√N*F)) ≤ D^3*U+D/ν*Y := by
  have D0 := k0.le.trans hk
  have u0 : 0 ≤ D^2*U := (mul_nonneg p hG).trans i₁
  calc _ = κ*(t*(t*G))+‖m‖*(√N*(t^2*F)) := by ring
    _ ≤ D*(1*(D^2*U))+D*ν*(1/ν^2*Y) := by gcongr
    _ = _ := by field_simp
end numbers

variable (A : a.Ok ρ D ν U) (B : b.Ok ρ D ν U)
include A B

/-- **The test summed over the own rows** is the mass with the factor ζ₁ ζ₂, up to the weighted column sums. -/
theorem own_mass (ha : a.κ ≤ D) (hb : b.κ ≤ D) (ω : n → Ω) :
    ‖∑ i, a.pairTest b ω (ω i)-a.ζ*b.ζ*a.pairMass b ω‖ ≤ 4*D^6*U^2/ν^3
      +2*D^2/ν^2*((a.pairRoot b ω^2*‖flatRow n*a.G ω‖)^2+(a.pairRoot b ω^2*‖flatRow n*b.G ω‖)^2) := by
  have hU := A.u_pos; have hν := A.hν; have D2 := A.D2; have ν1 := A.ν1; have k₁ := A.hk; have k₂ := B.hk
  have W := pairRoot_weight A B; have W' : b.Weight (a.pairRoot b) := pairRoot_comm (a := a) ▸ pairRoot_weight B A
  have p := W.pos ω; have q := W.one A ω
  have size : ∀ {c : Slot n Ω}, c.Ok ρ D ν U → c.Weight (a.pairRoot b) → a.pairRoot b ω*‖c.G ω‖ ≤ D^2*U := fun {c} H V =>
    (V.size H ω).trans (by rw [div_eq_mul_one_div]; exact (mul_le_mul_of_nonneg_left H.lower (by linarith)).trans_eq (by ring))
  have s₁ := size A W; have s₂ := size B W'
  have e : ∑ i, a.pairTest b ω (ω i)-a.ζ*b.ζ*a.pairMass b ω = ((a.pairRoot b ω^6 : ℝ) : ℂ)*
      (a.ζ*∑ i, ∑ j, a.block ω i j*b.rest ω i j+b.ζ*∑ i, ∑ j, b.block ω i j*a.rest ω i j
        +∑ i, ∑ j, a.rest ω i j*b.rest ω i j) := by
    simp only [pairTest, pairMass, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply (M := low _*_*_), transpose_apply,
      own_split k₁, own_split k₂, mass, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [block, submatrix_apply, G]; ring
  have x₁ := block_rest k₂ ω a; have x₂ := block_rest k₁ ω b
  have x₃ := (pair_le (a.rest ω) (b.rest ω)).trans (mul_le_mul (rest_le k₁ ω) (rest_le k₂ ω) (norm_nonneg _)
    (by positivity))
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have g₁ := norm_nonneg (a.G ω); have g₂ := norm_nonneg (b.G ω)
  have h₁ := norm_nonneg (flatRow n*a.G ω); have h₂ := norm_nonneg (flatRow n*b.G ω)
  refine (mul_le_mul (pow_le_pow_of_le_one p.le q (by norm_num : 4 ≤ 6)) (norm_add₃_le.trans (add_le_add_three
    ((norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left x₁ (norm_nonneg _)))
    ((norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left x₂ (norm_nonneg _))) x₃)) (norm_nonneg _)
    (by positivity)).trans ?_
  have z₁ := A.hζ; have z₂ := B.hζ; have m₁ := A.hm; have m₂ := B.hm; have nn := A.root_card
  generalize ‖a.G ω‖ = G₁ at *
  generalize ‖b.G ω‖ = G₂ at *
  generalize ‖flatRow n*a.G ω‖ = F₁ at *
  generalize ‖flatRow n*b.G ω‖ = F₂ at *
  generalize a.pairRoot b ω = t at *
  have y₁ := rest_side p.le q hν z₁ m₂ k₂ hb g₁ g₂ h₁ h₂ (by positivity) s₁ s₂ le_rfl le_rfl
  have y₂ := rest_side p.le q hν z₂ m₁ k₁ ha g₂ g₁ h₂ h₁ (by positivity) s₂ s₁ le_rfl le_rfl
  have y₃ := mul_le_mul (rest_half p.le q hν nn m₁ k₁ ha g₁ h₁ s₁ le_rfl)
    (rest_half p.le q hν nn m₂ k₂ hb g₂ h₂ s₂ le_rfl) (by positivity) (by positivity)
  generalize t^2*F₁ = Y₁ at *
  generalize t^2*F₂ = Y₂ at *
  have d : D^6*U^2 ≤ D^6*U^2/ν^3 := by
    rw [le_div_iff₀ (by positivity)]; exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hν.le ν1)
  have young : ∀ A B C : ℝ, (A+B)*(A+C) ≤ 2*A^2+(B^2+C^2) :=
    fun A B C => by nlinarith [sq_nonneg (A-B), sq_nonneg (A-C), sq_nonneg (B-C)]
  have y₄ : (D^3*U+D/ν*Y₁)*(D^3*U+D/ν*Y₂) ≤ 2*D^6*U^2+D^2/ν^2*(Y₁^2+Y₂^2) := (young _ _ _).trans (le_of_eq (by ring))
  have y₅ := mul_le_mul_of_nonneg_left (two_mul_le_add_sq Y₁ Y₂) (by positivity : 0 ≤ D^2/ν^2)
  calc _ = t^4*(‖a.ζ‖*(b.κ*(G₁*G₂)+‖b.m‖*(F₁*F₂)))+t^4*(‖b.ζ‖*(a.κ*(G₂*G₁)+‖a.m‖*(F₂*F₁)))
        +t^2*(a.κ*G₁+‖a.m‖*(√(Fintype.card n)*F₁))*(t^2*(b.κ*G₂+‖b.m‖*(√(Fintype.card n)*F₂))) := by ring
    _ ≤ (D^6*U^2/ν^3+D^2/ν^2*(Y₁*Y₂))+(D^6*U^2/ν^3+D^2/ν^2*(Y₂*Y₁))+(2*D^6*U^2+D^2/ν^2*(Y₁^2+Y₂^2)) :=
        add_le_add_three y₁ y₂ (y₃.trans y₄)
    _ = D^6*U^2/ν^3+D^6*U^2/ν^3+2*D^6*U^2+D^2/ν^2*(2*Y₁*Y₂)+D^2/ν^2*(Y₁^2+Y₂^2) := by ring
    _ ≤ D^6*U^2/ν^3+D^6*U^2/ν^3+2*(D^6*U^2/ν^3)+D^2/ν^2*(Y₁^2+Y₂^2)+D^2/ν^2*(Y₁^2+Y₂^2) := by linarith
    _ = _ := by ring

/-! ### A new row -/

/-- **The mean of the test over a new row** is the mass with the factor β. -/
theorem new_mean {β : ℂ} (cov : ∀ j k, ∫ y, a.x y j*b.x y k ∂ρ = if j = k then β else 0) (ω : n → Ω) :
    ∫ y, a.pairTest b ω y ∂ρ = β*a.pairMass b ω := by
  have ii : ∀ j k, Integrable (fun y => a.x y j*b.x y k) ρ := fun j k => (A.law.sq j).integrable_mul (B.law.sq k)
  have e : ∀ y, (low (a.x y)*a.G ω*right n*(low (b.x y)*b.G ω*right n)ᵀ) () () =
      ∑ j, ∑ k, ∑ l, a.x y k*b.x y l*(a.G ω (.inr k) (.inr j)*b.G ω (.inr l) (.inr j)) := fun y => by
    rw [right_dot]
    refine sum_congr rfl fun j _ => ?_
    simp only [Matrix.mul_apply, low, Fintype.sum_sum_type, of_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      zero_mul, sum_const_zero, zero_add, sum_mul_sum]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  simp only [pairTest, Matrix.smul_apply, smul_eq_mul, integral_const_mul, e]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
    (ii k l).mul_const _]
  simp only [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => (ii k l).mul_const _,
    integral_finsetSum _ fun l _ => (ii _ l).mul_const _, integral_mul_const, cov, ite_mul, zero_mul, sum_ite_eq,
      mem_univ, ite_true]
  simp only [← mul_sum]
  rw [pairMass, mass, mul_left_comm, sum_comm]; rfl
end Slot
end SparseEdge.MicroLaw.Replace.Decor
