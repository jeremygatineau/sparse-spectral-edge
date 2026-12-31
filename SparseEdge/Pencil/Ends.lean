module

public import SparseEdge.Pencil.Blocks
public import SparseEdge.Pencil.Fill

@[expose] public section


/-! # The third block and the ends of the path

The third block of the path is a multiple of the identity (`third_small`). If its size is M and T times its inverse is
b, all its traces of degree two are M b² and all those of degree four are M b⁴. At each end of the path two of the
three factors tend to zero, and the mean tends to the mean of the remaining pencil (`first_end`, `second_end`). A
function with a small derivative inside the path has close limits at the two ends (`ends_close`). -/

open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.Pencil
open Resolvent MicroLaw MicroLaw.Process

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### The third block -/

/-- A multiple of the identity, whose inverse is b/T. -/
def third (ι : Type) (M : ℕ) (T b : ℝ) : ι → Matrix (Fin M) (Fin M) ℂ := fun _ => ((T/b : ℝ) : ℂ) • 1

lemma third_closed (t : ℝ) (σ : ι → ι) (M : ℕ) (T b : ℝ) : Closed t σ (third ι M T b) := fun _ q => by
  ext i j; by_cases h : i = j <;> simp [third, h]

section third
variable {M : ℕ} {T b : ℝ} (hT : 0 < T) (hb : 0 < b)
include hT hb

lemma third_inv (q : ι) : (third ι M T b q)⁻¹ = ((b/T : ℝ) : ℂ) • 1 := by
  refine inv_eq_right_inv ?_
  have : T/b*(b/T) = 1 := by field_simp
  rw [third, smul_mul_smul_comm, ← Complex.ofReal_mul, this]; simp

lemma third_unit (q : ι) : IsUnit (third ι M T b q).det := by
  refine isUnit_det_of_right_inverse (B := ((b/T : ℝ) : ℂ) • 1) ?_
  have : T/b*(b/T) = 1 := by field_simp
  rw [third, smul_mul_smul_comm, ← Complex.ofReal_mul, this]; simp

lemma third_gram (q q' : ι) : gramT T (third ι M T b) q q' = ((M*b^2 : ℝ) : ℂ) := by
  have : (T:ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  simp only [gramT, third_inv hT hb, conjTranspose_smul, conjTranspose_one, smul_mul_smul_comm, mul_one, trace_smul,
    trace_one, Fintype.card_fin, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
  push_cast; field_simp

lemma third_quart (q₁ q₂ q₃ q₄ : ι) : quartT T (third ι M T b) q₁ q₂ q₃ q₄ = ((M*b^4 : ℝ) : ℂ) := by
  have : (T:ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  simp only [quartT, third_inv hT hb, conjTranspose_smul, conjTranspose_one, smul_mul_smul_comm, mul_one, trace_smul,
    trace_one, Fintype.card_fin, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
  push_cast; field_simp

open scoped Matrix.Norms.L2Operator in
lemma third_op (q : ι) : T*opNorm (third ι M T b q)⁻¹ ≤ b := by
  have n : opNorm (third ι M T b q)⁻¹ ≤ b/T := by
    rw [third_inv hT hb, opNorm, smul_one_eq_diagonal, l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ T*(b/T) := by gcongr
    _ = b := by field_simp

/-- The bounds for the third block. -/
lemma third_small {β g C : ℝ} (h1 : b ≤ β) (h2 : M*b^2 ≤ g) (h4 : M*b^4 ≤ C) : Small T β g C (third ι M T b) where
  op q := (third_op hT hb q).trans h1
  gram q q' := by rw [third_gram hT hb, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; exact h2
  quart q₁ q₂ q₃ q₄ := by rw [third_quart hT hb, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; exact h4

end third

/-! ### The ends -/

section ends
variable {k m n : Type} [Fintype k] [DecidableEq k] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  (A : ι → Matrix m m ℂ) (B : ι → Matrix k k ℂ) (C : ι → Matrix n n ℂ) {N : Noise} {κ : ι → ℝ} (hκ : ∀ q, 0 < κ q)
  {F : (ι → ℝ) → ℝ} (hF : Continuous F) (hs : HasCompactSupport F) (T : ℝ) {l : Filter ℝ} [l.IsCountablyGenerated]
  {a b c : ℝ → ℝ}
include hκ hF hs

/-- The factors of two blocks tend to zero. -/
lemma two_fill (uB : ∀ q, IsUnit (B q).det) (uC : ∀ q, IsUnit (C q).det) (ha : Tendsto a l (𝓝 1))
    (hb : Tendsto b l (𝓝 0)) (hc : Tendsto c l (𝓝 0)) (b0 : ∀ᶠ x in l, 0 < b x) (c0 : ∀ᶠ x in l, 0 < c x) :
    Tendsto (fun x => pencilMean N κ F T fun q =>
      fromBlocks (fromBlocks ((b x)⁻¹ • B q) 0 0 ((c x)⁻¹ • C q)) 0 0 ((a x)⁻¹ • A q)) l
      (𝓝 (pencilMean N κ F T A)) := by
  refine mean_fill hκ hF hs T (R := fun x q => fromBlocks ((b x)⁻¹ • B q) 0 0 ((c x)⁻¹ • C q))
    (U := fun x q => fromBlocks (b x • (B q)⁻¹) 0 0 (c x • (C q)⁻¹)) (C := fun x q => (a x)⁻¹ • A q) ?_ ?_ ?_
  · filter_upwards [b0, c0] with x hb hc q
    rw [fromBlocks_multiply]
    simp [mul_nonsing_inv _ (uB q), mul_nonsing_inv _ (uC q), smul_smul, hb.ne', hc.ne']
  · intro q
    have z : (fromBlocks ((0:ℝ) • (B q)⁻¹) 0 0 ((0:ℝ) • (C q)⁻¹) : Matrix (k ⊕ n) (k ⊕ n) ℂ) = 0 := by simp
    rw [← z]
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    rcases i with i | i <;> rcases j with j | j <;> simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.zero_apply]
    exacts [hb.smul_const _, tendsto_const_nhds, tendsto_const_nhds, hc.smul_const _]
  · intro q
    have := (ha.inv₀ one_ne_zero).smul_const (A q)
    simpa using this

/-- The end of the path at which the first pencil remains. -/
theorem first_end (uB : ∀ q, IsUnit (B q).det) (uC : ∀ q, IsUnit (C q).det) (ha : Tendsto a l (𝓝 1))
    (hb : Tendsto b l (𝓝 0)) (hc : Tendsto c l (𝓝 0)) (b0 : ∀ᶠ x in l, 0 < b x) (c0 : ∀ᶠ x in l, 0 < c x) :
    Tendsto (fun x => pencilMean N κ F T (three A B C (a x)⁻¹ (b x)⁻¹ (c x)⁻¹)) l (𝓝 (pencilMean N κ F T A)) := by
  let e : (m ⊕ k) ⊕ n ≃ (k ⊕ n) ⊕ m := (Equiv.sumAssoc m k n).trans (Equiv.sumComm m (k ⊕ n))
  refine (two_fill A B C hκ hF hs T uB uC ha hb hc b0 c0).congr fun x => ?_
  rw [← pencilMean_equiv hκ hF e]
  congr 1; ext q i j
  rcases i with (i | i) | i <;> rcases j with (j | j) | j <;> simp [three, e]

/-- The end of the path at which the second pencil remains. -/
theorem second_end (uA : ∀ q, IsUnit (A q).det) (uC : ∀ q, IsUnit (C q).det) (hb : Tendsto b l (𝓝 1))
    (ha : Tendsto a l (𝓝 0)) (hc : Tendsto c l (𝓝 0)) (a0 : ∀ᶠ x in l, 0 < a x) (c0 : ∀ᶠ x in l, 0 < c x) :
    Tendsto (fun x => pencilMean N κ F T (three A B C (a x)⁻¹ (b x)⁻¹ (c x)⁻¹)) l (𝓝 (pencilMean N κ F T B)) := by
  let e : (m ⊕ k) ⊕ n ≃ (m ⊕ n) ⊕ k :=
    ((Equiv.sumAssoc m k n).trans ((Equiv.refl m).sumCongr (Equiv.sumComm k n))).trans (Equiv.sumAssoc m n k).symm
  refine (two_fill B A C hκ hF hs T uA uC hb ha hc a0 c0).congr fun x => ?_
  rw [← pencilMean_equiv hκ hF e]
  congr 1; ext q i j
  rcases i with (i | i) | i <;> rcases j with (j | j) | j <;> simp [three, e]

end ends

/-- Limits at the two ends of an interval on which the derivative is bounded. -/
lemma ends_close {f : ℝ → ℝ} {L₀ L₁ D : ℝ} (h0 : Tendsto f (𝓝[>] 0) (𝓝 L₀)) (h1 : Tendsto f (𝓝[<] 1) (𝓝 L₁))
    (hd : ∀ x ∈ Set.Ioo (0:ℝ) 1, ∃ d, HasDerivAt f d x ∧ |d| ≤ D) : |L₀-L₁| ≤ D := by
  have D0 : 0 ≤ D := by obtain ⟨d, -, h⟩ := hd (1/2) (by norm_num); exact (abs_nonneg d).trans h
  have mv : ∀ x ∈ Set.Ioo (0:ℝ) 1, ∀ y ∈ Set.Ioo (0:ℝ) 1, |f x-f y| ≤ D := fun x hx y hy => by
    choose! d hd hD using hd
    have := (convex_Ioo (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (hd z hz).hasDerivWithinAt) hD hy hx
    simp only [Real.norm_eq_abs] at this
    refine this.trans (mul_le_of_le_one_right D0 (abs_le.2 ⟨?_, ?_⟩)) <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have i0 : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Set.Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have i1 : ∀ᶠ x in 𝓝[<] (1:ℝ), x ∈ Set.Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT one_pos
  have one : ∀ y ∈ Set.Ioo (0:ℝ) 1, |L₀-f y| ≤ D := fun y hy =>
    le_of_tendsto (h0.sub_const (f y)).abs (i0.mono fun x hx => mv x hx y hy)
  exact le_of_tendsto (tendsto_const_nhds.sub h1).abs (i1.mono one)

end SparseEdge.Pencil
