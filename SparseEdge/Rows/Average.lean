module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Upper bounds of means and of sums of squares

`Avg μ f X` says that f has an integrable majorant with integral at most X. It is monotone and additive and
needs no measurability of f. `Energy μ f a` says that the mean of Σᵢ fᵢ² is at most a². Energies satisfy the
triangle inequality (`Energy.add`), and by the Cauchy–Schwarz inequality the mean of Σᵢ fᵢ gᵢ is at most a b
(`Energy.mul`). So a sum of products over the rows of a matrix is estimated factor by factor. -/
open MeasureTheory Finset Function
noncomputable section
namespace SparseEdge.MicroLaw.Replace.Decor

variable {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι] {μ : Measure Ω} {ν : Measure Ω'}

/-- The mean along a map which preserves the measure. -/
lemma integral_pull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : Ω' → Ω} (hφ : MeasurePreserving φ ν μ)
    {f : Ω → E} (mf : AEStronglyMeasurable f μ) : ∫ ω, f (φ ω) ∂ν = ∫ ω, f ω ∂μ := by
  rw [← integral_map hφ.measurable.aemeasurable (by rwa [hφ.map_eq]), hφ.map_eq]

/-! ### Upper means -/

section average
variable {f g : Ω → ℝ} {X Y : ℝ}

/-- The function f has an integrable majorant with integral at most X. -/
def Avg (μ : Measure Ω) (f : Ω → ℝ) (X : ℝ) : Prop :=
  ∃ F, Integrable F μ ∧ (∀ ω, f ω ≤ F ω) ∧ ∫ ω, F ω ∂μ ≤ X

/-- An integrable function is its own majorant. -/
lemma avg_of (h : Integrable f μ) (le : ∫ ω, f ω ∂μ ≤ X) : Avg μ f X := ⟨f, h, fun _ => le_rfl, le⟩

/-- The mean of a constant. -/
lemma avg_const [IsProbabilityMeasure μ] (X : ℝ) : Avg μ (fun _ => X) X := avg_of (integrable_const X) (by simp)

/-- Means are monotone. -/
lemma Avg.mono (h : Avg μ g X) (le : ∀ ω, f ω ≤ g ω) (hX : X ≤ Y) : Avg μ f Y := by
  obtain ⟨F, i, l, b⟩ := h
  exact ⟨F, i, fun ω => (le ω).trans (l ω), b.trans hX⟩

/-- Means are additive. -/
lemma Avg.add (h : Avg μ f X) (k : Avg μ g Y) : Avg μ (fun ω => f ω+g ω) (X+Y) := by
  obtain ⟨F, i, l, b⟩ := h
  obtain ⟨F', i', l', b'⟩ := k
  exact ⟨_, i.add i', fun ω => add_le_add (l ω) (l' ω), by
    simp only [Pi.add_apply]; rw [integral_add i i']; exact add_le_add b b'⟩

/-- Means are homogeneous. -/
lemma Avg.const_mul (h : Avg μ f X) {c : ℝ} (hc : 0 ≤ c) : Avg μ (fun ω => c*f ω) (c*X) := by
  obtain ⟨F, i, l, b⟩ := h
  exact ⟨_, i.const_mul c, fun ω => mul_le_mul_of_nonneg_left (l ω) hc, by
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left b hc⟩

/-- The mean of a finite sum. -/
lemma Avg.sum {f : ι → Ω → ℝ} {X : ι → ℝ} (h : ∀ i, Avg μ (f i) (X i)) : Avg μ (fun ω => ∑ i, f i ω) (∑ i, X i) := by
  choose F i l b using h
  exact ⟨fun ω => ∑ j, F j ω, integrable_finsetSum _ fun j _ => i j, fun ω => sum_le_sum fun j _ => l j ω,
    (integral_finsetSum _ fun j _ => i j).trans_le (sum_le_sum fun j _ => b j)⟩

/-- Means are transported by measure preserving maps. -/
lemma Avg.comp (h : Avg μ f X) {φ : Ω' → Ω} (hφ : MeasurePreserving φ ν μ) : Avg ν (fun ω => f (φ ω)) X := by
  obtain ⟨F, i, l, b⟩ := h
  exact ⟨F ∘ φ, hφ.integrable_comp_of_integrable i, fun ω => l _, (integral_pull hφ i.aestronglyMeasurable).trans_le b⟩

/-- A bound of a sum of nonnegative terms, term by term. -/
lemma Avg.split {f : ι → Ω → ℝ} (mf : ∀ i, Measurable (f i)) (f0 : ∀ i ω, 0 ≤ f i ω)
    (h : Avg μ (fun ω => ∑ i, f i ω) X) : ∃ Y : ι → ℝ, (∀ i, Avg μ (f i) (Y i)) ∧ ∑ i, Y i ≤ X := by
  obtain ⟨F, iF, lF, bF⟩ := h
  have ii : ∀ i, Integrable (f i) μ := fun i => iF.mono' (mf i).aestronglyMeasurable (.of_forall fun ω => by
    rw [Real.norm_of_nonneg (f0 i ω)]; exact (single_le_sum (fun j _ => f0 j ω) (mem_univ i)).trans (lF ω))
  refine ⟨fun i => ∫ ω, f i ω ∂μ, fun i => avg_of (ii i) le_rfl, ?_⟩
  rw [← integral_finsetSum _ fun i _ => ii i]
  exact (integral_mono (integrable_finsetSum _ fun i _ => ii i) iF lF).trans bF

/-- A measurable function with a bounded norm is integrable. -/
lemma Avg.integrable {f : Ω → ℂ} (h : Avg μ (fun ω => ‖f ω‖) X) (mf : Measurable f) : Integrable f μ := by
  obtain ⟨F, iF, lF, -⟩ := h
  exact iF.mono' mf.aestronglyMeasurable (.of_forall lF)

/-- A bound of the norm bounds the integral, measurable or not. -/
lemma Avg.integral_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Ω → E} (h : Avg μ (fun ω => ‖f ω‖) X) :
    ‖∫ ω, f ω ∂μ‖ ≤ X := by
  obtain ⟨F, i, l, b⟩ := h
  exact (norm_integral_le_of_norm_le i (.of_forall l)).trans b
end average

/-! ### Energies -/

section energy
variable {f g : ι → Ω → ℝ} {a b : ℝ}

/-- The mean of the sum of the squares fᵢ² is at most a². -/
structure Energy (μ : Measure Ω) (f : ι → Ω → ℝ) (a : ℝ) : Prop where
  nonneg : 0 ≤ a
  avg : Avg μ (fun ω => ∑ i, f i ω^2) (a^2)

/-- Energies are monotone. -/
lemma Energy.mono (h : Energy μ g b) (f0 : ∀ i ω, 0 ≤ f i ω) (le : ∀ i ω, f i ω ≤ g i ω) (hb : b ≤ a) : Energy μ f a :=
  ⟨h.nonneg.trans hb, h.avg.mono (fun ω => sum_le_sum fun i _ => pow_le_pow_left₀ (f0 i ω) (le i ω) 2)
    (pow_le_pow_left₀ h.nonneg hb 2)⟩

/-- Energies are homogeneous. -/
lemma Energy.const_mul (h : Energy μ f a) {c : ℝ} (hc : 0 ≤ c) : Energy μ (fun i ω => c*f i ω) (c*a) :=
  ⟨mul_nonneg hc h.nonneg, by simpa only [mul_pow, ← mul_sum] using h.avg.const_mul (sq_nonneg c)⟩

/-- The same constant for each index. -/
lemma energy_const [IsProbabilityMeasure μ] {c : ℝ} (ha : 0 ≤ a) (h : Fintype.card ι*c^2 ≤ a^2) :
    Energy μ (fun (_ : ι) _ => c) a :=
  ⟨ha, (avg_const (Fintype.card ι*c^2)).mono (fun ω => by simp) h⟩

/-- **The Cauchy–Schwarz inequality** for a sum and a mean together. -/
theorem Energy.mul (h : Energy μ f a) (k : Energy μ g b) : Avg μ (fun ω => ∑ i, f i ω*g i ω) (a*b) := by
  obtain ⟨a0, F, i, l, m⟩ := h
  obtain ⟨b0, F', i', l', m'⟩ := k
  have p : ∀ ω, 0 ≤ F ω := fun ω => (sum_nonneg fun _ _ => sq_nonneg _).trans (l ω)
  have p' : ∀ ω, 0 ≤ F' ω := fun ω => (sum_nonneg fun _ _ => sq_nonneg _).trans (l' ω)
  have two : ∀ {G : Ω → ℝ}, Integrable G μ → (∀ ω, 0 ≤ G ω) → MemLp (fun ω => √(G ω)) (ENNReal.ofReal 2) μ :=
    fun {G} j r => by
    rw [show ENNReal.ofReal 2 = 2 by norm_num,
      memLp_two_iff_integrable_sq j.aestronglyMeasurable.aemeasurable.sqrt.aestronglyMeasurable]
    simpa only [Real.sq_sqrt (r _)] using j
  have q : Integrable (fun ω => √(F ω)*√(F' ω)) μ := by
    have := two i p; have := two i' p'
    rw [show ENNReal.ofReal 2 = 2 by norm_num] at *
    exact MemLp.integrable_mul ‹MemLp (fun ω => √(F ω)) 2 μ› ‹_›
  refine ⟨_, q, fun ω => (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans
    (mul_le_mul (Real.sqrt_le_sqrt (l ω)) (Real.sqrt_le_sqrt (l' ω)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), ?_⟩
  refine (integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two (.of_forall fun ω => Real.sqrt_nonneg _)
    (.of_forall fun ω => Real.sqrt_nonneg _) (two i p) (two i' p')).trans ?_
  simp only [Real.rpow_two, Real.sq_sqrt (p _), Real.sq_sqrt (p' _), ← Real.sqrt_eq_rpow]
  exact mul_le_mul ((Real.sqrt_le_sqrt m).trans_eq (Real.sqrt_sq a0))
    ((Real.sqrt_le_sqrt m').trans_eq (Real.sqrt_sq b0)) (Real.sqrt_nonneg _) a0

/-- **The triangle inequality** for energies. -/
theorem Energy.add (h : Energy μ f a) (k : Energy μ g b) : Energy μ (fun i ω => f i ω+g i ω) (a+b) :=
  ⟨add_nonneg h.nonneg k.nonneg, ((h.avg.add ((h.mul k).const_mul zero_le_two)).add k.avg).mono (fun ω => le_of_eq (by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring)) (le_of_eq (by ring))⟩
end energy

/-- The solutions of q² ≤ a q + b². -/
lemma root_le {q a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (h : q^2 ≤ a*q+b^2) : q ≤ a+b := by
  by_contra! lt
  nlinarith [mul_nonneg a0 b0, mul_pos (sub_pos.2 lt) (by linarith : 0 < q)]

end SparseEdge.MicroLaw.Replace.Decor
