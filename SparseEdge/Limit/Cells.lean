module

public import SparseEdge.Limit.Fixed
public import Mathlib.Geometry.Manifold.SmoothApprox

@[expose] public section


/-! # Continuous weights on Perron cells

Extend the joint fixed-shift formula to compactly supported continuous
functions of the Perron coordinate, including the rounding plateaus. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Limit
open Walks MicroLaw MicroLaw.Process MicroLaw.Replace MicroLaw.Closing Assembly Perron

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {d : ℝ≥0} {v : Γ → ℂ}
  {J : Type} [Fintype J] [DecidableEq J] {η : J → ℝ} {F : Γ → (J → ℝ) → ℝ} {g h : ℝ → ℝ}

omit [DecidableEq Γ] in
lemma edge_bounds (hd : 1 < (d:ℝ)) (v : Γ → ℂ) (good : Good η F h) :
    Continuous (edgeMean d v η F) ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |edgeMean d v η F x| ≤ B := by
  choose A b using fun i => (good.smooth i).continuous.bounded_above_of_compact_support (good.supp i)
  refine ⟨continuous_finsetProd _ fun i _ =>
    limitA_continuous good.pos (good.smooth i) (good.supp i) _ (ratio_pos hd).le,
    ∏ i, A i, prod_nonneg (fun i _ => (norm_nonneg _).trans (b i 0)), fun x => ?_⟩
  rw [edgeMean, abs_prod]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ =>
    limitA_bound good.pos (good.smooth i) (good.supp i) (b i) (ratio_pos hd).le

lemma integral_gap {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) {C : ℝ} (h : ∀ x, |f x-g x| ≤ C) :
    |(∫ x, f x ∂μ) - ∫ x, g x ∂μ| ≤ C := by
  rw [← integral_sub hf hg]
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => f x-g x) (.of_forall h)

omit [DecidableEq Γ] in
lemma edge_integrable (hd : 1 < (d:ℝ)) (v : Γ → ℂ) (good : Good η F h) (p : ℝ)
    (cg : Continuous g) (sg : HasCompactSupport g) :
    Integrable (fun x => g x.1*h x.2*edgeMean d v η F (x.1-p)) (pairLaw d) := by
  obtain ⟨ce, B, B0, be⟩ := edge_bounds hd v good
  obtain ⟨H, H0, bh⟩ := flat_bound good.flat
  obtain ⟨G, bg⟩ := cg.bounded_above_of_compact_support sg
  have ch := good.flat.1.continuous
  refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) (G*H*B) (.of_forall fun x => ?_)
  rw [norm_mul, norm_mul, Real.norm_eq_abs (h _), Real.norm_eq_abs (edgeMean _ _ _ _ _)]
  exact mul_le_mul (mul_le_mul (bg _) (bh _) (abs_nonneg _) ((norm_nonneg _).trans (bg 0)))
    (be _) (abs_nonneg _) (mul_nonneg ((norm_nonneg _).trans (bg 0)) H0)

theorem fixed_cell [Nonempty Γ] (hd : 1 < (d:ℝ)) (hv : ∀ r, ‖v r‖ = 1)
    (distinct : ∀ r l, r ≠ l → v r ≠ v l ∧ v r ≠ conj (v l))
    (z : Γ → ℕ → ℂ) (converges : ∀ r, Tendsto (z r) atTop (𝓝 (v r)))
    (real : ∀ r, (v r).im = 0 → ∀ n, (z r n).im = 0)
    {p : ℝ} (lim : ∀ r, Tendsto (offset z r) atTop (𝓝 p)) (good : Good η F h) (cg : Continuous g) (sg : HasCompactSupport g) :
    Tendsto (fun n => ∫ A, g (perron d A)*test η F h (sparseState d scale z n A) ∂graphLaw d n)
      atTop (𝓝 (∫ x, g x.1*h x.2*edgeMean d v η F (x.1-p) ∂pairLaw d)) := by
  obtain ⟨φ, eq⟩ := good.exists_eq
  obtain ⟨_, B, B0, be⟩ := edge_bounds hd v good
  obtain ⟨H, H0, bh⟩ := flat_bound good.flat
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  let a := ε/(‖φ‖+H*B+2)
  have a0 : 0 < a := by positivity
  obtain ⟨u, cu, near, su⟩ := cg.exists_contDiff_approx ⊤ (ε := fun _ => a) continuous_const (fun _ => a0)
  have gap (x) : |u x-g x| ≤ a := (Real.dist_eq _ _ ▸ (near x).le)
  have t := fixed_pair hd hv distinct z converges real lim good (flat_compact cu (sg.mono su))
  filter_upwards [Metric.tendsto_nhds.1 t a a0] with n hn
  let X := sparseState d scale z n
  have e1 : |(∫ A, u (perron d A)*test η F h (X A) ∂graphLaw d n) -
      ∫ A, g (perron d A)*test η F h (X A) ∂graphLaw d n| ≤ a*‖φ‖ := by
    refine integral_gap .of_finite .of_finite fun A => ?_
    rw [← sub_mul, abs_mul, ← eq]
    exact mul_le_mul (gap _) (φ.norm_coe_le_norm _) (abs_nonneg _) a0.le
  have e2 := integral_gap (edge_integrable hd v good p cu.continuous (sg.mono su))
    (edge_integrable hd v good p cg sg) (C := a*H*B) fun x => by
      rw [← sub_mul, ← sub_mul, abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (gap _) (bh _) (abs_nonneg _) a0.le)
        (be _) (abs_nonneg _) (by positivity)
  have ea : a*(‖φ‖+H*B+2) = ε := by unfold a; field_simp
  unfold X at e1
  rw [Real.dist_eq] at hn ⊢
  rw [abs_lt]
  constructor <;> linarith [(abs_le.1 e1).1, (abs_le.1 e1).2, (abs_le.1 e2).1, (abs_le.1 e2).2,
    (abs_lt.1 hn).1, (abs_lt.1 hn).2]

end SparseEdge.Limit
