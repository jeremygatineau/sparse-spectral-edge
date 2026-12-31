module

public import SparseEdge.Limit.Partition

@[expose] public section


/-! # The rounded Perron limit with the pair retained -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Limit
open Walks MicroLaw MicroLaw.Process MicroLaw.Replace MicroLaw.Closing Assembly Perron

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {d : ℝ≥0} {v : Γ → ℂ}
  {J : Type} [Fintype J] [DecidableEq J] {η : J → ℝ} {F : Γ → (J → ℝ) → ℝ} {h : ℝ → ℝ}

abbrev pairEdge (d : ℝ) (v : Γ → ℂ) := (pairLaw d).prod (plainEdge v : Measure (Γ → Cloud))

omit [DecidableEq Γ] in
private lemma edge_integral (hd : 1 < (d:ℝ)) (v : Γ → ℂ) (good : Good η F h) (g : ℝ → ℝ) :
    (∫ x, g x.1.1*test η F h (x.2,x.1.2) ∂pairEdge d v) =
    ∫ x, g x.1*h x.2*edgeMean d v (fun j => η j / ((d:ℝ)/(d-1))^(-(1/4):ℝ)) F 0 ∂pairLaw d := by
  let l := ((d:ℝ)/(d-1))^(-(1/4):ℝ)
  have l0 : 0 < l := Real.rpow_pos_of_pos (ratio_pos hd) _
  have one (r) : (∫ w, F r (fun j => w.trace (η j)) ∂(ginibreEdge (symmetry (v r)) 0 : Measure Cloud)) =
      limitA (symmetry (v r)) (fun j => η j/l) (F r) 0 (d/(d-1)) := by
    have e := congrArg Subtype.val (gaussLaw_ginibre (v r) 0 (ratio_pos hd))
    rw [zero_div] at e
    have c : Continuous fun w : Cloud => F r fun j => w.trace (η j) :=
      (good.smooth r).continuous.comp (continuous_pi fun _ => Cloud.continuous_trace _)
    change Measure.map (Cloud.dilate l) _ = (ginibreEdge (symmetry (v r)) 0 : Measure Cloud) at e
    rw [← e, integral_map (Cloud.continuous_dilate _).measurable.aemeasurable c.aestronglyMeasurable]
    simp only [Cloud.dilate_trace _ l0]
    exact gaussLaw_test (symmetry_kind _) (ratio_pos hd) 0 (fun j => div_pos (good.pos j) l0)
      (good.smooth r) (good.supp r)
  simp only [test, ← mul_assoc]
  rw [integral_prod_mul (fun x : ℝ × ℝ => g x.1*h x.2)
    (fun w : Γ → Cloud => ∏ r, F r fun j => (w r).trace (η j)), integral_mul_const]
  change _ * (∫ w, _ ∂Measure.pi fun r => (ginibreEdge (symmetry (v r)) 0 : Measure Cloud)) = _
  rw [integral_fintype_prod_eq_prod (fun r (w : Cloud) => F r fun j => w.trace (η j))]
  exact congrArg (_ * ·) (prod_congr rfl fun r _ => one r)

/-- The double limit for the products determining the full law. -/
theorem rounded_joint [Nonempty Γ] (hd : 1 < (d:ℝ)) (hv : ∀ r, ‖v r‖ = 1)
    (distinct : ∀ r l, r ≠ l → v r ≠ v l ∧ v r ≠ conj (v l))
    (z : ℕ → Γ → ℂ) (hz : ∀ n r, ‖z n r‖ = 1)
    (converges : ∀ r, Tendsto (fun n => z n r) atTop (𝓝 (v r)))
    (real : ∀ r, (v r).im = 0 → ∀ n, (z n r).im = 0)
    (good : Good η F h) (g : ℝ →ᵇ ℝ) (sg : HasCompactSupport g) :
    ∀ ε > 0, ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      |(∫ A, g (perron d A)*test η F h (perronOwn d (z n) δ n A, graphScore d n A) ∂graphLaw d n) -
        ∫ x, g x.1.1*test η F h (x.2,x.1.2) ∂pairEdge d v| ≤ ε := by
  let l := ((d:ℝ)/(d-1))^(-(1/4):ℝ)
  have l0 : 0 < l := Real.rpow_pos_of_pos (ratio_pos hd) _
  let a := fun j => η j/l
  have ga : Good a F h := ⟨fun j => div_pos (good.pos j) l0,good.smooth,good.supp,good.flat⟩
  obtain ⟨φ, eq⟩ := ga.exists_eq
  let Z := fun p r n => shiftAt (z n) p r n
  let X := fun p n (A : Sample n) => g (perron d A)*test a F h (sparseState d scale (Z p) n A)
  let W := fun x : ℝ × ℝ => g x.1*h x.2
  let M := edgeMean d v a F
  obtain ⟨cM, B, B0, bM⟩ := edge_bounds hd v ga
  obtain ⟨H,H0,bH⟩ := flat_bound good.flat
  have bW (x) : |W x| ≤ ‖g‖*H := by
    unfold W; rw [abs_mul]; exact mul_le_mul (g.norm_coe_le_norm _) (bH _) (abs_nonneg _) (norm_nonneg _)
  have iw : Integrable W (pairLaw d) := by
    have ch := good.flat.1.continuous
    exact Integrable.of_bound (Continuous.aestronglyMeasurable (by unfold W; fun_prop)) _
      (.of_forall bW)
  have e (δ : ℝ) (n : ℕ) (A : Sample n) : test η F h (perronOwn d (z n) δ n A, graphScore d n A) =
      test a F h (sparseState d scale (Z (rounded δ (perron d A))) n A) := by
    simp only [test, perronOwn, graphScore, sparseState]
    refine congrArg (_ * ·) (prod_congr rfl fun r _ => congrArg (F r) (funext fun j => ?_))
    rw [show ((perronRadius d δ A:ℂ)*z n r) = Z (rounded δ (perron d A)) r n from rfl,
      edgeMatrix_eq, cloud_dilate l0, Cloud.dilate_trace _ l0]
  simp only [e, edge_integral hd v good g]
  refine partition_limit hd (X := X) (Y := fun p x => W x*M (x.1-p)) (Z := fun x => W x*M 0)
    (B := ‖g‖*‖φ‖+‖g‖*H*B) (by positivity) ?_ (fun p => edge_integrable hd v ga p g.continuous sg)
    (iw.mul_const _) ?_ ?_ ?_
  · intro p n A
    unfold X; rw [← eq, abs_mul]
    exact le_add_of_le_of_nonneg (mul_le_mul (g.norm_coe_le_norm _) (φ.norm_coe_le_norm _)
      (abs_nonneg _) (norm_nonneg _)) (by positivity)
  · intro x
    rw [abs_mul]
    exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul (bW _) (bM _) (abs_nonneg _) (by positivity))
  · intro ε hε
    obtain ⟨t, t0, ht⟩ := Metric.continuousAt_iff.1 (cM.continuousAt (x := 0))
      (ε/(‖g‖*H+1)) (by positivity)
    filter_upwards [Ioo_mem_nhdsGT t0] with δ hδ x
    have le := ht (show dist (x.1-rounded δ x.1) 0 < t by
      rw [Real.dist_eq, sub_zero]; exact (rounded_close hδ.1 _).trans_lt (by linarith [hδ.1,hδ.2]))
    rw [Real.dist_eq, lt_div_iff₀' (by positivity)] at le
    rw [← mul_sub, abs_mul, abs_sub_comm]
    exact (mul_le_mul_of_nonneg_right ((bW x).trans (le_add_of_nonneg_right zero_le_one)) (abs_nonneg _)).trans le.le
  · intro δ _ N m
    have cv (r) : Tendsto (Z (δ*m) r) atTop (𝓝 (v r)) := by
      have t := (shiftAt_tendsto (fun _ : Γ => 1) (δ*m) r).mul (converges r)
      simpa only [Z, shiftAt, mul_one, one_mul] using t
    have off (r) : Tendsto (offset (Z (δ*m)) r) atTop (𝓝 (δ*m)) := by
      refine (shiftAt_offset hv (δ*m) r).congr' (Eventually.of_forall fun n => ?_)
      simp only [offset, Z, shiftAt, norm_mul, hz, hv]
    have c := fixed_cell hd hv distinct (Z (δ*m)) cv (fun r h n => shiftAt_real (z n) (δ*m) r (real r h n) n)
      off ga (plateau_continuous.mul g.continuous)
      (sg.mul_left (f := plateau δ N m))
    simpa only [X, W, M, Pi.mul_apply, mul_assoc] using c

end SparseEdge.Limit
