module

public import SparseEdge.Assembly.Statistic

@[expose] public section


/-! # The number of Ginibre points in a disk is tight

The sums of test functions over the zeros are tight for every sequence which satisfies the assumptions of the comparison
(`zeros_tight`), because they are close to bounded variables. For the model the zeros are the points θx + a(p_n) of the
Ginibre matrix, where |p_n| ≤ K with probability at least 1/2, independently of the matrix. So the statistics of the
Ginibre points themselves are tight (`ginibre_tight`). -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology Metric
open scoped NNReal ComplexConjugate
noncomputable section
namespace SparseEdge.Assembly
open MicroLaw MicroLaw.Drift MicroLaw.Closing Eigen Resolvent

/-- **The statistics of the zeros are tight.** -/
theorem zeros_tight {ι : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {N : ℕ → Type*} [∀ n, Fintype (N n)] [∀ n, DecidableEq (N n)]
    {Q : ∀ n, ι → Ω n → Matrix (N n) (N n) ℂ} {l : ℕ → ι → ℂ} {H : ∀ n, Ω n → ℝ} {W : ∀ n, ι → Ω n → ℝ} {z : ι → ℂ}
    {t : ℕ → ℂ} {a : ℕ → ι → ℂ} (h : SplitInput P Q l H W z t a) (r : ι) {f : ℂ → ℝ} (tf : Test f) :
    BoundedInLaw P fun n ω => ((pencilZeros (Q n r ω) (l n r)).map f).sum := fun η hη => by
  obtain ⟨S, ρ, S0, ρ0, hS, hρ⟩ := tf.derivatives
  obtain ⟨κ, a, κ0⟩ := ((h.close r tf hρ ρ0.le one_pos hη).and (eventually_gt_atTop 0)).exists
  obtain ⟨ε, a, ε0, hε⟩ := (a.and ((eventually_mem_nhdsWithin (s := Set.Ioi (0:ℝ))).and
    (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds κ0)))).exists
  obtain ⟨k, a, k0⟩ := (a.and (eventually_ge_atTop 0)).exists
  set C := (S*‖(z r)⁻¹‖*k/(κ-ε)+S*(κ*√k/ε))*(box ρ ε κ).real Set.univ
  refine ⟨C+1, a.mono fun n hn => (measureReal_mono fun ω hω => ?_).trans hn⟩
  have b : |truncated f (z r) ρ κ ε k (Q n r ω) (l n r)| ≤ C := by
    rw [← Real.norm_eq_abs, truncated]
    exact norm_integral_le_of_norm_le_const ((ae_box ρ ε κ).mono fun p hp =>
      cell_bound hS ε0 hε k0 hp.1.le (reg_nonneg ((show (0:ℝ) < ε from ε0).trans hp.1) _))
  have hω : C+1 < |((pencilZeros (Q n r ω) (l n r)).map f).sum| := hω
  have := abs_sub_abs_le_abs_sub ((pencilZeros (Q n r ω) (l n r)).map f).sum
    (truncated f (z r) ρ κ ε k (Q n r ω) (l n r))
  have one : (1:ℝ) < |((pencilZeros (Q n r ω) (l n r)).map f).sum|-|truncated f (z r) ρ κ ε k (Q n r ω) (l n r)| := by
    linarith
  exact one.trans_le this

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {d : ℝ≥0} (hd : 1 < (d:ℝ)) {v : Γ → ℂ} (hv : ∀ r, ‖v r‖ = 1)
  (distinct : ∀ r s, r ≠ s → v r ≠ v s ∧ v r ≠ conj (v s)) {m : ℕ → ℕ} (size : Sized d m)
include hd hv distinct size

/-- **The statistics of the Ginibre points are tight.** -/
theorem ginibre_tight (r : Γ) {f : ℂ → ℝ} (tf : Test f) :
    BoundedInLaw (fun n => std (Fin (m n) × Fin (m n) × Fin (symmetry (v r)).c)) fun _ g =>
      statistic f (ginibrePoints (symmetry (v r)) g) := fun η hη => by
  set c := (d:ℝ)/(d-1)
  have c0 : 0 < c := div_pos (by linarith) (by linarith)
  have c1 : 1 ≤ √c := Real.one_le_sqrt.2 ((one_le_div (by linarith)).2 (by linarith))
  obtain ⟨B, hB⟩ := tf.compact.exists_bound_of_continuous tf.smooth.continuous
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  obtain ⟨R, hR⟩ := tf.compact.isBounded.subset_closedBall 0
  -- the parameter is bounded with probability 1/2
  set D := 1/((d:ℝ)-1)+1
  have D0 : 0 < D := add_pos (div_pos one_pos (by linarith)) one_pos
  set K := √(2*D)
  have K0 : 0 < K := Real.sqrt_pos.2 (by positivity)
  have half (n : ℕ) : 1/2 ≤ (tiltedLaw d time n).real {A | |radial d 1 n A| ≤ K} := by
    have mk := mul_meas_ge_le_integral_of_nonneg (μ := tiltedLaw d time n) (f := fun A => radial d 1 n A^2)
      (.of_forall fun A => sq_nonneg _) .of_finite (K^2)
    rw [Real.sq_sqrt (by positivity)] at mk
    have s := mk.trans (radial_square (u := 1) hd n)
    have b : (tiltedLaw d time n).real {A | 2*D ≤ radial d 1 n A^2} ≤ 1/2 := by nlinarith
    have u : 1 ≤ (tiltedLaw d time n).real {A | |radial d 1 n A| ≤ K}+
        (tiltedLaw d time n).real {A | 2*D ≤ radial d 1 n A^2} := by
      refine le_trans ?_ (measureReal_union_le _ _)
      rw [← probReal_univ (μ := tiltedLaw d time n)]
      refine measureReal_mono fun A _ => ?_
      rcases le_or_gt (|radial d 1 n A|) K with h | h
      · exact .inl h
      · refine .inr ?_
        have := pow_lt_pow_left₀ h K0.le two_ne_zero
        rw [Real.sq_sqrt (by positivity), sq_abs] at this
        exact this.le
    linarith
  -- a statistic of the model which bounds the one of the points
  obtain ⟨χ, tχ, χ0, χ1⟩ := exists_plateau (2*|R|+2*K)
  have a0 : conj (v r)/((√c : ℝ):ℂ) ≠ 0 := div_ne_zero
    ((map_ne_zero _).2 (norm_ne_zero_iff.1 (by rw [hv]; exact one_ne_zero))) (by exact_mod_cast (by linarith : √c ≠ 0))
  obtain ⟨C, hC⟩ := zeros_tight (model_input hd hv distinct size (norm_one (α := ℂ)) 0 0 0) r (tχ.affine a0 0)
    (η/2) (half_pos hη)
  refine ⟨B*C, ?_⟩
  have mlim := sized_large hd size
  filter_upwards [hC, time_large.eventually_ge_atTop (2*K), mlim.eventually_ge_atTop 2] with n hn hT hm
  have T0 := time_pos n
  have m0 : 0 < m n := by omega
  have dil := dilation_near T0 c0 m0 (size n)
  have m2 : (1/m n : ℝ) ≤ 1/2 := by
    have : (2:ℝ) ≤ m n := by exact_mod_cast hm
    gcongr
  let E : Set (Fin (m n) × Fin (m n) × Fin (symmetry (v r)).c → ℝ) :=
    {g | B*C < |statistic f (ginibrePoints (symmetry (v r)) g)|}
  have mE : MeasurableSet E := measurableSet_lt measurable_const 
    (continuous_abs.measurable.comp (measurable_ginibre (symmetry (v r)) tf))
  have sub : {A | |radial d 1 n A| ≤ K} ×ˢ {g : Noises v (m n) | -(g r) ∈ E} ⊆ {ω | C < |((pencilZeros
      (modelPencil d 1 v (level m) n r ω) (levelSlope v m n r)).map fun w => χ (conj (v r)/((√c : ℝ):ℂ)*w+0)).sum|} := by
    rintro ⟨A, g⟩ ⟨hA, hg⟩
    have hA : |radial d 1 n A| ≤ K := hA
    have hg : B*C < |statistic f (ginibrePoints (symmetry (v r)) (-(g r)))| := hg
    set p := radial d 1 n A
    have hp : |p| ≤ time n/2 := hA.trans (by linarith)
    have Tp : 0 < time n+p := by linarith [(abs_le.1 hp).1]
    have e := model_points T0 c0 Tp m0 (hv r) (symmetry (v r)) (g r) χ
    have e' (w : ℂ) : conj (v r)/((√c : ℝ):ℂ)*w+0 = conj (v r)*w/((√c : ℝ):ℂ) := by ring
    have dr : |drift (time n) c p| ≤ 2*K := by
      have a := drift_near (c := c) T0 hp
      have b : 2*p^2/time n/√c ≤ K := by
        rw [div_div, div_le_iff₀ (by positivity), ← sq_abs p]
        have : |p|^2 ≤ K^2 := by gcongr
        nlinarith [mul_le_mul hT c1 zero_le_one T0.le]
      have q : |p/(2*√c)| ≤ K := by
        rw [abs_div, abs_of_pos (by positivity : 0 < 2*√c), div_le_iff₀ (by positivity)]
        nlinarith
      have := abs_sub_abs_le_abs_sub (drift (time n) c p) (p/(2*√c))
      linarith
    have low : |statistic f (ginibrePoints (symmetry (v r)) (-(g r)))| ≤
        B*statistic (fun x => χ (dilation (time n) c (m n)*x+drift (time n) c p))
          (ginibrePoints (symmetry (v r)) (-(g r))) := by
      have := statistic_sub_le (f := f) (g := fun _ => 0) (C := B)
        (h := fun x => χ (dilation (time n) c (m n)*x+drift (time n) c p)) (fun x => ?_)
        (ginibrePoints (symmetry (v r)) (-(g r)))
      · simpa [statistic] using this
      rw [sub_zero]
      by_cases hx : x ∈ closedBall (0:ℂ) R
      · have hx := mem_closedBall_zero_iff.1 hx
        rw [χ1, mul_one]
        · exact hB x
        · refine (norm_add_le _ _).trans (add_le_add ?_ ((Complex.norm_real _).trans_le dr))
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have t : |dilation (time n) c (m n)| ≤ 2 := by
            have := abs_sub_abs_le_abs_sub (dilation (time n) c (m n)) 1
            rw [abs_one] at this; linarith
          exact mul_le_mul t (hx.trans (le_abs_self R)) (norm_nonneg x) (by norm_num)
      · rw [image_eq_zero_of_notMem_tsupport fun c => hx (hR c), abs_zero]
        exact mul_nonneg B0 (χ0 _)
    have := hg.trans_le low
    have s := lt_of_mul_lt_mul_left this B0
    rw [← e] at s
    change C < |_|
    simp only [e']
    exact s.trans_le (le_abs_self _)
  have pr := (measureReal_mono sub (h₂ := measure_ne_top _ _)).trans hn
  rw [modelLaw, measureReal_prod_prod] at pr
  have law : (Measure.pi fun r => std (Fin (m n) × Fin (m n) × Fin (symmetry (v r)).c)).real {g | -(g r) ∈ E} =
      (std (Fin (m n) × Fin (m n) × Fin (symmetry (v r)).c)).real E :=
    ((noise_symmetric _).comp (measurePreserving_eval (fun r => std (Fin (m n) × Fin (m n) × Fin (symmetry (v r)).c))
      r)).measureReal_preimage mE.nullMeasurableSet
  rw [law] at pr
  have q0 : 0 ≤ (std (Fin (m n) × Fin (m n) × Fin (symmetry (v r)).c)).real E := measureReal_nonneg
  have := mul_le_mul_of_nonneg_right (half n) q0
  change (std _).real E ≤ η
  linarith

end SparseEdge.Assembly
