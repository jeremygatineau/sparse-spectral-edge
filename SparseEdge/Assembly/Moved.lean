module

public import SparseEdge.Assembly.Tight

@[expose] public section


/-! # Means of the statistics of moved Ginibre points

For independent Ginibre matrices G_r of size m_n and a bounded Lipschitz function F let

    J_n(θ, a, s) = E F(s, (Σ_{x ∈ X_{r_i}} f_i(θx + a))_i),     X_r the points of G_r                          (`movedMean`).

These functions are asymptotically equicontinuous, uniformly for θ near one and for bounded a (`moved_equi`), since the
number of points in a disk is tight. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology Metric
open scoped NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Assembly
open MicroLaw MicroLaw.Closing Eigen

variable {Γ : Type*} [Fintype Γ]

/-- The law of independent standard Gaussian matrices of size m, one for each direction, real for v_r = ±1 and circular
otherwise. -/
abbrev ginibreLaw (v : Γ → ℂ) (m : ℕ) : Measure (Noises v m) :=
  Measure.pi fun r => std (Fin m × Fin m × Fin (symmetry (v r)).c)

variable (v : Γ → ℂ) {k : ℕ} (r : Fin k → Γ) (f : Fin k → ℂ → ℝ) (F : ℝ × (Fin k → ℝ) →ᵇ ℝ)

omit [Fintype Γ] in
/-- The statistics of the moved points. -/
def movedStat (θ a : ℝ) {m : ℕ} (g : Noises v m) (i : Fin k) : ℝ :=
  statistic (fun x => f i (θ*x+a)) (ginibrePoints (symmetry (v (r i))) (g (r i)))

/-- The mean of a function of the statistics of the moved points. -/
def movedMean (m : ℕ) (θ : ℝ) (y : ℝ × ℝ) : ℝ := ∫ g, F (y.2, movedStat v r f θ y.1 g) ∂ginibreLaw v m

variable {f}

omit [Fintype Γ] in
lemma measurable_movedStat (tf : ∀ i, Test (f i)) {θ : ℝ} (hθ : θ ≠ 0) {m : ℕ} :
    Measurable fun x : (ℝ × ℝ) × Noises v m => F (x.1.2, movedStat v r f θ x.1.1 x.2) :=
  F.continuous.measurable.comp ((measurable_snd.comp measurable_fst).prodMk (Measurable.of_eval fun i =>
    (measurable_moved (symmetry (v (r i))) (tf i) hθ).comp (f := fun x : (ℝ × ℝ) × Noises v m => (x.1.1, x.2 (r i)))
      ((measurable_fst.comp measurable_fst).prodMk ((measurable_pi_apply _).comp measurable_snd))))

lemma measurable_movedMean (tf : ∀ i, Test (f i)) {θ : ℝ} (hθ : θ ≠ 0) (m : ℕ) : Measurable (movedMean v r f F m θ) :=
  (measurable_movedStat v r F tf hθ).stronglyMeasurable.integral_prod_right'.measurable

variable (f) in
lemma movedMean_bound (m : ℕ) (θ : ℝ) (y : ℝ × ℝ) : |movedMean v r f F m θ y| ≤ ‖F‖ := by
  have := norm_integral_le_of_norm_le_const (μ := ginibreLaw v m) (f := fun g => F (y.2, movedStat v r f θ y.1 g))
    (.of_forall fun g => F.norm_coe_le_norm _)
  rwa [probReal_univ, mul_one] at this

variable [DecidableEq Γ] {v} {d : ℝ≥0} (hd : 1 < (d:ℝ)) (hv : ∀ r, ‖v r‖ = 1)
  (distinct : ∀ r s, r ≠ s → v r ≠ v s ∧ v r ≠ conj (v s)) {m : ℕ → ℕ} (size : Sized d m)
include hd hv distinct size

/-- **Asymptotic equicontinuity** of the means. -/
theorem moved_equi (tf : ∀ i, Test (f i)) {L : ℝ≥0} (hF : LipschitzWith L F) (K : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ (θ θ' : ℝ) (y y' : ℝ × ℝ), |θ-1| ≤ 1/2 → |θ'-1| ≤ 1/2 → |y.1| ≤ K → |y'.1| ≤ K →
      |θ-θ'| ≤ δ → dist y y' ≤ δ → |movedMean v r f F (m n) θ y-movedMean v r f F (m n) θ' y'| ≤ η := by
  rcases lt_or_ge K 0 with K0 | K0
  · exact ⟨1, one_pos, .of_forall fun n θ θ' y y' _ _ h _ _ _ => absurd ((abs_nonneg _).trans h) K0.not_ge⟩
  choose Λ hΛ using fun i => ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) (tf i).compact (tf i).smooth (by simp)
  choose R hR using fun i => (tf i).compact.isBounded.subset_closedBall 0
  set ρ := ∑ i, |R i|
  have ρ0 : 0 ≤ ρ := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hρ (i) : tsupport (f i) ⊆ closedBall 0 ρ := (hR i).trans (closedBall_subset_closedBall
    ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |R i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))))
  obtain ⟨χ, tχ, χ0, χ1⟩ := exists_plateau (2*(ρ+K))
  set q := η/(4*(‖F‖+1)*(k+1))
  have q0 : 0 < q := by positivity
  choose C hC using fun i => ginibre_tight hd hv distinct size (r i) tχ q q0
  set U := ∑ i, (Λ i:ℝ)*(2*(ρ+K)+1)*|C i|
  have U0 : 0 ≤ U := Finset.sum_nonneg fun i _ => by have := (Λ i).2; positivity
  set δ := η/(2*(L+1)*(U+1))
  have δ0 : 0 < δ := by have := L.2; positivity
  have δL : L*(δ*(U+1)) ≤ η/2 := by
    have e : (L+1)*(δ*(U+1)) = η/2 := by simp only [δ]; field_simp
    have : 0 ≤ δ*(U+1) := by positivity
    linarith
  refine ⟨δ, δ0, ?_⟩
  filter_upwards [eventually_all.2 hC] with n hn θ θ' y y' h1 h2 h3 h4 h5 h6
  have n0 {θ : ℝ} (h : |θ-1| ≤ 1/2) : θ ≠ 0 := by rintro rfl; norm_num at h
  have hy := (Prod.dist_eq (x := y) (y := y')).ge.trans h6
  have hy1 : |y.1-y'.1| ≤ δ := (le_max_left _ _).trans hy
  have hy2 : |y.2-y'.2| ≤ δ := (le_max_right _ _).trans hy
  have mE (i) : MeasurableSet {g : Fin (m n) × Fin (m n) × Fin (symmetry (v (r i))).c → ℝ |
      C i < |statistic χ (ginibrePoints (symmetry (v (r i))) g)|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_ginibre _ tχ))
  refine (mean_close (P := ginibreLaw v (m n)) (B := ‖F‖) (δ := L*(δ*(U+1)))
    ((measurable_movedStat v r F tf (n0 h1)).comp (measurable_prodMk_left (x := y)))
    ((measurable_movedStat v r F tf (n0 h2)).comp (measurable_prodMk_left (x := y'))) (by positivity)
    (fun g => F.norm_coe_le_norm _) (fun g => F.norm_coe_le_norm _)
    (s := ⋃ i, {g | C i < |statistic χ (ginibrePoints (symmetry (v (r i))) (g (r i)))|}) fun g hg => ?_).trans ?_
  · rw [Set.mem_iUnion, not_exists] at hg
    have l := hF.dist_le_mul (y.2, movedStat v r f θ y.1 g) (y'.2, movedStat v r f θ' y'.1 g)
    rw [Real.dist_eq] at l
    refine l.trans (mul_le_mul_of_nonneg_left ?_ L.2)
    rw [Prod.dist_eq]
    have pos : 0 ≤ δ*(U+1) := by positivity
    refine max_le (hy2.trans (by nlinarith)) ((dist_pi_le_iff pos).2 fun i => ?_)
    have b := moved_close (hΛ i) ρ0 (hρ i) χ0 χ1 h1 h2 h3 h4 h5 hy1 (ginibrePoints (symmetry (v (r i))) (g (r i)))
    have c : statistic χ (ginibrePoints (symmetry (v (r i))) (g (r i))) ≤ |C i| :=
      (le_abs_self _).trans ((not_lt.1 (hg i)).trans (le_abs_self _))
    rw [Real.dist_eq]
    refine b.trans ?_
    have Λ0 := (Λ i).2
    calc _ ≤ Λ i*(δ*(2*(ρ+K)+1))*|C i| := by gcongr
      _ = δ*((Λ i:ℝ)*(2*(ρ+K)+1)*|C i|) := by ring
      _ ≤ δ*(U+1) := by
        gcongr
        refine (Finset.single_le_sum (f := fun i => (Λ i:ℝ)*(2*(ρ+K)+1)*|C i|) (fun i _ => ?_)
          (Finset.mem_univ i)).trans (le_add_of_nonneg_right zero_le_one)
        have := (Λ i).2; positivity
  · have p := (measureReal_iUnion_fintype_le (μ := ginibreLaw v (m n)) (fun i : Fin k => {g : Noises v (m n) |
      C i < |statistic χ (ginibrePoints (symmetry (v (r i))) (g (r i)))|})).trans (Finset.sum_le_sum fun i _ =>
        ((measurePreserving_eval (fun r => std (Fin (m n) × Fin (m n) × Fin (symmetry (v r)).c)) (r i)).measureReal_preimage
          (mE i).nullMeasurableSet).trans_le (hn i))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at p
    have c : 2*‖F‖*(k*q) ≤ η/2 := by
      have e : 2*(‖F‖+1)*((k+1)*q) = η/2 := by simp only [q]; field_simp; norm_num
      rw [← e]; gcongr <;> linarith
    have := mul_le_mul_of_nonneg_left p (by positivity : 0 ≤ 2*‖F‖)
    linarith

end SparseEdge.Assembly
