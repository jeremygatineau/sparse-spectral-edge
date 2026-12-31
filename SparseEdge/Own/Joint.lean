module

public import SparseEdge.Assembly.Main
public import SparseEdge.Own.Near
public import SparseEdge.Perron.Tight

@[expose] public section


/-! # The points at the edge jointly with the Perron root and the number of edges

Let P_n = √n(ρ(A)/d-1), where ρ(A) is the Perron root of the directed graph, and let H_n be the centered and normalized
number of edges. Consider the points √(n/c) v̄_r (λ_j(A/√d) - v_r) near finitely many points v_r of the unit circle, no
two equal or complex conjugate.

`joint_universality`: if the points of Gaussian matrices converge in law to point processes E_r (`EdgeLimit`), then P_n,
H_n and the points converge jointly in law to P, H and to the points of independent E_r, moved by P/(2√c), where the
Gaussian pair (P, H) is independent of the E_r. So the common translation is the fluctuation of the Perron root.

By `Assembly.universality_of_means` it is enough to compare the means of functions of s P_n + t H_n and of the points with
means over Ginibre matrices, for fixed s and t (`joint_means`). The steps, for bounded Lipschitz F:

1. replace P_n by the walk statistic S^(k) of the graph, for large k (`Perron.perron_near_walks`),
2. compare the zeros of the graph and of the model, jointly with s S^(k) + t H_n (`Assembly.zeros_merge`),
3. replace S^(k) of the thinned matrix by its random edge (`common_near_walks`),
4. use the convergence in law of the random edge and the number of edges of the thinned matrix (`Assembly.model_limit`).

The limits are taken in the order n → ∞, k → ∞. -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ComplexConjugate BoundedContinuousFunction Matrix.Norms.Frobenius
noncomputable section
namespace SparseEdge.Own
open MicroLaw MicroLaw.Drift MicroLaw.Closing Walks Nearby Assembly Eigen Perron

variable {Γ : Type*} [Fintype Γ] {d : ℝ≥0} {v : Γ → ℂ}

/-- The means over the Ginibre matrices are Lipschitz in the score. -/
lemma movedMean_score {k : ℕ} (r : Fin k → Γ) {f : Fin k → ℂ → ℝ} (tf : ∀ i, Test (f i)) (F : ℝ × (Fin k → ℝ) →ᵇ ℝ)
    {L : ℝ≥0} (hF : LipschitzWith L F) {θ : ℝ} (hθ : θ ≠ 0) (M : ℕ) (a s s' : ℝ) :
    |movedMean v r f F M θ (a, s)-movedMean v r f F M θ (a, s')| ≤ L*|s-s'| := by
  have i (s : ℝ) : Integrable (fun g => F (s, movedStat v r f θ a g)) (ginibreLaw v M) :=
    .of_bound ((measurable_movedStat v r F tf hθ (m := M)).comp
      (measurable_prodMk_left (x := (a, s)))).aestronglyMeasurable ‖F‖ (.of_forall fun g => F.norm_coe_le_norm _)
  simp only [movedMean]
  rw [← integral_sub (i s) (i s')]
  have b := norm_integral_le_of_norm_le_const (μ := ginibreLaw v M) (C := L*|s-s'|)
    (f := fun g => F (s, movedStat v r f θ a g)-F (s', movedStat v r f θ a g)) (.of_forall fun g => by
      have := hF.dist_le_mul (s, movedStat v r f θ a g) (s', movedStat v r f θ a g)
      rwa [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm, Real.dist_eq] at this)
  rwa [probReal_univ, mul_one] at b

variable [DecidableEq Γ] (hd : 1 < (d:ℝ)) (hv : ∀ r, ‖v r‖ = 1)
  (distinct : ∀ r s, r ≠ s → v r ≠ v s ∧ v r ≠ conj (v s))
  (z : ℕ → Γ → ℂ) (hz : ∀ n r, ‖z n r‖ = 1)
  (lim : ∀ r, Tendsto (fun n => z n r) atTop (𝓝 (v r))) (real : ∀ r, (v r).im = 0 → ∀ n, (z n r).im = 0)
include hd hv distinct hz lim real

/-- **The Perron root, the number of edges and the points at the edge**: the comparison with means over the Ginibre
matrices, where the limit P of the Perron root gives the translation P/(2√c) of the points. -/
theorem joint_means {m : ℕ → ℕ} (size : Sized d m) (s t : ℝ) {k : ℕ} (r : Fin k → Γ) {f : Fin k → ℂ → ℝ}
    (tf : ∀ i, Test (f i)) (F : ℝ × (Fin k → ℝ) →ᵇ ℝ) {L : ℝ≥0} (hF : LipschitzWith L F) :
    Tendsto (fun n =>
      ∫ A, F (s*perron d A+t*graphScore d n A, fun i => statistic (f i) (orientedPoints d (v (r i)) (z n (r i)) A)) ∂graphLaw d n-
      ∫ y, movedMean v r f F (m n) 1 (y.1/(2*√((d:ℝ)/(d-1))), s*y.1+t*y.2) ∂gaussPair (1/((d:ℝ)-1)) (1/√(d:ℝ)))
      atTop (𝓝 0) := by
  have c0 : 0 < (d:ℝ)/(d-1) := div_pos (by linarith) (by linarith)
  have tg (i) : Test fun w => f i (conj (v (r i))*w/(√((d:ℝ)/(d-1)) : ℝ)) := by
    have := (tf i).affine (a := conj (v (r i))/((√((d:ℝ)/(d-1)) : ℝ):ℂ)) (div_ne_zero ((map_ne_zero _).2
      (norm_ne_zero_iff.1 (by rw [hv]; exact one_ne_zero))) (by exact_mod_cast (Real.sqrt_pos.2 c0).ne')) 0
    convert this using 3
    ring
  have modelLim := model_limit hd hv r tf F distinct size s t hF
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have L0 := L.2
  -- the accuracy of the exchanges
  set a := ε/(10*(L+1)*(|s|+1))
  have a0 : 0 < a := by positivity
  have La {x y z : ℝ} (h : |x-y| ≤ a) : L*|s*x+z-(s*y+z)| ≤ ε/10 := by
    rw [add_sub_add_right_eq_sub, ← mul_sub, abs_mul]
    calc L*(|s| * |x-y|) ≤ (L+1)*((|s|+1)*a) := by gcongr <;> linarith
      _ = ε/10 := by simp only [a]; field_simp
  set η := ε/(20*(‖F‖+1))
  have η0 : 0 < η := by positivity
  have Fη : 2*‖F‖*η ≤ ε/10 := by
    have : 2*(‖F‖+1)*η = ε/10 := by simp only [η]; field_simp; norm_num
    linarith
  obtain ⟨k₁, h₁⟩ := perron_near_walks hd a0 η0
  obtain ⟨k₂, h₂⟩ := common_near_walks hd a0 η0
  let K := max k₁ k₂
  have merge := zeros_merge hd hv distinct size (norm_one (α := ℂ)) K s t z hz lim real r _ tg F hF
  filter_upwards [h₁ K (le_max_left _ _), h₂ K (le_max_right _ _), Metric.tendsto_nhds.1 merge (ε/5) (by positivity),
    Metric.tendsto_nhds.1 modelLim (ε/5) (by positivity), eventually_gt_atTop 0, time_large.eventually_ge_atTop 16,
    (sized_large hd size).eventually_gt_atTop 0] with n n1 n2 n3 n4 hn hT hm
  rw [model_mean hd hv r tf F (thinnedStat d K s t) hT hm] at n3
  simp only [← oriented_points hd (z n) v hn] at n3
  rw [Real.toNNReal_coe] at n1
  have θ0 : dilation (time n) ((d:ℝ)/(d-1)) (m n) ≠ 0 := by
    have : (0:ℝ) < m n := by exact_mod_cast hm
    have := time_pos n
    unfold dilation; positivity
  have x1 := mean_close (P := graphLaw d n)
    (X := fun A => F (s*perron d A+t*graphScore d n A, fun i => statistic (f i) (orientedPoints d (v (r i)) (z n (r i)) A)))
    (Y := fun A => F (graphStat d K s t n A, fun i => statistic (f i) (orientedPoints d (v (r i)) (z n (r i)) A)))
    .of_discrete .of_discrete (B := ‖F‖) (δ := ε/10) (by positivity) (fun A => F.norm_coe_le_norm _)
    (fun A => F.norm_coe_le_norm _) (s := {A | a < |perron d A-walkStat d (d/n) K A|}) fun A hA => by
      have := hF.dist_le_mul (s*perron d A+t*graphScore d n A, fun i => statistic (f i) (orientedPoints d (v (r i)) (z n (r i)) A))
        (graphStat d K s t n A, fun i => statistic (f i) (orientedPoints d (v (r i)) (z n (r i)) A))
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, Real.dist_eq] at this
      exact this.trans (La (not_lt.1 hA))
  have x2 := mean_close (P := tiltedLaw d time n)
    (X := fun A => movedMean v r f F (m n) (dilation (time n) (d/(d-1)) (m n))
      (drift (time n) (d/(d-1)) (radial d 1 n A), thinnedStat d K s t n A))
    (Y := fun A => movedMean v r f F (m n) (dilation (time n) (d/(d-1)) (m n))
      (drift (time n) (d/(d-1)) (radial d 1 n A), s*common d 1 n A+t*S d time n A))
    .of_discrete .of_discrete (B := ‖F‖) (δ := ε/10) (by positivity) (fun A => movedMean_bound v r f F _ _ _)
    (fun A => movedMean_bound v r f F _ _ _) (s := {A | a < |common d 1 n A-thinStat d time K n A|}) fun A hA =>
      (movedMean_score r tf F hF θ0 (m n) _ _ _).trans (La (by rw [abs_sub_comm]; exact not_lt.1 hA))
  have y1 := x1.trans (add_le_add_right ((mul_le_mul_of_nonneg_left n1 (by positivity)).trans Fη) _)
  have y2 := x2.trans (add_le_add_right ((mul_le_mul_of_nonneg_left n2 (by positivity)).trans Fη) _)
  rw [Real.dist_eq, sub_zero, abs_lt] at n3 n4 ⊢
  rw [abs_le] at y1 y2
  constructor <;> linarith [y1.1, y1.2, y2.1, y2.2, n3.1, n3.2, n4.1, n4.2]

/-- **The Perron root, the number of edges and the eigenvalues at the edge converge jointly in law**, relative to the edge
limits of Gaussian matrices. Let E_r be point processes, given by their counting measures on probability spaces (Ω_r, P_r),
which are the edge limits of real (v_r = ±1) or circular matrices of even size. Then P_n = √n(ρ(A)/d-1), H_n and the points
of the graph converge jointly in law to P, H and to the points of independent E_r, all moved by P/(2√c). Here
x = ((P, H), ω), and the Gaussian pair (P, H), with variances 1/(d-1) and 1 and covariance 1/√d, is independent of the
E_r. -/
theorem joint_universality {Ω : Γ → Type*} [∀ r, MeasurableSpace (Ω r)] {P : ∀ r, Measure (Ω r)}
    [∀ r, IsProbabilityMeasure (P r)] {E : ∀ r, Ω r → Measure ℂ} (mE : ∀ r, Measurable (E r))
    (fE : ∀ r ω, IsLocallyFiniteMeasure (E r ω)) (edge : ∀ r, EdgeLimit (symmetry (v r)) (P r) (E r))
    {k : ℕ} (r : Fin k → Γ) (f : Fin k → ℂ → ℝ) (tf : ∀ i, Test (f i)) :
    TendstoInDistribution
      (fun n A => ((perron d A, graphScore d n A), fun i => statistic (f i) (orientedPoints d (v (r i)) (z n (r i)) A))) atTop
      (fun x : (ℝ × ℝ) × ∀ r, Ω r => (x.1, fun i => ∫ y, f i (y+(x.1.1/(2*√((d:ℝ)/(d-1))) : ℝ)) ∂E (r i) (x.2 (r i))))
      (graphLaw d) ((gaussPair (1/((d:ℝ)-1)) (1/√(d:ℝ))).prod (Measure.pi P)) :=
  universality_of_means mE fE r f tf hd edge (X := fun n A => (perron d A, graphScore d n A)) fun s t F _ hF =>
    joint_means hd hv distinct z hz lim real (even_sized hd) s t r tf F hF

end SparseEdge.Own
