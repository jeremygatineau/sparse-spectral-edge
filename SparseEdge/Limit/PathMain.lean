module

public import SparseEdge.Limit.PathJoint
public import SparseEdge.Limit.PathPair
public import SparseEdge.Perron.PathTail

@[expose] public section


/-! # The singular edge with all walk lengths, and both rounded centerings

The common limiting law has coordinates (P,X₁,X₂,…). The map `record`
adds H and all the partial sums, and `limit` samples the product of the
Ginibre laws conditional on this whole record. -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Limit.PathRound
open Walks Perron MicroLaw MicroLaw.Process MicroLaw.Closing
open SingularValues hiding scale test

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {v : Γ → ℂ} {d : ℝ≥0}

/-- This choice is unique by `WalkLimit.unique` and the product law. -/
def pathLaw (hd : 1 < (d:ℝ)) : ProbabilityMeasure WalkVector :=
  (WalkLimit.exists_full hd).choose

theorem pathLaw_spec (hd : 1 < (d:ℝ)) : WalkLimit d id (pathLaw hd) :=
  (WalkLimit.exists_full hd).choose_spec

/-- Independent increments of variances d⁻ʲ, a Gaussian sum, and the exact
L² error at every length. The joint coordinate P is the sum in L². -/
theorem path_gaussian (hd : 1 < (d:ℝ)) :
    let μ := (pathLaw hd : Measure WalkVector)
    iIndepFun WalkLimit.X μ ∧
    (∀ i, μ.map (WalkLimit.X i) = gaussianReal 0 ((1/(d:ℝ))^(i+1)).toNNReal) ∧
    μ.map Prod.fst = gaussianReal 0 (1/((d:ℝ)-1)).toNNReal ∧
    (∀ k, Integrable (fun x => (x.1-WalkLimit.S k x)^2) μ ∧
      ∫ x, (x.1-WalkLimit.S k x)^2 ∂μ = (1/d)^k/((d:ℝ)-1)) ∧
    Tendsto (fun k => ∫ x, (x.1-WalkLimit.S k x)^2 ∂μ) atTop (𝓝 0) := by
  have h := pathLaw_spec hd
  exact ⟨h.increments.1,h.increments.2,h.gaussian,fun k => ⟨(h.tail k).1,h.tail_eq k⟩,h.sum_L2⟩

/-- The same sum and increments as in the singular limit occur on the
retained graph, with the product topology on all the path coefficients. -/
theorem path_retained (hd : 1 < (d:ℝ)) :
    Tendsto (PathTransfer.distLaw (Drift.tiltedLaw d time) (Perron.PathCoupling.vector d)) atTop
      (𝓝 (pathLaw hd)) :=
  Perron.PathCoupling.retained_limit (pathLaw_spec hd)

/-- The pair in the path law is precisely the Gaussian pair of the limit theorem. -/
theorem path_pair (hd : 1 < (d:ℝ)) :
    (markLaw d (pathLaw hd) : Measure Marks).map Prod.fst =
      gaussPair (1/((d:ℝ)-1)) (1/√(d:ℝ)) :=
  mark_pair (pathLaw_spec hd)

def firsts (x : JointSpace Γ) := (x,fun r => (x.2 r).first)

/-- **The limit with all walk lengths.** All the centered walk terms, the growth ratios, Pₙ
and Hₙ, jointly with the singular configurations and their first points.
The graph shifts may move and have distinct limiting radial offsets. -/
theorem path_edge (hd : 1 < (d:ℝ)) (z : Γ → ℕ → ℂ) (hv : ∀ r, ‖v r‖ = 1)
    (conv : ∀ r, Tendsto (z r) atTop (𝓝 (v r)))
    (distinct : ∀ r l, r ≠ l → v r ≠ v l ∧ v r ≠ conj (v l))
    (real : ∀ r, (v r).im = 0 → ∀ n, (z r n).im = 0)
    {p : Γ → ℝ} (lim : ∀ r, Tendsto (fun n : ℕ => √n*(‖z r n‖^2-1)) atTop (𝓝 (p r))) :
    Tendsto (fun n => sparseLaw d n fun A =>
      ((marks d n A,fun r => cloud (edgeMatrix d (z r n) A)),
        fun r => ⨅ j, singularValues (edgeMatrix d (z r n) A) j))
      atTop (𝓝 ((limit d v p (markLaw d (pathLaw hd))).map firsts)) := by
  have t := path_joint (pathLaw_spec hd) hv distinct z conv real p lim
  have hc : Continuous fun x : JointSpace Γ => x.2 := continuous_snd
  have m : Measurable (firsts (Γ := Γ)) := measurable_with_firsts hc
  have c := continuousAt_with_firsts hc ((limit_ae d v p (markLaw d (pathLaw hd))).mono fun x hx r => (hx r).2.1)
  refine (c.tendsto.comp t).congr fun n => ?_
  refine Subtype.ext ((Measure.map_map m .of_discrete).trans ?_)
  simp only [Function.comp_def,firsts,cloud_first]
  rfl

set_option synthInstance.maxSize 512 in
/-- The same convergence on the uniform coupling, retaining the sum and
every injective path coefficient of the thinned graph as well. The limit
repeats P and the increments already present in the original record. -/
theorem path_edge_coupled (hd : 1 < (d:ℝ)) (z : Γ → ℕ → ℂ) (hv : ∀ r, ‖v r‖ = 1)
    (conv : ∀ r, Tendsto (z r) atTop (𝓝 (v r)))
    (distinct : ∀ r l, r ≠ l → v r ≠ v l ∧ v r ≠ conj (v l))
    (real : ∀ r, (v r).im = 0 → ∀ n, (z r n).im = 0)
    {p : Γ → ℝ} (lim : ∀ r, Tendsto (fun n : ℕ => √n*(‖z r n‖^2-1)) atTop (𝓝 (p r))) :
    Tendsto (PathTransfer.distLaw (Perron.PathCoupling.law d) fun n A =>
      (Perron.PathCoupling.vector d n A.2,
        (marks d n A.1,graphCloud d z n A.1),
        fun r => ⨅ j, singularValues (edgeMatrix d (z r n) A.1) j))
      atTop (𝓝 (((limit d v p (markLaw d (pathLaw hd))).map firsts).map
        (fun x => (((x.1.1.1.1,x.1.1.2.1) : WalkVector),x)))) := by
  let X := fun n (A : Sample n) => ((marks d n A,graphCloud d z n A),
    fun r => ⨅ j, singularValues (edgeMatrix d (z r n) A) j)
  let ν := (limit d v p (markLaw d (pathLaw hd))).map firsts
  let π := fun x : JointSpace Γ × (Γ → ℝ) => ((x.1.1.1.1,x.1.1.2.1) : WalkVector)
  have cπ : Continuous π := by unfold π; fun_prop
  have a : Tendsto (PathTransfer.distLaw (Perron.PathCoupling.law d) (fun n A => X n A.1)) atTop (𝓝 ν) := by
    rw [Perron.PathCoupling.project_fst]
    exact path_edge hd z hv conv distinct real lim
  have b := PathTransfer.push a (cπ.prodMk continuous_id)
  have near : Tendsto (fun w : Perron.PathCoupling.Pair =>
      π (X w.1 w.2.1)-Perron.PathCoupling.vector d w.1 w.2.2) (Perron.PathCoupling.coupled d) (𝓝 0) :=
    (Perron.PathCoupling.perron_paths hd).prodMk_nhds
      (tendsto_pi_nhds.2 fun i => Perron.PathCoupling.coefficient (by linarith) i)
  refine PathTransfer.weak_iff.2 fun f => ?_
  have c := PathTransfer.small a near
    (g := fun y => f (π y.2-y.1,y.2)-f (π y.2,y.2)) (by fun_prop) (by simp)
  simp only [sub_sub_cancel] at c
  have q := mean_of_probability (B := ‖f‖+‖f‖) (fun _ =>
    (abs_sub _ _).trans (add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _))) c
  simp only [FiniteMean.sub] at q
  simpa only [id_eq,zero_add,sub_add_cancel] using q.add (PathTransfer.weak_iff.1 b f)

omit [Fintype Γ] [DecidableEq Γ] in
/-- The error on changing the scalar weight from Pₙ to the growth ratio
of length k+1. The estimate is uniform in the deterministic shifts. -/
theorem path_weighted {𝕜 : Type*} [RCLike 𝕜] (hd : 1 < (d:ℝ)) (z : Γ → ℕ → ℂ) (k : ℕ)
    (F : (Γ → Cloud) →ᵇ 𝕜) (g : ℝ →ᵇ 𝕜) {L : ℝ} (lip : ∀ x y, ‖g x-g y‖ ≤ L*|x-y|)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ‖(∫ A, F (graphCloud d z n A)*g (growth d (k+1) A) ∂Perron.graph d n) -
      ∫ A, F (graphCloud d z n A)*g (perron d A) ∂Perron.graph d n‖ ≤
        ‖F‖*L*√((1/d)^(k+1)/((d:ℝ)-1))+ε :=
  weighted_bound (pathLaw_spec hd) k g lip (fun n A => F (graphCloud d z n A))
    (fun _ _ => F.norm_coe_le_norm _) he

/-- The actual limiting weighted error, for real or complex tests.
The limit exists jointly, and the estimate uses the exact Gaussian tail. -/
theorem path_weighted_limit {𝕜 : Type*} [RCLike 𝕜] (hd : 1 < (d:ℝ)) (z : Γ → ℕ → ℂ)
    (hv : ∀ r, ‖v r‖ = 1) (conv : ∀ r, Tendsto (z r) atTop (𝓝 (v r)))
    (distinct : ∀ r l, r ≠ l → v r ≠ v l ∧ v r ≠ conj (v l))
    (real : ∀ r, (v r).im = 0 → ∀ n, (z r n).im = 0)
    {p : Γ → ℝ} (lim : ∀ r, Tendsto (fun n : ℕ => √n*(‖z r n‖^2-1)) atTop (𝓝 (p r)))
    (k : ℕ) (F : (Γ → Cloud) →ᵇ 𝕜) (g : ℝ →ᵇ 𝕜) {L : ℝ}
    (lip : ∀ x y, ‖g x-g y‖ ≤ L*|x-y|) :
    let err := ∫ x, F x.2*(g (growthMark k x.1)-g (perronMark x.1))
      ∂(limit d v p (markLaw d (pathLaw hd)) : Measure (JointSpace Γ))
    Tendsto (fun n => (∫ A, F (graphCloud d z n A)*g (growth d (k+1) A) ∂Perron.graph d n) -
      ∫ A, F (graphCloud d z n A)*g (perron d A) ∂Perron.graph d n) atTop (𝓝 err) ∧
      ‖err‖ ≤ ‖F‖*L*√((1/d)^(k+1)/((d:ℝ)-1)) := by
  let G : JointSpace Γ →ᵇ 𝕜 := F.compContinuous ⟨_,continuous_snd⟩ *
    (g.compContinuous ⟨_,(growth_cont k).comp continuous_fst⟩ -
      g.compContinuous ⟨_,perron_cont.comp continuous_fst⟩)
  have a := path_joint (pathLaw_spec hd) hv distinct z conv real p lim
  have t := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto 𝕜).1 a G
  let err := ∫ x, G x ∂(limit d v p (markLaw d (pathLaw hd)) : Measure (JointSpace Γ))
  have q : Tendsto (fun n => (∫ A, F (graphCloud d z n A)*g (growth d (k+1) A) ∂Perron.graph d n) -
      ∫ A, F (graphCloud d z n A)*g (perron d A) ∂Perron.graph d n) atTop (𝓝 err) := by
    refine t.congr fun n => ?_
    rw [← FiniteMean.sub]
    simp only [← mul_sub]
    exact integral_map Measurable.of_discrete.aemeasurable G.continuous.aestronglyMeasurable
  refine ⟨q,le_of_forall_pos_le_add fun ε he => ?_⟩
  exact le_of_tendsto q.norm (path_weighted hd z k F g lip he)

/-- **Rounded radii.** Both orders of iterated limits and deterministic
diagonals, with the actual rounding statistic retained in each tuple.
Index k in `growthMark` means length k+1. -/
theorem path_rounded (hd : 1 < (d:ℝ)) (hv : ∀ r, ‖v r‖ = 1)
    (distinct : ∀ r l, r ≠ l → v r ≠ v l ∧ v r ≠ conj (v l))
    (z : ℕ → Γ → ℂ) (hz : ∀ n r, ‖z n r‖ = 1)
    (conv : ∀ r, Tendsto (fun n => z n r) atTop (𝓝 (v r)))
    (real : ∀ r, (v r).im = 0 → ∀ n, (z n r).im = 0) :
    let ν := finalLaw d v (markLaw d (pathLaw hd))
    Tendsto (fun t : ℝ × ℕ => observed d z perronMark t.1 t.2)
      ((𝓝[>] 0).curry atTop) (𝓝 ν) ∧
    (∃ δ : ℕ → ℝ, (∀ n, 0 < δ n) ∧ Antitone δ ∧ Tendsto δ atTop (𝓝 0) ∧
      Tendsto (fun n => observed d z perronMark (δ n) n) atTop (𝓝 ν)) ∧
    Tendsto (fun t : ℝ × ℕ × ℕ => observed d z (growthMark t.2.1) t.1 t.2.2)
      ((𝓝[>] 0).curry (atTop.curry atTop)) (𝓝 ν) ∧
    ∃ (δ : ℕ → ℝ) (κ : ℕ → ℕ), (∀ n, 0 < δ n) ∧ Antitone δ ∧ Tendsto δ atTop (𝓝 0) ∧
      Tendsto κ atTop atTop ∧ Tendsto (fun n => observed d z (growthMark (κ n)) (δ n) n)
        atTop (𝓝 ν) := by
  have h := pathLaw_spec hd
  have j := path_joint h hv distinct
  have a := perron_diffuse h
  have b := growth_diffuse h
  have c := growth_converges h
  exact ⟨model_exact j hz conv real a,model_exact_diagonal j hz conv real a,
    model_finite j hz conv real a b c,model_finite_diagonal j hz conv real a b c⟩

/-- Independence at the rounded edge, explicitly as a product measure
before retaining the redundant score and the first points. -/
theorem rounded_product (hd : 1 < (d:ℝ)) (v : Γ → ℂ) :
    let μ := markLaw d (pathLaw hd)
    finalLaw d v μ = (μ.prod (plainEdge v)).map
      (fun x => ((x.1,perronMark x.1,x.2), fun r => (x.2 r).first)) := by
  dsimp only
  have eq : clouds d v (fun _ => 0) 0 = plainEdge v := by
    unfold clouds plainEdge
    simp only [sub_zero,zero_div]
    rfl
  unfold finalLaw
  rw [target_eq,eq]
  have m : Measurable (withFirst (Γ := Γ)) :=
    measurable_with_firsts (show Continuous fun x : Tuple Γ => x.2.2 from continuous_snd.snd)
  exact Subtype.ext (Measure.map_map m (measurable_fst.prodMk
    ((perron_cont.measurable.comp measurable_fst).prodMk measurable_snd)))

end SparseEdge.Limit.PathRound
