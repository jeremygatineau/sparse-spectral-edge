module

public import SparseEdge.Walks.Balance
public import SparseEdge.Walks.Recentering
public import SparseEdge.Walks.Replace
public import SparseEdge.Rate.Ginibre

@[expose] public section


/-! # The random edge is the growth rate of the number of walks

The statements without hypotheses on the matrix. `walk_inputs` proves the two estimates that `walk_limit`
and `recentering` take as inputs.

* `walk_edge` is the limit of the configurations jointly with the growth rate S of the number of walks of k
  steps is governed by a pair (P,S) with E|P-S|² ≤ d⁻ᵏ/(d-1).
* `own_radius` and `own_radius_sequence` are the limits measured from its own radius, computed from the number of
  walks, each graph has the Ginibre edge law with parameter 0. -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
namespace SparseEdge.Walks
open MicroLaw MicroLaw.Drift MicroLaw.Process MicroLaw.Replace MicroLaw.Closing
open SingularValues hiding scale test

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] [Nonempty Γ] {d : ℝ≥0} {v : Γ → ℂ}

omit [Nonempty Γ] in
/-- **The two estimates hold** at shifts which converge to distinct nonconjugate directions in the edge window. -/
theorem walk_inputs (hd : 1 < (d:ℝ)) (z : Γ → ℕ → ℂ) (hv : ∀ r, ‖v r‖ = 1)
    (converges : ∀ r, Tendsto (z r) atTop (𝓝 (v r)))
    (distinct : ∀ r l, r ≠ l → v r ≠ v l ∧ v r ≠ conj (v l))
    {p : Γ → ℝ} (lim : ∀ r, Tendsto (offset z r) atTop (𝓝 (p r))) (k : ℕ) :
    WalkInputs d k z fun r => symmetry (v r) := by
  obtain ⟨O, ho⟩ := offset_bound lim
  have rad := radial_eq z
  have near : ∀ᶠ n : ℕ in atTop, ∀ i, |‖z i n‖-1| ≤ 1/(n:ℝ)^(1/4:ℝ) := by
    simpa only [Signed.radial_distance, Real.rpow_neg (Nat.cast_nonneg _), one_div] using Signed.radial_near ho rad
  obtain ⟨g, A⟩ := Decor.apart_of_limits (Z := fun r => symmetry (v r)) (by norm_num : (0:ℝ) < 1/4) hv converges near
    distinct fun r => by
      unfold symmetry
      split_ifs with h
      · exact .inl rfl
      · refine .inr ⟨rfl, fun e => h ?_⟩
        have := congrArg Complex.im e
        rw [Complex.conj_im] at this
        linarith
  choose u hu eu using fun r n => Decor.circle_distance (z r n)
  exact .of_rate (by norm_num : (0:ℝ) ≤ 1/8) rate (walk_balance hd ho rad (TraceLaw.entrance hd ho rad) k)
    (walk_replacement hd (by norm_num : (0:ℝ) < 1/4) time_pos slow scaling z u hu
      (near.mono fun n h r => (eu r n).trans_le (h r)) _ (wide hd ho rad _) (Decor.correlation hd time_pos slow scaling A) k)

/-- The configurations {c^(-1/4) n^(3/4) s_j(A/√d-z_{r,n} I)} together with the growth rate of the number of walks. -/
def edgeState (d : ℝ) (z : Γ → ℕ → ℂ) (k n : ℕ) (A : Sample n) : State Γ :=
  (fun r => cloud (edgeMatrix d (z r n) A), growth d k A)

omit [Fintype Γ] [DecidableEq Γ] [Nonempty Γ] in
lemma rescale_walkState (hd : 1 < (d:ℝ)) (z : Γ → ℕ → ℂ) (k n : ℕ) (A : Sample n) :
    rescale d (walkState d scale z k n A) = edgeState d z k n A := by
  have l0 : 0 < ((d:ℝ)/(d-1))^(-(1/4):ℝ) := Real.rpow_pos_of_pos (ratio_pos hd) _
  simp only [rescale, walkState, edgeState, ← cloud_dilate l0, ← edgeMatrix_eq]

/-- **The random edge is the growth rate of walks**. Let z_{r,n} → v_r be shifts with
√n(|z_{r,n}|²-1) → w_r, for finitely many distinct points v_r of the unit circle, no two conjugate, with real z_{r,n} at
real v_r. Let k ≥ 1. Every sequence of sizes has a subsequence on which the configurations and the growth rate of the
number of walks converge jointly in law. For every such limit there is a pair (P,S) with P ~ N(0,1/(d-1)) and
E|P-S|² ≤ d⁻ᵏ/(d-1), such that S is the limit of the growth rate and, given the pair, the configurations are independent
with the Ginibre edge laws of parameters (P-w_r)/√c. -/
theorem walk_edge (hd : 1 < (d:ℝ)) (z : Γ → ℕ → ℂ) (hv : ∀ r, ‖v r‖ = 1)
    (converges : ∀ r, Tendsto (z r) atTop (𝓝 (v r)))
    (distinct : ∀ r l, r ≠ l → v r ≠ v l ∧ v r ≠ conj (v l))
    (real : ∀ r, (v r).im = 0 → ∀ n, (z r n).im = 0)
    {w : Γ → ℝ} (lim : ∀ r, Tendsto (fun n : ℕ => √n*(‖z r n‖^2-1)) atTop (𝓝 (w r))) {k : ℕ} (hk : 1 ≤ k)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    (∃ (ν : ProbabilityMeasure (State Γ)) (ψ : ℕ → ℕ), StrictMono ψ ∧
      Tendsto (fun i => sparseLaw d (φ (ψ i)) (edgeState d z k (φ (ψ i)))) atTop (𝓝 ν)) ∧
    ∀ ν : ProbabilityMeasure (State Γ), Tendsto (fun i => sparseLaw d (φ i) (edgeState d z k (φ i))) atTop (𝓝 ν) →
      ∃ μ : ProbabilityMeasure (ℝ × ℝ), (μ : Measure (ℝ × ℝ)).map Prod.fst = gaussianReal 0 (1/((d:ℝ)-1)).toNNReal ∧
        Integrable (fun x => (x.1-x.2)^2) (μ : Measure (ℝ × ℝ)) ∧
        ∫ x, (x.1-x.2)^2 ∂(μ : Measure (ℝ × ℝ)) ≤ (1/d)^k/((d:ℝ)-1) ∧
        ν = randomEdgeOf d v w (μ : Measure (ℝ × ℝ)) := by
  have push {ν : ProbabilityMeasure (State Γ)} {θ : ℕ → ℕ}
      (conv : Tendsto (fun i => sparseLaw d (θ i) (walkState d scale z k (θ i))) atTop (𝓝 ν)) :
      Tendsto (fun i => sparseLaw d (θ i) (edgeState d z k (θ i))) atTop (𝓝 (ν.map (rescale d))) := by
    refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ conv (continuous_rescale d)).congr fun i => ?_
    refine Subtype.ext ((Measure.map_map (continuous_rescale d).measurable .of_discrete).trans ?_)
    simp only [Function.comp_def, rescale_walkState hd]; rfl
  obtain ⟨ν, ψ, hψ, conv⟩ := walk_subseq hd z v hv converges distinct real lim hk hφ
  refine ⟨⟨_, ψ, hψ, push conv⟩, fun ν' conv' => ?_⟩
  have : T2Space (ProbabilityMeasure (State Γ)) := TopologicalSpace.t2Space_of_metrizableSpace
  obtain ⟨μ, fst, int, gap, law⟩ := walk_limit hd z v real lim hk (walk_inputs hd z hv converges distinct lim k)
    (hφ.comp hψ) conv
  refine ⟨μ, fst, int, gap, (tendsto_nhds_unique (conv'.comp hψ.tendsto_atTop) (push conv)).trans ?_⟩
  rw [law, mixtureOf_rescale hd]

omit [Nonempty Γ] in
lemma shift_inputs (hd : 1 < (d:ℝ)) (hv : ∀ r, ‖v r‖ = 1)
    (distinct : ∀ r l, r ≠ l → v r ≠ v l ∧ v r ≠ conj (v l)) (k : ℕ) (p : ℝ) :
    WalkInputs d k (shiftAt v p) fun r => symmetry (v r) :=
  walk_inputs hd _ hv (shiftAt_tendsto v p) distinct (shiftAt_offset hv p) k

/-- Independent configurations with the Ginibre edge laws of parameter 0, real at real points v_r and complex otherwise. -/
def plainEdge (v : Γ → ℂ) : ProbabilityMeasure (Γ → Cloud) :=
  ⟨Measure.pi fun r => (ginibreEdge (symmetry (v r)) 0 : Measure Cloud), inferInstance⟩

/-- The configurations {c^(-1/4) n^(3/4) s_j(A/√d-R v_r I)}, where R² = 1+[P]_δ/√n is computed from the growth rate P of
the number of walks of the same graph, rounded to a multiple of δ. -/
def ownEdge (d : ℝ) (v : Γ → ℂ) (δ : ℝ) (k n : ℕ) (A : Sample n) : Γ → Cloud :=
  fun r => cloud (edgeMatrix d (ownRadius d δ k A*v r) A)

/-- **Each graph from its own radius**. In the limits n → ∞, then k → ∞, then δ → 0 the
configurations at the shifts R·v_r converge jointly in law to independent Ginibre edge configurations at squared modulus
one. The limit does not depend on the degree. -/
theorem own_radius (hd : 1 < (d:ℝ)) (hv : ∀ r, ‖v r‖ = 1)
    (distinct : ∀ r l, r ≠ l → v r ≠ v l ∧ v r ≠ conj (v l)) :
    Tendsto (fun x : ℝ × ℕ × ℕ => sparseLaw d x.2.2 (ownEdge d v x.1 x.2.1 x.2.2)) iterated (𝓝 (plainEdge v)) := by
  have l0 : 0 < ((d:ℝ)/(d-1))^(-(1/4):ℝ) := Real.rpow_pos_of_pos (ratio_pos hd) _
  have c : Continuous fun (y : Γ → Cloud) r => (y r).dilate (((d:ℝ)/(d-1))^(-(1/4):ℝ)) :=
    continuous_pi fun r => (Cloud.continuous_dilate _).comp (continuous_apply r)
  have limit : (recenteredLaw d v).map (fun y r => (y r).dilate (((d:ℝ)/(d-1))^(-(1/4):ℝ))) = plainEdge v := by
    refine Subtype.ext ((Measure.pi_map_pi fun _ => (Cloud.continuous_dilate _).measurable.aemeasurable).trans ?_)
    refine congrArg Measure.pi (funext fun r => ?_)
    have := congrArg Subtype.val (gaussLaw_ginibre (v r) 0 (ratio_pos hd))
    rwa [zero_div] at this
  rw [← limit]
  refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (recentering_law hd hv distinct fun k _ p => shift_inputs hd hv distinct k p) c).congr fun x => ?_
  refine Subtype.ext ((Measure.map_map c.measurable .of_discrete).trans (congrArg (Measure.map · _) ?_))
  funext A r
  have e := edgeMatrix_eq (d:ℝ) (fun (r : Γ) (_ : ℕ) => (ownRadius d x.1 x.2.1 A*v r : ℂ)) x.2.2 r A
  simp only [Function.comp_def, recentered, ownEdge, ← cloud_dilate l0, e]; rfl

/-- The same along one sequence: there are deterministic δ_n → 0 and k_n → ∞ for which the convergence holds as n → ∞. -/
theorem own_radius_sequence (hd : 1 < (d:ℝ)) (hv : ∀ r, ‖v r‖ = 1)
    (distinct : ∀ r l, r ≠ l → v r ≠ v l ∧ v r ≠ conj (v l)) :
    ∃ (δ : ℕ → ℝ) (κ : ℕ → ℕ), (∀ n, 0 < δ n) ∧ Tendsto δ atTop (𝓝 0) ∧ Tendsto κ atTop atTop ∧
      Tendsto (fun n => sparseLaw d n (ownEdge d v (δ n) (κ n) n)) atTop (𝓝 (plainEdge v)) :=
  exists_diagonal (own_radius hd hv distinct)

end SparseEdge.Walks
