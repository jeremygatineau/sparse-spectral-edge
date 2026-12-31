module

public import SparseEdge.Eigen.Marginals
public import SparseEdge.Limit.Statistics

@[expose] public section


/-! # Marginal estimates for the finite-family comparison

The samples of different windows may be identical or otherwise dependent.
The model only uses independence of the Gaussian matrix and parameter in
each individual window. Each graph is compared to a separate single-window
reference to obtain its input estimates.
-/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Limit
open Eigen Assembly MicroLaw MicroLaw.Process MicroLaw.Closing

variable {Γ : Type*} [Fintype Γ] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]

/-- Canonical pencils in possibly repeated fields and under any coupling. -/
theorem canonical_family {N : Γ → Noise} (kind : ∀ r, N r = complexNoise ∨ N r = realNoise)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {G : ∀ n r, Ω n → Fin (m n) × Fin (m n) × Fin (N r).c → ℝ}
    (law : ∀ n r, MeasurePreserving (G n r) (P n) (std _)) :
    SplitInput P (fun n r ω => edgeMatrix (N r) (m n) (G n r ω))
      (fun n _ => edgeSlope (m n)) (fun _ _ => 0) (fun _ _ _ => 1) (fun _ => 1)
      (fun n => (1/√(m n:ℝ) : ℝ)) := by
  have shift : Tendsto (fun n => ((1/√(m n:ℝ) : ℝ):ℂ)) atTop (𝓝 0) := by
    have t := (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hm)).const_div_atTop 1
    exact_mod_cast (Complex.continuous_ofReal.tendsto 0).comp t
  exact SplitInput.marginals (S := fun r n => Fin (m n) × Fin (m n) × Fin (N r).c → ℝ)
    (μ := fun _ _ => std _) (Q := fun r n => edgeMatrix (N r) (m n))
    (H := fun _ _ _ => 0) (W := fun _ _ _ => 1) (X := G)
    (l := fun n _ => edgeSlope (m n)) (z := fun _ => 1) (a := fun _ _ => 1)
    (fun r => edge_input (kind r) hm) shift law

variable {d : ℝ≥0} {v : Γ → ℂ} (hd : 1 < (d:ℝ)) (hv : ∀ r, ‖v r‖ = 1)
  (z : ℕ → Γ → ℂ) (hz : ∀ n r, ‖z n r‖ = 1)
  (lim : ∀ r, Tendsto (fun n => z n r) atTop (𝓝 (v r))) (real : ∀ r, (v r).im = 0 → ∀ n, (z n r).im = 0)
  {X : ∀ n, Γ → Ω n → Sample n} (law : ∀ n r, MeasurePreserving (X n r) (P n) (graphLaw d n))
include hd hv hz lim real law

/-- Only the one-window graph laws are prescribed. -/
theorem graph_family :
    ∃ W, SplitInput P (fun n r ω => graphPencil d (z n) n r (X n r ω))
      graphSlope (fun _ _ => 0) W v (fun n => ((√n : ℝ) : ℂ)⁻¹) z := by
  have single (i : Γ) : ∃ W, SplitInput (graphLaw d)
      (fun n (_ : Unit) => graphPencil d (z n) n i) (fun n _ => graphSlope n i)
      (graphStat d 0 0 0) W (fun _ => v i) (fun n => ((√n : ℝ) : ℂ)⁻¹) (fun n _ => z n i) := by
    let u (_ : Unit) := v i
    let y (n : ℕ) (_ : Unit) := z n i
    have hu : ∀ j, ‖u j‖ = 1 := fun _ => hv i
    have hy : ∀ n j, ‖y n j‖ = 1 := fun n _ => hz n i
    have sep : ∀ j k, j ≠ k → u j ≠ u k ∧ u j ≠ conj (u k) := fun _ _ h => (h rfl).elim
    have ref := model_input hd hu sep (even_sized hd) (norm_one (α := ℂ)) 0 0 0
    have same := same_counts 0 0 0 hd hu (norm_one (α := ℂ)) sep y hy (fun _ => lim i)
      (fun _ => real i) (ginibre_levels hd hu (even_sized hd))
    obtain ⟨W,input,_⟩ := graph_rate hd hu y hy (fun _ => lim i) (fun _ => real i)
      ref (graph_stat 0 0 0 (by linarith)) same fun r ρ hρ => by
        obtain ⟨A, A1, h⟩ := (ginibre_model hd hu (even_sized hd) 1).third r hρ
        exact ⟨A, by linarith, h⟩
    exact ⟨W, input⟩
  choose W hW using single
  have shift : Tendsto (fun n : ℕ => ((√n : ℝ):ℂ)⁻¹) atTop (𝓝 0) := by
    have t := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp t
  exact ⟨_, SplitInput.marginals (S := fun _ n => Sample n) (μ := fun _ => graphLaw d)
    (Q := fun r n => graphPencil d (z n) n r) (l := graphSlope)
    (H := fun _ => graphStat d 0 0 0) (W := fun i n => W i n ()) (z := v) (a := z) hW shift law⟩

omit [Fintype Γ] [∀ n, IsProbabilityMeasure (P n)] in
/-- Real-offset regularity of each graph copy. -/
theorem family_regular (i : Γ) (t : ℝ) :
    Regular P (fun n ω => graphPencil d (z n) n i (X n i ω)) (fun n => graphSlope n i) t := by
  have h := moving_graph_regular hd hv z hz lim real i (fun _ => Complex.ofReal_im t)
  have e (n) (S : Set (Sample n)) : (P n).real (X n i ⁻¹' S) = (graphLaw d n).real S :=
    (law n i).measureReal_preimage (Set.toFinite S).measurableSet.nullMeasurableSet
  constructor
  · intro κ hk ε he
    obtain ⟨K,hK⟩ := h.bounded κ hk ε he
    exact ⟨K,hK.mono fun n hn => (e n _).trans_le hn⟩
  · intro θ hθ ε he
    obtain ⟨c,hc,h⟩ := h.away θ hθ ε he
    exact ⟨c,hc,h.mono fun n hn => (e n _).trans_le hn⟩

/-- The input estimates of the reference family for every matched comparison.
There is no independence condition across windows in `Ginibre.Model`. -/
theorem reference_family {Ω' : ℕ → Type*} [∀ n, MeasurableSpace (Ω' n)]
    {P' : ∀ n, Measure (Ω' n)} [∀ n, IsProbabilityMeasure (P' n)]
    {N : Γ → Noise} {m : ℕ → ℕ} {p : ∀ n, Γ → Ω' n → ℝ}
    {G : ∀ n r, Ω' n → Ginibre.Coord (N r) (Fin (m n)) → ℝ}
    (model : Ginibre.Model N ((d:ℝ)/(d-1)) P' time m v p G)
    {H : ∀ n, Ω n → ℝ} {H' : ∀ n, Ω' n → ℝ}
    (same : SameCounts P P' (fun n r ω => graphPencil d (z n) n r (X n r ω))
      (Ginibre.matrices N time m p G) graphSlope (Ginibre.slopes time m v) H H') :
    SplitInput P' (Ginibre.matrices N time m p G) (Ginibre.slopes time m v)
      (fun _ _ => 0) (fun _ _ _ => 1) v (fun n => (1/time n : ℝ)) := by
  refine model.input (fun _ => measurable_const) (fun ε hε => ⟨0, by simp [hε.le]⟩) le_rfl fun r t => ?_
  exact (same.regular (fun n i => (Measurable.of_discrete (f := graphPencil d (z n) n i)).comp
    (law n i).measurable) model.measurable_matrices t
    (fun i => family_regular hd hv z hz lim real law i t) r).tightLog one_pos

end SparseEdge.Limit
