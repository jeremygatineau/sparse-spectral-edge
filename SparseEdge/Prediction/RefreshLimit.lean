module

public import SparseEdge.Prediction.Statement
public import SparseEdge.Prediction.Refresh

@[expose] public section


/-! # A graph and its refresh

The refresh keeps each entry with probability e^(-h/√n) and draws the others again. The graph and its refresh have the
joint law of two completions of the retained graph (`pair_law`). So the limit theorem for two completions
holds for this pair (`refreshed_of_critical`). -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SparseEdge.Prediction
open scoped Bulk.EdgePositive
set_option synthInstance.maxSize 1024
open SingularValues MicroLaw MicroLaw.Drift MicroLaw.Closing Assembly Bulk Bulk.JointEdge Bulk.EdgeMarks Perron

local instance : BorelSpace Window := Prod.borelSpace

/-- The original graph (0) and its refresh (1). -/
def refreshPair {n : ℕ} (i : Fin 2) (ω : Sample n × Sample n × Sample n) : Sample n :=
  if i = 0 then ω.1 else refresh ω.1 ω.2.1 ω.2.2

instance (d : ℝ≥0) (r : unitInterval) (n : ℕ) : IsProbabilityMeasure (refreshLaw d r n) := by
  unfold refreshLaw; infer_instance

variable {Γ : Type*} [Fintype Γ]

/-- **The limits for a graph and its refresh** with the retention probability e^(-h_n/√n), h_n → h ∈ [0,∞]: from each
graph's own radius, and at h_n ≤ n^(1/16) with the Perron roots and the numbers of edges, for both centers. -/
structure Refreshed (d : ℝ≥0) (v : Γ → ℂ) (z : ℕ → Γ → ℂ) (D : Disks) : Prop where
  own : ∀ {J : Type} [Countable J] (a : J → Γ) (q : J → View) (k : J → Fin 2),
    (∀ j, ViewFits (v (a j)) (q j)) → (∀ j, OwnView (q j)) → ∀ (h : ℕ → ℝ≥0∞) (H : ℝ≥0∞), Tendsto h atTop (𝓝 H) →
    TendstoInDistribution (fun n ω j => observe d z a q n (refreshPair (k j) ω) j) atTop
      (fun x j => (q j).read d 0 (x.2 (a j) (k j))) (fun n => refreshLaw d (retention (h n) n) n)
      (experimentCopies d v D (scaled d H))
  scores : ∀ {J : Type} [Countable J] (a : J → Γ) (q : J → View) (k : J → Fin 2),
    (∀ j, ViewFits (v (a j)) (q j)) → ∀ (h : ℕ → ℝ≥0∞) (H : ℝ≥0∞), Tendsto h atTop (𝓝 H) →
    (∀ n, h n ≤ ENNReal.ofReal (time n)) →
    TendstoInDistribution (fun n ω => (fun i : Fin 2 => (perron d (refreshPair i ω), graphScore d n (refreshPair i ω)),
        fun j => observe d z a q n (refreshPair (k j) ω) j)) atTop
      (fun x => (fun _ : Fin 2 => x.1, fun j => (q j).read d x.1.1 (x.2 (a j) (k j))))
      (fun n => refreshLaw d (retention (h n) n) n) (experimentCopies d v D (scaled d H))

/-- Convergence in law of a function of two completions gives that of the same function of a graph and its refresh. -/
private lemma transfer {E Ω : Type*} [MeasurableSpace E] [TopologicalSpace E] [OpensMeasurableSpace E]
    [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {Z : Ω → E} {d : ℝ≥0} {h : ℕ → ℝ≥0∞}
    (f : ∀ n, (Fin 2 → Sample n) → E)
    (c : TendstoInDistribution (fun n ω => f n fun i => completion i ω) atTop Z (fun n => copiesLaw d (h n) (Fin 2) n) ν) :
    TendstoInDistribution (fun n ω => f n fun i => refreshPair i ω) atTop Z
      (fun n => refreshLaw d (retention (h n) n) n) ν := by
  refine ⟨fun n => (Measurable.of_discrete).aemeasurable, c.aemeasurable_limit, c.tendsto.congr' ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (d:ℝ)] with n hn
  refine Subtype.ext ?_
  let g (x : Sample n × Sample n) : E := f n fun i => if i = 0 then x.1 else x.2
  have mg : Measurable g := .of_discrete
  have e := congrArg (Measure.map g) (pair_law (h := h n) hn)
  rw [Measure.map_map mg .of_discrete, Measure.map_map mg .of_discrete] at e
  have l : (g ∘ fun ω : Sample n × (Fin 2 → Sample n) => (completion 0 ω, completion 1 ω)) =
      fun ω => f n fun i => completion i ω :=
    funext fun ω => congrArg (f n) (funext fun i => by fin_cases i <;> rfl)
  rw [l] at e
  exact e

/-- **A graph and its refresh** have the same limits as two completions. -/
theorem refreshed_of_critical {d : ℝ≥0} {v : Γ → ℂ} {z : ℕ → Γ → ℂ} {D : Disks} (C : Critical d v z D (Fin 2)) :
    Refreshed d v z D where
  own a q k ok own h H hh := transfer (fun n A j => observe d z a q n (A (k j)) j) (C.completions a q k ok own h H hh)
  scores a q k ok h H hh le := transfer (fun n A => (fun i : Fin 2 => (perron d (A i), graphScore d n (A i)),
    fun j => observe d z a q n (A (k j)) j)) (C.scores a q k ok h H hh le)

end SparseEdge.Prediction
