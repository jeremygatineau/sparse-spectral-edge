module

public import SparseEdgeSolution.Eigenvalues.Definitions
public import SparseEdge.Giant.Size
public import SparseEdge.Giant.JointSpectrum

@[expose] public section

/-!
# The giant component

The definitions of the statement and those of the library, and the theorem on the giant component.
-/

noncomputable section
namespace SparseEdge.EigenvalueLimits
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ComplexConjugate BoundedContinuousFunction NNReal

variable {d : ℝ≥0} {n : ℕ}

lemma component_eq (A : Graph n) (i : Fin n) : component A i = (Giant.comp A i : Set (Fin n)) := by
  ext j
  rw [Finset.mem_coe, Giant.mem_comp]
  rfl

lemma ncard_component (A : Graph n) (i : Fin n) : (component A i).ncard = (Giant.comp A i).card := by
  rw [component_eq, Set.ncard_coe_finset]

lemma ncard_edges (A : Graph n) (i : Fin n) :
    {e : Fin n × Fin n | e.1 ∈ component A i ∧ e.2 ∈ component A i ∧ A e.1 e.2}.ncard =
      Giant.edges A (Giant.comp A i) := by
  rw [Giant.edges, ← Set.ncard_coe_finset]
  congr 1
  ext e
  simp [component_eq, and_assoc]

/-- The giant component is the one of the library. -/
lemma giant_eq (A : Graph n) : giant A = Giant.giant A := by
  classical
  ext i
  simp only [giant, Giant.giant, Finset.mem_filter, Finset.mem_univ, true_and, ncard_component, ncard_edges]

/-- The order isomorphism of the indices. -/
def label (H : Finset (Fin n)) : Fin H.card ≃ H := (H.orderIsoOfFin rfl).toEquiv

/-- The block, with its indices put in order. -/
lemma block_part {M : Matrix (Fin n) (Fin n) ℂ} {H : Finset (Fin n)} (f : ∀ {m : ℕ}, Graph m → Matrix (Fin m) (Fin m) ℂ)
    (A : Graph n) (hf : ∀ i j : Fin H.card, f (Giant.part A H) i j = M (H.orderEmbOfFin rfl i) (H.orderEmbOfFin rfl j)) :
    f (Giant.part A H) = (block M H).submatrix (label H) (label H) := by
  ext i j
  rw [hf]; rfl

lemma charpoly_block (M : Matrix (Fin n) (Fin n) ℂ) (H : Finset (Fin n)) :
    ((block M H).submatrix (label H) (label H)).charpoly = (block M H).charpoly :=
  charpoly_reindex (label H).symm (block M H)

lemma graphLaw_bernoulli (d : ℝ≥0) (n : ℕ) :
    graphLaw d n = SingularValues.bernoulliMatrix n (SingularValues.edgeProb (d : ℝ).toNNReal n) := by
  rw [Real.toNNReal_coe]; rfl

lemma adjacency_eq (A : Graph n) : adjacency A = Perron.cx (Walks.adjacency A) := by
  ext i j
  simp only [adjacency, Walks.adjacency, Perron.cx, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

/-- What holds with high probability in the library holds for the graph. -/
lemma likely {S : ∀ n, Set (Graph n)} (h : ∀ᶠ x in Walks.sparse (d : ℝ), x.2 ∈ S x.1) :
    Tendsto (fun n => (graphLaw d n).real (S n)ᶜ) atTop (𝓝 0) := by
  simpa only [graphLaw_bernoulli] using! eventually_inProbability.1 h

/-- **The giant component.** -/
theorem giant_component' (hd : 1 < d) :
    (∀ (n : ℕ) (A : Graph n), (adjacency A).charpoly.roots.filter (fun x => 1 < ‖x‖) =
      (block (adjacency A) (giant A)).charpoly.roots.filter (fun x => 1 < ‖x‖)) ∧
    ∃ C : ℝ, ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, 1 - ε ≤ (graphLaw d n).real {A |
      (∃ i, (giant A : Set (Fin n)) = component A i) ∧ δ * n ≤ (giant A).card ∧
      ∀ i ∉ giant A, (component A i).ncard ≤ C * Real.log n} := by
  have hd' : 1 < (d : ℝ) := by exact_mod_cast hd
  refine ⟨fun n A => ?_, ?_⟩
  · have h := Giant.giant_spectrum A
    rw [← adjacency_eq, ← giant_eq, block_part (M := adjacency A) (fun A => Perron.cx (Walks.adjacency A)) A
      (fun i j => by rw [adjacency_eq]; rfl), charpoly_block] at h
    exact h
  obtain ⟨p, hp⟩ := Giant.exists_root hd'
  obtain ⟨C, hC⟩ := Giant.components hd' hp
  refine ⟨C, fun ε hε => ?_⟩
  obtain ⟨δ, δ0, hδ⟩ := Giant.giant_size hd' hp (half_pos hε)
  refine ⟨δ, δ0, ?_⟩
  let S (n : ℕ) : Set (Graph n) := {A | (∃ i, (giant A : Set (Fin n)) = component A i) ∧
    ∀ i ∉ giant A, ((component A i).ncard : ℝ) ≤ C * Real.log n}
  have hS : ∀ᶠ x in Walks.sparse (d : ℝ), x.2 ∈ S x.1 := by
    filter_upwards [hC 1 one_pos] with ⟨n, A⟩ ⟨v, big, _, _, small⟩
    have mem (i : Fin n) : i ∈ Giant.giant A ↔ i ∈ Giant.comp A v := by
      rw [Giant.giant, Finset.mem_filter_univ]
      refine ⟨fun hi => by_contra fun c => absurd (small i c).1 (not_le.2 hi), fun hi => ?_⟩
      have k := Giant.mem_comp.1 hi
      have : Giant.comp A i = Giant.comp A v := by
        ext j; rw [Giant.mem_comp, Giant.mem_comp]; exact ⟨fun h => k.trans h, fun h => k.symm.trans h⟩
      rwa [this]
    refine ⟨⟨v, ?_⟩, fun i hi => ?_⟩
    · rw [component_eq, giant_eq, Finset.coe_inj]; exact Finset.ext mem
    · rw [ncard_component]
      exact (small i fun h => hi (by rw [giant_eq]; exact (mem i).2 h)).2
  filter_upwards [hδ, (likely hS).eventually_le_const (half_pos hε)] with n h1 h2
  rw [← graphLaw_bernoulli] at h1
  have : IsProbabilityMeasure (graphLaw d n) := by rw [graphLaw_bernoulli]; infer_instance
  rw [sub_le_comm, ← probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
  refine (measureReal_mono (s₂ := {A | ¬δ * n ≤ (Giant.giant A).card} ∪ (S n)ᶜ) (fun A hA => ?_) (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans ((add_le_add h1 h2).trans_eq (add_halves ε)))
  by_contra c
  rw [Set.mem_union, not_or] at c
  obtain ⟨a, b⟩ := not_not.1 c.2
  exact hA ⟨a, by rw [giant_eq]; exact not_not.1 c.1, b⟩

end SparseEdge.EigenvalueLimits
