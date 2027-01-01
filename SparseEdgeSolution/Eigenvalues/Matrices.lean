module

public import SparseEdgeSolution.Eigenvalues.Windows

@[expose] public section

/-!
# The windows of a matrix

The window of a matrix orders the lists with the same points and overlaps (`window_orders`). The projectors of
the statements are those of the library, and they do not change if the matrix is multiplied by a number.
-/

noncomputable section
namespace SparseEdge.EigenvalueLimits
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open Bulk Bulk.EdgePositive Bulk.EdgeMarks Limit Limit.WindowPencil MicroLaw
open scoped ComplexConjugate Matrix

section
variable {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)

/-- The trace normalization cancels a factor. -/
lemma normalized_smul {c : ℂ} (hc : c ≠ 0) (B : Matrix (Fin n) (Fin n) ℂ) :
    ((c • B).adjugate.trace)⁻¹ • (c • B).adjugate = (B.adjugate.trace)⁻¹ • B.adjugate := by
  rw [Matrix.adjugate_smul, Matrix.trace_smul, smul_eq_mul, smul_smul, mul_inv, mul_right_comm,
    inv_mul_cancel₀ (pow_ne_zero _ hc), one_mul]

lemma projector_eq (x : ℂ) : Eigen.projector M 1 x = projector M x := by
  rw [Eigen.projector, projector, ← normalized_smul (c := -1) (by simp) (x • 1 - M)]
  simp [Eigen.pencil]

lemma overlap_eq (x y : ℂ) : Eigen.overlap M 1 x y = overlap M x y := by
  rw [Eigen.overlap, overlap, projector_eq, projector_eq]

lemma overlap_smul {c : ℂ} (hc : c ≠ 0) (x y : ℂ) : overlap (c • M) (c * x) (c * y) = overlap M x y := by
  have e (x : ℂ) : projector (c • M) (c * x) = projector M x := by
    rw [projector, projector, ← normalized_smul hc (x • 1 - M), smul_sub, smul_smul]
  rw [overlap, overlap, e, e]

/-- The defining property of the ordered list of eigenvalues. -/
lemma nearest_spec (w : ℂ) : M.charpoly.roots = Finset.univ.val.map (nearest M w) ∧
    Monotone fun j => ‖nearest M w j - w‖ := by
  refine Classical.epsilon_spec (p := fun l : Fin n → ℂ => M.charpoly.roots = Finset.univ.val.map l ∧
    Monotone fun j => ‖l j - w‖) ?_
  have card : M.charpoly.roots.card = n := by
    rw [← (IsAlgClosed.splits M.charpoly).natDegree_eq_card_roots, M.charpoly_natDegree_eq_dim, Fintype.card_fin]
  obtain ⟨L, hL⟩ := Quot.exists_rep M.charpoly.roots
  have len : L.length = n := by rw [← card, ← hL]; rfl
  subst len
  have e : M.charpoly.roots = Finset.univ.val.map L.get := by
    rw [← hL, Fin.univ_val_map]; exact congrArg _ (List.ofFn_get L).symm
  let σ := Tuple.sort fun j => ‖L.get j - w‖
  refine ⟨L.get ∘ σ, ?_, Tuple.monotone_sort fun j => ‖L.get j - w‖⟩
  rw [e, ← Multiset.map_map]
  congr 1
  exact (congrArg Finset.val (Finset.map_univ_equiv σ)).symm

variable {M}

/-- **The window of a matrix orders its lists.** The lists have the points `φ x` for the eigenvalues `x`. -/
theorem window_orders {a b C : ℝ} {u w : ℂ} {κ : ℝ × ℂ} (φ : ℂ → ℂ) (hC : 0 ≤ C)
    (h1 : ∀ x, a * conj u * (x - w) = κ.1 * (φ x + κ.2)) (h2 : ∀ x, ‖φ x + κ.2‖ = C * ‖x - w‖)
    {x : ℕ → ListSpace} (hx : ∀ R : ℕ, ∃ e : Fin (x R).1 → Fin n, Function.Injective e ∧
      (∀ p, (x R).2.1 p = φ (nearest M w (e p))) ∧
      (∀ p q, (x R).2.2 p q = overlap M (nearest M w (e p)) (nearest M w (e q)) / b) ∧
      ∀ i, ‖φ (nearest M w i)‖ ≤ R → i ∈ range e) :
    Orders κ (window M a b u w) x := by
  obtain ⟨-, mono⟩ := nearest_spec M w
  let y (j : ℕ) : ℂ := if h : j < n then φ (nearest M w ⟨j, h⟩) else 0
  have hy {j : ℕ} (h : j < n) : y j = φ (nearest M w ⟨j, h⟩) := dite_eq_left h
  refine ⟨n, y, fun j hj => ?_, fun i j hij hj => ?_, fun j hj => ?_, fun R => ?_⟩
  · have h : j < n := Nat.cast_lt.1 hj
    rw [hy h, ← h1]; exact dite_eq_left h
  · have h : j < n := Nat.cast_lt.1 hj
    rw [hy h, hy (hij.trans_lt h), h2, h2]
    exact mul_le_mul_of_nonneg_left (mono (Fin.mk_le_mk.2 hij)) hC
  · have h : ¬j < n := not_lt.2 (Nat.cast_le.1 hj)
    exact ⟨dite_eq_right h, fun k => ⟨dite_eq_right fun c => h c.1, dite_eq_right fun c => h c.2⟩⟩
  · obtain ⟨e, inj, e1, e2, e3⟩ := hx R
    refine ⟨fun p => e p, ⟨fun p hp => ⟨Nat.cast_lt.2 (e p).2, ?_⟩, fun p _ q _ h => inj (Fin.ext h), fun j hj => ?_⟩,
      fun p _ => ⟨?_, fun q _ => ?_⟩⟩
    · rw [hy (e p).2]; rw [mem_ofPred_eq, e1] at hp; exact hp
    · have h : j < n := Nat.cast_lt.1 hj.1
      have hj2 := hj.2
      rw [hy h] at hj2
      obtain ⟨p, hp⟩ := e3 _ hj2
      exact ⟨p, by rw [mem_ofPred_eq, e1, hp]; exact hj2, congrArg Fin.val hp⟩
    · rw [hy (e p).2, e1]
    · rw [e2]
      have h : (e p : ℕ) < n ∧ (e q : ℕ) < n := ⟨(e p).2, (e q).2⟩
      simp only [window, h, and_self, dite_true]

end

/-- The points of a list on a disk are a part of a given enumeration of all points. -/
lemma read_points {A : WindowPencil} {k : ℕ} {v : Fin k → ℂ} (h : A.roots = Finset.univ.val.map v) (r : ℝ) :
    ∃ e : Fin (EdgeLists.read r A).1 → Fin k, Function.Injective e ∧
      (∀ p, (EdgeLists.read r A).2.1 p = v (e p)) ∧
      (∀ p q, (EdgeLists.read r A).2.2 p q = A.mark (v (e p)) (v (e q))) ∧ ∀ i, ‖v i‖ ≤ r → i ∈ range e := by
  classical
  let T : Finset (Fin k) := {i | ‖v i‖ ≤ r}
  let f : Fin T.card ≃ T := T.equivFin.symm
  have hr : A.inside r = Finset.univ.val.map fun i => v (f i) := by
    have a : A.inside r = A.roots.filter fun z => ‖z‖ ≤ r := rfl
    have b : (Finset.univ.val.map fun i => v (f i)) = T.val.map v := by
      have := congrArg (Multiset.map v) (congrArg Finset.val (Finset.attach_map_val (s := T)))
      rw [← this, Finset.map_val, Multiset.map_map]
      have c : (Finset.univ : Finset T).val = (Finset.univ : Finset (Fin T.card)).val.map f :=
        congrArg Finset.val (Finset.map_univ_equiv f).symm
      rw [← Finset.univ_eq_attach, c, Multiset.map_map]; rfl
    rw [a, b, h, Multiset.filter_map]; rfl
  obtain ⟨e, he⟩ := EdgeLists.reorder hr
  rw [he]
  refine ⟨fun i => f (e i), fun i j k => e.injective (f.injective (Subtype.ext k)), fun p => rfl, fun p q => rfl,
    fun i hi => ⟨e.symm (f.symm ⟨i, by simpa [T] using hi⟩), by simp⟩⟩

end SparseEdge.EigenvalueLimits
