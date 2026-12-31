module

public import SparseEdge.Walks.PathDeletion

@[expose] public section


/-! # Conditioning the deleted path sum

The minor and the incoming column can carry an arbitrary weight. An
outgoing edge contributes a single fresh centered factor unless the path
ends at the deleted vertex. The remaining sum is linear in the column.
-/
open MeasureTheory Finset
noncomputable section
namespace SparseEdge.Walks.PathPolynomial
open SingularValues MicroLaw.Drift MicroLaw.Signed MicroLaw.Signed.NoisyClose Green Green.Micro
variable {n j k : ℕ} {p : unitInterval}

lemma depart_zero {a : Fin n} {v : Fin (j+2) → Fin n} (hv : v.Injective)
    (hh : hits a j v) (he : ¬ ends a j v) (W : Sample n → ℝ)
    (hw : ∀ A y, W (Function.update A a y) = W A) :
    ∫ A, W A * weight (centered p A) v ∂bernoulliMatrix n p = 0 := by
  obtain ⟨i, _, hi⟩ := mem_image.mp hh
  cases i using Fin.lastCases with
  | last => exact (he hi).elim
  | cast i =>
    let g (y : Fin n → Bool) : ℝ := (if y (v i.succ) then 1 else 0) - p
    let f (A : Sample n) := W A * ∏ l ∈ univ.erase i, centered p A (v l.castSucc) (v l.succ)
    have e (A : Sample n) : W A * weight (centered p A) v = g (A a) * f A := by
      rw [weight, ← mul_prod_erase _ _ (mem_univ i), mul_left_comm, ← hi]; rfl
    simp_rw [e]
    apply FiniteMean.centered_mul (P := fun _ : Fin n => bitLaw (Fin n) p)
    · simpa [g, Green.Micro.coord, centerBit] using coord_mean 1 p (v i.succ)
    · intro A y
      dsimp only [f]
      rw [hw]
      refine congrArg (W A * ·) (prod_congr rfl fun l hl => ?_)
      have hn : v l.castSucc ≠ a := fun h =>
        (mem_erase.mp hl).1 (Fin.castSucc_injective _ (hv (h.trans hi.symm)))
      simp [centered, hn]

theorem project (p : unitInterval) (r : ℝ) (k : ℕ) (a : Fin (n+1))
    (W : Sample n → (Fin n → Bool) → ℝ) :
    (∫ A, W (cutBits a A) (low a A) *
      (series p r k allPaths A - series p r k allPaths (cutBits a A)) ∂bernoulliMatrix (n+1) p) =
    ∫ A, W (cutBits a A) (low a A) * (endpoint p r k A a - 1) ∂bernoulliMatrix (n+1) p := by
  let F (A : Sample (n+1)) := W (cutBits a A) (low a A)
  have hw (A : Sample (n+1)) (y) : F (Function.update A a y) = F A := by
    unfold F
    congr 1
    · funext i l; simp [cutBits, Fin.succAbove_ne]
    · funext i; simp [low, Fin.succAbove_ne]
  simp_rw [delete_series _ _ _ _ _ allPaths allPaths (fun _ _ => Iff.rfl)]
  simp only [endpoint, add_sub_cancel_left, series, mul_sum, mul_left_comm (W _ _) (r^_), FiniteMean.sum, integral_const_mul]
  refine sum_congr rfl fun i _ => Eq.symm (sum_subset ?_ ?_)
  · intro v hv
    have e := (mem_paths.mp hv).2
    exact mem_paths.mpr ⟨(mem_paths.mp hv).1, e ▸ mem_vertices v _, trivial⟩
  · intro v hv he
    rw [mul_eq_zero]; right
    exact depart_zero (mem_paths.mp hv).1 (mem_paths.mp hv).2.1
      (fun e => he (mem_paths.mpr ⟨(mem_paths.mp hv).1, e⟩)) F hw

def append (a : Fin (n+1)) (v : Fin (j+1) → Fin n) : Fin (j+2) → Fin (n+1) :=
  Fin.snoc (a.succAbove ∘ v) a

lemma append_mem (a : Fin (n+1)) (v : Fin (j+1) → Fin n) :
    append a v ∈ paths (ends a) j ↔ v.Injective := by
  simp [append, ends, Fin.snoc_injective_iff, Fin.succAbove_right_injective.of_comp_iff,
    Set.mem_range, Fin.succAbove_ne]

lemma append_weight (p : ℝ) (a : Fin (n+1)) (v : Fin (j+1) → Fin n) (A : Sample (n+1)) :
    weight (centered p A) (append a v) = weight (centered p (cutBits a A)) v *
      centered p A (a.succAbove (v (Fin.last j))) a := by
  rw [weight, Fin.prod_univ_castSucc]
  simp [-Fin.castSucc_succ, append, edge, Fin.succ_castSucc, weight, cutBits, centered]
  exact Or.inl rfl

lemma ending_sum (p : ℝ) (a : Fin (n+1)) (j : ℕ) (A : Sample (n+1)) :
    (∑ v ∈ paths (ends a) j, weight (centered p A) v) =
      ∑ i : Fin n, (∑ v : Fin (j+1) → Fin n with v.Injective ∧ v (Fin.last j) = i,
        weight (centered p (cutBits a A)) v) * centered p A (a.succAbove i) a := by
  let s : Finset (Fin (j+1) → Fin n) := {v | v.Injective}
  have e : (∑ v ∈ paths (ends a) j, weight (centered p A) v) =
      ∑ v ∈ s, weight (centered p (cutBits a A)) v * centered p A (a.succAbove (v (Fin.last j))) a := by
    symm
    refine sum_bij (fun v _ => append a v) (fun v hv => (append_mem _ _).mpr (mem_filter.mp hv).2)
      ?_ ?_ (fun v _ => (append_weight _ _ _ _).symm)
    · intro v _ w _ h
      exact funext fun i => by simpa [append] using congrFun h i.castSucc
    · intro v hv
      obtain ⟨hinj, hend⟩ := mem_paths.mp hv
      have h : a ∉ vertices (Fin.init v) := by
        intro ha
        obtain ⟨i, _, hi⟩ := mem_image.mp ha
        exact Fin.castSucc_ne_last i (hinj (hi.trans hend.symm))
      obtain ⟨w, hw⟩ := avoids h
      have he : append a w = v := by
        unfold append
        rw [hw, ← show v (Fin.last (j+1)) = a from hend, Fin.snoc_init_self]
      exact ⟨w, mem_filter.mpr ⟨mem_univ _, (append_mem a w).mp (he.symm ▸ hv)⟩, he⟩
  rw [e, ← sum_fiberwise_of_maps_to (s := s) (t := univ) (g := fun v => v (Fin.last j))
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul, show s = univ.filter Function.Injective from rfl, filter_filter]
  exact sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2.2]

/-- The empty path contributes the constant one at each endpoint. -/
lemma empty_sum (p : ℝ) (A : Sample n) (i : Fin n) :
    (∑ v : Fin (0+1) → Fin n with v.Injective ∧ v (Fin.last 0) = i,
        weight (centered p A) v) = 1 := by
  rw [sum_eq_single_of_mem (fun _ => i)]
  · simp [weight]
  · exact mem_filter.mpr ⟨mem_univ _, fun _ _ _ => by omega, rfl⟩
  · intro v hv h
    exact (h (funext fun j => by rw [show j = Fin.last 0 by omega, (mem_filter.mp hv).2.2])).elim

theorem recursion (p r : ℝ) (a : Fin (n+1)) (k : ℕ) (A : Sample (n+1)) :
    endpoint p r (k+1) A a - 1 =
      r * ∑ i, endpoint p r k (cutBits a A) i * centered p A (a.succAbove i) a := by
  rw [endpoint, add_sub_cancel_left, series, sum_range_succ']
  simp_rw [ending_sum, empty_sum, one_mul]
  simp only [endpoint, series, add_mul, one_mul, sum_add_distrib, mul_add, zero_add, pow_one]
  rw [add_comm, add_right_inj]
  simp only [sum_mul (s := range k), mul_sum (s := univ), mul_sum (s := range k)]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    have e : paths (ends i) j = univ.filter (fun v => v.Injective ∧ v (Fin.last (j+1)) = i) := by ext; simp [ends]
    rw [e, pow_succ]; ring

end SparseEdge.Walks.PathPolynomial
