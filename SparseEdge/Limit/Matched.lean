module

public import SparseEdge.Limit.ClearedLimit
public import SparseEdge.Limit.Recover

@[expose] public section


open Matrix Metric Filter Topology MeasureTheory Set
open scoped Matrix.Norms.Frobenius ComplexConjugate
noncomputable section
namespace SparseEdge.Limit
open Eigen Nearby Resolvent
variable {k : ℕ} {R r : ℝ} {w : Fin k → ℂ}

structure MatchedList (k : ℕ) (R : ℝ) (w : Fin k → ℂ) where
  m : ℕ → ℕ
  Q : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℂ
  l : ℕ → ℂ
  hl : ∀ n, l n ≠ 0
  z : ℕ → Fin k → ℂ
  roots : ∀ n, localRoots (Q n) (l n) R = Finset.univ.val.map (z n)
  lim : ∀ i, Tendsto (fun n => z n i) atTop (𝓝 (w i))
  M : ℝ
  mass : ∀ n, ∫ x in closedBall 0 R, pencilPot 1 (Q n) (l n) x ≤ M

def rootWeight (w : Fin k → ℂ) (i : Fin k) := ∏ j ∈ Finset.univ.erase i, (w i-w j)

lemma rootWeight_ne (inj : Function.Injective w) (i : Fin k) : rootWeight w i ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hj => sub_ne_zero.mpr (inj.ne (Finset.mem_erase.mp hj).1.symm)

namespace MatchedList
variable (A : MatchedList k R w)
def U (n : ℕ) := clearedInverse (A.Q n) (A.l n) R
def entry (n : ℕ) (i j : Fin k) :=
  overlap (A.Q n) (A.l n) (A.z n i) (A.z n j)/(A.l n*conj (A.l n))
def countAt (n : ℕ) (x : ℂ) (b : ℝ) := reg b (pencil (A.Q n) (A.l n) x)

lemma residue (n : ℕ) (inj : Function.Injective (A.z n)) (i : Fin k) :
    A.U n (A.z n i) = (-rootWeight (A.z n) i/A.l n) • projector (A.Q n) (A.l n) (A.z n i) := by
  let p (x : ℂ) := ∏ j, (x-A.z n j)
  let g (x : ℂ) := ∏ j ∈ Finset.univ.erase i, (x-A.z n j)
  have e : p = fun x => (x-A.z n i)*g x := by
    funext x
    exact (Finset.mul_prod_erase _ (fun j => x-A.z n j) (Finset.mem_univ i)).symm
  have dg : Differentiable ℂ g := by unfold g; fun_prop
  have dp : HasDerivAt p (rootWeight (A.z n) i) (A.z n i) := by
    rw [e]
    simpa! [g, rootWeight] using (((hasDerivAt_id' (A.z n i)).sub_const (A.z n i)).fun_mul (dg (A.z n i)).hasDerivAt)
  have mem : A.z n i ∈ localRoots (A.Q n) (A.l n) R := by
    rw [A.roots]; exact Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
  have nd : (localRoots (A.Q n) (A.l n) R).Nodup := by
    rw [A.roots]; exact Finset.univ.nodup.map inj
  have cnt := Multiset.count_eq_one_of_mem nd mem
  unfold localRoots at cnt
  rw [Multiset.count_filter_of_pos (p := fun z : ℂ => ‖z‖ ≤ R) (Multiset.mem_filter.mp mem).2] at cnt
  refine cleared_value (p := p) (r := fun x => (-A.l n)^(A.m n)*clearFactor (outerRoots (A.Q n) (A.l n) R) x)
    (A.hl n) cnt dp (by rw [e]; simp) ((differentiableAt_const _).mul (clearFactor_diff _ _)) ?_
  filter_upwards with x
  have h := A.roots n
  unfold localRoots at h
  rw [det_pencil (A.hl n), Fintype.card_fin, ← Multiset.filter_add_not (fun z : ℂ => ‖z‖ ≤ R) (pencilZeros (A.Q n) (A.l n)),
    Multiset.map_add, Multiset.prod_add, h, Multiset.map_map]
  change _ * (p x * clearFactor (outerRoots (A.Q n) (A.l n) R) x) = _
  ring

lemma eventually_inj (inj : Function.Injective w) : ∀ᶠ n in atTop, Function.Injective (A.z n) := by
  have h := eventually_all.2 fun i => eventually_all.2 fun j =>
    (show ∀ᶠ n in atTop, A.z n i = A.z n j → i = j from by
      by_cases e : i = j
      · exact .of_forall fun _ _ => e
      exact (((A.lim i).sub (A.lim j)).eventually_ne (sub_ne_zero.mpr (inj.ne e))).mono fun _ h eq => (h (sub_eq_zero.mpr eq)).elim)
  exact h.mono fun n hn _ _ => hn _ _
end MatchedList
end SparseEdge.Limit
