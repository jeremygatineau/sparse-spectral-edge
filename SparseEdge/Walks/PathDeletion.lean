module

public import SparseEdge.Walks.PathPolynomial

@[expose] public section


/-! # Deleting a vertex from the polynomial

The full and minor polynomials use the same degree cutoff. Above the
number of vertices all summands vanish. Deleting a vertex costs O(1)
in mean square before multiplication by the inverse square root of size.
The same estimate holds for the sum of the squares at all endpoints.
-/
open MeasureTheory Finset
noncomputable section
namespace SparseEdge.Walks.PathPolynomial
open SingularValues MicroLaw.Drift MicroLaw.Signed Green Green.Micro
variable {n j k : ℕ} {d x : ℝ}

lemma avoids {a : Fin (n+1)} {v : Fin j → Fin (n+1)} (h : a ∉ vertices v) :
    ∃ w : Fin j → Fin n, a.succAbove ∘ w = v := by
  have e (i) : ∃ z, a.succAbove z = v i :=
    Fin.exists_succAbove_eq_iff.mpr (fun eq => h (eq ▸ mem_vertices v i))
  choose w hw using e
  exact ⟨w, funext hw⟩

def through (a : Fin n) (f : Mark n) : Mark n := fun j v => hits a j v ∧ f j v

lemma delete_series (p r : ℝ) (k : ℕ) (a : Fin (n+1)) (A : Sample (n+1)) (f : Mark (n+1))
    (g : Mark n) (h : ∀ j v, f j (a.succAbove ∘ v) ↔ g j v) :
    series p r k f A - series p r k g (cutBits a A) = series p r k (through a f) A := by
  classical
  simp only [series, ← sum_sub_distrib, ← mul_sub]
  refine sum_congr rfl fun j _ => congrArg (_ * ·) ?_
  let s := (paths f j).filter fun v => a ∉ vertices v
  have c : (∑ v ∈ paths g j, weight (centered p (cutBits a A)) v) =
      ∑ v ∈ s, weight (centered p A) v := by
    refine sum_bij (fun v _ => a.succAbove ∘ v) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro v hv
      exact mem_filter.mpr ⟨mem_paths.mpr ⟨Fin.succAbove_right_injective.comp (mem_paths.mp hv).1,
        (h _ _).2 (mem_paths.mp hv).2⟩, by simp [vertices, Fin.succAbove_ne]⟩
    · intro v _ w _ he
      exact funext fun i => Fin.succAbove_right_injective (congrFun he i)
    · intro v hv
      obtain ⟨hv, h'⟩ := mem_filter.mp hv
      obtain ⟨w, rfl⟩ := avoids h'
      exact ⟨w, mem_paths.mpr ⟨Function.Injective.of_comp (mem_paths.mp hv).1,
        (h _ _).1 (mem_paths.mp hv).2⟩, rfl⟩
  have t : paths (through a f) j = (paths f j).filter (fun v => a ∈ vertices v) := by
    ext; simp [through, hits, and_assoc, and_left_comm, and_comm]
  rw [c, t, sub_eq_iff_eq_add]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

def stat (d x : ℝ) (p : unitInterval) (N : ℕ) (A : Sample n) :=
  (√N / (N:ℝ)) * series p (x/d) N allPaths A

theorem deletion_second (hd : 1 < d) {p : unitInterval} (hp : (p:ℝ) ≤ d/(n+1:ℕ))
    (hx : |x| ≤ 1) (a : Fin (n+1)) :
    ∫ A, (poly d x p A - stat d x p (n+1) (cutBits a A))^2 ∂bernoulliMatrix (n+1) p ≤
      budget d / (n+1:ℕ) := by
  simp only [poly, stat, ← mul_sub, delete_series _ _ _ _ _ allPaths allPaths (fun _ _ => Iff.rfl),
    mul_pow, integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (rooted_second hd hp hx (n+1) a _ (fun _ _ h => h.1))
    (sq_nonneg _)).trans_eq ?_
  rw [div_pow, Real.sq_sqrt (by positivity)]
  field_simp

lemma count_ends (f : Mark n) (j : ℕ) :
    (∑ b : Fin n, #(paths (fun i v => f i v ∧ ends b i v) j)) = #(paths f j) := by
  have e (b : Fin n) : paths (fun i v => f i v ∧ ends b i v) j =
      (paths f j).filter (fun v => v (Fin.last (j+1)) = b) := by
    ext; simp [ends, and_assoc]
  simp_rw [e, card_filter]
  rw [sum_comm]; simp

lemma split_second (p : unitInterval) (r : ℝ) (k : ℕ) (f : Mark n) :
    (∑ b : Fin n, ∫ A, (series p r k (fun i v => f i v ∧ ends b i v) A)^2 ∂bernoulliMatrix n p) =
      ∫ A, (series p r k f A)^2 ∂bernoulliMatrix n p := by
  simp_rw [series_second]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum, ← Nat.cast_sum, count_ends]

/-- The endpoint vector changes by a bounded amount in mean square, with
no factor equal to the number of endpoints. -/
theorem endpoint_deletion_second (hd : 1 < d) {p : unitInterval} (hp : (p:ℝ) ≤ d/(n+1:ℕ))
    (hx : |x| ≤ 1) (k : ℕ) (a : Fin (n+1)) :
    ∫ A, (∑ i, (endpoint p (x/d) k A (a.succAbove i) -
      endpoint p (x/d) k (cutBits a A) i)^2) ∂bernoulliMatrix (n+1) p ≤ budget d := by
  let H (b : Fin (n+1)) := ∫ A, (series p (x/d) k (through a (ends b)) A)^2 ∂bernoulliMatrix (n+1) p
  have e (A : Sample (n+1)) (i : Fin n) : endpoint p (x/d) k A (a.succAbove i) -
      endpoint p (x/d) k (cutBits a A) i = series p (x/d) k (through a (ends (a.succAbove i))) A := by
    rw [endpoint, endpoint, add_sub_add_left_eq_sub]
    exact delete_series _ _ _ _ _ _ _ fun j v => Fin.succAbove_right_injective.eq_iff
  simp_rw [e, FiniteMean.sum]
  have m : (∑ b, H b) ≤ budget d :=
    (split_second p (x/d) k (hits a)).trans_le (rooted_second hd hp hx k a _ (fun _ _ h => h))
  rw [Fin.sum_univ_succAbove _ a] at m
  exact (le_add_of_nonneg_left (show 0 ≤ H a from integral_nonneg fun _ => sq_nonneg _)).trans m

end SparseEdge.Walks.PathPolynomial
