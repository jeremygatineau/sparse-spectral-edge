module

public import SparseEdge.Eigen.Sample
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

@[expose] public section


/-! # Transferring a statistic determined by countably many observables

On a good set it suffices to check a deterministic sequential condition
on pairs of samples. A finite list of observables then predicts the
statistic to any fixed accuracy. This avoids a representation theorem
for random matrices with varying dimensions.
-/
open Filter Topology Metric Set MeasureTheory
open scoped BoundedContinuousFunction NNReal
noncomputable section
namespace SparseEdge.Eigen

variable {S : Type*} {data : S → ℕ → ℝ} {f : S → ℝ} {B : ℝ}

def firstData (data : S → ℕ → ℝ) (k : ℕ) (x : S) (i : Fin k) := data x i

/-- Sequential criterion for reconstruction of a test on the good set. -/
def Reads (data : S → ℕ → ℝ) (f : S → ℝ) (good : Set S) :=
  ∀ x y : ℕ → S, (∀ n, x n ∈ good) → (∀ n, y n ∈ good) →
    (∀ j, Tendsto (fun n => data (x n) j-data (y n) j) atTop (𝓝 0)) →
      Tendsto (fun n => f (x n)-f (y n)) atTop (𝓝 0)

lemma Reads.modulus {good : Set S} (h : Reads data f good) {ε : ℝ} (he : 0 < ε) :
    ∃ k : ℕ, ∀ x ∈ good, ∀ y ∈ good, dist (firstData data k x) (firstData data k y) ≤ 1/((k:ℝ)+1) →
      |f x-f y| ≤ ε := by
  by_contra! bad
  choose x gx y gy close far using bad
  have lim (j : ℕ) : Tendsto (fun n => data (x n) j-data (y n) j) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [eventually_gt_atTop j] with n hn
    rw [← dist_eq_norm]
    exact (dist_le_pi_dist (firstData data n (x n)) (firstData data n (y n)) ⟨j,hn⟩).trans (close n)
  obtain ⟨n,hn⟩ := ((h x y gx gy lim).abs.eventually_lt_const (by simpa using he : |(0:ℝ)| < ε)).exists
  exact hn.not_ge (far n).le

/-- A bounded Lipschitz approximation, including when the good set is empty. -/
theorem Reads.approx {good : Set S} (h : Reads data f good) (b0 : 0 ≤ B) (bound : ∀ x, |f x| ≤ B)
    {ε : ℝ} (he : 0 < ε) : ∃ (k : ℕ) (G : (Fin k → ℝ) →ᵇ ℝ), (∃ L, LipschitzWith L G) ∧
      (∀ u, |G u| ≤ B) ∧ ∀ x ∈ good, |f x-G (firstData data k x)| ≤ ε := by
  obtain ⟨k,hk⟩ := h.modulus he
  let D := firstData data k
  let C := 2*B*((k:ℝ)+1)
  have c0 : 0 ≤ C := by unfold C; positivity
  let V (u : Fin k → ℝ) : Set ℝ := insert B ((fun x => f x+C*dist u (D x)) '' good)
  let g (u : Fin k → ℝ) := sInf (V u)
  have ne (u) : (V u).Nonempty := ⟨B, mem_insert _ _⟩
  have low (u) : -B ∈ lowerBounds (V u) := by
    rintro _ (rfl | ⟨x,_,rfl⟩)
    · linarith
    · exact (abs_le.1 (bound x)).1.trans (le_add_of_nonneg_right (by positivity))
  have up (u) : g u ≤ B := csInf_le ⟨_,low u⟩ (mem_insert _ _)
  have cone (u) (x) (hx : x ∈ good) : g u ≤ f x + C*dist u (D x) :=
    csInf_le ⟨_,low u⟩ (mem_insert_of_mem _ (mem_image_of_mem _ hx))
  have lip : LipschitzWith C.toNNReal g := LipschitzWith.of_le_add_mul' C fun u v => by
    rw [← sub_le_iff_le_add]
    refine le_csInf (ne v) ?_
    rintro _ (rfl | ⟨x,hx,rfl⟩)
    · exact (sub_le_self _ (by positivity)).trans (up u)
    · linarith [cone u x hx, mul_le_mul_of_nonneg_left (dist_triangle u v (D x)) c0]
  have bg (u) : |g u| ≤ B := abs_le.2 ⟨le_csInf (ne u) (low u),up u⟩
  let G := BoundedContinuousFunction.ofNormedAddCommGroup g lip.continuous B (fun u => bg u)
  refine ⟨k,G,⟨_,lip⟩,bg,fun x hx => ?_⟩
  have top : g (D x) ≤ f x := by simpa using cone (D x) x hx
  change |f x-g (D x)| ≤ ε
  rw [abs_of_nonneg (sub_nonneg.mpr top), sub_le_comm]
  refine le_csInf (ne _) ?_
  rintro _ (rfl | ⟨y,hy,rfl⟩)
  · linarith [(abs_le.1 (bound x)).2]
  · rcases le_or_gt (dist (D x) (D y)) (1/((k:ℝ)+1)) with small | large
    · linarith [(abs_le.1 (hk x hx y hy small)).2, mul_nonneg c0 (dist_nonneg (x := D x) (y := D y))]
    · have e : C*(1/((k:ℝ)+1)) = 2*B := by unfold C; field_simp
      linarith [mul_le_mul_of_nonneg_left large.le c0, (abs_le.1 (bound x)).2, (abs_le.1 (bound y)).1]

end SparseEdge.Eigen
