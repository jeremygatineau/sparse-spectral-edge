module

public import Mathlib.Tactic

@[expose] public section


/-! # The three inputs of a list of weights

For a finite list b of nonnegative weights and a time T put A = Σb-T (`excess`), C = Σb² (`square`), M = max b (`top`)
and F_k = Σ b/(1+kb)-T (`trace`). Then F_k = A-kC up to k²MC (`trace_bounds`), and the second difference of F bounds
the cube of every weight. So the limits of F₁, F₂, F₃ and those of A, C, M determine each other: `tendsto_iff`. -/
open Filter Topology Finset
noncomputable section
namespace SparseEdge.MicroLaw

variable {ι : Type*} [Fintype ι]

/-- The centered trace at width √k T, divided by k. -/
def trace (b : ι → ℝ) (T k : ℝ) : ℝ := ∑ j, b j/(1+k*b j) - T
/-- The centered sum. -/
def excess (b : ι → ℝ) (T : ℝ) : ℝ := ∑ j, b j - T
/-- The sum of squares. -/
def square (b : ι → ℝ) : ℝ := ∑ j, b j^2
/-- The largest weight, zero for the empty list. -/
def top (b : ι → ℝ) : ℝ := ⨆ j, b j

variable {b : ι → ℝ} {T : ℝ}

/-- Every weight is at most the largest one. -/
lemma le_top (b : ι → ℝ) (j : ι) : b j ≤ top b := le_ciSup (Set.finite_range b).bddAbove j

/-- The exact remainder of the expansion of F_k in k. -/
lemma trace_expand (h : ∀ j, 0 ≤ b j) {k : ℝ} (hk : 0 ≤ k) :
    trace b T k-excess b T+k*square b = ∑ j, k^2*(b j/(1+k*b j))*b j^2 := by
  have : ∀ j, k^2*(b j/(1+k*b j))*b j^2 = b j/(1+k*b j)-b j+k*b j^2 := fun j => by
    have := h j; field_simp; ring
  simp only [this, trace, excess, square, sum_add_distrib, sum_sub_distrib, mul_sum]; ring

/-- 0 ≤ F_k-A+kC ≤ k²MC. -/
theorem trace_bounds (h : ∀ j, 0 ≤ b j) {k : ℝ} (hk : 0 ≤ k) : 0 ≤ trace b T k-excess b T+k*square b ∧
    trace b T k-excess b T+k*square b ≤ k^2*top b*square b := by
  rw [trace_expand h hk, square, mul_sum]
  refine ⟨sum_nonneg fun j _ => by have := h j; positivity, sum_le_sum fun j _ => ?_⟩
  have := h j
  gcongr
  exact (div_le_self this (le_add_of_nonneg_right (by positivity))).trans (le_top b j)

/-- The second difference F₁-2F₂+F₃ bounds every weight. -/
lemma second_difference (h : ∀ j, 0 ≤ b j) (j : ι) :
    2*(b j/(1+3*b j))^3 ≤ trace b T 1-2*trace b T 2+trace b T 3 := by
  let f (x : ℝ) : ℝ := 2*(x/(1+x)*(x/(1+2*x))*(x/(1+3*x)))
  have e : trace b T 1-2*trace b T 2+trace b T 3 = ∑ j, f (b j) := by
    have : ∀ j, f (b j) = b j/(1+1*b j)-2*(b j/(1+2*b j))+b j/(1+3*b j) := fun j => by
      have := h j; simp only [f]; field_simp; ring
    simp only [this, trace, sum_add_distrib, sum_sub_distrib, ← mul_sum]; ring
  have := h j
  rw [e]
  refine le_trans ?_ (single_le_sum (f := fun j => f (b j)) (fun i _ => by have := h i; positivity) (mem_univ j))
  rw [pow_succ, sq]
  simp only [f]
  gcongr <;> linarith

variable {α : Type*} {l : Filter α} {κ : α → Type*} [∀ n, Fintype (κ n)] {β : ∀ n, κ n → ℝ} {τ : α → ℝ}

/-- The limits of (A, C, M) and those of (F₁, F₂, F₃) are equivalent. The lists may have different lengths. -/
theorem tendsto_iff (h : ∀ n j, 0 ≤ β n j) {p c : ℝ} :
    (Tendsto (fun n => excess (β n) (τ n)) l (𝓝 p) ∧ Tendsto (fun n => square (β n)) l (𝓝 c) ∧
        Tendsto (fun n => top (β n)) l (𝓝 0)) ↔
      Tendsto (fun n => trace (β n) (τ n) 1) l (𝓝 (p-c)) ∧
        Tendsto (fun n => trace (β n) (τ n) 2) l (𝓝 (p-2*c)) ∧
        Tendsto (fun n => trace (β n) (τ n) 3) l (𝓝 (p-3*c)) := by
  have err : ∀ k : ℝ, 0 ≤ k → Tendsto (fun n => square (β n)) l (𝓝 c) → Tendsto (fun n => top (β n)) l (𝓝 0) →
      Tendsto (fun n => trace (β n) (τ n) k-excess (β n) (τ n)+k*square (β n)) l (𝓝 0) := fun k hk hC hM =>
    squeeze_zero (fun n => (trace_bounds (h n) hk).1) (fun n => (trace_bounds (h n) hk).2)
      (by simpa using (hM.const_mul (k^2)).mul hC)
  constructor
  · rintro ⟨hA, hC, hM⟩
    have key : ∀ k : ℝ, 0 ≤ k → Tendsto (fun n => trace (β n) (τ n) k) l (𝓝 (p-k*c)) := fun k hk => by
      have := ((err k hk hC hM).add hA).sub (hC.const_mul k)
      rw [zero_add] at this
      exact this.congr fun n => by ring
    exact ⟨by simpa using key 1 zero_le_one, key 2 zero_le_two, key 3 zero_le_three⟩
  · rintro ⟨h1, h2, h3⟩
    have hM : Tendsto (fun n => top (β n)) l (𝓝 0) := by
      have d := (h1.sub (h2.const_mul 2)).add h3
      rw [show p-c-2*(p-2*c)+(p-3*c) = 0 by ring] at d
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      filter_upwards [d.eventually_lt_const (show 0 < 2*(ε/2/(1+3*(ε/2)))^3 by positivity)] with n hn
      have t : 0 ≤ top (β n) := Real.iSup_nonneg (h n)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg t]
      refine (Real.iSup_le (fun j => ?_) (half_pos hε).le).trans_lt (half_lt_self hε)
      by_contra! c
      refine absurd ((second_difference (h n) j).trans_lt hn) (not_lt.2 ?_)
      have := h n j
      have : ε/2/(1+3*(ε/2)) ≤ β n j/(1+3*β n j) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      gcongr
    have hC : Tendsto (fun n => square (β n)) l (𝓝 c) := by
      have d := h1.sub h2
      rw [show p-c-(p-2*c) = c by ring] at d
      have lo := d.div (hM.const_add 1) (by norm_num)
      have hi := d.div ((hM.const_mul 4).const_sub 1) (by norm_num)
      rw [add_zero, div_one] at lo
      rw [mul_zero, sub_zero, div_one] at hi
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_ <;>
        filter_upwards [hM.eventually_lt_const (show (0:ℝ) < 1/4 by norm_num)] with n hn <;>
        obtain ⟨a1, a2⟩ := trace_bounds (T := τ n) (h n) zero_le_one <;>
        obtain ⟨b1, b2⟩ := trace_bounds (T := τ n) (h n) zero_le_two
      · have t : 0 ≤ top (β n) := Real.iSup_nonneg (h n)
        exact (div_le_iff₀ (by positivity : 0 < 1+top (β n))).2 (by linarith)
      · exact (le_div_iff₀ (by linarith : 0 < 1-4*top (β n))).2 (by linarith)
    refine ⟨?_, hC, hM⟩
    have := (h1.sub (err 1 zero_le_one hC hM)).add (hC.const_mul 1)
    rw [show p-c-0+1*c = p by ring] at this
    exact this.congr fun n => by ring

end SparseEdge.MicroLaw
