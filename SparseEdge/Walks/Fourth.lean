module

public import SparseEdge.Walks.Growth
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Four centered walks

Only vertices without an incoming edge can contribute to V-E. Each such
vertex starts at least two walks, since a singleton edge has zero mean.
Thus V ≤ E+2 and the fourth moment before normalization is O(n²). -/
open Finset Matrix MeasureTheory Filter Topology
noncomputable section
namespace SparseEdge.Walks
open SingularValues

variable {n j : ℕ}
private abbrev Path (n j : ℕ) := Fin (j+2) → Fin n

private lemma source (v : Path n j) (a : Fin n) (h : a ∉ (edges v).image Prod.snd) :
    (a ∈ vertices v → v 0 = a) ∧ ∀ e : Fin n × Fin n, e.1 = a →
      uses v e = if edge v 0 = e then 1 else 0 := by
  have t (i : Fin (j+2)) (hi : v i = a) : i = 0 := by
    cases i using Fin.cases with
    | zero => rfl
    | succ l => exact (h (mem_image.2 ⟨edge v l, mem_image_of_mem _ (mem_univ l), hi⟩)).elim
  constructor
  · intro ha
    obtain ⟨i, -, hi⟩ := mem_image.1 ha
    rwa [t i hi] at hi
  · intro e he
    have eq : ({i | edge v i = e} : Finset (Fin (j+1))) = ({0} : Finset (Fin (j+1))).filter (fun i => edge v i = e) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h => ⟨Fin.castSucc_injective _ ((t i.castSucc ((congrArg Prod.fst h).trans he)).trans
        Fin.castSucc_zero.symm), h⟩, And.right⟩
    rw [uses, eq]; simp [filter_singleton]; split <;> simp

private lemma four_card (v w x y : Path n j)
    (h : ∀ e, uses v e+uses w e+uses x e+uses y e ≠ 1) :
    #(vertices v ∪ vertices w ∪ vertices x ∪ vertices y) ≤ #(edges v ∪ edges w ∪ edges x ∪ edges y)+2 := by
  let V := vertices v ∪ vertices w ∪ vertices x ∪ vertices y
  let E := edges v ∪ edges w ∪ edges x ∪ edges y
  let S := V \ E.image Prod.snd
  have b (a) (ha : a ∈ S) :
      2 ≤ (if v 0 = a then 1 else 0)+(if w 0 = a then 1 else 0)+
        (if x 0 = a then 1 else 0)+(if y 0 = a then 1 else 0) := by
    simp only [S, V, E, Finset.mem_sdiff, image_union, Finset.mem_union, not_or] at ha
    obtain ⟨hv, tv⟩ := source v a ha.2.1.1.1
    obtain ⟨hw, tw⟩ := source w a ha.2.1.1.2
    obtain ⟨hx, tx⟩ := source x a ha.2.1.2
    obtain ⟨hy, ty⟩ := source y a ha.2.2
    have one (e : Fin n × Fin n) (he : e.1 = a) :
        (if edge v 0 = e then 1 else 0)+(if edge w 0 = e then 1 else 0)+
        (if edge x 0 = e then 1 else 0)+(if edge y 0 = e then 1 else 0) ≠ 1 := by
      simpa only [tv e he, tw e he, tx e he, ty e he] using h e
    have fst (z : Path n j) : (edge z 0).1 = z 0 := rfl
    rcases ha.1 with ((ha|ha)|ha)|ha
    · have := one _ ((fst v).trans (hv ha)); grind
    · have := one _ ((fst w).trans (hw ha)); grind
    · have := one _ ((fst x).trans (hx ha)); grind
    · have := one _ ((fst y).trans (hy ha)); grind
  have c := sum_le_sum b
  simp only [sum_add_distrib, sum_ite_eq, sum_const, smul_eq_mul] at c
  have s : #S ≤ 2 := by split_ifs at c <;> omega
  have u : V ⊆ S ∪ E.image Prod.snd := by unfold S; rw [sdiff_union_self_eq_union]; exact subset_union_left
  change #V ≤ #E+2
  exact (card_le_card u).trans ((card_union_le _ _).trans (by have := card_image_le (f := Prod.snd) (s := E); omega))

private lemma four_term (v w x y : Path n j) {C : ℝ} (hc : 1 ≤ C)
    (p : unitInterval) (hp : 2*(p:ℝ) ≤ C/n) (hn : 0 < n) :
    ∫ A, weight (centered p A) v*weight (centered p A) w*weight (centered p A) x*weight (centered p A) y
      ∂bernoulliMatrix n p ≤ C^(4*(j+1))*n^2*(n:ℝ)⁻¹^#(vertices v ∪ vertices w ∪ vertices x ∪ vertices y) := by
  let E := edges v ∪ edges w ∪ edges x ∪ edges y
  let m := fun e => uses v e+uses w e+uses x e+uses y e
  have z (e) : m e = 0 ↔ e ∉ E := by simp only [m, E, Nat.add_eq_zero_iff, uses_eq_zero, mem_union, not_or]
  simp only [weight_eq, ← prod_mul_distrib, ← pow_add, mean_monomial]
  have c0 : 0 < C := by linarith
  by_cases h : ∀ e, m e ≠ 1
  · have a (u : Path n j) : #(edges u) ≤ j+1 := card_image_le.trans (by simp)
    have b : #E ≤ 4*(j+1) := by
      unfold E
      have := card_union_le (edges v) (edges w)
      have := card_union_le (edges v ∪ edges w) (edges x)
      have := card_union_le (edges v ∪ edges w ∪ edges x) (edges y)
      linarith [a v, a w, a x, a y]
    have b1 : (n:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
    refine (le_abs_self _).trans ?_
    rw [abs_prod, ← prod_subset (subset_univ E) fun e _ he => by
      change |entry p (m e)| = 1; rw [(z e).2 he, entry_zero, abs_one]]
    calc _ ≤ ∏ _ ∈ E, C*(n:ℝ)⁻¹ := prod_le_prod₀ (fun _ _ => abs_nonneg _) fun e he =>
            (entry_le p (mt (z e).1 (not_not.2 he))).trans (by rwa [← div_eq_mul_inv])
      _ = C^#E*n^2*(n:ℝ)⁻¹^(#E+2) := by rw [prod_const, mul_pow, pow_add]; field_simp
      _ ≤ _ := mul_le_mul (by gcongr) (pow_le_pow_of_le_one (by positivity) b1 (four_card v w x y h))
        (by positivity) (by positivity)
  · push Not at h
    obtain ⟨e,he⟩ := h
    rw [prod_eq_zero (mem_univ e) (by change entry p (m e) = 0; rw [he, entry_one])]
    positivity

private lemma quad_sum (hn : 0 < n) (j : ℕ) :
    ∑ v : Path n j, ∑ w : Path n j, ∑ x : Path n j, ∑ y : Path n j,
      (n:ℝ)⁻¹^#(vertices v ∪ vertices w ∪ vertices x ∪ vertices y) ≤
        ((4*(j+2:ℕ):ℕ)+1:ℝ)^(4*(j+2)) := by
  let r := (n:ℝ)⁻¹
  let K := 4*(j+2)
  have a (v : Path n j) : #(vertices v) ≤ j+2 := card_image_le.trans (by simp)
  have s := sum_vertices_le (n := n) (r := r) (K := K) (by positivity) (by unfold r; rw [mul_inv_cancel₀ (by positivity)]) (j+2)
  have t (v w x : Path n j) := s (vertices v ∪ vertices w ∪ vertices x) (by
    unfold K
    linarith [a v, a w, a x, card_union_le (vertices v) (vertices w),
      card_union_le (vertices v ∪ vertices w) (vertices x)])
  have u (v w : Path n j) := s (vertices v ∪ vertices w) (by
    unfold K; linarith [a v, a w, card_union_le (vertices v) (vertices w)])
  refine (sum_le_sum fun v _ => sum_le_sum fun w _ => sum_le_sum fun x _ => t v w x).trans ?_
  simp only [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => sum_le_sum fun w _ => u v w) (by positivity)).trans ?_
  simp only [← mul_sum]
  have b := sum_vertices (n := n) (r := r) (by positivity) (by unfold r; rw [mul_inv_cancel₀ (by positivity)]) (j+2) (j+2)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (by positivity)) (by positivity)).trans ?_
  have e : ((j+2:ℕ):ℝ)+(j+2:ℕ)+1 ≤ (K:ℝ)+1 := by unfold K; push_cast; linarith
  calc _ ≤ ((K:ℝ)+1)^(j+2)*(((K:ℝ)+1)^(j+2)*((K:ℝ)+1)^(j+2+(j+2))) := by gcongr
    _ = _ := by rw [← pow_add, ← pow_add]; unfold K; congr 1; omega

private lemma expand_fourth {α Ω : Type*} [Fintype α] [MeasurableSpace Ω] [Finite Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → α → ℝ) :
    ∫ z, (∑ i, f z i)^4 ∂μ = ∑ v, ∑ w, ∑ x, ∑ y, ∫ z, f z v*f z w*f z x*f z y ∂μ := by
  simp only [← FiniteMean.sum, ← mul_sum, ← sum_mul]
  simp only [show ∀ b : ℝ, b^4 = b*b*b*b by intro b; ring]

/-- The fourth moment before normalization is at most a constant times n². -/
theorem total_fourth {C : ℝ} (hc : 1 ≤ C) (p : unitInterval) (hp : 2*(p:ℝ) ≤ C/n) (hn : 0 < n) (j : ℕ) :
    ∫ A, total (centered p A^(j+1))^4 ∂bernoulliMatrix n p ≤
      C^(4*(j+1))*n^2*((4*(j+2:ℕ):ℕ)+1:ℝ)^(4*(j+2)) := by
  have c0 : 0 < C := by linarith
  simp only [total_pow]
  rw [expand_fourth _ (fun A v => weight (centered p A) v)]
  refine (sum_le_sum fun v _ => sum_le_sum fun w _ => sum_le_sum fun x _ => sum_le_sum fun y _ =>
    four_term v w x y hc p hp hn).trans ?_
  simp only [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact quad_sum hn j

variable {d : ℝ}

/-- Uniform fourth moments for each fixed walk length. -/
theorem walkTerm_fourth (hd : 1 < d) (j : ℕ) : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
    ∫ A, walkTerm d j ⟨n,A⟩^4 ∂bernoulliMatrix n (edgeProb d.toNNReal n) ≤ C := by
  let B := ((4*(j+2:ℕ):ℕ)+1:ℝ)^(4*(j+2))
  refine ⟨(2*d)^(4*(j+1))*B/(d^(j+1))^4, ?_⟩
  have d0 : 0 < d := by linarith
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop d, eventually_gt_atTop 0] with n hn hn0
  let p := edgeProb d.toNNReal n
  have ep : (p:ℝ) = d/n := edgeProb_eq d0 hn
  have h := total_fourth (C := 2*d) (by linarith) p (by rw [ep, mul_div_assoc]) hn0 j
  simp only [walkTerm, walkMean, ← ep, mul_pow, div_pow, integral_const_mul, integral_div]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h (by positivity)) (by positivity)).trans_eq ?_
  rw [show √(n:ℝ)^4 = (n:ℝ)^2 by rw [show 4 = 2*2 by rfl, pow_mul, Real.sq_sqrt (by positivity)]]
  unfold B
  field_simp; rw [mul_pow]

private lemma simple_centered (p : unitInterval) (j : ℕ) :
    ∫ A : Sample n, simpleTotal p (j+1) A ∂bernoulliMatrix n p = 0 := by
  simp only [simpleTotal, weight_eq]
  rw [FiniteMean.sum]
  refine sum_eq_zero fun v hv => ?_
  rw [mean_monomial]
  have h := uses_le_one (mem_filter.1 hv).2 (edge v 0)
  have ne : uses v (edge v 0) ≠ 0 := fun eq => uses_eq_zero.1 eq (mem_image_of_mem _ (mem_univ _))
  exact prod_eq_zero (mem_univ (edge v 0)) (by rw [show uses v (edge v 0) = 1 by omega, entry_one])

/-- Only walks returning to a vertex contribute to the mean. -/
theorem walkMean_centered (hd : 1 < d) {q : ℕ → unitInterval}
    (hq : Tendsto (fun n : ℕ => (n:ℝ)*q n) atTop (𝓝 d)) (j : ℕ) : Tendsto (fun n =>
    ∫ A, √n*walkMean d (q n) (j+1) A ∂bernoulliMatrix n (q n)) atTop (𝓝 0) := by
  let B := (2*(d+1))^(2*(j+1))*(2*(j+1:ℕ)+3:ℝ)^(2*(j+1)+2)
  have d0 : 0 < d := by linarith
  refine squeeze_zero_norm' ?_ (sqrt_atTop.const_div_atTop ((1+B)/d^(j+1)))
  filter_upwards [hq.eventually_le_const (lt_add_one d), eventually_gt_atTop 0] with n hn hn0
  let p := q n
  have ep : 2*(p:ℝ) ≤ 2*(d+1)/n := by
    rw [le_div_iff₀ (by positivity : (0:ℝ) < n)]
    unfold p
    linarith
  have h := returning_second_moment (C := 2*(d+1)) (by linarith) p ep hn0 (j+1)
  have b : |∫ A, returning p (j+1) A ∂bernoulliMatrix n p| ≤ 1+B := by
    have a (A : Sample n) : |returning p (j+1) A| ≤ 1+returning p (j+1) A^2 := by
      generalize returning p (j+1) A = x
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x-1), sq_nonneg (x+1)]
    integrate a
    exact add_le_add le_rfl h
  change |∫ A, √n*walkMean d p (j+1) A ∂bernoulliMatrix n p| ≤ _
  simp only [walkMean, total_split, integral_const_mul, integral_div, FiniteMean.add,
    simple_centered, zero_add, abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_pos (show 0 < (n:ℝ)*d^(j+1) by positivity)]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right b (show 0 ≤ (n:ℝ)*d^(j+1) by positivity)) (Real.sqrt_nonneg _)).trans_eq ?_
  field_simp
  rw [Real.sq_sqrt (by positivity), mul_comm]

/-- In particular, the unthinned coordinates have vanishing means. -/
theorem walkTerm_centered (hd : 1 < d) (j : ℕ) : Tendsto (fun n =>
    ∫ A, walkTerm d j ⟨n,A⟩ ∂bernoulliMatrix n (edgeProb d.toNNReal n)) atTop (𝓝 0) := by
  have hd0 : 0 < d := by linarith
  refine (walkMean_centered hd (edgeProb_degree hd0) j).congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop d] with n hn
  simp only [walkTerm, edgeProb_eq hd0 hn]

end SparseEdge.Walks
