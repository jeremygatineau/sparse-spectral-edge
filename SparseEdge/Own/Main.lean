module

public import SparseEdge.Own.Joint
public import SparseEdge.Own.Points

@[expose] public section


/-! # The eigenvalues at the edge, measured from the radius of the graph itself

Let ρ(A) be the Perron root of the directed graph and P_n = √n(ρ(A)/d-1). Near finitely many points v_r of the
unit circle, no two equal or complex conjugate, consider the points √(n/c) v̄_r (λ_j(A/√d) - √(ρ(A)/d) v_r)
(`ownPoints`). The point v_r is replaced by the point at the same angle on the circle of radius √(ρ(A)/d).

`own_universality`: if the points of Gaussian matrices converge in law to point processes E_r (`EdgeLimit`), then P_n, the
number of edges H_n and the points converge jointly in law to P, H and to the points of the E_r. The pair (P, H) and the
E_r are independent, and the points are not moved.

By `joint_universality` the points measured from 1 are moved by P/(2√c), with the limit P of P_n. The change of the
origin moves them back by about a_n = P_n/(2√c). This is the continuous mapping theorem for the translation of a point
process by a random number. In terms of test functions, let h_b be a partition of unity with h_b(a) = 0 for |a-b| > δ. Then

    Σ_x f(x-a_n) ≈ Σ_b h_b(a_n) Σ_x f(x-b),

and the right side is a continuous function of a_n and of finitely many sums with fixed translations b. The error is small
with δ, for the graph since the number of points in a disk is tight, and in the limit for each configuration. -/
open MeasureTheory ProbabilityTheory Filter Topology Metric
open scoped NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Own
open MicroLaw MicroLaw.Closing Walks Assembly Eigen Perron

/-- A weighted average of numbers close to w is close to w. -/
lemma average_close {ι : Type*} {t : Finset ι} {h u : ι → ℝ} {w η : ℝ} (h0 : ∀ b ∈ t, 0 ≤ h b) (h1 : ∑ b ∈ t, h b = 1)
    (near : ∀ b ∈ t, h b ≠ 0 → |u b-w| ≤ η) : |∑ b ∈ t, h b*u b-w| ≤ η := by
  have e : ∑ b ∈ t, h b*u b-w = ∑ b ∈ t, h b*(u b-w) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, one_mul]
  rw [e]
  calc _ ≤ ∑ b ∈ t, h b*η := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b hb => by
        rw [abs_mul, abs_of_nonneg (h0 b hb)]
        rcases eq_or_ne (h b) 0 with c | c
        · rw [c, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (near b hb c) (h0 b hb))
    _ = η := by rw [← Finset.sum_mul, h1, one_mul]

/-- A rotation and a real translation, restricted to the common support disk. -/
lemma rotated_close {f χ : ℂ → ℝ} {Λ : ℝ≥0} (hf : LipschitzWith Λ f) {ρ K : ℝ}
    (ρ0 : 0 ≤ ρ) (hρ : tsupport f ⊆ closedBall 0 ρ)
    (χ0 : ∀ x, 0 ≤ χ x) (χ1 : ∀ x, ‖x‖ ≤ 2*(ρ+K) → χ x = 1)
    {θ : ℂ} {a b δ : ℝ} (hθ : ‖θ‖ = 1) (ha : |a| ≤ K) (hb : |b| ≤ K)
    (h1 : ‖θ-1‖ ≤ δ) (h2 : |a-b| ≤ δ) (X : Multiset ℂ) :
    |statistic (fun x => f (x-a)) X-statistic (fun x => f (θ*x-b)) X| ≤
      Λ*(δ*(2*(ρ+K)+1))*statistic χ X := by
  have δ0 := (norm_nonneg _).trans h1
  have K0 := (abs_nonneg a).trans ha
  have far {y : ℂ} {c : ℝ} (hc : |c| ≤ K) (hy : 2*(ρ+K) < ‖y‖) : f (y-c) = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun h => ?_
    have t := norm_sub_norm_le y (c:ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at t
    linarith [mem_closedBall_zero_iff.1 (hρ h)]
  refine statistic_sub_le (fun x => ?_) X
  rcases le_or_gt ‖x‖ (2*(ρ+K)) with hx | hx
  · rw [χ1 x hx, mul_one]
    have l := hf.dist_le_mul (x-a) (θ*x-b)
    rw [Real.dist_eq, dist_eq_norm, norm_sub_rev] at l
    refine l.trans (mul_le_mul_of_nonneg_left ?_ Λ.2)
    rw [show θ*x-b-(x-a) = (θ-1)*x+((a-b : ℝ):ℂ) by push_cast; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    linarith [mul_le_mul h1 hx (norm_nonneg x) δ0]
  · rw [far ha hx, far hb (by rw [norm_mul, hθ, one_mul]; exact hx), sub_zero, abs_zero]
    have := χ0 x
    positivity

/-- A single list of tests can use either center, including both for one direction. -/
def centerPoints (d : ℝ) (z : ℂ) (own : Bool) {n : ℕ} (A : Sample n) : Multiset ℂ :=
  if own then ownPoints d z A else graphPoints d z A

lemma center_statistic (d : ℝ) {v z : ℂ} (hv : ‖v‖ = 1) (hz : ‖z‖ = 1)
    (b : Bool) {n : ℕ} (A : Sample n) (f : ℂ → ℝ) :
    statistic f (centerPoints d z b A) =
      statistic (fun x => f (conj z*v*x-((if b then ownShift d A else 0 : ℝ):ℂ))) (orientedPoints d v z A) := by
  have one : v*conj v = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hv]; norm_num
  have eq (g : ℂ → ℝ) : statistic g (graphPoints d z A) =
      statistic (fun x => g (conj z*v*x)) (orientedPoints d v z A) := by
    rw [graphPoints, orientedPoints, statistic_map, statistic_map]
    congr 1
    funext x
    congr 1
    linear_combination -((√(n/(d/(d-1))) : ℝ):ℂ)*conj z*(x-z)*one
  cases b <;> simp only [centerPoints, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_zero, sub_zero, statistic_own _ hz] <;>
    exact eq _

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {d : ℝ≥0} (hd : 1 < (d:ℝ)) {v : Γ → ℂ} (hv : ∀ r, ‖v r‖ = 1)
  (distinct : ∀ r s, r ≠ s → v r ≠ v s ∧ v r ≠ conj (v s))
  (z : ℕ → Γ → ℂ) (hz : ∀ n r, ‖z n r‖ = 1)
  (lim : ∀ r, Tendsto (fun n => z n r) atTop (𝓝 (v r))) (real : ∀ r, (v r).im = 0 → ∀ n, (z n r).im = 0)
include hd hv distinct hz lim real

/-- `joint_universality` for any finite family of test functions. -/
lemma joint_family {Ω : Γ → Type*} [∀ r, MeasurableSpace (Ω r)] {P : ∀ r, Measure (Ω r)}
    [∀ r, IsProbabilityMeasure (P r)] {E : ∀ r, Ω r → Measure ℂ} (mE : ∀ r, Measurable (E r))
    (fE : ∀ r ω, IsLocallyFiniteMeasure (E r ω)) (edge : ∀ r, EdgeLimit (symmetry (v r)) (P r) (E r))
    {ι : Type} [Fintype ι] (r : ι → Γ) (f : ι → ℂ → ℝ) (tf : ∀ i, Test (f i)) :
    TendstoInDistribution
      (fun n A => ((perron d A, graphScore d n A), fun i => statistic (f i) (orientedPoints d (v (r i)) (z n (r i)) A))) atTop
      (fun x : (ℝ × ℝ) × ∀ r, Ω r => (x.1, fun i => ∫ y, f i (y+(x.1.1/(2*√((d:ℝ)/(d-1))) : ℝ)) ∂E (r i) (x.2 (r i))))
      (graphLaw d) ((gaussPair (1/((d:ℝ)-1)) (1/√(d:ℝ))).prod (Measure.pi P)) := by
  let e := Fintype.equivFin ι
  let J (r : Γ) (f : ℂ → ℝ) (x : (ℝ × ℝ) × ∀ r, Ω r) : ℝ := ∫ y, f (y+(x.1.1/(2*√((d:ℝ)/(d-1))) : ℝ)) ∂E r (x.2 r)
  have h := (joint_universality hd hv distinct z hz lim real mE fE edge (fun j => r (e.symm j)) _ fun j => tf (e.symm j)).continuous_comp
    (g := fun y : (ℝ × ℝ) × (Fin (Fintype.card ι) → ℝ) => (y.1, fun i => y.2 (e i))) (by fun_prop)
  have h : TendstoInDistribution (fun n A => ((perron d A, graphScore d n A), fun i =>
      statistic (f (e.symm (e i))) (orientedPoints d (v (r (e.symm (e i)))) (z n (r (e.symm (e i)))) A))) atTop
      (fun x => (x.1, fun i => J (r (e.symm (e i))) (f (e.symm (e i))) x)) (graphLaw d) _ := h
  simpa only [e.symm_apply_apply] using h

/-- **Each graph measured from its own radius**, relative to the edge limits of Gaussian
matrices. Let E_r be point processes, given by their counting measures on probability spaces (Ω_r, P_r), which
are the edge limits of real (v_r = ±1) or circular matrices of even size. Then P_n = √n(ρ(A)/d-1), the number of edges H_n
and the points √(n/c) v̄_r (λ_j(A/√d) - √(ρ(A)/d) v_r) converge jointly in law to P, H and to the points of the E_r. Here
x = ((P, H), ω), so the pair (P, H) and the E_r are independent, and the points are not moved. -/
theorem centers_universality {Ω : Γ → Type*} [∀ r, MeasurableSpace (Ω r)] {P : ∀ r, Measure (Ω r)}
    [∀ r, IsProbabilityMeasure (P r)] {E : ∀ r, Ω r → Measure ℂ} (mE : ∀ r, Measurable (E r))
    (fE : ∀ r ω, IsLocallyFiniteMeasure (E r ω)) (edge : ∀ r, EdgeLimit (symmetry (v r)) (P r) (E r))
    {k : ℕ} (center : Fin k → Bool) (r : Fin k → Γ) (f : Fin k → ℂ → ℝ) (tf : ∀ i, Test (f i)) :
    TendstoInDistribution
      (fun n A => ((perron d A, graphScore d n A), fun i => statistic (f i) (centerPoints d (z n (r i)) (center i) A))) atTop
      (fun x : (ℝ × ℝ) × ∀ r, Ω r => (x.1, fun i => ∫ y, f i (y+((if center i then 0 else x.1.1/(2*√((d:ℝ)/(d-1))) : ℝ):ℂ)) ∂E (r i) (x.2 (r i)))) (graphLaw d)
      ((gaussPair (1/((d:ℝ)-1)) (1/√(d:ℝ))).prod (Measure.pi P)) := by
  set s := 2*√((d:ℝ)/(d-1))
  set Q := (gaussPair (1/((d:ℝ)-1)) (1/√(d:ℝ))).prod (Measure.pi P)
  have s1 : 1 ≤ s := by
    have : 1 ≤ √((d:ℝ)/(d-1)) := Real.one_le_sqrt.2 ((one_le_div (by linarith)).2 (by linarith))
    simp only [s]; linarith
  -- the joint law with the points measured from 1, for any finite family of test functions
  have joint {ι : Type} [Fintype ι] (r : ι → Γ) (g : ι → ℂ → ℝ) (tg : ∀ i, Test (g i)) :=
    joint_family hd hv distinct z hz lim real mE fE edge r g tg
  -- the partitions of unity on [-K,K] with δ = 1/(K+1)
  choose t h ht ch h0 h1 h2 h3 using fun K : ℕ => exists_hats (E := ℝ) K (Nat.one_div_pos_of_nat (α := ℝ) (n := K))
  have one {K : ℕ} {a : ℝ} (ha : |a| ≤ K) : ∑ b : t K, h K b a = 1 :=
    (Finset.sum_coe_sort (t K) fun b => h K b a).trans (h2 K a (mem_closedBall_zero_iff.2 ha))
  have near {K : ℕ} {a b : ℝ} (c : h K b a ≠ 0) : |b-a| ≤ 1/(K+1) := by
    by_contra o; exact c (h3 K b a (by rw [Real.dist_eq]; exact not_le.1 o))
  let own (n : ℕ) (A : Sample n) (i : Fin k) : ℝ := statistic (f i) (centerPoints d (z n (r i)) (center i) A)
  let I (x : (ℝ × ℝ) × ∀ r, Ω r) (i : Fin k) : ℝ := ∫ y, f i (y+((if center i then 0 else x.1.1/(2*√((d:ℝ)/(d-1))) : ℝ):ℂ)) ∂E (r i) (x.2 (r i))
  let W (K n : ℕ) (A : Sample n) (i : Fin k) : ℝ :=
    ∑ b : t K, h K b (perron d A/s)*statistic (fun x => f i (x-((if center i then (b:ℝ) else 0 : ℝ):ℂ))) (orientedPoints d (v (r i)) (z n (r i)) A)
  let V (K : ℕ) (x : (ℝ × ℝ) × ∀ r, Ω r) (i : Fin k) : ℝ :=
    ∑ b : t K, h K b (x.1.1/s)*∫ y, f i (y+(x.1.1/s : ℝ)-((if center i then (b:ℝ) else 0 : ℝ):ℂ)) ∂E (r i) (x.2 (r i))
  have tb (i) (b : ℝ) : Test fun x => f i (x-b) := by
    simpa [sub_eq_add_neg] using (tf i).affine one_ne_zero (-(b:ℂ))
  have mI : Measurable I := Measurable.of_eval fun i =>
    (measurable_translate (mE (r i)) (fE (r i)) (tf i)).comp
      (f := fun x : (ℝ × ℝ) × ∀ r, Ω r => (if center i then (0:ℝ) else x.1.1/s, x.2 (r i)))
      (by cases center i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop)
  -- the limit for a fixed partition
  have fixed (K : ℕ) : TendstoInDistribution (fun n A => ((perron d A, graphScore d n A), W K n A)) atTop
      (fun x => (x.1, V K x)) (graphLaw d) Q := by
    have c (b : t K) : Continuous fun y : (ℝ × ℝ) × (Fin k × t K → ℝ) => h K b (y.1.1/s) :=
      (ch K b).comp (by fun_prop)
    exact (joint (ι := Fin k × t K) (fun j => r j.1) (fun j x => f j.1 (x-((if center j.1 then (j.2:ℝ) else 0 : ℝ):ℂ))) fun j => tb j.1 (if center j.1 then (j.2:ℝ) else 0)).continuous_comp
      (g := fun y : (ℝ × ℝ) × (Fin k × t K → ℝ) => (y.1, fun i => ∑ b : t K, h K b (y.1.1/s)*y.2 (i, b))) (by fun_prop)
  -- the limit of fine partitions
  have fine (x : (ℝ × ℝ) × ∀ r, Ω r) : Tendsto (fun K => (x.1, V K x)) atTop (𝓝 (x.1, I x)) := by
    refine tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.2 fun i => Metric.tendsto_nhds.2 fun ε hε => ?_)
    let a : ℝ := if center i then 0 else x.1.1/s
    obtain ⟨δ, δ0, hδ⟩ := Metric.continuousAt_iff.1
      ((continuous_translate (fE (r i)) (tf i) (x.2 (r i))).continuousAt (x := a)) (ε/2) (half_pos hε)
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const δ0,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop |x.1.1/s|] with K hK hx
    rw [Real.dist_eq]
    refine (average_close (fun (b : t K) _ => h0 K b _) (one hx) fun b _ c => ?_).trans_lt
      (half_lt_self hε)
    have c := @hδ (x.1.1/s-(if center i then (b:ℝ) else 0)) (by
      unfold a
      split_ifs
      · rw [dist_zero_right, Real.norm_eq_abs, abs_sub_comm]; exact (near c).trans_lt hK
      · simpa using δ0)
    simp only [Real.dist_eq, Complex.ofReal_sub, ← add_sub_assoc] at c
    exact c.le
  -- constants of the test functions
  choose Λ' hΛ' using fun i =>
    ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) (tf i).compact (tf i).smooth (by simp)
  choose R' hR' using fun i => (tf i).compact.isBounded.subset_closedBall 0
  set Λ := ∑ i, Λ' i
  have hΛ (i) : LipschitzWith Λ (f i) := (hΛ' i).weaken (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i))
  set ρ := ∑ i, |R' i|
  have ρ0 : 0 ≤ ρ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hρ (i) : tsupport (f i) ⊆ closedBall 0 ρ := (hR' i).trans (closedBall_subset_closedBall
    ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |R' i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))))
  refine ⟨fun n => Measurable.of_discrete.aemeasurable, (measurable_fst.prodMk mI).aemeasurable,
    tendsto_iff_forall_lipschitz_integral_tendsto.2 ?_⟩
  rintro F₀ ⟨C, hC⟩ ⟨L, hL⟩
  let F : (ℝ × ℝ) × (Fin k → ℝ) →ᵇ ℝ := ⟨⟨F₀, hL.continuous⟩, C, hC⟩
  change Tendsto (fun n => ∫ y, F y ∂(graphLaw d n).map _) atTop (𝓝 (∫ y, F y ∂Q.map _))
  rw [integral_map (measurable_fst.prodMk mI).aemeasurable F.continuous.measurable.aestronglyMeasurable]
  refine Tendsto.congr (f₁ := fun n => ∫ A, F ((perron d A, graphScore d n A), own n A) ∂graphLaw d n) (fun n =>
    (integral_map Measurable.of_discrete.aemeasurable F.continuous.measurable.aestronglyMeasurable).symm) ?_
  have limV : Tendsto (fun K => ∫ x, F (x.1, V K x) ∂Q) atTop (𝓝 (∫ x, F (x.1, I x) ∂Q)) :=
    tendsto_integral_of_dominated_convergence (fun _ => ‖F‖)
      (fun K => F.continuous.measurable.comp_aemeasurable (fixed K).aemeasurable_limit |>.aestronglyMeasurable)
      (integrable_const _) (fun K => .of_forall fun x => F.norm_coe_le_norm _)
      (.of_forall fun x => (F.continuous.tendsto _).comp (fine x))
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have L0 := L.2
  have Λ0 := Λ.2
  set q := ε/(16*(‖F‖+1))
  have q0 : 0 < q := by positivity
  have Fq : 2*‖F‖*(q+q) ≤ ε/4 := by
    have : 2*(‖F‖+1)*(q+q) = ε/4 := by simp only [q]; field_simp; norm_num
    nlinarith
  -- P_n and the number of points in a disk are tight
  have tight {ι : Type} [Fintype ι] (r : ι → Γ) (g : ι → ℂ → ℝ) (tg : ∀ i, Test (g i)) : ∃ K₀, 0 ≤ K₀ ∧ ∀ n,
      (graphLaw d n).real {A | ¬(|perron d A| ≤ K₀ ∧ ∀ i, statistic (g i) (orientedPoints d (v (r i)) (z n (r i)) A) ≤ K₀)} ≤ q := by
    obtain ⟨S, hS, tS⟩ := tight_of_law (joint r g tg) q0
    obtain ⟨K₀, b⟩ := hS.isBounded.exists_norm_le
    refine ⟨|K₀|, abs_nonneg _, fun n => (measureReal_mono (s₂ := {A | ((perron d A, graphScore d n A),
      fun i => statistic (g i) (orientedPoints d (v (r i)) (z n (r i)) A)) ∉ S}) fun A hA hs => ?_).trans (tS n)⟩
    refine (hA : ¬_) ?_
    have b := (b _ hs).trans (le_abs_self _)
    exact ⟨((norm_fst_le _).trans (norm_fst_le _)).trans b,
      fun i => (le_abs_self _).trans ((norm_le_pi_norm _ i).trans ((norm_snd_le _).trans b))⟩
  obtain ⟨K₀, K0, tK⟩ := tight r f tf
  obtain ⟨χ, tχ, χ0, χ1⟩ := exists_plateau (2*(ρ+(K₀+1)))
  obtain ⟨C₀, C0, tC⟩ := tight r (fun _ => χ) fun _ => tχ
  set D := Λ*(2*(2*(ρ+(K₀+1))+1))*C₀
  have small : Tendsto (fun K : ℕ => L*(D*(1/((K:ℝ)+1)))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul D).const_mul (L:ℝ)
  obtain ⟨K, nV, nK, nL⟩ := ((Metric.tendsto_nhds.1 limV (ε/4) (by positivity)).and
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop K₀).and
      (small.eventually_le_const (by positivity : 0 < ε/8)))).exists
  have δ0 : (0:ℝ) < 1/(K+1) := Nat.one_div_pos_of_nat
  have δ1 : 1/((K:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [K.cast_nonneg (α := ℝ)])
  have limW := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ (fixed K).forall_aemeasurable
    (fixed K).aemeasurable_limit).1 (fixed K) F
  have origin : Tendsto (fun n : ℕ => K₀^2/(2*√n)) atTop (𝓝 0) := (Tendsto.const_mul_atTop two_pos
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_div_atTop _
  have turn (r : Γ) : Tendsto (fun n => conj (z n r)*v r) atTop (𝓝 1) := by
    have t := ((Complex.continuous_conj.tendsto _).comp (lim r)).mul_const (v r)
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hv, one_pow, Complex.ofReal_one] at t
    exact t
  filter_upwards [eventually_all.2 fun r => (tendsto_iff_norm_sub_tendsto_zero.1 (turn r)).eventually_le_const δ0,
    Metric.tendsto_nhds.1 limW (ε/4) (by positivity), origin.eventually_le_const δ0,
    eventually_gt_atTop 0] with n nt nW no hn
  -- the graph for this partition
  have x := mean_close (P := graphLaw d n) (X := fun A => F ((perron d A, graphScore d n A), own n A))
    (Y := fun A => F ((perron d A, graphScore d n A), W K n A)) .of_discrete .of_discrete (B := ‖F‖)
    (δ := L*(D*(1/((K:ℝ)+1)))) (by positivity) (fun A => F.norm_coe_le_norm _) (fun A => F.norm_coe_le_norm _)
    (s := {A | ¬(|perron d A| ≤ K₀ ∧ ∀ i, statistic (f i) (orientedPoints d (v (r i)) (z n (r i)) A) ≤ K₀)} ∪
      {A | ¬(|perron d A| ≤ C₀ ∧ ∀ i, statistic χ (orientedPoints d (v (r i)) (z n (r i)) A) ≤ C₀)}) fun A hA => by
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hA
    obtain ⟨⟨hP, -⟩, -, hC⟩ := hA
    have hp : |perron d A/s| ≤ K₀ := by
      rw [abs_div, abs_of_pos (by linarith : 0 < s)]; exact (div_le_self (abs_nonneg _) s1).trans hP
    have ho : |ownShift d A-perron d A/s| ≤ 1/((K:ℝ)+1) := by
      refine (ownShift_close hd hn A).trans (le_trans ?_ no)
      have : perron d A^2 ≤ K₀^2 := by rw [← sq_abs (perron d A)]; gcongr
      gcongr
    have l := hL.dist_le_mul ((perron d A, graphScore d n A), own n A) ((perron d A, graphScore d n A), W K n A)
    rw [Real.dist_eq, Prod.dist_eq, dist_self, max_eq_right dist_nonneg] at l
    refine l.trans (mul_le_mul_of_nonneg_left ((dist_pi_le_iff (by positivity)).2 fun i => ?_) L0)
    rw [dist_comm, Real.dist_eq]
    refine average_close (fun (b : t K) _ => h0 K b _) (one (hp.trans nK)) fun b _ c => ?_
    have hb := near c
    have b1 := abs_sub_abs_le_abs_sub (b:ℝ) (perron d A/s)
    have o1 := abs_sub_abs_le_abs_sub (ownShift d A) (perron d A/s)
    have close := rotated_close (θ := conj (z n (r i))*v (r i))
      (a := if center i then (b:ℝ) else 0) (b := if center i then ownShift d A else 0)
      (δ := 2*(1/((K:ℝ)+1))) (hΛ i) ρ0 (hρ i) χ0 χ1
      (by rw [norm_mul, Complex.norm_conj, hz, hv, one_mul])
      (by split <;> first | linarith | simp only [abs_zero]; positivity)
      (by split <;> first | linarith | simp only [abs_zero]; positivity)
      ((nt _).trans (by linarith)) (by
        split
        · rw [show (b:ℝ)-ownShift d A = (b-perron d A/s)-(ownShift d A-perron d A/s) by ring]
          exact (abs_sub _ _).trans (by linarith)
        · rw [sub_self, abs_zero]; positivity) (orientedPoints d (v (r i)) (z n (r i)) A)
    simp only [own, center_statistic _ (hv (r i)) (hz n (r i))]
    refine close.trans ?_
    calc _ ≤ Λ*(2*(1/((K:ℝ)+1))*(2*(ρ+(K₀+1))+1))*C₀ := by gcongr; exact hC i
      _ = D*(1/((K:ℝ)+1)) := by simp only [D]; ring
  have x := x.trans (add_le_add nL ((mul_le_mul_of_nonneg_left ((measureReal_union_le _ _).trans
    (add_le_add (tK n) (tC n))) (by positivity)).trans Fq))
  rw [Real.dist_eq, abs_lt] at nV nW ⊢
  rw [abs_le] at x
  constructor <;> linarith [x.1, x.2, nV.1, nV.2, nW.1, nW.2]

end SparseEdge.Own
