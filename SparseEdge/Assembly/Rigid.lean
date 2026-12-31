module

public import SparseEdge.Eigen.Cap
public import SparseEdge.Assembly.Graph
public import SparseEdge.Eigen.SplitMerge
public import SparseEdge.Nearby.FirstSparse

@[expose] public section


/-! # Step 3: the error for the graph

The error ξ_κ of the graph is bounded by the first moment (`First.sparse_weight`) in terms of the integral over a disk of
E min(Y_w², k). By Step 1 this mean is asymptotically that of the second sequence, for each w (`SameCounts.merge_one`), and
there E Y'_w² ≤ A κ^(2/3), since E Y'_w³ ≤ A κ. By dominated convergence in w

    limsup_n E W min(|ξ_κ|, |ξ_κ|²) ≤ C κ^(-2/3)                                                       (`graph_rate`).

Together with Step 2 for the graph this gives all the assumptions of the comparison (`graph_input`). The second sequence
is arbitrary here. Only its counts and the bound of the third moments are used. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology Metric
open scoped NNReal ComplexConjugate BoundedContinuousFunction Real
noncomputable section
namespace SparseEdge.Assembly
open Resolvent MicroLaw MicroLaw.Closing Eigen Nearby

section general
variable {ι : Type*} {Ω Ω' : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ω' n)]
  {P : ∀ n, Measure (Ω n)} {P' : ∀ n, Measure (Ω' n)}
  [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (P' n)]
  {N N' : ℕ → Type*} [∀ n, Fintype (N n)] [∀ n, DecidableEq (N n)] [∀ n, Fintype (N' n)] [∀ n, DecidableEq (N' n)]

/-- The counts are tight if their squares are uniformly integrable under a weight which tends to one. -/
lemma tight_of_tail {Q : ∀ n, Ω n → Matrix (N n) (N n) ℂ} {l : ℕ → ℂ} {W : ∀ n, Ω n → ℝ} (mQ : ∀ n, Measurable (Q n))
    (mW : ∀ n, Measurable (W n)) (W0 : ∀ n ω, 0 ≤ W n ω) (W1 : ∀ n ω, W n ω ≤ 1)
    (one : ∀ δ > 0, Tendsto (fun n => (P n).real {ω | W n ω ≤ 1-δ}) atTop (𝓝 0))
    (tail : ∀ κ ≥ (1:ℝ), ∀ ρ : ℝ, ∀ ε > 0, ∃ k : ℝ, ∀ᶠ n in atTop, ∀ w ∈ closedBall (0:ℂ) ρ,
      ∫ ω, W n ω*max (pencilLevel κ (Q n ω) (l n) w^2-k) 0 ∂P n ≤ ε) (w : ℂ) {κ : ℝ} (hκ : 0 < κ) :
    BoundedInLaw P fun n ω => reg κ (pencil (Q n ω) (l n) w) := fun ε hε => by
  set s := max κ 1
  have s0 : 0 < s := lt_max_of_lt_left hκ
  obtain ⟨k, hk⟩ := tail s (le_max_right _ _) ‖w‖ (ε/4) (by positivity)
  refine ⟨s*√(|k|+1), ?_⟩
  filter_upwards [hk, (one (1/2) (by norm_num)).eventually (gt_mem_nhds (half_pos hε))] with n hn hw
  have m := weight_markov (P := P n) (W0 n) (fun ω => le_max_right (pencilLevel s (Q n ω) (l n) w^2-k) 0)
    (integrable_tail (mQ n) (mW n) (W0 n) (W1 n) s0 (l n) w k) one_pos
  have hn := hn w (by simp)
  refine ((measureReal_mono fun ω hω => ?_).trans m).trans (by linarith)
  have hω : s*√(|k|+1) < |reg κ (pencil (Q n ω) (l n) w)| := hω
  rw [abs_of_nonneg (reg_nonneg hκ _)] at hω
  have a := hω.trans_le (reg_mono hκ (le_max_left κ 1) (pencil (Q n ω) (l n) w))
  rw [← lt_div_iff₀' s0] at a
  have b := pow_lt_pow_left₀ a (Real.sqrt_nonneg _) two_ne_zero
  rw [Real.sq_sqrt (by positivity)] at b
  change 1 ≤ max ((reg s (pencil (Q n ω) (l n) w)/s)^2-k) 0
  exact le_max_of_le_left (by linarith [le_abs_self k])

attribute [local irreducible] reg pencil

variable [Fintype ι] {Q : ∀ n, ι → Ω n → Matrix (N n) (N n) ℂ} {Q' : ∀ n, ι → Ω' n → Matrix (N' n) (N' n) ℂ}
  {l l' : ℕ → ι → ℂ} {H : ∀ n, Ω n → ℝ} {H' : ∀ n, Ω' n → ℝ}

/-- **One count of two sequences with the same counts**: the means of bounded continuous functions merge, at each point
and each width, if the counts are tight. -/
theorem _root_.SparseEdge.Eigen.SameCounts.merge_one (same : SameCounts P P' Q Q' l l' H H')
    (mQ : ∀ n r, Measurable (Q n r)) (mQ' : ∀ n r, Measurable (Q' n r))
    (tR : ∀ r w, ∀ κ > 0, BoundedInLaw P fun n ω => reg κ (pencil (Q n r ω) (l n r) w))
    (tR' : ∀ r w, ∀ κ > 0, BoundedInLaw P' fun n ω => reg κ (pencil (Q' n r ω) (l' n r) w))
    (r : ι) (w : ℂ) {κ : ℝ} (hκ : 0 < κ) (g : ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, g (reg κ (pencil (Q n r ω) (l n r) w)) ∂P n-
      ∫ ω, g (reg κ (pencil (Q' n r ω) (l' n r) w)) ∂P' n) atTop (𝓝 0) := by
  let v : Fin 2 → ℂ := ![w, conj w]
  have closed (i : Fin 2) : ∃ j, v j = conj (v i) ∧ κ = κ := by
    fin_cases i
    · exact ⟨1, by simp [v]⟩
    · exact ⟨0, by simp [v]⟩
  have m {n} {Q : ι → Ω n → Matrix (N n) (N n) ℂ}
      (mQ : ∀ r, Measurable (Q r)) (l : ι → ℂ) :
      Measurable fun ω (q : ι × Fin 2) => reg κ (pencil (Q q.1 ω) (l q.1) (v q.2)) :=
    Measurable.of_eval fun q => (measurable_count (mQ q.1) (l q.1) (measurable_const (a := κ))).comp measurable_prodMk_right
  have m' {n} {Q : ι → Ω' n → Matrix (N' n) (N' n) ℂ}
      (mQ : ∀ r, Measurable (Q r)) (l : ι → ℂ) :
      Measurable fun ω (q : ι × Fin 2) => reg κ (pencil (Q q.1 ω) (l q.1) (v q.2)) :=
    Measurable.of_eval fun q => (measurable_count (mQ q.1) (l q.1) (measurable_const (a := κ))).comp measurable_prodMk_right
  have zero : BoundedInLaw P fun _ _ => (0:ℝ) := fun ε hε => ⟨0, .of_forall fun n => by simpa using hε.le⟩
  have zero' : BoundedInLaw P' fun _ _ => (0:ℝ) := fun ε hε => ⟨0, .of_forall fun n => by simpa using hε.le⟩
  let X (n) (ω : Ω n) (q : ι × Fin 2) : ℝ := reg κ (pencil (Q n q.1 ω) (l n q.1) (v q.2))
  let X' (n) (ω : Ω' n) (q : ι × Fin 2) : ℝ := reg κ (pencil (Q' n q.1 ω) (l' n q.1) (v q.2))
  have tests (F : (ι × Fin 2 → ℝ) → ℝ) (sF : ContDiff ℝ (⊤ : ℕ∞) F) (cF : HasCompactSupport F) (τ : ℝ) :
      Tendsto (fun n => ∫ ω, Complex.exp (τ*(0:ℝ)*Complex.I)*F (X n ω) ∂P n-
        ∫ ω, Complex.exp (τ*(0:ℝ)*Complex.I)*F (X' n ω) ∂P' n) atTop (𝓝 0) := by
    have s := same 2 v (fun _ => κ) (fun _ => hκ) closed F sF cF 0
    simp only [Complex.ofReal_zero, zero_mul, mul_zero] at s ⊢
    exact s
  exact joint_tests (P := P) (P' := P') (H := fun _ _ => 0) (H' := fun _ _ => 0) (X := X) (X' := X')
    (fun _ => measurable_const) (fun _ => measurable_const) (fun n => m (mQ n) (l n))
    (fun n => m' (mQ' n) (l' n))
    zero zero' (fun q => tR q.1 (v q.2) κ hκ) (fun q => tR' q.1 (v q.2) κ hκ) tests
    (g.compContinuous ⟨fun x => x.2 (r, 0), by fun_prop⟩)
end general

/-! ### The graph -/

/-- Third moments of order κ give second moments of order κ^(2/3). -/
lemma square_le {y κ : ℝ} (y0 : 0 ≤ y) (hκ : 0 < κ) : y^2 ≤ κ^(2/3:ℝ)+κ^(-(1/3):ℝ)*y^3 := by
  have a : 0 < κ^(1/3:ℝ) := by positivity
  have e : κ^(2/3:ℝ) = (κ^(1/3:ℝ))^2 := by rw [← Real.rpow_mul_natCast hκ.le]; norm_num
  rw [e, Real.rpow_neg hκ.le]
  generalize κ^(1/3:ℝ) = b at a
  rcases le_total y b with h | h
  · have : y^2 ≤ b^2 := by gcongr
    have : 0 ≤ b⁻¹*y^3 := by positivity
    linarith
  · have : y^2 ≤ b⁻¹*y^3 := by rw [inv_mul_eq_div, le_div_iff₀ a]; nlinarith [sq_nonneg y]
    nlinarith [sq_nonneg b]

variable {Γ : Type*} [Fintype Γ] {d : ℝ≥0} (hd : 1 < (d:ℝ)) {v : Γ → ℂ} (hv : ∀ r, ‖v r‖ = 1)
  {Ω' : ℕ → Type*} [∀ n, MeasurableSpace (Ω' n)] {P' : ∀ n, Measure (Ω' n)} [∀ n, IsProbabilityMeasure (P' n)]
  {N' : ℕ → Type*} [∀ n, Fintype (N' n)] [∀ n, DecidableEq (N' n)] {Q' : ∀ n, Γ → Ω' n → Matrix (N' n) (N' n) ℂ}
  {l' : ℕ → Γ → ℂ} {H' : ∀ n, Ω' n → ℝ} {W' : ∀ n, Γ → Ω' n → ℝ} {t' : ℕ → ℂ}
include hd hv

set_option maxHeartbeats 450000 in
/-- The weighted second moment estimate before removing the weight. -/
theorem graph_rate (z : ℕ → Γ → ℂ) (hz : ∀ n r, ‖z n r‖ = 1)
    (lim : ∀ r, Tendsto (fun n => z n r) atTop (𝓝 (v r))) (real : ∀ r, (v r).im = 0 → ∀ n, (z n r).im = 0)
    (h' : SplitInput P' Q' l' H' W' v t')
    {H : ∀ n, Sample n → ℝ} (tH : BoundedInLaw (graphLaw d) H)
    (same : SameCounts (graphLaw d) P' (fun n => graphPencil d (z n) n) Q' graphSlope l' H H')
    (third : ∀ r, ∀ ρ ≥ (0:ℝ), ∃ A : ℝ, 0 ≤ A ∧ ∀ κ ≥ (1:ℝ), ∀ᶠ n in atTop, ∀ w ∈ closedBall (0:ℂ) ρ,
      Integrable (fun ω => pencilLevel κ (Q' n r ω) (l' n r) w^3) (P' n) ∧
        ∫ ω, pencilLevel κ (Q' n r ω) (l' n r) w^3 ∂P' n ≤ A*κ) :
    ∃ W, SplitInput (graphLaw d) (fun n => graphPencil d (z n) n) graphSlope H W v (fun n => ((√n : ℝ) : ℂ)⁻¹) z ∧
      ∀ r f, Test f → ∃ C : ℝ, 0 ≤ C ∧ ∀ κ ≥ (1:ℝ), ∀ δ > 0, ∀ᶠ n in atTop,
        ∫ ω, W n r ω*min ‖splitError κ (graphPencil d (z n) n r ω) (graphSlope n r) (invShift (z n r) ((√n : ℝ) : ℂ)⁻¹) f‖
          (‖splitError κ (graphPencil d (z n) n r ω) (graphSlope n r) (invShift (z n r) ((√n : ℝ) : ℂ)⁻¹) f‖^2)
          ∂graphLaw d n ≤ C*κ^(-(2/3):ℝ)+δ := by
  choose W W0 W1 one tail rate using fun r => First.sparse_weight hd (fun n => hz n r)
  have mQ (n) (r : Γ) : Measurable (graphPencil d (z n) n r) := .of_discrete
  have tR (r w) (κ : ℝ) (hκ : κ > 0) := tight_of_tail (fun n => mQ n r) (fun n => .of_discrete) (W0 r) (W1 r)
    (one r) (tail r) w hκ
  have root : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨fun n r => W r n, ?_⟩
  suffices rates : ∀ r f, Test f → ∃ C : ℝ, 0 ≤ C ∧ ∀ κ ≥ (1:ℝ), ∀ δ > 0, ∀ᶠ n in atTop,
      ∫ ω, W r n ω*min ‖splitError κ (graphPencil d (z n) n r ω) (graphSlope n r) (invShift (z n r) ((√n : ℝ) : ℂ)⁻¹) f‖
        (‖splitError κ (graphPencil d (z n) n r ω) (graphSlope n r) (invShift (z n r) ((√n : ℝ) : ℂ)⁻¹) f‖^2)
        ∂graphLaw d n ≤ C*κ^(-(2/3):ℝ)+δ by
    refine ⟨{
    converges := lim
    measurable_pencil := mQ
    measurable_score := fun n => .of_discrete
    measurable_weight := fun n r => .of_discrete
    slope := (eventually_gt_atTop 0).mono fun n hn r => slope_ne hn
    direction := fun r => norm_ne_zero_iff.1 (by rw [hv]; exact one_ne_zero)
    shift := by
      have := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp root)
      simpa [Function.comp_def] using this
    tight_score := tH
    weight_nonneg := fun n r => W0 r n
    weight_le_one := fun n r => W1 r n
    weight_one := one
    tail := tail
    soft := fun r => (soft_compact one_pos (fun n => mQ n r) ((eventually_gt_atTop 0).mono fun n hn => slope_ne hn)
      (moving_graph_log hd hv z hz lim real r one_pos) (First.sparse_mass hd (fun n => hz n r) le_rfl)).2
    rigid := fun r f tf => ?_ }, rates⟩
    obtain ⟨C, -, hC⟩ := rates r f tf
    refine rigid_of_rate (β := fun κ => C*κ^(-(2/3):ℝ)) ?_ hC
    simpa using (tendsto_rpow_neg_atTop (show (0:ℝ) < 2/3 by norm_num)).const_mul C
  intro r f tf
  obtain ⟨C, ρ, C0, ρ0, bound⟩ := rate r f tf
  obtain ⟨A, A0, third⟩ := third r ρ ρ0.le
  set D := volume.real (closedBall (0:ℂ) ρ)
  have D0 : 0 ≤ D := measureReal_nonneg
  refine ⟨C*(1+D*(1+A)), by positivity, fun κ κ1 δ hδ => ?_⟩
  have k0 : 0 < κ := by linarith
  obtain ⟨k, hk, bound⟩ := bound κ κ1 (δ/2) (half_pos hδ)
  set b := (1+A)*κ^(2/3:ℝ)
  have b0 : 0 ≤ b := by positivity
  let a (n : ℕ) (w : ℂ) : ℝ := ∫ x, min (pencilLevel κ (First.sparseUnits d (z n r) x) (slopeOf n) w^2) k ∂graphLaw d n
  have a0 (n w) : 0 ≤ a n w := integral_nonneg fun _ => le_min (sq_nonneg _) hk
  have ak (n w) : a n w ≤ k := by
    refine (integral_mono_of_nonneg (.of_forall fun _ => le_min (sq_nonneg _) hk) (integrable_const k)
      (.of_forall fun _ => min_le_right _ _)).trans_eq ?_
    simp
  have ma (n) : StronglyMeasurable (a n) := by
    have : Measurable fun p : Sample n × ℂ => min (pencilLevel κ (graphPencil d (z n) n r p.1) (slopeOf n) p.2^2) k :=
      ((measurable_level (κ := κ) (mQ n r) (slopeOf n)).pow_const 2).min measurable_const
    exact this.stronglyMeasurable.integral_prod_left'
  -- the excess over the bound of the second sequence
  have point (w : ℂ) (hw : w ∈ closedBall (0:ℂ) ρ) : Tendsto (fun n => max (a n w-b) 0) atTop (𝓝 0) := by
    let g : ℝ →ᵇ ℝ := .ofNormedAddCommGroup (fun x => min ((x/κ)^2) k) (by fun_prop) k fun x => by
      rw [Real.norm_of_nonneg (le_min (sq_nonneg _) hk)]; exact min_le_right _ _
    have lim := same.merge_one mQ h'.measurable_pencil tR (fun r w κ hκ => h'.tight_count r w hκ) r w k0 g
    refine squeeze_zero' (.of_forall fun n => le_max_right _ _) ?_ (by simpa using lim.abs)
    filter_upwards [third κ κ1] with n hn
    obtain ⟨i, hi⟩ := hn w hw
    refine max_le ?_ (abs_nonneg _)
    have up : ∫ ω, g (reg κ (pencil (Q' n r ω) (l' n r) w)) ∂P' n ≤ b := by
      refine (integral_mono_of_nonneg (.of_forall fun ω => le_min (sq_nonneg _) hk)
        ((integrable_const (κ^(2/3:ℝ))).add (i.const_mul (κ^(-(1/3):ℝ)))) (.of_forall fun ω =>
          (min_le_left _ _).trans (square_le (pencilLevel_nonneg k0 (Q' n r ω) (l' n r) w) k0))).trans ?_
      simp only [Pi.add_apply]
      rw [integral_add (integrable_const _) (i.const_mul _), integral_const_mul]
      have e : κ^(-(1/3):ℝ)*(A*κ) = A*κ^(2/3:ℝ) := by
        rw [mul_left_comm, ← Real.rpow_add_one k0.ne']; norm_num
      have := mul_le_mul_of_nonneg_left hi (show 0 ≤ κ^(-(1/3):ℝ) by positivity)
      rw [e] at this
      simp only [integral_const, probReal_univ, one_smul, b]
      linarith
    have : a n w-b ≤ a n w-∫ ω, g (reg κ (pencil (Q' n r ω) (l' n r) w)) ∂P' n := by linarith
    exact this.trans (le_abs_self _)
  have fin : IsFiniteMeasure (volume.restrict (closedBall (0:ℂ) ρ)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have me (n) : StronglyMeasurable fun w => max (a n w-b) 0 := ((ma n).sub stronglyMeasurable_const).sup
    stronglyMeasurable_const
  have be (n w) : ‖max (a n w-b) 0‖ ≤ k := by
    rw [Real.norm_of_nonneg (le_max_right _ _)]; exact max_le (by linarith [ak n w]) hk
  have lim : Tendsto (fun n => ∫ w in closedBall 0 ρ, max (a n w-b) 0) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := volume.restrict (closedBall (0:ℂ) ρ)) (fun _ => k)
      (fun n => (me n).aestronglyMeasurable) (integrable_const _) (fun n => .of_forall (be n))
      ((ae_restrict_iff' measurableSet_closedBall).2 (.of_forall point))
    simpa using this
  have lim2 : Tendsto (fun n => C*κ^(-(4/3):ℝ)*∫ w in closedBall 0 ρ, max (a n w-b) 0) atTop (𝓝 0) := by
    simpa using lim.const_mul (C*κ^(-(4/3):ℝ))
  filter_upwards [bound, lim2.eventually_le_const (half_pos hδ)] with n h1 h2
  have int : ∫ w in closedBall 0 ρ, a n w ≤ D*b+∫ w in closedBall 0 ρ, max (a n w-b) 0 := by
    have ie : Integrable (fun w => max (a n w-b) 0) (volume.restrict (closedBall (0:ℂ) ρ)) :=
      .of_bound (me n).aestronglyMeasurable k (.of_forall (be n))
    calc _ ≤ ∫ w in closedBall 0 ρ, b+max (a n w-b) 0 :=
          integral_mono_of_nonneg (.of_forall (a0 n)) ((integrable_const b).add ie)
            (.of_forall fun w => by have := le_max_left (a n w-b) 0; linarith)
      _ = _ := by
        rw [integral_add (integrable_const b) ie, integral_const, smul_eq_mul, measureReal_restrict_apply_univ]
  have h1 : _ ≤ C*(κ^(-(2/3):ℝ)+κ^(-(4/3):ℝ)*∫ w in closedBall 0 ρ, a n w)+δ/2 := h1
  refine h1.trans ?_
  have e : κ^(-(4/3):ℝ)*κ^(2/3:ℝ) = κ^(-(2/3):ℝ) := by rw [← Real.rpow_add k0]; norm_num
  have key := mul_le_mul_of_nonneg_left int (show 0 ≤ C*κ^(-(4/3):ℝ) by positivity)
  have e2 : C*κ^(-(4/3):ℝ)*(D*b) = C*(D*(1+A))*κ^(-(2/3):ℝ) := by rw [← e]; ring
  rw [mul_add, e2] at key
  calc _ = C*κ^(-(2/3):ℝ)+C*κ^(-(4/3):ℝ)*(∫ w in closedBall 0 ρ, a n w)+δ/2 := by ring
    _ ≤ C*(1+D*(1+A))*κ^(-(2/3):ℝ)+δ := by linarith

/-- **The assumptions of the comparison hold for the graph**, with some weights, the shifts v_r + w/√n and any tight
score H, if there is a sequence with the same counts for which they hold and whose third moments are at most A κ. -/
theorem graph_input (h' : SplitInput P' Q' l' H' W' v t')
    {H : ∀ n, Sample n → ℝ} (tH : BoundedInLaw (graphLaw d) H)
    (same : SameCounts (graphLaw d) P' (graphPencil d v) Q' graphSlope l' H H')
    (third : ∀ r, ∀ ρ ≥ (0:ℝ), ∃ A : ℝ, 0 ≤ A ∧ ∀ κ ≥ (1:ℝ), ∀ᶠ n in atTop, ∀ w ∈ closedBall (0:ℂ) ρ,
      Integrable (fun ω => pencilLevel κ (Q' n r ω) (l' n r) w^3) (P' n) ∧
        ∫ ω, pencilLevel κ (Q' n r ω) (l' n r) w^3 ∂P' n ≤ A*κ) :
    ∃ W, SplitInput (graphLaw d) (graphPencil d v) graphSlope H W v fun n => ((√n : ℝ) : ℂ)⁻¹ := by
  obtain ⟨W, input, _⟩ := graph_rate hd hv (fun _ => v) (fun _ => hv) (fun _ => tendsto_const_nhds)
    (fun _ h _ => h) h' tH same third
  exact ⟨W, input⟩

/-- The bound with constant denominator, no weight and cap one. -/
theorem graph_capped_rate (h' : SplitInput P' Q' l' H' W' v t')
    {H : ∀ n, Sample n → ℝ} (tH : BoundedInLaw (graphLaw d) H)
    (same : SameCounts (graphLaw d) P' (graphPencil d v) Q' graphSlope l' H H')
    (third : ∀ r, ∀ ρ ≥ (0:ℝ), ∃ A : ℝ, 0 ≤ A ∧ ∀ κ ≥ (1:ℝ), ∀ᶠ n in atTop, ∀ w ∈ closedBall (0:ℂ) ρ,
      Integrable (fun ω => pencilLevel κ (Q' n r ω) (l' n r) w^3) (P' n) ∧
        ∫ ω, pencilLevel κ (Q' n r ω) (l' n r) w^3 ∂P' n ≤ A*κ) :
    ∀ r f, Test f → ∃ C : ℝ, 0 ≤ C ∧ ∀ κ ≥ (1:ℝ), ∀ δ > 0, ∀ᶠ n in atTop,
      ∫ ω, min 1 ‖splitError κ (graphPencil d v n r ω) (graphSlope n r) (fun _ => (v r)⁻¹) f‖ ∂graphLaw d n
        ≤ C*κ^(-(1/3):ℝ)+δ := by
  obtain ⟨W, input, rates⟩ := graph_rate hd hv (fun _ => v) (fun _ => hv) (fun _ => tendsto_const_nhds)
    (fun _ h _ => h) h' tH same third
  intro r f tf
  obtain ⟨C, C0, rate⟩ := rates r f tf
  exact ⟨2*C+5, by positivity, cap_rate tf (fun n => input.measurable_pencil n r)
    (fun n => input.measurable_weight n r) (fun n => input.weight_nonneg n r) (fun n => input.weight_le_one n r)
    (input.weight_one r (1/2) (by norm_num)) (input.slope.mono fun _ hn => hn r) (input.direction r)
    input.shift (input.tail r) C0 rate⟩

end SparseEdge.Assembly
