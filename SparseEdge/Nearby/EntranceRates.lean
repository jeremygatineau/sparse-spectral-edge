module

public import SparseEdge.Nearby.DataWave
public import SparseEdge.Rate.Entrance
public import SparseEdge.Rate.Ginibre

@[expose] public section


/-! # Quantitative data for the thinned graph

At T = n^(1/16), use an arbitrarily small loss T^η in the common
equation. A smooth box at log n bounds the traces simultaneously.
The same balance gives the bend tail at the moving threshold T^(-4/5).
-/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ContDiff
noncomputable section
namespace SparseEdge.Nearby
open MicroLaw MicroLaw.Drift MicroLaw.Closing

variable {Γ : Type} [Fintype Γ] [DecidableEq Γ]
  {d : ℝ≥0} {z : Γ → ℕ → ℂ} {o : Γ → ℕ → ℝ} {O η : ℝ}
  (hd : 1 < (d:ℝ)) (ho : ∀ i n, |o i n| ≤ O)
  (rad : ∀ᶠ n : ℕ in atTop, ∀ i, ‖z i n‖^2 = 1+o i n/√n)
  (e0 : 0 < η) (e1 : η ≤ 1)
include hd ho rad e0 e1

/-- The two errors of the balance at the thinned time. -/
theorem thinned_balance : ∀ᶠ n in atTop, Sparse d time scale z o
    (fun m => (m:ℝ)^(η/32)/time m) (fun m => (m:ℝ)^(η/32)) n :=
  Rate.sparse_power hd ho rad (by norm_num : (1:ℝ)/16 ≤ 1/8) (by positivity) (by linarith)

omit hd ho rad e1 in
lemma thinned_rate : Tendsto (fun n : ℕ => time n^(1-η)*((n:ℝ)^(η/32)/time n+(n:ℝ)^(η/32)/time n))
    atTop (𝓝 0) := by
  have q := ((tendsto_rpow_neg_atTop (show 0 < η/32 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul 2
  rw [mul_zero] at q
  refine q.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  change 2*(n:ℝ)^(-(η/32)) = _
  rw [show time n = (n:ℝ)^(1/16:ℝ) from power_eq (by norm_num) hn, ← Real.rpow_mul n0.le,
    ← two_mul, ← Real.rpow_sub n0, mul_left_comm, ← Real.rpow_add n0]
  congr 2; ring

/-- I.8, the coordinate differences at a fixed threshold. -/
theorem thinned_close (k l : Γ × Fin 3) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ᶠ n in atTop, (tiltedLaw d time n).real
      {w : Sample n | δ ≤ |(primary d time scale z o n w).1 k-(primary d time scale z o n w).1 l|} ≤
        C*((n:ℝ)^(η/32)/time n) := by
  obtain ⟨C,h⟩ := coordinate_close hd time_large ho (thinned_balance hd ho rad e0 e1) k l hδ
  exact ⟨2*C, h.mono fun n hn => hn.trans_eq (by ring)⟩

/-- I.8, the second difference at a moving threshold. -/
theorem thinned_bend (r : Γ) : ∀ᶠ n in atTop, (tiltedLaw d time n).real
    {w : Sample n | time n^(-(4/5):ℝ) ≤ matrixBend (tiltedQ d (time n) (z r n) w) (scale n) (time n)}
      ≤ time n^(η-1/5) := by
  have t := bend_tail hd time_large ho (thinned_balance hd ho rad e0 e1)
    scale_pos time_pos (by norm_num : (0:ℝ) ≤ 4/5) (thinned_rate e0) r zero_lt_one le_rfl
  simpa only [one_mul, show (4:ℝ)/5-(1-η) = η-1/5 by ring] using t

omit hd ho rad e0 e1 in
lemma log_test (J : Type) [Fintype J] : ∃ K : ℝ, ∀ l : ℝ, 1 ≤ l →
    ∃ F : (J → ℝ) → ℝ, ContDiff ℝ 3 F ∧
    (∀ k : ℕ, k ≤ 3 → ∀ y, ‖iteratedFDeriv ℝ k F y‖ ≤ K) ∧
    (∀ y, F y ∈ Set.Icc (0:ℝ) 1) ∧ (∀ y j, l ≤ |y j| → F y = 0) ∧
    ∀ p : ℝ, |p| ≤ l/2 → F (fun _ => p) = 1 := by
  let f (x : J → ℝ) := ∏ j, gate (5/4+x j)
  have c : ContDiff ℝ 3 f := contDiff_prod fun j _ => gate.contDiff.comp (by fun_prop)
  have supp : HasCompactSupport f := by
    refine HasCompactSupport.intro (isCompact_univ_pi fun _ => isCompact_Icc (a := (-1:ℝ)) (b := 1)) ?_
    intro y hy
    by_contra q
    apply hy
    intro j _
    have h := Finset.prod_ne_zero_iff.mp q j (Finset.mem_univ j)
    have a : dist (5/4+y j) (5/4:ℝ) < 1 := lt_of_not_ge fun b => h (gate.zero_of_le_dist b)
    rw [Real.dist_eq, add_sub_cancel_left, abs_lt] at a
    exact ⟨a.1.le,a.2.le⟩
  choose B b using fun i : Fin 4 => (c.continuous_iteratedFDeriv (m := i.val)
    (by exact_mod_cast Nat.lt_succ_iff.mp i.2)).bounded_above_of_compact_support (supp.iteratedFDeriv i)
  refine ⟨∑ i, |B i|, fun l hl => ?_⟩
  have lp : 0 < l := by linarith
  let L : (J → ℝ) →L[ℝ] (J → ℝ) := l⁻¹ • ContinuousLinearMap.id ℝ _
  have nL : ‖L‖ ≤ 1 := by
    rw [show L = _ from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < l⁻¹)]
    exact (mul_le_of_le_one_right (by positivity) (ContinuousLinearMap.norm_id_le ..)).trans (inv_le_one_of_one_le₀ hl)
  refine ⟨f ∘ L, c.comp L.contDiff, fun k hk y => ?_, fun y => ?_, fun y j hj => ?_, fun p hp => ?_⟩
  · rw [L.iteratedFDeriv_comp_right c y (by exact_mod_cast hk)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => nL))).trans ?_)
    exact (b ⟨k, by omega⟩ _).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)))
  · exact ⟨Finset.prod_nonneg fun _ _ => gate.nonneg,
      Finset.prod_le_one₀ (fun _ _ => gate.nonneg) fun _ _ => gate.le_one⟩
  · refine Finset.prod_eq_zero (Finset.mem_univ j) (gate.zero_of_le_dist ?_)
    change 1 ≤ dist (5/4+l⁻¹*y j) (5/4:ℝ)
    rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos (inv_pos.mpr lp), le_inv_mul_iff₀ lp, mul_one]
    exact hj
  · refine Finset.prod_eq_one fun j _ => gate_one ?_ ?_
    all_goals
      have a : |l⁻¹*p| ≤ 1/2 := by rw [abs_mul, abs_of_pos (inv_pos.mpr lp), inv_mul_le_iff₀ lp]; linarith
      simp only [L, smul_apply, ContinuousLinearMap.id_apply, Pi.smul_apply, smul_eq_mul]
      linarith [abs_le.mp a]

/-- I.8, the log box simultaneously for the primary coordinates. -/
theorem thinned_box [Nonempty Γ] : ∃ C : ℝ, ∀ᶠ n in atTop, (tiltedLaw d time n).real
    {w : Sample n | ∃ j, Real.log n ≤ |(primary d time scale z o n w).1 j|} ≤ C*((n:ℝ)^(η/32)/time n) := by
  obtain ⟨K,hK⟩ := log_test (Γ × Fin 3)
  obtain ⟨C,C0,hC⟩ := Rate.entrance_power hd ho rad (by norm_num : (1:ℝ)/16 ≤ 1/8)
    (by positivity : 0 < η/32) (by linarith) 0
  let γ := gaussianReal 0 (1/((d:ℝ)-1)).toNNReal
  let g (x : ℝ) := Real.exp (2*x)+Real.exp (-2*x)
  have ig : Integrable g γ := (integrable_exp_mul_gaussianReal 2).add (integrable_exp_mul_gaussianReal (-2))
  let B := ∫ x, g x ∂γ
  have B0 : 0 ≤ B := integral_nonneg fun x => by unfold g; positivity
  refine ⟨C*K+B, ?_⟩
  filter_upwards [hC, (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
    eventually_gt_atTop 0] with n comp l hn
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨F,s,b,m,out,inn⟩ := hK (Real.log n) l
  let U w := (primary d time scale z o n w).1
  let P := tiltedLaw d time n
  let ψ (p : ℝ) := F fun _ => p
  have cψ : Continuous ψ := s.continuous.comp (continuous_pi fun _ => continuous_id)
  have j : Integrable ψ γ := .of_bound cψ.aestronglyMeasurable 1 (.of_forall fun p => by
    rw [Real.norm_of_nonneg (m _).1]; exact (m _).2)
  have dot : (∫ p, ψ p.1 ∂gaussPair (1/((d:ℝ)-1)) (1/√d)) = ∫ p, ψ p ∂γ := by
    unfold γ; rw [← gaussPair_fst hd, integral_map measurable_fst.aemeasurable cψ.aestronglyMeasurable]
  have diff : |(∫ w, F (U w) ∂P)-∫ p, ψ p ∂γ| ≤ C*K*((n:ℝ)^(η/32)/time n) := by
    rw [← dot, ← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, ← integral_complex_ofReal,
      ← integral_complex_ofReal]
    simpa only [U, P, ψ, time, power, zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_mul] using! comp F K s b
  have tail : 1-(∫ p, ψ p ∂γ) ≤ B/n := by
    have q (p : ℝ) : 1-ψ p ≤ g p/n := by
      have gn : 0 < g p := by unfold g; positivity
      by_cases a : |p| ≤ Real.log n/2
      · rw [show ψ p = 1 from inn p a, sub_self]; positivity
      have e : (n:ℝ) ≤ g p := by
        rw [← Real.exp_log n0]
        unfold g
        rcases le_total 0 p with h | h
        · rw [abs_of_nonneg h] at a
          exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr (by linarith)) (by positivity)
        · rw [abs_of_nonpos h] at a
          exact le_add_of_nonneg_of_le (by positivity) (Real.exp_le_exp.mpr (by linarith))
      exact (sub_le_self _ (m _).1).trans ((one_le_div n0).2 e)
    have u := integral_mono ((integrable_const 1).sub j) (ig.div_const n) q
    simpa [integral_sub (integrable_const _) j, integral_div, B] using u
  have error : 1/(n:ℝ) ≤ (n:ℝ)^(η/32)/time n := by
    have t := time_pos n
    rw [show time n = (n:ℝ)^(1/16:ℝ) from power_eq (by norm_num) hn]
    calc _ ≤ 1/(n:ℝ)^(1/16:ℝ) := one_div_le_one_div_of_le (by positivity)
            (Real.rpow_le_self_of_one_le n1 (by norm_num))
      _ ≤ _ := div_le_div_of_nonneg_right (Real.one_le_rpow n1 (by positivity)) (by positivity)
  rw [← integral_indicator_one (Set.toFinite _).measurableSet]
  refine (FiniteMean.mono (g := fun w => 1-F (U w)) fun w => ?_).trans ?_
  · unfold Set.indicator; split_ifs with q
    · obtain ⟨j,hj⟩ := q
      rw [out _ j hj]; simp
    · exact sub_nonneg.mpr (m _).2
  · rw [FiniteMean.sub, integral_const, probReal_univ, one_smul]
    have a := mul_le_mul_of_nonneg_left error B0
    rw [← mul_div_assoc, mul_one] at a
    unfold P at *
    linarith [abs_le.mp diff]

end SparseEdge.Nearby
