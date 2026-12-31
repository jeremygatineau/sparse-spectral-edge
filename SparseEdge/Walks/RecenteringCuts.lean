module

public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section


/-! # Rounding and Lipschitz cut-offs

`rounded δ x` is the multiple of δ nearest to x, with ties rounded up. The indicator of the points that are rounded to
δm is bounded from below by the Lipschitz function `plateau δ N m`. For a law without atoms the plateaus with |m| ≤ N
have a total mass close to one if N is large (`exists_plateaus`). -/
open MeasureTheory Filter Topology Finset
noncomputable section
namespace SparseEdge.Walks

/-- The multiple of δ nearest to x. -/
def rounded (δ x : ℝ) : ℝ := δ*round (x/δ)

/-- Rounding moves a point by at most δ/2. -/
lemma rounded_close {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : |x-rounded δ x| ≤ δ/2 := by
  have e : x-rounded δ x = δ*(x/δ-round (x/δ)) := by unfold rounded; field_simp
  rw [e, abs_mul, abs_of_pos hδ]
  have := mul_le_mul_of_nonneg_left (abs_sub_round (x/δ)) hδ.le
  linarith

/-- One in the middle of the interval of the points rounded to δm, zero outside, with slope N/δ near the ends. -/
def plateau (δ : ℝ) (N : ℕ) (m : ℤ) (x : ℝ) : ℝ := max 0 (min 1 (N*(1/2-|x/δ-m|)))

variable {δ : ℝ} {N : ℕ} {m : ℤ} {x : ℝ}

lemma plateau_nonneg : 0 ≤ plateau δ N m x := le_max_left _ _
lemma plateau_le : plateau δ N m x ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma plateau_continuous : Continuous (plateau δ N m) := by unfold plateau; fun_prop

lemma plateau_lipschitz (hδ : 0 < δ) (x y : ℝ) : |plateau δ N m x-plateau δ N m y| ≤ N/δ*|x-y| := by
  unfold plateau
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)
  rw [← mul_sub, abs_mul, Nat.abs_cast, div_mul_eq_mul_div, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ N.cast_nonneg
  have a := abs_abs_sub_abs_le_abs_sub (y/δ-m) (x/δ-m)
  have b : |y/δ-m-(x/δ-m)| = |x-y|/δ := by
    rw [show y/δ-m-(x/δ-m) = (y-x)/δ by ring, abs_div, abs_of_pos hδ, abs_sub_comm]
  rw [b] at a
  convert a using 2
  ring

/-- The plateau lives on the points that are rounded to δm. -/
lemma plateau_round (h : plateau δ N m x ≠ 0) : round (x/δ) = m := by
  have p : |x/δ-m| < 1/2 := by
    by_contra! q
    refine h (max_eq_left ((min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos N.cast_nonneg (by linarith))))
  obtain ⟨a, b⟩ := abs_lt.1 p
  rw [round_eq, Int.floor_eq_iff]
  constructor <;> linarith

/-- At most one plateau is not zero. -/
lemma plateau_sum_le (s : Finset ℤ) : ∑ m ∈ s, plateau δ N m x ≤ 1 := by
  calc _ ≤ ∑ m ∈ s, if round (x/δ) = m then (1:ℝ) else 0 := by
        refine sum_le_sum fun m _ => ?_
        split_ifs with h
        · exact plateau_le
        · by_contra q; exact h (plateau_round fun e => q e.le)
    _ ≤ 1 := by rw [sum_ite_eq]; split_ifs <;> norm_num

/-- The finitely many indices in use. -/
def indices (N : ℕ) : Finset ℤ := Icc (-(N:ℤ)) N

lemma plateau_sum_eventually (h : |x/δ-round (x/δ)| ≠ 1/2) :
    ∀ᶠ N : ℕ in atTop, ∑ m ∈ indices N, plateau δ N m x = 1 := by
  have p : 0 < 1/2-|x/δ-round (x/δ)| := sub_pos.2 (lt_of_le_of_ne (abs_sub_round _) h)
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const p).eventually_ge_atTop 1,
    eventually_ge_atTop (round (x/δ)).natAbs] with N a b
  refine le_antisymm (plateau_sum_le _) ?_
  have one : plateau δ N (round (x/δ)) x = 1 := by rw [plateau, min_eq_left a, max_eq_right zero_le_one]
  rw [← one]
  refine single_le_sum (f := fun m => plateau δ N m x) (fun _ _ => plateau_nonneg) (mem_Icc.2 ?_)
  omega

/-- **The plateaus exhaust a law without atoms.** -/
lemma exists_plateaus (ρ : Measure ℝ) [IsProbabilityMeasure ρ] [NullSingletonClass ρ] (hδ : 0 < δ) {ε : ℝ}
    (hε : 0 < ε) : ∃ N : ℕ, 1-ε ≤ ∫ x, ∑ m ∈ indices N, plateau δ N m x ∂ρ := by
  have null : ∀ᵐ x ∂ρ, |x/δ-round (x/δ)| ≠ 1/2 := by
    have c : (Set.range (fun m : ℤ => δ*(m+1/2)) ∪ Set.range fun m : ℤ => δ*(m-1/2)).Countable :=
      (Set.countable_range _).union (Set.countable_range _)
    filter_upwards [c.ae_notMem ρ] with x hx h
    refine hx ?_
    rcases (abs_eq (by norm_num)).1 h with h | h
    · exact .inl ⟨round (x/δ), (congrArg (δ*·) (show (round (x/δ):ℝ)+1/2 = x/δ by linarith)).trans
        (mul_div_cancel₀ x hδ.ne')⟩
    · exact .inr ⟨round (x/δ), (congrArg (δ*·) (show (round (x/δ):ℝ)-1/2 = x/δ by linarith)).trans
        (mul_div_cancel₀ x hδ.ne')⟩
  have lim : Tendsto (fun N : ℕ => ∫ x, ∑ m ∈ indices N, plateau δ N m x ∂ρ) atTop (𝓝 (∫ _, 1 ∂ρ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun N => (continuous_finsetSum _ fun m _ => plateau_continuous).aestronglyMeasurable) (integrable_const _)
      (fun N => .of_forall fun x => ?_)
      (null.mono fun x hx => tendsto_const_nhds.congr' ((plateau_sum_eventually hx).mono fun _ h => h.symm))
    rw [Real.norm_of_nonneg (sum_nonneg fun _ _ => plateau_nonneg)]
    exact plateau_sum_le _
  rw [integral_const, probReal_univ, one_smul] at lim
  exact (lim.eventually_const_le (sub_lt_self 1 hε)).exists

lemma plateau_integrable (ρ : Measure ℝ) [IsProbabilityMeasure ρ] : Integrable (plateau δ N m) ρ :=
  .of_bound plateau_continuous.aestronglyMeasurable 1
    (.of_forall fun x => by rw [Real.norm_of_nonneg plateau_nonneg]; exact plateau_le)

/-- The mean of M(x-δm) over the points rounded to δm, summed over m, is close to M(0) if M varies little on
[-δ/2,δ/2]. The error is the mass that the plateaus miss. -/
lemma plateau_mean (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {M : ℝ → ℝ} {B ε : ℝ} (cM : Continuous M)
    (bM : ∀ x, |M x| ≤ B) (hδ : 0 < δ) (near : ∀ x, |x| ≤ δ/2 → |M x-M 0| ≤ ε) :
    |∑ m ∈ indices N, ∫ x, M (x-δ*m)*plateau δ N m x ∂ρ-M 0| ≤
      ε+B*(1-∑ m ∈ indices N, ∫ x, plateau δ N m x ∂ρ) := by
  have gi (m : ℤ) : Integrable (plateau δ N m) ρ := plateau_integrable ρ
  have Mi (m : ℤ) : Integrable (fun x => M (x-δ*m)*plateau δ N m x) ρ := (gi m).bdd_mul (c := B)
    (cM.comp (by fun_prop)).aestronglyMeasurable (.of_forall fun x => bM _)
  have si := integrable_finsetSum (indices N) fun m _ => gi m
  have sM := integrable_finsetSum (indices N) fun m _ => Mi m
  have ri : Integrable (fun x => B*(1-∑ m ∈ indices N, plateau δ N m x)) ρ := ((integrable_const 1).sub si).const_mul B
  have a : ∑ m ∈ indices N, ∫ x, M (x-δ*m)*plateau δ N m x ∂ρ-M 0 =
      ∫ x, (∑ m ∈ indices N, M (x-δ*m)*plateau δ N m x-M 0) ∂ρ := by
    rw [integral_sub sM (integrable_const _), integral_finsetSum _ fun m _ => Mi m]
    simp
  have b : ε+B*(1-∑ m ∈ indices N, ∫ x, plateau δ N m x ∂ρ) =
      ∫ x, (ε+B*(1-∑ m ∈ indices N, plateau δ N m x)) ∂ρ := by
    rw [integral_add (integrable_const _) ri, integral_const_mul,
      integral_sub (integrable_const 1) si, integral_finsetSum _ fun m _ => gi m]
    simp
  rw [a, b, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((integrable_const _).add ri)
    (.of_forall fun x => ?_)
  have h : ∑ m ∈ indices N, M (x-δ*m)*plateau δ N m x = M (x-rounded δ x)*∑ m ∈ indices N, plateau δ N m x := by
    rw [mul_sum]
    refine sum_congr rfl fun m _ => ?_
    by_cases h : plateau δ N m x = 0
    · simp [h]
    · rw [rounded, plateau_round h]
  have t0 : 0 ≤ ∑ m ∈ indices N, plateau δ N m x := sum_nonneg fun _ _ => plateau_nonneg
  have t1 : ∑ m ∈ indices N, plateau δ N m x ≤ 1 := plateau_sum_le _
  rw [Real.norm_eq_abs, h, show ∀ a b t : ℝ, a*t-b = (a-b)*t-b*(1-t) from fun a b t => by ring]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg t0]
    exact (mul_le_of_le_one_right (abs_nonneg _) t1).trans (near _ (rounded_close hδ x))
  · rw [abs_mul, abs_of_nonneg (sub_nonneg.2 t1)]
    exact mul_le_mul_of_nonneg_right (bM 0) (sub_nonneg.2 t1)

/-- **A diagonal sequence** for an iterated limit, first n → ∞, then k → ∞, then δ → 0. -/
lemma exists_diagonal {E : Type*} [TopologicalSpace E] [FirstCountableTopology E] {X : ℝ × ℕ × ℕ → E} {a : E}
    (h : Tendsto X ((𝓝[>] (0:ℝ)).curry (atTop.curry atTop)) (𝓝 a)) :
    ∃ (δ : ℕ → ℝ) (κ : ℕ → ℕ), (∀ n, 0 < δ n) ∧ Tendsto δ atTop (𝓝 0) ∧ Tendsto κ atTop atTop ∧
      Tendsto (fun n => X (δ n, κ n, n)) atTop (𝓝 a) := by
  obtain ⟨U, hU⟩ := (𝓝 a).exists_antitone_basis
  have pick (j : ℕ) : ∃ (δ : ℝ) (κ N : ℕ), 0 < δ ∧ δ < 1/((j:ℝ)+1) ∧ j ≤ κ ∧ ∀ n ≥ N, X (δ, κ, n) ∈ U j := by
    have e : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ k in atTop, ∀ᶠ n in atTop, X (δ, k, n) ∈ U j := h (hU.1.mem_of_mem trivial)
    obtain ⟨δ, e, d0, d1⟩ := (e.and (Ioo_mem_nhdsGT (show (0:ℝ) < 1/((j:ℝ)+1) by positivity))).exists
    obtain ⟨κ, e, hκ⟩ := (e.and (eventually_ge_atTop j)).exists
    obtain ⟨N, hN⟩ := eventually_atTop.1 e
    exact ⟨δ, κ, N, d0, d1, hκ, hN⟩
  choose δ κ N d0 d1 hκ hN using pick
  let q (n : ℕ) := Nat.findGreatest (fun j => N j ≤ n) n
  have large (J n : ℕ) (hn : max J (N J) ≤ n) : J ≤ q n ∧ N (q n) ≤ n :=
    ⟨Nat.le_findGreatest ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn),
      Nat.findGreatest_spec (P := fun j => N j ≤ n) ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn)⟩
  have hq : Tendsto q atTop atTop := tendsto_atTop.2 fun J =>
    (eventually_ge_atTop (max J (N J))).mono fun n hn => (large J n hn).1
  refine ⟨fun n => δ (q n), fun n => κ (q n), fun n => d0 _, ?_, tendsto_atTop_mono (fun n => hκ _) hq, ?_⟩
  · exact (squeeze_zero (fun j => (d0 j).le) (fun j => (d1 j).le) tendsto_one_div_add_atTop_nhds_zero_nat).comp hq
  · refine hU.1.tendsto_right_iff.2 fun J _ => ?_
    filter_upwards [eventually_ge_atTop (max J (N J))] with n hn
    exact hU.2 (large J n hn).1 (hN _ n (large J n hn).2)

end SparseEdge.Walks
