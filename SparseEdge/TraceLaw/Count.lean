module

public import SparseEdge.TraceLaw

@[expose] public section


/-! # The cubic equation at every width

The trace law describes the trace of the centered matrix by the positive root `r` of `c r³ + ω r = η`, `c = d/(d-1)`.
The theorems on small singular values count those of the uncentered matrix. Centering changes the regularized count by at most one, so
the count divided by `n η r` is close to 1 as well (`count_near`).

If the drift `ω` is small against `η^(2/3)`, then `r` has the order `η^(1/3)` and solves `c r³ = η` up to a small
discrepancy. This gives the cubic equation of `Coarse/Widths` at every width (`balanced`). -/
noncomputable section
open MeasureTheory Finset Filter Topology Real
open scoped NNReal
namespace SparseEdge.TraceLaw
open MicroLaw Resolvent
open MicroLaw.Signed MicroLaw.Drift Green.Micro SingularValues
variable {d : ℝ≥0} {n : ℕ} {O s : ℝ} {z : ℂ}

/-- If the normalized trace is close to 1, so is the normalized count of the uncentered matrix. -/
lemma count_near {η r ε : ℝ} (hη : 0 < η) (hr : 0 < r) {A : Sample (n+1)} (h : A ∉ {A | ε < |trace d s z η A/r-1|}) :
    |reg η (tiltedQ d s z A)/(size n*η*r)-1| ≤ ε+1/(size n*η*r) := by
  have h : |trace d s z η A/r-1| ≤ ε := not_lt.1 h
  have mp : 0 < size n*η*r := mul_pos (mul_pos (size_pos n) hη) hr
  have rank := rank_core d s z A hη
  rw [abs_sub_comm] at rank
  have near : |reg η (tiltedQ d s z A)/(size n*η*r)-trace d s z η A/r| ≤ 1/(size n*η*r) := by
    rw [show trace d s z η A/r = reg η (core d (tilt d s (n+1)) z A)/(size n*η*r) from div_div _ _ _,
      ← sub_div,abs_div,abs_of_pos mp]
    gcongr
  linarith [abs_sub_le (reg η (tiltedQ d s z A)/(size n*η*r)) (trace d s z η A/r) 1]

/-- The root solves the cubic equation without the drift up to a small discrepancy. So does every number close
to the root. -/
lemma discrepancy_root {η w r b δ : ℝ} (hd : 1 < (d:ℝ)) (hη : 0 < η) (h : Root d η w r) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1)
    (hw : |w| ≤ δ*η^(2/3:ℝ)) (b0 : 0 ≤ b) (near : |b-r| ≤ δ*(η^(1/3:ℝ)+r)) :
    |discrepancy (coeff d) η b| ≤ 10*(1+coeff d)*δ := by
  have cube := root_cube hd hη (neg_le_of_abs_le (hw.trans (mul_le_of_le_one_left (by positivity) δ1))) h
  obtain ⟨rp,e⟩ := h
  have c1 := one_le_coeff hd
  set t := η^(1/3:ℝ) with ht
  have tp : 0 < t := by positivity
  rw [show η^(2/3:ℝ) = t^2 by scale [ht]] at hw
  rw [show η = t^3 by scale [ht]] at e ⊢
  have l := discrepancy_sub (zero_le_one.trans c1) tp b0 rp.le
  have l' : 3*(1+coeff d)/t*|b-r| ≤ 9*(1+coeff d)*δ := by
    calc _ ≤ 3*(1+coeff d)/t*(δ*(t+2*t)) := by gcongr; exact near.trans (by gcongr)
      _ = _ := by field_simp; ring
  have root : |discrepancy (coeff d) (t^3) r| ≤ δ := by
    rw [discrepancy,show t^3-coeff d*r^3 = w*r by linarith,abs_div,abs_mul,abs_of_pos rp,
      abs_of_pos (by positivity : 0 < t^3+r^3),div_le_iff₀ (by positivity)]
    calc _ ≤ δ*t^2*r := by gcongr
      _ ≤ δ*(t^3+r^3) := by
        rw [mul_assoc]; gcongr
        nlinarith [mul_nonneg (add_pos tp rp).le (sq_nonneg (t-r)),mul_nonneg tp.le (sq_nonneg (t-r)),pow_pos rp 3]
  have := abs_sub_abs_le_abs_sub (discrepancy (coeff d) (t^3) b) (discrepancy (coeff d) (t^3) r)
  nlinarith

section widths
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (M : BernoulliModel P d)

/-- Without tilt the law and the matrix are the original ones. -/
lemma tilt_zero (dp : 0 < (d:ℝ)) (hn : (d:ℝ) ≤ n) (z : ℂ) :
    edgeProb d n = tilt d 0 n ∧ ∀ A : Sample n, tiltedQ d 0 z A = shifted d z A := by
  have t : (tilt d 0 n : ℝ) = d/n := by simp [tilt,dp,hn]
  exact ⟨Subtype.ext ((min_eq_left ((div_le_one (dp.trans_le hn)).2 hn)).trans t.symm),
    fun A => by ext i j; simp [tiltedQ,t]⟩

/-- **The cubic equation at every width.** It holds at each vanishing width whose mass `n a^(4/3)` diverges. -/
theorem balanced (hd : 1 < (d:ℝ)) (hz : ‖z‖ = 1) {a : ℕ → ℝ} (ha : Width a) :
    BalancedWidth M z a := by
  have dp := zero_lt_one.trans hd
  have c1 := one_le_coeff hd
  -- widths above `n^(-1/24)` are covered by the coarse estimate
  have up : BalancedWidth M z fun n => max (a n) (polyWidth (1/24) n) := coarse_balanced M hd hz
    (by simpa using ha.lim.max (plim (show (0:ℝ) < 1/24 by norm_num))) (.of_forall fun _ => le_max_right ..)
  unfold BalancedWidth at up ⊢
  rw [tendstoInMeasure_iff_measureReal_norm] at up ⊢
  intro ε hε
  obtain ⟨δ,δ0,δ1,small⟩ : ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ 10*(1+coeff d)*δ < ε :=
    ⟨min 1 (ε/(20*(1+coeff d))),by positivity,min_le_left _ _,by
      have := (le_div_iff₀ (by positivity)).1 (min_le_right 1 (ε/(20*(1+coeff d))))
      linarith⟩
  obtain ⟨C,C0,law⟩ := trace_law hd 0 (half_pos δ0)
  have lim := (up ε hε).add ((ha.mass.const_div_atTop (2*coeff d*C)).add (plim (show (0:ℝ) < 3/4 by norm_num)))
  rw [add_zero,add_zero] at lim
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) (ev_succ ?_) lim
  have sub := tendsto_add_atTop_nat 1
  have fine := ha.lim.rpow_const (p := (2/3:ℝ)) (Or.inr (by norm_num))
  rw [zero_rpow (by norm_num)] at fine
  filter_upwards [law,drift_le hd 0,size_large one_pos (d:ℝ),sub.eventually ha.pos,
    (fine.comp sub).eventually_le_const δ0,(ha.mass.comp sub).eventually_ge_atTop ((2/δ)^2),
    (ha.mass.comp sub).eventually_ge_atTop (4*coeff d/δ)] with n law dr hn ap fine mass mass'
  rw [rpow_one] at hn
  have np := size_pos n
  have n1 := one_le_size n
  simp only [Function.comp_apply,sub_zero,Real.norm_eq_abs] at fine mass mass' ⊢
  change _ ≤ size n*_ at mass mass'
  set η := a (n+1)
  by_cases top : η ≤ polyWidth (1/24) (n+1)
  swap
  · refine le_add_of_le_of_nonneg (le_of_eq ?_) (add_nonneg ?_ (rpow_nonneg np.le _))
    · rw [max_eq_left (not_le.1 top).le]
    · exact div_nonneg (by positivity) (mul_nonneg np.le (rpow_nonneg ap.le _))
  refine le_add_of_nonneg_of_le measureReal_nonneg ?_
  have W : Window n 0 0 z := ⟨⟨le_rfl,by positivity⟩,by simp [hz]⟩
  have flat : |drift n d 0 z| ≤ δ*η^(2/3:ℝ) := by
    refine ((le_div_iff₀ (sqrt_pos.2 np)).2 ((dr 0 z W).trans_eq (by norm_num : _ = (2:ℝ)))).trans ?_
    scale [mass,δ0]
  have flat' : |drift n d 0 z| ≤ η^(2/3:ℝ) := flat.trans (mul_le_of_le_one_left (by positivity) δ1)
  obtain ⟨r,root⟩ := root_exists hd ap (drift n d 0 z)
  have rp := root.1
  have low := root_low hd ap root flat'
  have count : size n*η^(4/3:ℝ) ≤ 2*coeff d*(size n*η*r) := by
    calc _ = size n*η*η^(1/3:ℝ) := by scale []
      _ ≤ size n*η*(2*coeff d*r) := by gcongr
      _ = _ := by ring
  have large : 1/(size n*η*r) ≤ δ/2 := by
    rw [div_le_iff₀ δ0] at mass'
    rw [div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  obtain ⟨prob,matrix⟩ := tilt_zero (n := n+1) dp hn z
  have pull (S : Set (Sample (n+1))) : P.real (M.A (n+1) ⁻¹' S) = (fullLaw n d 0).real S := by
    rw [← map_measureReal_apply (M.measurable _) .of_discrete,M.law,prob]
  refine (measureReal_mono fun ω hω => ?_).trans ((pull _).trans_le
    ((law 0 z W η ⟨by scale [mass,δ0,δ1,n1],top⟩ r (neg_le_of_abs_le flat') root).trans (add_le_add ?_ le_rfl)))
  · by_contra far
    have near : _ ≤ δ/2+1/(size n*η*r) := count_near ap rp far
    rw [matrix] at near
    refine hω.not_gt (lt_of_le_of_lt (discrepancy_root hd ap root δ0.le δ1 flat ?_ ?_) small)
    · exact add_nonneg ap.le (resolventMean_nonneg _ ap.le _ _)
    · rw [M.resolventMean_eq z ap, normTrace, ← size]
      have e : reg η (shifted d z (M.A (n+1) ω))/(size n*η)-r =
          (reg η (shifted d z (M.A (n+1) ω))/(size n*η*r)-1)*r := by field_simp
      have η' : η ≤ δ*η^(1/3:ℝ) := by
        calc η = η^(2/3:ℝ)*η^(1/3:ℝ) := by scale []
          _ ≤ _ := by gcongr
      rw [add_sub_assoc,e,mul_add]
      refine (abs_add_le _ _).trans (add_le_add (by rwa [abs_of_pos ap]) ?_)
      rw [abs_mul,abs_of_pos rp]
      gcongr
      linarith
  · change _ ≤ 2*coeff d*C/(size n*_)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_left count C0]
end widths

end SparseEdge.TraceLaw
