module

public import SparseEdge.Noise.TraceTrial

@[expose] public section


/-! # The two tests of the deleted-vertex balance

The first application controls the second moment locally. The second
one eliminates it, leaving the cubic at the drift including noise.
The weak form allows the integrations below to use only minor events. -/
noncomputable section
open MeasureTheory Filter Real
open scoped NNReal
namespace SparseEdge.TraceLaw.Noisy.Trial
open MicroLaw MicroLaw.Drift MicroLaw.Signed MicroLaw.Signed.NoisyClose Green Green.Micro Resolvent SingularValues
variable {n : ℕ} {d : ℝ≥0} {L T : ℝ} (S : Trial d n L)

/-- The normalized incoming second moment on the support neighbourhood. -/
def localMoment (q : Draw n S.F → ℝ) (T : ℝ) (x : Draw n S.F) :=
  if S.B x ≤ 2*T then q x/(S.B x+S.r)^2 else 0

/-- The signed balance for admissible pairs of tests, in lower-bound form.
Here q is the conditional second moment of the incoming quadratic form.
Only its nonnegativity and its appearance in this balance matter. -/
structure Balance (q : Draw n S.F → ℝ) : Prop where
  pos : ∀ x, 0 ≤ q x
  finite : ∀ T, IntegrableOn (S.localMoment q T) S.good S.μ
  bound : ∀ {a b T : ℝ} {f g : ℝ → ℝ},
    S.Tests a T f (fun t => g t/(d-1)) →
    (∀ t, 0 ≤ t → |g t| ≤ b/(t+S.r)^2) →
    ∀ w : Draw n S.F → ℝ, IntegrableOn w S.good S.μ →
    (∀ x ∈ S.good, w x ≤ f (S.B x)*(S.η-S.ω*S.B x-S.B x*q x)+g (S.B x)*(q x-coeff d*S.B x^2)-
      10*coeff d/L*(|f (S.B x)| *(S.η+(S.B x+S.r)^3)+|g (S.B x)| *(S.B x+S.r)^2)) →
    (∫ x in S.good, w x ∂S.μ) ≤ S.θ*(10^6*a*(1+∫ x in S.good, S.localMoment q T x ∂S.μ)+
      100+10*coeff d*b)

variable {S} {q : Draw n S.F → ℝ}

/-- The second test alone bounds the normalized moment. -/
lemma Balance.second (bal : S.Balance q) (hL : 4752*coeff d ≤ L) (hr : S.r ≤ T) (hT : 4*T ≤ 1/L^39) :
    ∫ x in S.good, S.localMoment q T x ∂S.μ ≤ 108*coeff d := by
  have L1 := S.L1; have L0 := S.L0; have θ0 := S.θ_pos; have rp := S.rp
  have T0 := rp.trans_le hr
  have c1 := one_le_coeff S.deg
  have d1 : 0 < (d:ℝ)-1 := by linarith [S.deg]
  have g1 (t : ℝ) (t0 : 0 ≤ t) : |weight (2*T) S.r t| ≤ 1/(t+S.r)^2 := by
    rw [abs_of_nonneg weight_nonneg,weight,← one_mul (1/(t+S.r)^2)]
    exact mul_le_mul (cut_le (by positivity) t0) (by field_simp; rfl) (mul_self_nonneg _) zero_le_one
  have E : S.Tests 0 (4*T) 0 fun t => weight (2*T) S.r t/(d-1) := by
    refine ⟨fun t t0 => ⟨by positivity,by simp,0,by simp⟩,fun t t0 => ?_,fun t ht => ⟨rfl,by
      rw [(test_zero (δ := 0) (T := 2*T) (by positivity) (by linarith)).1,zero_div]⟩,le_rfl,L0.le,by linarith,hT⟩
    have := (weight_jet rp (by linarith : S.r ≤ 2*T) t0).affine (1/(d-1)) 0
    simp only [add_zero,one_div_mul_eq_div] at this
    refine this.mono ?_ this.pos le_rfl
    rw [abs_zero,add_zero,abs_of_pos (by positivity),
      show 1/((d:ℝ)-1)*(4752/(t+S.r)^2) = 4752*(1/((d:ℝ)-1))/(t+S.r)^2 by ring]
    gcongr
    exact (mul_le_mul_of_nonneg_left S.inv_le (by norm_num)).trans hL

  let w := fun x => (1/36)*S.localMoment q T x - 2*coeff d
  have iw : IntegrableOn w S.good S.μ :=
    ((bal.finite T).const_mul _).sub (integrable_const _)
  have X := bal.bound E g1 w iw (by
    intro x _
    have B0 := S.positive x
    have s0 : 0 < S.B x+S.r := by positivity
    have gm := (le_div_iff₀ (by positivity)).1 (g1 (S.B x) B0)
    have wb : weight (2*T) S.r (S.B x)*S.B x^2 ≤ 1 := by
      rw [abs_of_nonneg weight_nonneg] at gm
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ B0 (by linarith : S.B x ≤ S.B x+S.r) 2)
        weight_nonneg).trans gm
    have wq : (1/36)*S.localMoment q T x ≤ weight (2*T) S.r (S.B x)*q x := by
      unfold localMoment
      split
      · next near =>
        have w0 := le_cut (by positivity : 0 < 2*T) B0 near
        calc _ = 1/36*(1/(S.B x+S.r)*(1/(S.B x+S.r)))*q x := by field_simp
          _ ≤ _ := by have := bal.pos x; unfold weight; gcongr
      · rw [mul_zero]
        exact mul_nonneg weight_nonneg (bal.pos x)
    have gc : 10*coeff d/L*(|weight (2*T) S.r (S.B x)| *(S.B x+S.r)^2) ≤ coeff d :=
      (mul_le_mul_of_nonneg_left gm (by positivity)).trans (by
        rw [mul_one,div_le_iff₀ L0]; nlinarith)
    simp only [w,Pi.zero_apply,zero_mul,abs_zero,zero_add]
    linarith [mul_le_mul_of_nonneg_left wb (by positivity : 0 ≤ coeff d)])
  simp only [w,integral_sub ((bal.finite T).const_mul _) (integrable_const _), integral_const_mul,
    setIntegral_const,smul_eq_mul,mul_zero,zero_mul,zero_add] at X
  have t₁ : S.θ*(100+10*coeff d*1) ≤ coeff d := by
    calc _ ≤ 1/1024*(110*coeff d) := by gcongr; exacts [S.θ_le,by linarith]
      _ ≤ _ := by linarith
  have t₂ : S.μ.real S.good*(2*coeff d) ≤ 2*coeff d := mul_le_of_le_one_left (by positivity) measureReal_le_one
  linarith

/-- Allowing the root cube bound to grow by a factor of `A` reduces the coercivity by the same factor. -/
lemma coercive_scaled {A : ℝ} (A1 : 1 ≤ A) (root : Root d S.η S.ω S.r)
    (cube : S.r^3 ≤ 3*A*S.η) {δ t : ℝ} (δ0 : 0 < δ) (t0 : 0 ≤ t) :
    δ/(13*A)*(|test δ T S.r t| *(S.η+(t+S.r)^3)) ≤ test δ T S.r t*(S.η-S.ω*t-coeff d*t^3) := by
  have Ap := zero_lt_one.trans_le A1
  have rp := S.rp; have ηp := S.ηp; have c1 := one_le_coeff S.deg
  have w0 : 0 ≤ weight T S.r t*(1/(t+S.r)) := mul_nonneg weight_nonneg (by positivity)
  have size : 1/(13*A)*(S.η+(t+S.r)^3) ≤ (t+S.r)*(S.η/S.r+coeff d*t*(t+S.r)) := by
    have a : S.η ≤ (t+S.r)*(S.η/S.r) := by
      calc S.η = S.r*(S.η/S.r) := by field_simp
        _ ≤ _ := by gcongr; linarith
    have b : 1*(t*(t+S.r)^2) ≤ coeff d*(t*(t+S.r)^2) := by gcongr
    have x : S.r*(t+S.r)^2 ≤ t*(t+S.r)^2+12*A*S.η := by
      have : 0 ≤ A*S.η := by positivity
      rcases le_total S.r t with h | h
      · have : S.r*(t+S.r)^2 ≤ t*(t+S.r)^2 := by gcongr
        linarith
      · have : S.r*(t+S.r)^2 ≤ S.r*(S.r+S.r)^2 := by gcongr
        have : 0 ≤ t*(t+S.r)^2 := by positivity
        linarith [cube]
    rw [one_div,inv_mul_le_iff₀ (by positivity)]
    have u := mul_le_mul_of_nonneg_left a Ap.le
    have v := mul_le_mul_of_nonneg_left b Ap.le
    linarith [mul_le_mul_of_nonneg_right A1 ηp.le,
      mul_le_mul_of_nonneg_right A1 (by positivity : 0 ≤ t*(t+S.r)^2),
      show 0 ≤ A*(t*(t+S.r)^2) by positivity]
  have factor : S.η-S.ω*t-coeff d*t^3 = gap S.r t*((t+S.r)*((t+S.r)*(S.η/S.r+coeff d*t*(t+S.r)))/(t+S.r)) := by
    have e : S.η/S.r = coeff d*S.r^2+S.ω := by rw [div_eq_iff rp.ne',← root.2]; ring
    have : S.r+t ≠ 0 := by positivity
    have : t+S.r ≠ 0 := by positivity
    rw [e,gap]; field_simp
    linear_combination -(S.r+t)*root.2
  have sign := (bend_sign δ0.le (gap S.r t)).1
  have s0 : t+S.r ≠ 0 := by positivity
  have pos : 0 ≤ gap S.r t*bend δ (gap S.r t) := sign.trans' (by positivity)
  rw [factor,test,abs_mul,abs_of_nonneg w0,mul_div_cancel_left₀ _ s0]
  calc _ = δ*|bend δ (gap S.r t)| *(weight T S.r t*(1/(t+S.r)))*(1/(13*A)*(S.η+(t+S.r)^3)) := by ring
    _ ≤ gap S.r t*bend δ (gap S.r t)*(weight T S.r t*(1/(t+S.r)))*((t+S.r)*(S.η/S.r+coeff d*t*(t+S.r))) := by
      gcongr
    _ = _ := by ring


/-- Integrating a test with the sign of the cubic bounds the probability of a large relative gap. -/
theorem Balance.far (bal : S.Balance q) (root : Root d S.η S.ω S.r)
    (cube : S.r^3 ≤ 3*S.η) {δ : ℝ} (δ0 : 0 < δ) (δ1 : δ ≤ 1) (hL : 10^11*coeff d ≤ δ*L)
    (hr : S.r ≤ T) (hT : 8*T ≤ 1/L^39) :
    S.μ.real (S.good ∩ {x | S.B x ≤ T ∧ 2*δ ≤ |gap S.r (S.B x)|}) ≤
      10^23*coeff d/δ^3*S.θ := by
  have L1 := S.L1; have L0 := S.L0; have θ0 := S.θ_pos; have rp := S.rp; have ηp := S.ηp
  have T0 := rp.trans_le hr
  have c1 := one_le_coeff S.deg
  have d1 : 0 < (d:ℝ)-1 := by linarith [S.deg]
  have cL : 10^11*coeff d ≤ L :=
    hL.trans (mul_le_of_le_one_left L0.le δ1)
  have jet (t : ℝ) (t0 : 0 ≤ t) := test_jet δ0.le δ1 rp hr t0
  have g1 (t : ℝ) (t0 : 0 ≤ t) : |t*test δ T S.r t| ≤ 10^9/(t+S.r)^2 := by
    refine (Size.mul (show |t| ≤ t+S.r by rw [abs_of_nonneg t0]; linarith) (jet t t0).size).trans_eq ?_
    have : t+S.r ≠ 0 := by positivity
    field_simp
  have E : S.Tests (10^9) (2*T) (test δ T S.r) fun t => t*test δ T S.r t/(d-1) := by
    refine ⟨jet,fun t t0 => ?_,fun t ht => ?_,by norm_num,by linarith,by linarith,by linarith⟩
    · have := ((Jet.id rp t0).mul (jet t t0)).affine (1/(d-1)) 0
      simp only [add_zero,one_div_mul_eq_div] at this
      refine this.mono ?_ this.pos le_rfl
      have s0 : 0 < t+S.r := by linarith
      rw [abs_zero,add_zero,abs_of_pos (by positivity),show 1/((d:ℝ)-1)*(6*((t+S.r)*(10^9/(t+S.r)^3))) =
        6*10^9*(1/((d:ℝ)-1))/(t+S.r)^2 by field_simp]
      gcongr
      exact (mul_le_mul_of_nonneg_left S.inv_le (by norm_num)).trans (by linarith)
    · have e := (test_zero (δ := δ) (r := S.r) T0 ht).2
      exact ⟨e,by rw [e,mul_zero,zero_div]⟩

  let V := {x | S.B x ≤ T ∧ 2*δ ≤ |gap S.r (S.B x)|}
  have mV : MeasurableSet V :=
    (measurableSet_le S.B_measurable measurable_const).inter (measurableSet_le measurable_const
      (continuous_abs.measurable.comp ((measurable_const.sub S.B_measurable).div (measurable_const.add S.B_measurable))))
  let w := V.indicator (fun _ => δ/26*(δ^2/36))
  have iw : IntegrableOn w S.good S.μ := (integrable_const _).indicator mV
  have X := bal.bound E g1 w iw (by
    intro x _
    set t := S.B x
    have t0 := S.positive x
    have s0 : 0 < t+S.r := by positivity
    set I := |test δ T S.r t| *(S.η+(t+S.r)^3)
    have I0 : 0 ≤ I := by unfold I; positivity
    have cost : |t*test δ T S.r t| *(t+S.r)^2 ≤ I := by
      rw [abs_mul,abs_of_nonneg t0]
      calc _ ≤ (t+S.r)*|test δ T S.r t| *(t+S.r)^2 := by gcongr; linarith
        _ = |test δ T S.r t| *(0+(t+S.r)^3) := by ring
        _ ≤ _ := by unfold I; gcongr
    have small : 10*coeff d/L*(I+|t*test δ T S.r t| *(t+S.r)^2) ≤ δ/26*I := by
      have sc : 20*coeff d/L ≤ δ/26 := by
        rw [div_le_div_iff₀ L0 (by norm_num : (0:ℝ) < 26)]
        linarith
      calc _ ≤ 10*coeff d/L*(I+I) := by gcongr
        _ = 20*coeff d/L*I := by ring
        _ ≤ _ := by gcongr
    have low : w x ≤ δ/26*I := by
      refine Set.indicator_apply_le' (fun h => ?_) fun _ => by positivity
      have b := (bend_sign δ0.le (gap S.r t)).2 h.2
      have c := le_cut T0 t0 h.1
      have w0 : 0 ≤ weight T S.r t*(1/(t+S.r)) := mul_nonneg weight_nonneg (by positivity)
      unfold I
      rw [test,abs_mul,abs_of_nonneg w0]
      calc _ = δ/26*(δ^2*(1/36*(1/(t+S.r)*(1/(t+S.r)))*(1/(t+S.r)))*(0+(t+S.r)^3)) := by field_simp; ring
        _ ≤ _ := by unfold weight; gcongr
    have co := coercive_scaled (S := S) (A := 1) le_rfl root (by simpa using cube) (T := T) δ0 t0
    simp only [mul_one] at co
    unfold I at low small
    linarith only [co,low,small])
  have N := bal.second (T := 2*T) (by linarith) (by linarith) (by linarith)
  have up : S.θ*(10^6*10^9*(1+∫ x in S.good, S.localMoment q (2*T) x ∂S.μ)+
      100+10*coeff d*10^9) ≤ S.θ*(10^18*coeff d) := by
    exact mul_le_mul_of_nonneg_left (by linarith) θ0.le
  unfold w at X
  rw [setIntegral_indicator mV,setIntegral_const,smul_eq_mul] at X
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith [X.trans up,mul_pos θ0 (zero_lt_one.trans_le c1)]

end SparseEdge.TraceLaw.Noisy.Trial
