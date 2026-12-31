module

public import SparseEdge.Noise.TraceBalance
public import SparseEdge.Noise.TraceStart

@[expose] public section


/-! # From the noisy deletion balance to the uniform trace estimate -/
noncomputable section
open MeasureTheory Filter Real
open scoped NNReal
namespace SparseEdge.TraceLaw.Noisy
open MicroLaw MicroLaw.Drift MicroLaw.Signed MicroLaw.Signed.NoisyClose Green Green.Micro Resolvent SingularValues
variable {n : ℕ} {d : ℝ≥0} {L O : ℝ}

namespace Trial
variable {S : Trial d n L} {q : Draw n S.F → ℝ}

/-- Pull a minor event back to the full product space. -/
lemma pull (S : Trial d n L) (V : Set (Draw n S.F)) :
    (law n d S.s S.F).real (remove S.F 0 ⁻¹' V) ≤ S.μ.real V := by
  have h := remove_law (d := d) S.s S.F (0 : Fin (n+1))
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    ((Measure.le_map_apply h.measurable.aemeasurable V).trans_eq (by rw [h.map_eq]))

/-- Transfer the minor estimate to the full matrix by rank and trace monotonicity. -/
theorem Balance.step (bal : S.Balance q) (root : Root d S.η S.ω S.r)
    (low₀ : -(S.ω*S.r) ≤ 2*S.η) {ε : ℝ} (ε0 : 0 < ε) (ε1 : ε ≤ 1) (hL : 10^12*coeff d ≤ ε*L) :
    (law n d S.s S.F).real {x | ε < |trace d S.s S.z S.F S.intensity S.η x/S.r-1|} ≤
      S.μ.real {x | L*S.R < S.B₀ x}+10^27*coeff d/ε^3*S.θ := by
  have cube := Stage.root_cubed S.deg low₀ root
  have sr : S.r ≤ 1/L^40 := by
    have h := Stage.root_small S.deg S.L1 S.Rp S.wide S.short low₀ root
    have := S.L1; have := S.L0; have := S.Rp; have := S.rp; have a := S.small
    scale
  have L1 := S.L1; have L0 := S.L0; have rp := S.rp; have ηp := S.ηp; have θ0 := S.θ_pos; have np := size_pos n
  have c1 := one_le_coeff S.deg; have Rp := S.Rp; have up := S.up
  have P0 : 0 ≤ S.μ.real {M | L*S.R < S.B₀ M} := measureReal_nonneg
  -- there is nothing to prove unless one vertex is small against `ε r`
  rcases le_total (ε/10) S.θ with large | fine
  · refine measureReal_le_one.trans (le_add_of_nonneg_of_le P0 ?_)
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    have : ε^3 ≤ ε := pow_le_of_le_one ε0.le ε1 (by decide)
    nlinarith [mul_le_mul_of_nonneg_right c1 θ0.le]
  set T := 1/L^40 with hT
  have T0 : 0 < T := by positivity
  have r1 : S.r ≤ T := sr
  have far := bal.far root cube (δ := ε/10) (T := T) (by positivity) (by linarith) (by linarith) r1 (by scale)
  set V := {M | S.B M ≤ T ∧ 2*(ε/10) ≤ |gap S.r (S.B M)|}
  -- the trace is small if the wide trace has the size `R`
  have low {M : Draw n S.F} (hM : S.B₀ M ≤ L*S.R) : S.B M ≤ T := by
    have mono := reg_mono ηp (show S.η ≤ S.u by have := S.wide; scale) (S.mat M)
    rw [reg_normTrace ηp _ np,reg_normTrace up _ np] at mono
    refine le_of_mul_le_mul_left ((le_of_mul_le_mul_left mono np).trans ?_) ηp
    have := S.short
    calc S.u*S.B₀ M ≤ S.R^3*(L*S.R) := by gcongr
      _ = L*S.R^4 := by ring
      _ ≤ _ := by scale

  let b := trace (n := n) d S.s S.z S.F S.intensity S.η
  have sub : {x | ε < |b x/S.r-1|} ⊆ remove S.F 0 ⁻¹' {M | L*S.R < S.B₀ M} ∪
      (remove S.F 0 ⁻¹' (S.good ∩ V) ∪ remove S.F 0 ⁻¹' S.goodᶜ) := by
    refine fun x hx => or_iff_not_imp_left.2 fun a => or_iff_not_imp_right.2 fun bad => ?_
    have B1 := low (M := remove S.F 0 x) (not_lt.1 a)
    have B0 := S.positive (remove S.F 0 x)
    have good : remove S.F 0 x ∈ S.good := not_not.1 bad
    have near : |b x-S.B (remove S.F 0 x)| ≤ S.h := trace_gap S.s S.z S.F S.intensity 0 x ηp
    have hx : ε < |b x/S.r-1| := hx
    refine ⟨good,B1,?_⟩
    rw [show b x/S.r-1 = (b x-S.r)/S.r by field_simp,abs_div,abs_of_pos rp,lt_div_iff₀ rp] at hx
    have h1 : S.h ≤ ε/10*S.r := by rw [S.h_eq]; gcongr
    have t := abs_sub_le (b x) (S.B (remove S.F 0 x)) S.r
    have t' := abs_sub_le (S.B (remove S.F 0 x)) S.r 0
    rw [sub_zero,sub_zero,abs_of_nonneg B0,abs_of_pos rp] at t'
    rw [gap,abs_div,abs_of_pos (by positivity : 0 < S.r+S.B (remove S.F 0 x)),le_div_iff₀ (by positivity),abs_sub_comm]
    nlinarith [abs_nonneg (S.B (remove S.F 0 x)-S.r)]

  refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans
    ((add_le_add (S.pull _) ((measureReal_union_le _ _).trans (add_le_add (S.pull _) (S.pull _)))).trans ?_))
  have rare : 2*L/size n ≤ S.θ := by
    have := S.diag_cost
    calc 2*L/size n = 2*L*S.r^2*(1/(size n*S.r^2)) := by field_simp
      _ ≤ 2*L*(1/L^40)^2*(S.θ/L^100) := by gcongr
      _ ≤ _ := by scale
  have one : S.θ ≤ coeff d/ε^3*S.θ :=
    le_mul_of_one_le_left θ0.le ((one_le_div (by positivity)).2 ((pow_le_one₀ ε0.le ε1).trans c1))
  have e : 10^23*coeff d/(ε/10)^3*S.θ = 10^26*(coeff d/ε^3*S.θ) := by ring
  have e' : 10^27*coeff d/ε^3*S.θ = 10^27*(coeff d/ε^3*S.θ) := by ring
  rw [e] at far
  rw [e']
  exact add_le_add le_rfl ((add_le_add far (S.bad_prob.trans rare)).trans (by linarith))

end Trial

/-- The signed deletion estimate with independent Gaussian coordinates. -/
def DeletionBalance (d : ℝ≥0) : Prop :=
  ∀ {n : ℕ} {L : ℝ} (S : Trial d n L), momC 2 + momC 100 ≤ L → S.Wide → ∃ q, S.Balance q

/-- The two-width proposition with any fixed positive separation exponent. -/
theorem step_at_of_balance (hd : 1 < (d:ℝ)) (balance : DeletionBalance d) {α : ℝ} (ha : 0 < α) :
    StepAt d O α := by
  intro K ε K0 hε
  have c0 := zero_lt_one.trans_le (one_le_coeff hd)
  obtain ⟨ε',ε0,ε1,le⟩ : ∃ ε', 0 < ε' ∧ ε' ≤ 1 ∧ ε' ≤ ε :=
    ⟨min ε 1,lt_min hε one_pos,min_le_right _ _,min_le_left _ _⟩
  refine ⟨10^27*coeff d/ε'^3+1024,by positivity,?_⟩

  filter_upwards [slack hd (lt_min ha (by norm_num : (0:ℝ) < 1/8)) O (max (momC 2 + momC 100) (|K|+1+10^12*coeff d/ε')), size_large (by norm_num : (0:ℝ) < 1/1000) O]
    with n ⟨L,l,LC,sl,rm,tail,caps⟩ big s z W F σ hσ η u r ηp wide₀ short₀ flat₀ low root up
  obtain ⟨mom,LC⟩ := max_le_iff.mp LC
  set N := size n
  have np := size_pos n
  have n1 := one_le_size n
  have rp := root.1
  have mp : 0 < N*η*r := by positivity
  rcases lt_or_ge (N*η*r) 1024 with mass | mass
  · refine measureReal_le_one.trans (le_add_of_nonneg_of_le measureReal_nonneg ?_)
    rw [one_le_div mp]
    linarith [show 0 ≤ 10^27*coeff d/ε'^3 by positivity]
  have L1 : 100 ≤ L := by linarith [one_le_coeff hd,sq_nonneg (l+d)]
  have L0 : 0 < L := by linarith
  have room := rm.trans (rpow_le_rpow_of_exponent_le n1 (min_le_right _ _))
  have room' := rm.trans (rpow_le_rpow_of_exponent_le n1 (min_le_left _ _))
  have u0 : 0 < u := lt_of_lt_of_le (by positivity) wide₀
  set R := u^(1/3:ℝ)
  have Rp : 0 < R := by positivity
  have eu : R^3 = u := by unfold R; scale []
  change (law n d s F).real {A | K*R < trace d s z F σ u A} ≤ N^(-α) at up
  rw [← eu] at up ⊢
  have wide' : L^200*η ≤ R^3 := by rw [eu]; exact (mul_le_mul_of_nonneg_right room' ηp.le).trans wide₀
  have short : L^200*R^4 ≤ η := by
    rw [show R^4 = u^(4/3:ℝ) by unfold R; scale []]
    exact (mul_le_mul_of_nonneg_right room' (by positivity)).trans (by
      rw [rpow_neg np.le, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at short₀
      exact (mul_comm _ _).trans_le short₀)
  have flat : L^200*|drift n d s z σ| ≤ R^2 := by
    rw [show R^2 = u^(2/3:ℝ) by unfold R; scale []]
    refine (mul_le_mul_of_nonneg_right room' (abs_nonneg _)).trans ?_
    rw [rpow_neg np.le, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at flat₀
    exact (mul_comm _ _).trans_le flat₀
  have rare : N^(-α) ≤ 1/L^100 := by
    rw [rpow_neg np.le, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) ((pow_le_pow_right₀ (by linarith : 1 ≤ L)
      (by decide : 100 ≤ 200)).trans room')
  have grain : 1/(size n*R^3) ≤ R := by
    have near := root_cube hd ηp low root
    scale [mass,near,wide',L1]

  have wide := minor_tail (d := d) s z F σ Rp grain
    (by linarith [le_abs_self K, (by positivity : 0 ≤ 10^12*coeff d/ε')] : K+1 ≤ L)
  have low₀ : -(drift n d s z σ*r) ≤ 2*η := by
    have near := root_cube hd ηp low root
    have : η^(2/3:ℝ)*r ≤ 2*η := by scale [near]
    linarith [mul_le_mul_of_nonneg_right low rp.le]
  have sep := Stage.root_width hd L1 Rp wide' short low₀ root (by linarith only [sl,hd,sq_nonneg (l+d)])
      flat
  let S : Trial d n L := {
    s := s, z := z, η := η, r := r, R := R, l := l, deg := hd, slack := sl, tail := tail, window := W.tilt
    F := F, intensity := σ, admissible := hσ, diag := caps s z W, ηp := ηp, Rp := Rp, rp := rp, mass := mass
    room := room
    shift := W.shift.trans (by
      have : O ≤ N^(1/1000:ℝ) := big
      refine (div_le_div_of_nonneg_right this (sqrt_nonneg _)).trans ?_
      scale [room,n1,L1])
    wide := wide'
    short := short
    width := Trial.width_of_spaced L1 Rp wide' short sep
    grain := grain }

  have upper : S.Wide := ⟨sep,wide.trans (up.trans rare)⟩
  obtain ⟨q,hq⟩ := balance S mom upper
  have main := hq.step root low₀ ε0 ε1 ((div_le_iff₀' ε0).1 (by linarith [abs_nonneg K]))
  rw [S.θ_eq] at main
  refine (measureReal_mono fun A hA => le.trans_lt hA).trans (main.trans ?_)
  change (minorLaw n d s F).real {M | L*R < normTrace (size n) (R^3) (minor d s z F σ M)}+
    10^27*coeff d/ε'^3*(1/(N*η*r)) ≤ _
  rw [add_div, ← div_eq_mul_one_div]
  linarith [show 0 ≤ 1024/(N*η*r) by positivity]

theorem step_of_balance (hd : 1 < (d:ℝ)) (balance : DeletionBalance d) : Step d O :=
  step_at_of_balance hd balance (by norm_num)

theorem sharp_of_balance (hd : 1 < (d:ℝ)) (balance : DeletionBalance d) : Sharp d O :=
  sharp_of_step hd (step_of_balance hd balance)

end SparseEdge.TraceLaw.Noisy
