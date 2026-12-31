module

public import SparseEdge.Nearby.TailScale
public import SparseEdge.Nearby.TailStep

@[expose] public section


/-! # The tail of the trace at the scale `n^(-3/4)`

The iteration of `TailStep` is applied at the width `η = κ n^(-3/4)` and at the thresholds `y n^(-1/4)`. Only traces below
`n^(-α)` are considered. The trace at the larger width `u = n^(-9/16-α/2)` is large with a probability of at most
`C n^(-1/4+2α/3)`. The product of this probability with `h r`, where `h ≤ n^(-1/4)` and `r ≤ n^(-α)`, is smaller than `n^(-1/2)`
by a power of `n`. So the exchange needs no weight which restricts the trace at `u`. The result is `minor_tail`. -/
noncomputable section
open MeasureTheory Matrix Finset Filter Topology Real
open scoped NNReal
namespace SparseEdge.Nearby.Tail
open MicroLaw Resolvent TraceLaw TraceLaw.Stage
open MicroLaw.Signed MicroLaw.Signed.NoisyClose MicroLaw.Drift Green Green.Micro SingularValues
variable {d : ℝ≥0}

/-- The bound at one threshold, for a stage with the width `κ ν³` and the smallest threshold `y₁ ν`. -/
lemma of_stage {n : ℕ} {L ν κ K B C Δ T y₁ y ρ : ℝ} (S : Stage d n L) (hη : S.η = κ*ν^3) (hr : S.r = y₁*ν)
    (νN : size n = 1/ν^4) (νp : 0 < ν) (κ1 : 1 ≤ κ) (hκ : κ ≤ K*(1+S.s)) (dr : |S.ω*√(size n)-S.s| ≤ B)
    (hy₁ : y₁ = 1024+4*|K|+4*|B|) (hy : 243*y₁ ≤ y) (LC : 10^9*coeff d ≤ L) (hC : C = 10^5*(10^21*coeff d)^3)
    (T0 : 0 ≤ T) (cap : 2048*T ≤ 1/L^39) (hP : S.minorLaw.real {M | L*S.R < S.B₀ M} ≤ ρ)
    (t₁ : 4*L^12*(1/(size n*S.R^2)) ≤ Δ/C/4) (t₂ : 6*L^13/size n ≤ Δ/C/4)
    (t₃ : 2*L^10*(ν*(2048*T))*ρ ≤ Δ/C/4) (t₄ : 1/size n ≤ Δ/C/4) :
    S.minorLaw.real {M | y*ν ≤ S.B M ∧ S.B M ≤ T} ≤ C/y^3+Δ/ν^2/y^2 := by
  have np := size_pos n; have L0 := S.L0; have h0 := S.h_pos; have Rp := S.Rp
  have c1 := one_le_coeff S.deg
  have C0 : 0 < C := by rw [hC]; positivity
  have y₁0 : 0 < y₁ := by rw [hy₁]; positivity
  have y0 : 0 < y := by linarith
  have κ0 : 0 < κ := by linarith
  have steep : ∀ r, S.r ≤ r → Steep S r := fun r hr' t ht => by
    rw [hr] at hr'
    have near := (abs_le.1 dr).1
    have root : √(size n) = 1/ν^2 := by rw [νN]; scale []
    rw [hη]
    refine steep_of (K := K) (B := B) (s := S.s) (y := y₁) νp c1 S.window.1 ?_ hκ hy₁.ge (by linarith)
    rw [root,mul_one_div,neg_le_sub_iff_le_add] at near
    exact (le_div_iff₀ (by positivity : 0 < ν^2)).1 (by linarith : S.s-B ≤ S.ω/ν^2)
  have hh : S.h = ν/κ := by
    change 1/(size n*S.η) = _
    rw [hη,νN]; field_simp
  have rare : Rare S (2048*T) (Δ/C) := by
    have P' : S.minorLaw.real S.tameᶜ ≤ ρ := by
      refine le_of_eq_of_le ?_ hP
      congr 1; ext M; exact not_le (a := S.B₀ M) (b := L*S.R)
    have h₀ : S.h₀*S.R = 1/(size n*S.R^2) := by
      change 1/(size n*S.R^3)*S.R = _; field_simp
    unfold Rare
    rw [h₀,hh]
    have : 2*L^10*(ν/κ*(2048*T))*S.minorLaw.real S.tameᶜ ≤ 2*L^10*(ν*(2048*T))*ρ := by
      gcongr; exact div_le_self νp.le κ1
    linarith
  have main := three_steps (S := S) (r := y*ν) (T := T) steep LC (by rw [hr,← mul_assoc]; gcongr) T0 le_rfl cap rare
  rw [← hC,hh] at main
  refine main.trans ?_
  have e₁ : ν/κ/(y*ν) ≤ 1/y := by
    rw [show ν/κ/(y*ν) = 1/(κ*y) by field_simp]
    exact one_div_le_one_div_of_le y0 (le_mul_of_one_le_left y0.le κ1)
  calc _ ≤ C*((1/y)^3+Δ/C/(y*ν)^2) := by gcongr
    _ = _ := by field_simp

/-- **The cubic tail of the trace of the minor**, at all widths `κ n^(-3/4)` with `1 ≤ κ ≤ K (1+s)`. -/
theorem minor_tail (hd : 1 < (d:ℝ)) (O K : ℝ) {α : ℝ} (α0 : 0 < α) (α1 : α ≤ 1/20) : ∃ C y₀ : ℝ, 0 ≤ C ∧ 1 ≤ y₀ ∧
    ∀ᶠ n : ℕ in atTop, ∀ s z, Window n O s z → s ≤ size n^(1/16:ℝ) → ∀ κ ∈ Set.Icc 1 (K*(1+s)), ∀ y, y₀ ≤ y →
      (bernoulliMatrix n (tilt d s (n+1))).real
        {M | y*size n^(-(1/4):ℝ) ≤ normTrace (size n) (κ*(size n^(-(1/4):ℝ))^3) (core d (tilt d s (n+1)) z M) ∧
          normTrace (size n) (κ*(size n^(-(1/4):ℝ))^3) (core d (tilt d s (n+1)) z M) ≤ size n^(-α)} ≤
        C/y^3+size n^(-(α/4))/y^2 := by
  obtain ⟨C₁,C₁0,wide⟩ := wide_prob hd O α0 α1
  have c1 := one_le_coeff hd
  obtain ⟨C₀,hC₀⟩ : ∃ C, C = 10^5*(10^21*coeff d)^3 := ⟨_,rfl⟩
  have C₀0 : 0 < C₀ := by rw [hC₀]; positivity
  obtain ⟨y₁,hy₁⟩ : ∃ y, y = 1024+4*|K|+4*|2*O+2| := ⟨_,rfl⟩
  have y₁1 : 1024 ≤ y₁ := by linarith [abs_nonneg K,abs_nonneg (2*O+2)]
  refine ⟨C₀,243*y₁,C₀0.le,by linarith,?_⟩
  have e0 : 0 < α/100 := by positivity
  filter_upwards [wide,exists_slack_below hd O (10^9*coeff d) e0,drift_tilt hd O,size_large e0 (|K|+2),size_large e0 (|O|+1),
    size_large e0 (C₁+1),size_large e0 C₀,size_large e0 2048]
    with n wide ⟨L,l,LC,slack,room,tail,caps⟩ dr bK bO bC bC₀ b2 s z W s1 κ hκ y hy
  have np := size_pos n
  have n1 := one_le_size n
  have L1 : 100 ≤ L := by linarith [sq_nonneg (l+d)]
  obtain ⟨q,q1,q2,Re,qa,qb,qc⟩ := powers α0 α1 n
  rw [qc] at bK bO bC bC₀ b2
  have room' : L^200 ≤ size n^(1/8:ℝ) := room.trans (rpow_le_rpow_of_exponent_le n1 (by linarith))
  rw [qc] at room
  obtain ⟨ν,hν⟩ : ∃ ν, ν = size n^(-(1/4):ℝ) := ⟨_,rfl⟩
  have νp : 0 < ν := by rw [hν]; positivity
  have νN : size n = 1/ν^4 := by rw [hν]; scale []
  have q0 : 0 < q := by linarith
  have prob := wide s z W s1 L L1
  generalize wideSize α n = R at Re prob
  have Rp : 0 < R := by rw [Re]; positivity
  have κ1 := hκ.1
  have s0 := W.tilt.1
  have top : κ ≤ q^(1/100:ℝ)*(2*size n^(1/16:ℝ)) := by
    have : 1 ≤ size n^(1/16:ℝ) := one_le_rpow n1 (by norm_num)
    exact hκ.2.trans (mul_le_mul ((le_abs_self K).trans (by linarith)) (by linarith) (by linarith) (by positivity))
  obtain ⟨⟨shift,wideη,short,width,grain,_⟩,cap,t₁,t₂,t₃,t₄⟩ :=
    budget n1 q1 q2 L1 room κ1 top y₁1 C₀0 bC₀ b2 hν Re
  have prob := prob.trans (by gcongr; linarith : _ ≤ q^(1/100:ℝ)/(size n*R^4))
  have mass : 1024 ≤ size n*(κ*ν^3)*(y₁*ν) := by
    rw [show size n*(κ*ν^3)*(y₁*ν) = κ*y₁ by rw [νN]; field_simp]
    nlinarith
  have near : |‖z‖^2-1| ≤ 1/L^100 := W.shift.trans ((div_le_div_of_nonneg_right
    ((le_abs_self O).trans (by linarith) : O ≤ q^(1/100:ℝ)) (sqrt_nonneg _)).trans shift)
  have y₁0 : 0 < y₁ := by linarith
  have κ0 : 0 < κ := by linarith
  let S : Stage d n L := {
    s := s, z := z, η := κ*ν^3, r := y₁*ν, R := R, l := l, deg := hd, slack := slack, tail := tail, window := Stage.critical_tilt L1 room' W.tilt
    caps := caps s z W, ηp := by positivity, Rp := Rp, rp := by positivity, wide := wideη, short := short
    width := Stage.width_of_spaced L1 Rp wideη short width, grain := grain, room := room', shift := near, mass := mass }
  have main := of_stage S (y := y) (T := 1/q) rfl rfl νN νp κ1 hκ.2 (dr s z W) hy₁ hy LC hC₀ (by positivity) cap
    prob t₁ t₂ t₃ t₄
  have e : size n^(-(1/2):ℝ)*q^(-(1/4):ℝ)/ν^2 = q^(-(1/4):ℝ) := by rw [hν]; scale []
  rw [e] at main
  rw [qa,qb,← hν]
  exact main

end SparseEdge.Nearby.Tail
