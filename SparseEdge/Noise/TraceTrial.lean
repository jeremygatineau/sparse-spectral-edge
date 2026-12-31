module

public import SparseEdge.Noise.TraceDiagonal
public import SparseEdge.Noise.TraceMinor

@[expose] public section


/-! # Parameters and minors of one noisy two-width estimate -/
noncomputable section
open MeasureTheory Matrix Finset Filter Real
open scoped NNReal
namespace SparseEdge.TraceLaw.Noisy
open MicroLaw MicroLaw.Drift MicroLaw.Signed MicroLaw.Signed.NoisyClose Green Green.Micro Resolvent SingularValues
variable {n : ℕ} {d : ℝ≥0} {L : ℝ}

/-- Choose slack for the noisy stage. -/
lemma slack (hd : 1 < (d:ℝ)) {α : ℝ} (ha : 0 < α) (O C : ℝ) : ∀ᶠ n : ℕ in atTop, ∃ L l : ℝ, C ≤ L ∧
    100+d+coeff d+(l+d)^2 ≤ L ∧ L^200 ≤ size n^α ∧ size n^20*(2*exp (2*d-l)) ≤ 1 ∧
      ∀ s z, Window n O s z → Diagonal d z L n := by
  obtain ⟨g,hg,_,noisy⟩ := diagonal_depth hd O
  let L (N : ℕ) : ℝ := (|C|+100+d+coeff d)+((steps N:ℝ)^2+d)^2+g N
  have sp : Subpower L := ((sp_const _).add (((sp_steps.pow 2).add (sp_const _)).pow 2)).add hg
  have sub := tendsto_add_atTop_nat 1
  have c1 := one_le_coeff hd
  filter_upwards [noisy,sub.eventually ((sp.pow 200).eventually_le ha), sub.eventually (Balance.Site.Data.degree_cap d 20)] with n ⟨g0,noisy⟩ room tail
  have np := size_pos n
  have gL : g (n+1) ≤ L (n+1) := by
    unfold L; linarith only [sq_nonneg ((steps (n+1):ℝ)^2+d),abs_nonneg C,hd,c1]
  refine ⟨L (n+1),(steps (n+1):ℝ)^2,?_,?_,room,tail,fun s z W => ?_⟩
  · unfold L; linarith only [sq_nonneg ((steps (n+1):ℝ)^2+d),le_abs_self C,c1,hd,g0]
  · unfold L; linarith only [abs_nonneg C,g0]
  · intro m hm p hp u hu F σ hσ
    refine (measureReal_mono ?_).trans ((noisy s z W m hm p hp u hu F σ hσ).trans
      (div_le_div_of_nonneg_right gL np.le))
    rintro x ⟨k,hk⟩
    refine ⟨k,(mul_le_mul_of_nonneg_right gL ?_).trans_lt hk⟩
    have := reg_nonneg hu (core d p z x.1 + perturb F (size n^(-(3/4):ℝ)*√σ) x.2)
    positivity

/-- A stage with the added noise. The linear coefficient is shifted by its variance. -/
structure Trial (d : ℝ≥0) (n : ℕ) (L : ℝ) where
  /-- the tilt -/
  s : ℝ
  /-- the shift -/
  z : ℂ
  /-- the width at which the trace is estimated -/
  η : ℝ
  /-- the size of the trace at `η` which the tests resolve, in the trace law the predicted trace -/
  r : ℝ
  /-- the size `u^(1/3)` of the trace at the larger width `u` -/
  R : ℝ
  /-- the maximal degree of a list -/
  l : ℝ
  deg : 1 < (d:ℝ)
  slack : 100+d+coeff d+(l+d)^2 ≤ L
  room : L^200 ≤ size n^(1/8:ℝ)
  tail : size n^20*(2*exp (2*d-l)) ≤ 1
  window : s ∈ Set.Icc 0 (size n^(1/8:ℝ))
  shift : |‖z‖^2-1| ≤ 1/L^100
  ηp : 0 < η
  Rp : 0 < R
  wide : L^200*η ≤ R^3
  short : L^200*R^4 ≤ η
  rp : 0 < r
  width : η ≤ r/L^100
  grain : 1/(size n*R^3) ≤ R
  mass : 1024 ≤ size n*η*r

  F : Noise
  intensity : ℝ
  admissible : intensity ∈ Set.Icc 0 (size n^(1/8:ℝ))
  diag : Diagonal d z L n

namespace Trial
variable (S : Trial d n L)
/-- The probability of an edge. -/
abbrev p : unitInterval := tilt d S.s (n+1)
/-- The larger width. -/
abbrev u : ℝ := S.R^3
/-- The scale `1/(nη)` of one vertex at `η`. -/
abbrev h : ℝ := 1/(size n*S.η)
/-- The scale `1/(nu)` of one vertex at `u`. -/
abbrev h₀ : ℝ := 1/(size n*S.u)
/-- The admissible failure probability `1/(nηr)`. -/
abbrev θ : ℝ := S.h/S.r
include S
lemma L1 : 100 ≤ L := by linarith [S.slack,S.deg,one_le_coeff S.deg,sq_nonneg (S.l+d)]
lemma L0 : 0 < L := by linarith [S.L1]
lemma fine : 1/L^100 ≤ 1/L^10 := one_div_pow_le_one_div_pow_of_le (by linarith [S.L1]) (by decide)
lemma d_le : (d:ℝ) ≤ L := by linarith [S.slack,one_le_coeff S.deg,sq_nonneg (S.l+d)]
lemma c_le : coeff d ≤ L := by linarith [S.slack,S.deg,sq_nonneg (S.l+d)]
lemma inv_le : 1/((d:ℝ)-1) ≤ coeff d := by
  have := S.deg
  rw [show coeff d = d/((d:ℝ)-1) by unfold coeff; field_simp]
  gcongr
lemma l_le : (S.l+d)^2 ≤ L := by linarith [S.slack,S.deg,one_le_coeff S.deg]
lemma up : 0 < S.u := pow_pos S.Rp 3

lemma h_pos : 0 < S.h := by have := size_pos n; have := S.ηp; positivity
lemma h₀_pos : 0 < S.h₀ := by have := size_pos n; have := S.up; positivity
lemma θ_pos : 0 < S.θ := div_pos S.h_pos S.rp
lemma h_eq : S.h = S.θ*S.r := (div_mul_cancel₀ _ S.rp.ne').symm

/-- `θ` is the inverse of the predicted count `n η r`. -/
lemma θ_eq : S.θ = 1/(size n*S.η*S.r) := by
  have := S.rp; have := S.ηp; have := size_pos n
  simp only [θ,h]; field_simp

lemma θ_le : S.θ ≤ 1/1024 := by rw [S.θ_eq]; exact one_div_le_one_div_of_le (by norm_num) S.mass

/-- The size is larger than every power of the slack that occurs. -/
lemma size_le : L^1600 ≤ size n := by
  have := S.L1; have := size_pos n; have := S.room; scale

/-- The trace at `u` is small. -/
lemma small : S.R ≤ 1/L^40 := by
  have L1 := S.L1; have Rp := S.Rp; have ηp := S.ηp; have wide := S.wide; have short := S.short
  scale

/-- One vertex and the width are small against the size `r`. -/
lemma order : S.η ≤ S.r/L^100 ∧ S.h ≤ S.r/1024 ∧ S.h₀ ≤ S.h := by
  have L1 := S.L1; have Rp := S.Rp; have rp := S.rp; have ηp := S.ηp; have np := size_pos n
  have wide := S.wide
  refine ⟨S.width,?_,one_div_le_one_div_of_le (by positivity) (by gcongr; scale)⟩
  linarith [(div_le_iff₀ rp).1 S.θ_le]


omit S in
/-- Strong spacing implies the width condition needed to construct a stage. -/
lemma width_of_spaced {η r R L : ℝ} (L1 : 100 ≤ L) (Rp : 0 < R)
    (wide : L^200*η ≤ R^3) (short : L^200*R^4 ≤ η) (sep : η ≤ R^2*r/L^100) : η ≤ r/L^100 := by
  have ηp : 0 < η := lt_of_lt_of_le (by positivity) short
  have rp : 0 < r := pos_of_mul_pos_right
    (lt_of_lt_of_le (by positivity) ((le_div_iff₀ (by positivity)).1 sep)) (by positivity)
  have : R ≤ 1 := by scale
  scale

/-- The diagonal bound can fail at a cost much smaller than `θ` at every stage. -/
lemma diag_cost : 1/(size n*S.r^2) ≤ S.θ/L^100 := by
  have := S.L1; have := S.rp; have := S.ηp; have := size_pos n; have := S.width
  rw [S.θ_eq]; scale

/-- Spacing makes the cost of an irregular vertex small against `θ`. -/
lemma wide_cost (sep : S.η ≤ S.R^2*S.r/L^100) : S.h₀*S.R/S.r^2 ≤ S.θ/L^100 := by
  have := S.L1; have := S.Rp; have := S.rp; have := S.ηp; have := size_pos n
  rw [S.θ_eq]; simp only [h₀]; scale

lemma edges : size n*S.p.val ≤ d := by
  have := S.d_le; have := S.L1; have := S.size_le; have np := size_pos n; have dp := zero_lt_one.trans S.deg
  have dn : (d:ℝ) ≤ size n := by scale
  rw [mul_comm]
  exact (le_div_iff₀ np).1 (tilt_le dp dn S.window.1)

/-- A pair of tests which vanish for traces above `T`. Their sizes are `a (t+r)⁻³` and `L (t+r)⁻²`. -/
structure Tests (a T : ℝ) (f ψ : ℝ → ℝ) : Prop where
  first : ∀ t, 0 ≤ t → Jet (a/(t+S.r)^3) (t+S.r) f t
  second : ∀ t, 0 ≤ t → Jet (L/(t+S.r)^2) (t+S.r) ψ t
  zero : ∀ t, T ≤ t → f t = 0 ∧ ψ t = 0
  pos : 0 ≤ a
  le : a ≤ L
  root : S.r ≤ T
  small : T ≤ 1/L^39

abbrev μ := minorLaw n d S.s S.F
abbrev mat := minor (n := n) d S.s S.z S.F S.intensity
abbrev B (x : Draw n S.F) := normTrace (size n) S.η (S.mat x)
abbrev B₀ (x : Draw n S.F) := normTrace (size n) S.u (S.mat x)
abbrev ω := drift n d S.s S.z S.intensity
def good : Set (Draw n S.F) :=
  {x | ¬ HighDiag (S.mat x) S.η (size n) L ∧ ¬ HighDiag (S.mat x) S.u (size n) L}

structure Wide : Prop where
  spaced : S.η ≤ S.R^2*S.r/L^100
  bound : S.μ.real {x | L*S.R < S.B₀ x} ≤ 1/L^100

lemma high_meas (η : ℝ) :
    MeasurableSet {x | HighDiag (S.mat x) η (size n) L} := by
  have hq := minor_meas (n := n) (d := d) S.s S.z S.F S.intensity
  simp only [HighDiag, Set.ofPred_exists]
  refine MeasurableSet.iUnion fun i => measurableSet_lt ?_
    (Complex.measurable_im.comp (measurable_res hq i i))
  exact measurable_const.mul (((measurable_const.add (measurable_reg hq)).div_const _).add_const _)

lemma good_meas : MeasurableSet S.good :=
  (S.high_meas S.η).compl.inter (S.high_meas S.u).compl

lemma bad_prob : S.μ.real S.goodᶜ ≤ 2*L/size n := by
  have bound {η : ℝ} (he : 0 < η) :=
    S.diag n n.le_succ S.p (S.edges) η he S.F S.intensity S.admissible
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add (bound S.ηp) (bound S.up)).trans_eq (by ring)))
  intro x hx
  by_contra h
  exact hx ⟨(not_or.mp h).1,(not_or.mp h).2⟩

lemma positive (x : Draw n S.F) : 0 ≤ S.B x := normTrace_nonneg S.ηp _ (size_pos n).le
lemma B_measurable : Measurable S.B := B_meas _ _ _ _ _
lemma B₀_measurable : Measurable S.B₀ := B_meas _ _ _ _ _

end Trial
end SparseEdge.TraceLaw.Noisy
