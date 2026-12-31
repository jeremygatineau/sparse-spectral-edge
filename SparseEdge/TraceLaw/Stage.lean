module

public import SparseEdge.TraceLaw.Window

@[expose] public section


/-! # One stage of the trace law

Let `Q` be the centered tilted Bernoulli matrix minus `z`, with `n+1` vertices, and let `b(η)` be the mean diagonal
entry of the imaginary part of its resolvent at `iη`. The trace law compares `b(η)` with the positive root `r` of
`c r³ + ω r = η`, where `c = d/(d-1)` and `ω` is the drift. A `Stage` needs less: `r` is the smallest size of the
trace that the test functions resolve. For the trace law it is the root (`Rooted`), for the tail of the trace
(`Nearby/TailExchange`) it is a large threshold.

The law is proved from large to small widths. A `Stage` contains a width `η` with its root `r`, a larger width
`u = R³`, and a slack `L`. The slack is larger than every constant, the loss in the diagonal bound and the squared
list degrees, but `L^200` is still smaller than every gain of the stage. All gains are powers of `n`. The section
`gains` contains the consequences which the proof uses, most of them in the form `x ≤ 1/L^100`. The probability
that the law fails at `η` will be a constant times `θ = 1/(n η r)`. -/
noncomputable section
open MeasureTheory Matrix Finset Filter Topology Real
open scoped NNReal
namespace SparseEdge.TraceLaw
open MicroLaw Resolvent
open MicroLaw.Signed MicroLaw.Signed.NoisyClose MicroLaw.Drift Green Green.Micro SingularValues
open MicroLaw.Balance.Site.Data (listDeg)

/-- A width `η` with a size `r` of the trace, a larger width `u = R³`, and a slack `L`. -/
structure Stage (d : ℝ≥0) (n : ℕ) (L : ℝ) where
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
  /-- The relative tilt is small compared with the losses in variance and fourth moment. -/
  window : s ∈ Set.Icc 0 (√(size n)/L^12)
  shift : |‖z‖^2-1| ≤ 1/L^100
  caps : Caps d z L (n+1)
  ηp : 0 < η
  Rp : 0 < R
  wide : L^200*η ≤ R^3
  short : L^200*R^4 ≤ η
  rp : 0 < r
  width : η ≤ r/L^100
  grain : 1/(size n*R^3) ≤ R
  mass : 1024 ≤ size n*η*r

namespace Stage
variable {d : ℝ≥0} {n : ℕ} {L : ℝ} (S : Stage d n L)

/-- The critical window is contained in the wider range of relative tilts. -/
lemma critical_tilt {s : ℝ} (hL : 100 ≤ L) (room : L^200 ≤ size n^(1/8:ℝ))
    (h : s ∈ Set.Icc 0 (size n^(1/8:ℝ))) : s ∈ Set.Icc 0 (√(size n)/L^12) :=
  ⟨h.1,h.2.trans (by have := size_pos n; scale [hL,room])⟩

/-- The probability of an edge. -/
abbrev p : unitInterval := tilt d S.s (n+1)
/-- The larger width. -/
abbrev u : ℝ := S.R^3
/-- The drift. -/
abbrev ω : ℝ := drift n d S.s S.z
/-- The scale `1/(nη)` of one vertex at `η`. -/
abbrev h : ℝ := 1/(size n*S.η)
/-- The scale `1/(nu)` of one vertex at `u`. -/
abbrev h₀ : ℝ := 1/(size n*S.u)
/-- The admissible failure probability `1/(nηr)`. -/
abbrev θ : ℝ := S.h/S.r
/-- The law of the full matrix. -/
abbrev law : Measure (Sample (n+1)) := fullLaw n d S.s
/-- The law of the minor. It has `n` vertices and keeps the edge probability of the full matrix. -/
abbrev minorLaw : Measure (Sample n) := bernoulliMatrix n S.p

/-- Extra spacing lets the fixed-constant exchange bound absorb the cost at the larger width. -/
def Spaced : Prop := S.η ≤ S.R^2*S.r/L^100

/-- Spacing and the upper tail bound at the larger width for the fixed-constant law. -/
structure Upper : Prop where
  spaced : S.Spaced
  bound : S.minorLaw.real {M | L*S.R < normTrace (size n) S.u (core d S.p S.z M)} ≤ 1/L^100

/-- The size `r` is the root of the cubic equation, and a negative drift is small. -/
structure Rooted : Prop where
  low : -(S.ω*S.r) ≤ 2*S.η
  root : Root d S.η S.ω S.r

/-! ### The gains of a stage -/

section gains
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
lemma wide_cost (sep : S.Spaced) : S.h₀*S.R/S.r^2 ≤ S.θ/L^100 := by
  have := S.L1; have := S.Rp; have := S.rp; have := S.ηp; have := size_pos n
  unfold Spaced at sep
  rw [S.θ_eq]; simp only [h₀]; scale

/-- The variance of an entry is close to `1/n`, and the fourth moment of an entry to `1/(dn)`. -/
lemma variance : alpha n d S.p ∈ Set.Icc 0 1 ∧ 1-alpha n d S.p ≤ 1/L^10 ∧
    gamma n d S.p ≤ 1/d ∧ 1/d-gamma n d S.p ≤ 1/L^10 := by
  have np := size_pos n; have L1 := S.L1; have dp := zero_lt_one.trans S.deg
  have dL := S.d_le; have big := S.size_le; have room := S.room
  obtain ⟨s0,s1⟩ := S.window
  have hn : (d:ℝ) ≤ size n := by scale
  obtain ⟨a0,a1,a2,g0,g1,g2⟩ := coeffs S.deg hn s0
  have x : S.s/√(size n) ≤ 1/L^12 := by
    refine (div_le_div_of_nonneg_right s1 (by positivity)).trans ?_
    scale
  have y : S.s^2/size n ≤ 1/L^12 := by
    refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ s0 s1 2) np.le).trans ?_
    scale
  have w : (d:ℝ)/size n ≤ 1/L^12 := by scale
  have fine : 10*(1/L^12) ≤ 1/L^10 := by scale
  have := (abs_le.1 a2).1
  rw [add_div,mul_div_assoc] at this
  refine ⟨⟨a0,a1⟩,by linarith,g1,g2.trans ((div_le_self (by positivity) S.deg.le).trans ?_)⟩
  rw [mul_div_assoc]; linarith
end gains

/-! ### The root as the size of the trace -/

section root
variable {η r R w : ℝ} (hd : 1 < (d:ℝ)) (L1 : 100 ≤ L) (Rp : 0 < R) (wide : L^200*η ≤ R^3) (short : L^200*R^4 ≤ η)
  (low : -(w*r) ≤ 2*η) (root : Root d η w r)
include hd low root

/-- The root is at most of the size `η^(1/3)`. -/
lemma root_cubed : r^3 ≤ 3*η := by
  linarith [root.2,mul_le_mul_of_nonneg_right (one_le_coeff hd) (pow_pos root.1 3).le]

include L1 Rp wide short

/-- The root at `η` is small against the trace at `u`. -/
lemma root_small : r ≤ R/L^60 := by
  have cube := root_cubed hd low root
  have rp := root.1
  have ηp : 0 < η := lt_of_lt_of_le (by positivity) short
  scale

/-- The width is much smaller than the root, if the drift is small. -/
lemma root_width (cL : coeff d ≤ L) (flat : L^200*|w| ≤ R^2) : η ≤ R^2*r/L^100 := by
  have rp := root.1
  have rR := root_small hd L1 Rp wide short low root
  have c0 := zero_lt_one.trans_le (one_le_coeff hd)
  have a : coeff d*r^2 ≤ R^2/(2*L^100) := by scale
  have b : w ≤ R^2/(2*L^100) := by
    refine (le_abs_self _).trans (((le_div_iff₀' (by positivity)).2 flat).trans ?_)
    scale
  calc η = (coeff d*r^2+w)*r := by linear_combination -root.2
    _ ≤ (R^2/(2*L^100)+R^2/(2*L^100))*r := by gcongr
    _ = _ := by ring
end root

variable {S} in
lemma Rooted.cube (H : S.Rooted) : S.r^3 ≤ 3*S.η := root_cubed S.deg H.low H.root

variable {S} in
lemma Rooted.small (H : S.Rooted) : S.r ≤ S.R/L^60 := root_small S.deg S.L1 S.Rp S.wide S.short H.low H.root

end Stage
end SparseEdge.TraceLaw
