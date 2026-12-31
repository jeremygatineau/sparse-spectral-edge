module

public import SparseEdge.Coarse.Widths
public import SparseEdge.Edge.Cubic
public import SparseEdge.Tools.Scale
public import SparseEdge.Vertex.Bounds

@[expose] public section


/-! # The critical window and the cubic equation

The trace law concerns the matrix `Q = (A - p 11ᵀ)/√d - z` with `n+1` vertices, where the entries of `A` are
independent Bernoulli variables with the edge probability `p` at a tilt `s`. In the critical `Window` the tilt is at
most `n^(1/8)`, and `|z|² = 1 + O(n^(-1/2))`. Then the drift `ω` is `s/√n + O(1/√n)` (`drift_tilt`).

The prediction for the trace at the width `η` is the positive root `r` of `c r³ + ω r = η` with `c = d/(d-1)`. It
increases with `η` (`root_mono`) and has the order `η^(1/3)` if `|ω| ≤ η^(2/3)` (`root_cube`, `root_low`).

The theorem `exists_slack` collects all losses of the proof in one number `L`, which is smaller than any power of `n`:
constants, the loss in the diagonal bound, and the squared degrees of the lists. -/
noncomputable section
open MeasureTheory Matrix Finset Filter Topology Real
open scoped NNReal
namespace SparseEdge.TraceLaw
open MicroLaw Resolvent
open MicroLaw.Signed MicroLaw.Signed.NoisyClose MicroLaw.Drift Green Green.Micro SingularValues

/-- The law of the full matrix with `n+1` vertices at tilt `s`. -/
abbrev fullLaw (n : ℕ) (d : ℝ≥0) (s : ℝ) : Measure (Sample (n+1)) := bernoulliMatrix (n+1) (tilt d s (n+1))

/-- The trace per vertex of the full centered matrix at width `η`. -/
def trace (d : ℝ≥0) (s : ℝ) (z : ℂ) {n : ℕ} (η : ℝ) (A : Sample (n+1)) : ℝ :=
  normTrace (size n) η (core d (tilt d s (n+1)) z A)

lemma trace_nonneg {d : ℝ≥0} {s η : ℝ} {z : ℂ} {n : ℕ} (hη : 0 < η) (A : Sample (n+1)) : 0 ≤ trace d s z η A :=
  normTrace_nonneg hη _ (size_pos n).le

/-- The coefficient `ω = 1 - α/|z|²` of the linear term, where `α/n` is the variance of an entry. -/
def drift (n : ℕ) (d : ℝ≥0) (s : ℝ) (z : ℂ) : ℝ := 1-alpha n d (tilt d s (n+1))/‖z‖^2

/-- The fourth moment of an entry, times the number of vertices. -/
def gamma (n : ℕ) (d : ℝ≥0) (p : unitInterval) : ℝ := size n*(bitVar d p*bitSlope d p^2)

/-- The tilts and shifts of the critical window: `0 ≤ s ≤ n^(1/8)` and `|z|² = 1 + O(n^(-1/2))`. -/
structure Window (n : ℕ) (O s : ℝ) (z : ℂ) : Prop where
  tilt : s ∈ Set.Icc 0 (size n^(1/8:ℝ))
  shift : |‖z‖^2-1| ≤ O/√(size n)

/-- The distance of the shift from the unit circle. -/
lemma circle_gap (z : ℂ) : ‖z-unitDir z‖ ≤ |‖z‖^2-1| := by
  rw [radial_distance,show ‖z‖^2-1 = (‖z‖-1)*(‖z‖+1) by ring,abs_mul]
  exact le_mul_of_one_le_right (abs_nonneg _) (by rw [abs_of_nonneg (by positivity)]; linarith [norm_nonneg z])

/-- There is at least one vertex. -/
lemma one_le_size (n : ℕ) : 1 ≤ size n := by unfold size; exact_mod_cast n.succ_pos

/-- Every power of the size is eventually large. -/
lemma size_large {e : ℝ} (he : 0 < e) (C : ℝ) : ∀ᶠ n : ℕ in atTop, C ≤ size n^e :=
  ((tendsto_rpow_atTop he).comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).eventually_ge_atTop C

variable {d : ℝ≥0}

/-! ### The variance and the drift -/

/-- The variance and the fourth moment of an entry in the critical window, times `n`. -/
lemma coeffs {n : ℕ} {s : ℝ} (hd : 1 < (d:ℝ)) (hn : (d:ℝ) ≤ size n) (hs : 0 ≤ s) :
    let p := tilt d s (n+1)
    let w := s/√(size n)
    0 ≤ alpha n d p ∧ alpha n d p ≤ 1 ∧ |alpha n d p-(1-w)| ≤ (s^2+2*d)/size n ∧
    0 ≤ gamma n d p ∧ gamma n d p ≤ 1/d ∧ 1/d-gamma n d p ≤ (w+5*d/size n)/d := by
  intro p w
  have dp := zero_lt_one.trans hd
  have np := size_pos n
  let b := size n*p.val/d
  have h0 := p.property.1
  have b0 : 0 ≤ b := by positivity
  have hp : p.val ≤ d/size n := tilt_le dp hn hs
  have bu : b ≤ 1 := by rw [div_le_one dp,mul_comm]; exact (le_div_iff₀ np).mp hp
  have be : b-(1-w) ∈ Set.Icc (0:ℝ) ((s^2+d)/size n) := tilt_expansion dp hn hs
  have ae : alpha n d p = b*(1-p.val) := by unfold alpha b bitVar; ring
  have cg := tilted_cov_coeff (s := s) (n := n+1) dp hn hs
  have eg : size n*d*(bitVar d p*bitSlope d p^2) = gamma n d p*d := by unfold gamma; ring
  change 1-(w+5*d/size n) ≤ size n*d*(bitVar d p*bitSlope d p^2) ∧ size n*d*(bitVar d p*bitSlope d p^2) ≤ 1 at cg
  rw [eg] at cg
  have gu := (le_div_iff₀ dp).2 cg.2
  refine ⟨mul_nonneg np.le (bitVar_nonneg _ _),ae.le.trans (mul_le_of_le_one_right (by positivity)
    (sub_le_self _ h0) |>.trans bu),?_,mul_nonneg np.le (mul_nonneg (bitVar_nonneg _ _) (sq_nonneg _)),gu,?_⟩
  · rw [ae,abs_le,add_div,show 2*(d:ℝ)/size n = 2*(d/size n) by ring]
    have ub := be.2
    rw [add_div] at ub
    constructor <;> nlinarith [be.1,mul_nonneg b0 h0,mul_le_of_le_one_left h0 bu,div_nonneg (sq_nonneg s) np.le]
  · rw [sub_le_iff_le_add,div_le_iff₀ dp,add_mul,div_mul_cancel₀ _ dp.ne']; linarith [cg.1]

/-- The drift is `s/√n` up to `O(1/√n)`. -/
lemma drift_tilt (hd : 1 < (d:ℝ)) (O : ℝ) : ∀ᶠ n : ℕ in atTop, ∀ s z, Window n O s z →
    |drift n d s z*√(size n)-s| ≤ 2*O+2 := by
  filter_upwards [size_large (by norm_num : (0:ℝ) < 1/8) (2*O+2*d+2)] with n big s z ⟨⟨s0,s1⟩,hz⟩
  have np := size_pos n
  have d0 : (0:ℝ) < d := by linarith
  set y := size n^(1/8:ℝ) with hy
  have yq : √(size n) = y^4 := by scale [hy]
  have yn : size n = y^8 := by scale [hy]
  have y0 : 0 < y := by positivity
  rw [yq,le_div_iff₀ (by positivity)] at hz
  have O0 : 0 ≤ O := le_trans (by positivity) hz
  have y1 : 1 ≤ y := by linarith
  have yp : y ≤ y^4 := le_self_pow₀ y1 (by decide)
  have mean := (coeffs hd (by rw [yn]; linarith [le_self_pow₀ y1 (by decide : 8 ≠ 0)]) s0).2.2.1
  rw [yq,yn] at mean
  rw [yq]
  set a := alpha n d (tilt d s (n+1)) with ha
  set t := s/y^4 with ht
  have t0 : 0 ≤ t := by positivity
  have t1 : t ≤ 1 := (div_le_one (by positivity)).2 (s1.trans yp)
  have m : |(a-(1-t))*y^4| ≤ 1 := by
    rw [abs_mul,abs_of_pos (pow_pos y0 4)]
    calc _ ≤ (s^2+2*d)/y^8*y^4 := by gcongr
      _ = (s^2+2*d)/y^4 := by field_simp
      _ ≤ 1 := (div_le_one (by positivity)).2 (by
        have := pow_le_pow_left₀ s0 s1 2
        have y2 : 2 ≤ y := by linarith
        ladder y2)
  have zl : 1/2 ≤ ‖z‖^2 := by
    by_contra! h
    have : 1/2*y^4 ≤ |‖z‖^2-1| *y^4 := by gcongr; linarith [neg_abs_le (‖z‖^2-1)]
    linarith
  have e : (drift n d s z*y^4-s)*‖z‖^2 = (1-t)*((‖z‖^2-1)*y^4)-(a-(1-t))*y^4 := by
    have zz : ‖z‖ ≠ 0 := by rintro h; norm_num [h] at zl
    rw [drift,← ha,ht]; field_simp; ring
  have b : |(drift n d s z*y^4-s)*‖z‖^2| ≤ O+1 := by
    rw [e]
    refine (abs_sub _ _).trans (add_le_add ?_ m)
    rw [abs_mul,abs_mul,abs_of_pos (pow_pos y0 4),abs_of_nonneg (by linarith)]
    exact (mul_le_of_le_one_left (by positivity) (by linarith)).trans hz
  rw [abs_mul,abs_of_pos (by linarith : 0 < ‖z‖^2)] at b
  nlinarith [abs_nonneg (drift n d s z*y^4-s)]

/-- The same bound for the absolute value. -/
lemma drift_le (hd : 1 < (d:ℝ)) (O : ℝ) : ∀ᶠ n : ℕ in atTop, ∀ s z, Window n O s z →
    |drift n d s z| *√(size n) ≤ s+2*O+2 := by
  filter_upwards [drift_tilt hd O] with n h s z W
  rw [← abs_of_nonneg (sqrt_nonneg (size n)),← abs_mul]
  linarith [abs_sub_abs_le_abs_sub (drift n d s z*√(size n)) s,h s z W,abs_of_nonneg W.tilt.1]

/-! ### The root of the cubic -/

section
variable {η v w r R : ℝ}

/-- The number `r` is the positive root of `c r³ + w r = η`. -/
def Root (d η w r : ℝ) : Prop := 0 < r ∧ coeff d*r^3+w*r = η

lemma root_exists (hd : 1 < (d:ℝ)) (hη : 0 < η) (w : ℝ) : ∃ r, Root d η w r := by
  obtain ⟨r,⟨hr,h⟩,_⟩ := SparseEdge.Window.positive_root (div_pos (zero_lt_one.trans_le (one_le_coeff hd)) hη) (w/η)
  exact ⟨r,hr,by field_simp at h; linarith⟩

/-- The root increases with the width, for a drift of either sign. -/
lemma root_mono (hd : 1 < (d:ℝ)) (hv : 0 < v) (le : η ≤ v) (h : Root d η w r) (H : Root d v w R) : r ≤ R := by
  by_contra! lt
  have c := zero_lt_one.trans_le (one_le_coeff hd)
  have E : R*(coeff d*R^2+w) = v := by linear_combination H.2
  have pos : 0 < coeff d*R^2+w := pos_of_mul_pos_right (E ▸ hv) H.1.le
  have sq : coeff d*R^2+w ≤ coeff d*r^2+w := by have := H.1; gcongr
  linarith [mul_lt_mul lt sq pos h.1.le,h.2]

/-- A root is at most twice the cube root of its width. -/
lemma root_cube (hd : 1 < (d:ℝ)) (hη : 0 < η) (hw : -η^(2/3:ℝ) ≤ w) (h : Root d η w r) :
    r ≤ 2*η^(1/3:ℝ) := by
  obtain ⟨rp,e⟩ := h
  set x := η^(1/3:ℝ) with hx
  have x3 : η = x^3 := by scale [hx]
  rw [show η^(2/3:ℝ) = x^2 by scale [hx]] at hw
  have xp : 0 < x := by positivity
  by_contra! far
  have a := mul_le_mul_of_nonneg_right (one_le_coeff hd) (pow_pos rp 3).le
  have b := mul_le_mul_of_nonneg_right hw rp.le
  have c := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) far.le 2) rp.le
  nlinarith [pow_pos xp 3,mul_lt_mul_of_pos_left far (pow_pos xp 2)]

/-- If `|ω| ≤ η^(2/3)`, then the root is at least of the order `η^(1/3)`. -/
lemma root_low (hd : 1 < (d:ℝ)) (hη : 0 < η) (h : Root d η w r) (hw : |w| ≤ η^(2/3:ℝ)) :
    η^(1/3:ℝ) ≤ 2*coeff d*r := by
  obtain ⟨rp,e⟩ := h
  have c1 := one_le_coeff hd
  set t := η^(1/3:ℝ) with ht
  have tp : 0 < t := by positivity
  rw [show η^(2/3:ℝ) = t^2 by scale [ht]] at hw
  rw [show η = t^3 by scale [ht]] at e
  by_contra! small
  have a : w*r ≤ t^2*r := mul_le_mul_of_nonneg_right ((le_abs_self w).trans hw) rp.le
  have b : 2*r ≤ t := (mul_le_mul_of_nonneg_right (by linarith) rp.le).trans small.le
  have b₂ : (2*r)^2 ≤ t^2 := by gcongr
  have c : coeff d*r*(2*r)^2 ≤ coeff d*r*t^2 := by gcongr
  nlinarith [mul_lt_mul_of_pos_right small (pow_pos tp 2),pow_pos tp 3,
    mul_le_mul_of_nonneg_right c1 (by positivity : 0 ≤ r*t^2)]

end

/-! ### The slack -/

/-- **One slack for all losses.** It exceeds a given constant `C`, and `L^200` is at most a given small power of `n`. -/
theorem exists_slack_below (hd : 1 < (d:ℝ)) (O C : ℝ) {e : ℝ} (he : 0 < e) : ∀ᶠ n : ℕ in atTop, ∃ L l : ℝ, C ≤ L ∧
    100+d+coeff d+(l+d)^2 ≤ L ∧ L^200 ≤ size n^e ∧ size n^20*(2*exp (2*d-l)) ≤ 1 ∧
      ∀ s z, Window n O s z → Caps d z L (n+1) := by
  obtain ⟨c,hc,diag⟩ := core_diagonals hd
  let L (N : ℕ) : ℝ := (|C|+100+d+coeff d)+c N+((steps N:ℝ)^2+d)^2
  have sp : Subpower L := ((sp_const _).add hc).add (((sp_steps.pow 2).add (sp_const _)).pow 2)
  have sub := tendsto_add_atTop_nat 1
  have c1 := one_le_coeff hd
  filter_upwards [sub.eventually diag,sub.eventually ((sp.pow 200).eventually_le he),
    sub.eventually (Balance.Site.Data.degree_cap d 20),
    size_large (by norm_num : (0:ℝ) < 1/4) O] with n ⟨c0,diag⟩ room tail big
  have np := size_pos n
  have cL : c (n+1) ≤ L (n+1) := by
    change _ ≤ (|C|+100+d+coeff d)+c (n+1)+_
    linarith only [sq_nonneg ((steps (n+1):ℝ)^2+d),abs_nonneg C,hd,c1]
  refine ⟨L (n+1),(steps (n+1):ℝ)^2,?_,?_,room,tail,fun s z W => ?_⟩
  · change C ≤ (|C|+100+d+coeff d)+c (n+1)+_
    linarith only [sq_nonneg ((steps (n+1):ℝ)^2+d),c0,le_abs_self C,c1,hd]
  · change _ ≤ (|C|+100+d+coeff d)+c (n+1)+_
    linarith only [abs_nonneg C,c0]
  · have near : ‖z-unitDir z‖ ≤ 1/size n^(1/4:ℝ) := by
      refine (circle_gap z).trans (W.shift.trans ((div_le_div_of_nonneg_right big (sqrt_nonneg _)).trans ?_))
      scale []
    intro m hm p hp u hu
    refine (measureReal_mono ?_).trans ((diag z near m hm p hp u hu).trans
      (div_le_div_of_nonneg_right (by linarith only [cL]) (Nat.cast_nonneg _)))
    rintro A ⟨k,hk⟩
    refine ⟨k,(mul_le_mul_of_nonneg_right cL ?_).trans_lt hk⟩
    have := reg_nonneg hu (core d p z A)
    positivity

/-- The slack of the trace law is at most `n^(1/200000)`. -/
theorem exists_slack (hd : 1 < (d:ℝ)) (O C : ℝ) : ∀ᶠ n : ℕ in atTop, ∃ L l : ℝ, C ≤ L ∧
    100+d+coeff d+(l+d)^2 ≤ L ∧ L^200 ≤ size n^(1/1000:ℝ) ∧ size n^20*(2*exp (2*d-l)) ≤ 1 ∧
      ∀ s z, Window n O s z → Caps d z L (n+1) := exists_slack_below hd O C (by norm_num)

end SparseEdge.TraceLaw
