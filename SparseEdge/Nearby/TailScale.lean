module

public import SparseEdge.TraceLaw

@[expose] public section


/-! # Scales for the tail of the trace

The tail is proved at the width `η = κ n^(-3/4)`, with the larger width `u = R³ = n^(-9/16-α/2)`. This file has the
estimates which do not involve the exchange of vertices.

* At `u` the trace is at most a multiple of `R`, up to the probability `C/(n R⁴) = C n^(-1/4+2α/3)`, by the trace law
  (`wide_prob`).
* The cubic is negative above a large multiple of `n^(-1/4)`, since the drift is `(s+O(1)) n^(-1/2)` and `κ ≤ K (1+s)`
  (`steep_of`).
* The powers of `n` which the stage and its rare events need are compared in `budget`. -/
noncomputable section
open MeasureTheory Matrix Finset Filter Topology Real
open scoped NNReal
namespace SparseEdge.Nearby.Tail
open MicroLaw Resolvent TraceLaw TraceLaw.Stage
open MicroLaw.Signed MicroLaw.Signed.NoisyClose MicroLaw.Drift Green Green.Micro SingularValues
variable {d : ℝ≥0}

/-- The size of the trace at the larger width. -/
def wideSize (α : ℝ) (n : ℕ) : ℝ := size n^(-(3/16+α/6))

/-- The exponents in terms of `q = n^α`, which keeps all exponents numerical. -/
lemma powers {α : ℝ} (α0 : 0 < α) (α1 : α ≤ 1/20) (n : ℕ) : ∃ q : ℝ, 1 ≤ q ∧ q ≤ size n^(1/20:ℝ) ∧
    wideSize α n = size n^(-(3/16):ℝ)*q^(-(1/6):ℝ) ∧ size n^(-α) = 1/q ∧ size n^(-(α/4)) = q^(-(1/4):ℝ) ∧
      size n^(α/100) = q^(1/100:ℝ) := by
  have np := size_pos n
  refine ⟨size n^α,one_le_rpow (one_le_size n) α0.le,rpow_le_rpow_of_exponent_le (one_le_size n) α1,?_,?_,?_,?_⟩
  · rw [wideSize,← rpow_mul np.le,← rpow_add np]; congr 1; ring
  · rw [rpow_neg np.le,one_div]
  all_goals rw [← rpow_mul np.le]; congr 1; ring

/-- The larger width has a trace of its natural size, up to a small probability. -/
theorem wide_prob (hd : 1 < (d:ℝ)) (O : ℝ) {α : ℝ} (α0 : 0 < α) (α1 : α ≤ 1/20) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ s z, Window n O s z → s ≤ size n^(1/16:ℝ) → ∀ L, 100 ≤ L →
      (bernoulliMatrix n (tilt d s (n+1))).real
        {M | L*wideSize α n < normTrace (size n) (wideSize α n^3) (core d (tilt d s (n+1)) z M)} ≤
        C/(size n*wideSize α n^4) := by
  obtain ⟨C,C0,law⟩ := trace_law hd O one_pos
  have c1 := one_le_coeff hd
  refine ⟨2*coeff d*C+1,by positivity,?_⟩
  filter_upwards [law,drift_le hd O,size_large (by norm_num : (0:ℝ) < 1/40) (2*|O|+3)] with n law dr big s z W s1 L L1
  have np := size_pos n
  have n1 := one_le_size n
  set R := wideSize α n with hR
  obtain ⟨q,q1,q2,Re,-,-,-⟩ := powers α0 α1 n
  rw [← hR] at Re
  have Rp : 0 < R := by rw [Re]; positivity
  have flat : |drift n d s z| ≤ (R^3)^(2/3:ℝ) := by
    have a : s+2*O+2 ≤ size n^(1/40:ℝ)*size n^(1/16:ℝ) := by
      have : 1 ≤ size n^(1/16:ℝ) := one_le_rpow n1 (by norm_num)
      calc _ ≤ (2*|O|+3)*size n^(1/16:ℝ) := by nlinarith [le_abs_self O,abs_nonneg O]
        _ ≤ _ := by gcongr
    refine ((le_div_iff₀ (sqrt_pos.2 np)).2 ((dr s z W).trans a)).trans ?_
    rw [Re]; scale [n1,q1,q2]
  obtain ⟨r,root⟩ := root_exists hd (by positivity : 0 < R^3) (drift n d s z)
  have rp := root.1
  have up := root_cube hd (by positivity) (neg_le_of_abs_le flat) root
  have low := root_low hd (by positivity) root flat
  rw [show (R^3)^(1/3:ℝ) = R by scale []] at up low
  have hh : 1/(size n*R^3) ≤ R := by rw [Re]; scale [n1,q1,q2]
  rw [← minor_real s 0]
  refine (measureReal_mono fun A hA => ?_).trans ((law s z W (R^3) ⟨by rw [Re]; scale [n1,q1,q2],by rw [Re]; scale [n1,q1,q2]⟩ r
    (neg_le_of_abs_le flat) root).trans ?_)
  · have hA : L*R < normTrace (size n) (R^3) (core d (tilt d s (n+1)) z (cutBits 0 A)) := hA
    have g : -(1/(size n*R^3)) ≤ trace d s z (R^3) A-normTrace (size n) (R^3) (core d (tilt d s (n+1)) z (cutBits 0 A)) :=
      (abs_le.1 (trace_gap d (tilt d s (n+1)) z 0 A (by positivity : 0 < R^3))).1
    have : 100*R ≤ L*R := by gcongr
    have : 2 < trace d s z (R^3) A/r := (lt_div_iff₀ rp).2 (by linarith)
    exact lt_of_lt_of_le (by linarith : 1 < trace d s z (R^3) A/r-1) (le_abs_self _)
  · rw [add_div]
    refine add_le_add ?_ ?_
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc C*(size n*R^4) = C*(size n*R^3)*R := by ring
        _ ≤ C*(size n*R^3)*(2*coeff d*r) := by gcongr
        _ = _ := by ring
    · rw [Re]; scale [n1,q1,q2]

/-- **The sign of the cubic.** With `t = τ ν` the drift `ω ≥ (s-B) ν²` and the width `κ ν³`, `κ ≤ K (1+s)`, are dominated. -/
lemma steep_of {ν ω c s κ K B y t : ℝ} (hν : 0 < ν) (c1 : 1 ≤ c) (s0 : 0 ≤ s) (hω : (s-B)*ν^2 ≤ ω) (hκ : κ ≤ K*(1+s))
    (hy : 1024+4*|K|+4*|B| ≤ y) (ht : y*ν/2 ≤ t) : κ*ν^3+27*t^3 ≤ 108*(ω*t+c*t^3-κ*ν^3) := by
  obtain ⟨τ,rfl⟩ : ∃ τ, t = τ*ν := ⟨t/ν,by field_simp⟩
  have τ1 : y/2 ≤ τ := le_of_mul_le_mul_right (by linarith) hν
  have K0 := abs_nonneg K; have B0 := abs_nonneg B
  have τ2 : 512+2*|K|+2*|B| ≤ τ := by linarith
  have τ0 : 0 < τ := by linarith
  have k : κ ≤ |K| *(1+s) := hκ.trans (by gcongr; exact le_abs_self K)
  have a : 109*κ+108*|B| *τ ≤ 81*τ^3+108*(s*τ) := by
    have e₁ : |K| *s ≤ τ/2*s := by gcongr; linarith
    have e₂ : 512*τ ≤ τ*τ := by gcongr; linarith
    have e₃ : |B| *τ ≤ τ/2*τ := by gcongr; linarith
    have e₄ : 512*(τ*τ) ≤ τ*(τ*τ) := by gcongr; linarith
    have e₅ : 0 ≤ s*τ := by positivity
    nlinarith
  have b : (s-|B|)*ν^2*(τ*ν) ≤ ω*(τ*ν) := by
    gcongr; refine le_trans ?_ hω; gcongr; exact le_abs_self B
  have c' : 1*(τ*ν)^3 ≤ c*(τ*ν)^3 := by gcongr
  have := mul_le_mul_of_nonneg_right a (pow_pos hν 3).le
  linarith

/-- The error budget of the stage and of its rare events. Here `N` is the size, `q = N^α`, and `L` is the slack. -/
lemma budget {N q L κ y C ν R : ℝ} (n1 : 1 ≤ N) (q1 : 1 ≤ q) (q2 : q ≤ N^(1/20:ℝ)) (L1 : 100 ≤ L)
    (room : L^200 ≤ q^(1/100:ℝ)) (κ1 : 1 ≤ κ) (top : κ ≤ q^(1/100:ℝ)*(2*N^(1/16:ℝ))) (y1 : 1024 ≤ y) (C0 : 0 < C)
    (bC : C ≤ q^(1/100:ℝ)) (b2 : 2048 ≤ q^(1/100:ℝ)) (hν : ν = N^(-(1/4):ℝ))
    (hR : R = N^(-(3/16):ℝ)*q^(-(1/6):ℝ)) :
    (q^(1/100:ℝ)/√N ≤ 1/L^100 ∧ L^200*(κ*ν^3) ≤ R^3 ∧ L^200*R^4 ≤ κ*ν^3 ∧ κ*ν^3 ≤ R^2*(y*ν)/L^100 ∧
      1/(N*R^3) ≤ R ∧ q^(1/100:ℝ)/(N*R^4) ≤ 1/L^100) ∧ 2048*(1/q) ≤ 1/L^39 ∧
    4*L^12*(1/(N*R^2)) ≤ N^(-(1/2):ℝ)*q^(-(1/4):ℝ)/C/4 ∧ 6*L^13/N ≤ N^(-(1/2):ℝ)*q^(-(1/4):ℝ)/C/4 ∧
      2*L^10*(ν*(2048*(1/q)))*(q^(1/100:ℝ)/(N*R^4)) ≤ N^(-(1/2):ℝ)*q^(-(1/4):ℝ)/C/4 ∧
        1/N ≤ N^(-(1/2):ℝ)*q^(-(1/4):ℝ)/C/4 := by
  subst hν hR
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
  · scale [room,n1,L1,q1,q2]
  · scale [room,top,n1,L1,q1,q2,κ1,b2]
  · scale [room,n1,L1,q1,κ1]
  · scale [room,top,n1,L1,q1,q2,κ1,b2,y1]
  · scale [n1,q1,q2]
  · scale [room,n1,L1,q1,q2]
  · scale [room,n1,L1,q1,b2]
  · scale [room,n1,L1,q1,q2,bC,b2,C0]
  · scale [room,n1,L1,q1,q2,bC,b2,C0]
  · scale [room,n1,L1,q1,q2,bC,b2,C0]
  · scale [n1,q1,q2,bC,b2,C0]

end SparseEdge.Nearby.Tail
