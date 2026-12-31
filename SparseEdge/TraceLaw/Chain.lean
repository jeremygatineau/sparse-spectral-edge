module

public import SparseEdge.TraceLaw.Start
public import SparseEdge.TraceLaw.Step

@[expose] public section


/-! # The chain of widths

The step estimates the trace at a width `η` from an upper bound at the larger width `u = η^(4/5)`. An upper bound for
all widths above `n^(-x)` therefore gives the law for all widths above `n^(-5x/4)` (`law_of_upper`), and this contains
the upper bound for these widths (`Upper.next`). Thirteen steps lead from `x = 1/24`, where the coarse estimate
starts, to the end of the range `η ≥ n^(-3/4)`. Twelve extend the upper bound, and the last one gives the law.

The costs of all steps are at most a constant times `1/(n η r)`, since the root increases with the width. If
`n η r < 1`, there is nothing to prove. Otherwise the drift is small enough for the step, whatever its sign. -/
noncomputable section
open MeasureTheory Finset Filter Real
open scoped NNReal
namespace SparseEdge.TraceLaw
open MicroLaw Resolvent
open MicroLaw.Signed MicroLaw.Signed.NoisyClose MicroLaw.Drift MicroLaw.Replace Green Green.Micro
  SingularValues
variable {d : ℝ≥0} {O : ℝ}

/-- A positive drift is small since `ω r ≤ η` and `1 ≤ N η r`, a negative one by assumption. -/
lemma drift_small {N ω η r : ℝ} (hd : 1 < (d:ℝ)) (N1 : 1 ≤ N) (big : 2 ≤ N^(1/150:ℝ)) (hη : 0 < η)
    (small : |ω| ≤ 2*N^(-(3/8):ℝ)) (low : -η^(2/3:ℝ) ≤ ω) (root : Root d η ω r) (mass : 1 ≤ N*η*r)
    (top : η ≤ N^(-(1/24):ℝ)) : N^(1/1000:ℝ)*|ω| ≤ (η^(4/15:ℝ))^2 := by
  have rp := root.1
  have N0 : 0 < N := by linarith
  rcases lt_trichotomy ω 0 with neg | rfl | pos
  · rw [abs_of_neg neg]
    have low : -ω ≤ η^(2/3:ℝ) := by linarith
    have := neg_pos.2 neg
    scale [N1,low,top]
  · rw [abs_zero,mul_zero]; positivity
  · rw [abs_of_pos pos] at small ⊢
    have prod : ω*r ≤ η := by linarith [root.2,mul_nonneg (zero_le_one.trans (one_le_coeff hd)) (pow_pos rp 3).le]
    scale [N1,big,small,prod,mass,top]

/-- **The law at the width `η` from an upper bound at the width `η^(4/5)`.** -/
theorem law_of_upper {x : ℝ} (hd : 1 < (d:ℝ)) (h : Upper d O x) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ s z, Window n O s z → ∀ η, size n^(-(5/4*x)) ≤ η →
      size n^(-(3/4):ℝ) ≤ η → η ≤ size n^(-(1/24):ℝ) → ∀ r, -η^(2/3:ℝ) ≤ drift n d s z →
        Root d η (drift n d s z) r →
          (fullLaw n d s).real {A | ε < |trace d s z η A/r-1|} ≤ C/(size n*η*r)+size n^(-(3/4):ℝ) := by
  obtain ⟨K,C,C0,h⟩ := h
  have c0 := zero_lt_one.trans_le (one_le_coeff hd)
  obtain ⟨ε',ε0,ε1,le⟩ : ∃ ε', 0 < ε' ∧ ε' ≤ 1 ∧ ε' ≤ ε :=
    ⟨min ε 1,lt_min hε one_pos,min_le_right _ _,min_le_left _ _⟩
  refine ⟨C+10^23*coeff d/ε'^3+1024,by positivity,?_⟩
  filter_upwards [h,exists_slack hd O (|K|+1+10^12*coeff d/ε'),drift_le hd O,
    size_large (by norm_num : (0:ℝ) < 1/1000) (2*|O|+2+C),size_large (by norm_num : (0:ℝ) < 1/150) 2]
    with n h ⟨L,l,LC,slack,room,tail,caps⟩ dr big b2 s z W η lo lo' hi r low root
  have np := size_pos n
  have n1 := one_le_size n
  have rp := root.1
  have ηp : 0 < η := lt_of_lt_of_le (by positivity) lo'
  set N := size n
  have mp : 0 < N*η*r := by positivity
  have P0 : 0 ≤ N^(-(3/4):ℝ) := by positivity
  have split : (C+10^23*coeff d/ε'^3+1024)/(N*η*r) = C/(N*η*r)+10^23*coeff d/ε'^3*(1/(N*η*r))+1024/(N*η*r) := by ring
  rw [split]
  have t₁ : 0 ≤ C/(N*η*r) := by positivity
  have t₂ : 0 ≤ 10^23*coeff d/ε'^3*(1/(N*η*r)) := by positivity
  rcases lt_or_ge (N*η*r) 1024 with mass | mass
  · have : 1 ≤ 1024/(N*η*r) := (one_le_div mp).2 mass.le
    linarith [measureReal_le_one (μ := fullLaw n d s) (s := {A | ε < |trace d s z η A/r-1|})]
  have O0 := abs_nonneg O
  have L1 : 100 ≤ L := by linarith [one_le_coeff hd,sq_nonneg (l+d)]
  have L0 : 0 < L := by linarith
  -- the drift
  have small : |drift n d s z| ≤ 2*N^(-(3/8):ℝ) := by
    have b : 2*O+2 ≤ N^(1/8:ℝ) := by
      have : 2*|O|+2 ≤ N^(1/1000:ℝ) := by linarith
      exact (by linarith [le_abs_self O] : 2*O+2 ≤ 2*|O|+2).trans (by scale [this,n1])
    refine ((le_div_iff₀ (sqrt_pos.2 np)).2 ((dr s z W).trans
      (by linarith [W.tilt.2] : _ ≤ 2*N^(1/8:ℝ)))).trans ?_
    scale [n1]
  have flat := drift_small hd n1 b2 ηp small low root (by linarith) hi
  -- the trace at the larger width `u = R³`
  set R := η^(4/15:ℝ) with hR
  have Rp : 0 < R := by positivity
  have low' : -(R^3)^(2/3:ℝ) ≤ drift n d s z := (neg_le_neg (by scale [n1,hi])).trans low
  obtain ⟨ρ,hρ⟩ := root_exists hd (by positivity : 0 < R^3) (drift n d s z)
  have wider : N^(1/120:ℝ)*η ≤ R^3 := by scale [hi]
  have mono : r ≤ ρ := root_mono hd (by positivity) (by scale [n1,hi]) root hρ
  have up := h s z W (R^3) (by
    have : N^(-(5/4*x)*(4/5)) ≤ η^(4/5:ℝ) := by rw [rpow_mul np.le]; gcongr
    rw [show R^3 = η^(4/5:ℝ) by scale []]
    refine (le_of_eq ?_).trans this
    congr 1; ring) (by scale [n1,lo']) (by scale [n1,hi]) ρ low' hρ
  rw [show (R^3)^(1/3:ℝ) = R by scale []] at up
  have cost : C/(N*R^3*ρ) ≤ C/(N*η*r)/N^(1/120:ℝ) := by
    rw [div_div]
    refine div_le_div_of_nonneg_left C0 (by positivity) ?_
    calc N*η*r*N^(1/120:ℝ) = N*(N^(1/120:ℝ)*η)*r := by ring
      _ ≤ _ := by gcongr
  have cost₁ : C/(N*η*r)/N^(1/120:ℝ) ≤ C/(N*η*r) := div_le_self t₁ (one_le_rpow n1 (by norm_num))
  have cost₂ : C/(N*η*r)/N^(1/120:ℝ)+N^(-(3/4):ℝ) ≤ 1/L^100 := by
    have : C/(N*η*r) ≤ N^(1/1000:ℝ) := (div_le_self C0 (by linarith)).trans (by linarith)
    calc _ ≤ N^(1/1000:ℝ)/N^(1/120:ℝ)+N^(-(3/4):ℝ) := by gcongr
      _ ≤ N^(-(1/200):ℝ)+N^(-(1/200):ℝ) := add_le_add (by scale [n1]) (by scale [n1])
      _ = 2*N^(-(1/200):ℝ) := by ring
      _ ≤ _ := by scale [room,n1,L1]
  -- the same bound for the minor
  have wide : (bernoulliMatrix n (tilt d s (n+1))).real
      {M | L*R < normTrace (size n) (R^3) (core d (tilt d s (n+1)) z M)} ≤
      (fullLaw n d s).real {A | K*R < trace d s z (R^3) A} := by
    rw [← Stage.minor_real s 0]
    refine measureReal_mono fun A hA => ?_
    have hA : L*R < normTrace (size n) (R^3) (core d (tilt d s (n+1)) z (cutBits 0 A)) := hA
    have g : -(1/(size n*R^3)) ≤
        trace d s z (R^3) A-normTrace (size n) (R^3) (core d (tilt d s (n+1)) z (cutBits 0 A)) :=
      (abs_le.1 (trace_gap d (tilt d s (n+1)) z 0 A (by positivity : 0 < R^3))).1
    have hh : 1/(size n*R^3) ≤ R := by scale [n1,lo']
    have KL : (K+1)*R ≤ L*R := by
      gcongr; linarith [le_abs_self K,(by positivity : 0 ≤ 10^12*coeff d/ε')]
    change K*R < trace d s z (R^3) A
    linarith
  have fine : L^200*N^(-(1/360):ℝ) ≤ 1 := by scale [room,n1,L1]
  have wide' : L^200*η ≤ R^3 := by scale [hi,n1,room]
  have short : L^200*R^4 ≤ η := by scale [hi,n1,room]
  have low₀ : -(drift n d s z*r) ≤ 2*η := by
    have near := root_cube hd ηp low root
    have : η^(2/3:ℝ)*r ≤ 2*η := by scale [near]
    linarith [mul_le_mul_of_nonneg_right low rp.le]
  have sep := Stage.root_width hd L1 Rp wide' short low₀ root (by linarith only [slack,hd,sq_nonneg (l+d)])
      ((mul_le_mul_of_nonneg_right room (abs_nonneg _)).trans flat)
  let S : Stage d n L := {
    s := s, z := z, η := η, r := r, R := R, l := l, deg := hd, slack := slack, tail := tail, window := Stage.critical_tilt L1 (room.trans (by scale [n1])) W.tilt
    caps := caps s z W, ηp := ηp, Rp := Rp, rp := rp, mass := mass
    room := room.trans (by scale [n1])
    shift := W.shift.trans (by
      have : O ≤ N^(1/1000:ℝ) := by linarith [le_abs_self O]
      refine (div_le_div_of_nonneg_right this (sqrt_nonneg _)).trans ?_
      scale [room,n1,L1])
    wide := wide'
    short := short
    width := Stage.width_of_spaced L1 Rp wide' short sep
    grain := by scale [n1,lo'] }
  have upper : S.Upper := ⟨sep,wide.trans (up.trans ((add_le_add cost le_rfl).trans cost₂))⟩
  have main := Stage.step upper ⟨low₀,root⟩ ε0 ε1 ((div_le_iff₀' ε0).1 (by linarith [abs_nonneg K]))
  rw [S.θ_eq] at main
  refine (measureReal_mono fun A hA => le.trans_lt hA).trans (main.trans ?_)
  change (bernoulliMatrix n (tilt d s (n+1))).real {M | L*R < normTrace (size n) (R^3) (core d (tilt d s (n+1)) z M)}+
    10^23*coeff d/ε'^3*(1/(N*η*r)) ≤ _
  linarith [(by positivity : 0 ≤ 1024/(N*η*r))]

/-- An upper bound extends to smaller widths. -/
lemma Upper.next {x : ℝ} (hd : 1 < (d:ℝ)) (hx : 1/24 ≤ x) (h : Upper d O x) : Upper d O (5/4*x) := by
  obtain ⟨C',C'0,law⟩ := law_of_upper hd h one_pos
  obtain ⟨K,C,C0,h⟩ := h
  refine ⟨max K 4,C+C',by positivity,?_⟩
  filter_upwards [h,law] with n h law s z W v lo lo' hi r low root
  have np := size_pos n
  have vp : 0 < v := lt_of_lt_of_le (by positivity) lo'
  have rp := root.1
  have extra {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a/(size n*v*r) ≤ b/(size n*v*r) := by gcongr
  rcases le_total v (size n^(-(1/24):ℝ)) with top | top
  · refine (measureReal_mono fun A hA => ?_).trans ((law s z W v lo lo' top r low root).trans
      (add_le_add (extra C'0 (by linarith)) le_rfl))
    have hA : max K 4*v^(1/3:ℝ) < trace d s z v A := hA
    have b : 4*v^(1/3:ℝ) ≤ max K 4*v^(1/3:ℝ) := by gcongr; exact le_max_right _ _
    have : 2 < trace d s z v A/r := (lt_div_iff₀ rp).2 (by linarith [root_cube hd vp low root])
    exact lt_of_lt_of_le (by linarith : 1 < trace d s z v A/r-1) (le_abs_self _)
  · have wide : size n^(-x) ≤ v := (rpow_le_rpow_of_exponent_le (one_le_size n) (by linarith)).trans top
    refine (measureReal_mono fun A hA => ?_).trans ((h s z W v wide lo' hi r low root).trans
      (add_le_add (extra C0 (by linarith)) le_rfl))
    exact (mul_le_mul_of_nonneg_right (le_max_left K 4) (rpow_nonneg vp.le _)).trans_lt hA

end SparseEdge.TraceLaw
