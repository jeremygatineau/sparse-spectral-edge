module

public import SparseEdge.Noise.TraceModel
public import SparseEdge.TraceLaw.Chain

@[expose] public section


/-! # The noisy trace law from the two-width estimate

The wider-width failure probability is absorbed using the growth of the
predicted count. Both signs of the drift are allowed. -/
noncomputable section
open MeasureTheory Filter Real
open scoped NNReal
namespace SparseEdge.TraceLaw.Noisy
open MicroLaw MicroLaw.Signed MicroLaw.Signed.NoisyClose MicroLaw.Drift Green Green.Micro SingularValues
variable {d : ℝ≥0} {O : ℝ}

lemma drift_le (hd : 1 < (d:ℝ)) (O : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ s z, Window n O s z → ∀ σ ∈ Set.Icc 0 (size n^(1/8:ℝ)),
      |drift n d s z σ| ≤ 4*size n^(-(3/8):ℝ) := by
  filter_upwards [TraceLaw.drift_le hd O, size_large (by norm_num : (0:ℝ) < 1/8) (2*O+2)]
    with n dr big s z W σ hσ
  have np := size_pos n
  have n1 := one_le_size n
  have q : 1/2 ≤ ‖z‖^2 := by
    have b : O/√(size n) ≤ 1/2 := by
      rw [div_le_iff₀ (sqrt_pos.2 np)]
      linarith [show size n^(1/8:ℝ) ≤ √(size n) by scale [n1]]
    linarith [W.shift,neg_abs_le (‖z‖^2-1)]
  have t : |TraceLaw.drift n d s z| ≤ 2*size n^(-(3/8):ℝ) := by
    refine ((le_div_iff₀ (sqrt_pos.2 np)).2 ((dr s z W).trans
      (by linarith [W.tilt.2] : _ ≤ 2*size n^(1/8:ℝ)))).trans ?_
    scale [n1]
  have hp := hσ.1
  refine (abs_sub _ _).trans ((add_le_add t ?_).trans
    (by ring_nf; exact le_rfl : 2*size n^(-(3/8):ℝ)+2*size n^(-(3/8):ℝ) ≤ _))
  rw [abs_of_nonneg (by positivity)]
  calc _ ≤ size n^(1/8:ℝ)/√(size n)/(1/2) := by gcongr; exact hσ.2
    _ ≤ _ := by scale [n1]

/-- A positive drift is small since `ω r ≤ η` and `1 ≤ N η r`, a negative one by assumption. -/
lemma drift_small {N ω η r : ℝ} (hd : 1 < (d:ℝ)) (N1 : 1 ≤ N) (big : 4 ≤ N^(1/150:ℝ)) (hη : 0 < η)
    (small : |ω| ≤ 4*N^(-(3/8):ℝ)) (low : -η^(2/3:ℝ) ≤ ω) (root : Root d η ω r) (mass : 1 ≤ N*η*r)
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

/-- One step with the wider-width estimate supplied by induction. -/
theorem law_of_upper {x : ℝ} (hd : 1 < (d:ℝ)) (step : Step d O) (h : Upper d O x) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ s z, Window n O s z →
    ∀ (F : Noise) (σ : ℝ), σ ∈ Set.Icc 0 (size n^(1/8:ℝ)) → ∀ η, size n^(-(5/4*x)) ≤ η →
    size n^(-(3/4):ℝ) ≤ η → η ≤ size n^(-(1/24):ℝ) → ∀ r, -η^(2/3:ℝ) ≤ drift n d s z σ →
    Root d η (drift n d s z σ) r →
    (law n d s F).real {A | ε < |trace d s z F σ η A/r-1|} ≤ C/(size n*η*r)+size n^(-(3/4):ℝ) := by
  obtain ⟨K,C,K0,C0,h⟩ := h
  obtain ⟨D,D0,st⟩ := step K ε K0 hε
  refine ⟨C+D+1,by positivity,?_⟩
  filter_upwards [h,st,drift_le hd O,size_large (by norm_num : (0:ℝ) < 1/1000) (2+C),
    size_large (by norm_num : (0:ℝ) < 1/150) 4]
    with n h st dr big b2 s z W F σ hσ η lo lo' hi r low root
  have np := size_pos n
  have n1 := one_le_size n
  have rp := root.1
  have ηp : 0 < η := lt_of_lt_of_le (by positivity) lo'
  set N := size n
  have mp : 0 < N*η*r := by positivity
  rcases lt_or_ge (N*η*r) 1 with mass | mass
  · refine measureReal_le_one.trans (le_add_of_le_of_nonneg ?_ (by positivity))
    rw [one_le_div mp]
    linarith
  have flat := drift_small hd n1 b2 ηp (dr s z W σ hσ) low root mass hi
  -- the trace at the larger width `u = R³`
  set R := η^(4/15:ℝ) with hR
  have Rp : 0 < R := by positivity
  have low' : -(R^3)^(2/3:ℝ) ≤ drift n d s z σ := (neg_le_neg (by scale [n1,hi])).trans low
  obtain ⟨ρ,hρ⟩ := root_exists hd (by positivity : 0 < R^3) (drift n d s z σ)
  have wider : N^(1/120:ℝ)*η ≤ R^3 := by scale [hi]
  have mono : r ≤ ρ := root_mono hd (by positivity) (by scale [n1,hi]) root hρ
  have up := h s z W F σ hσ (R^3) (by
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
  have cost₁ : C/(N*η*r)/N^(1/120:ℝ) ≤ C/(N*η*r) := div_le_self (by positivity) (one_le_rpow n1 (by norm_num))
  have cost₂ : C/(N*η*r)/N^(1/120:ℝ)+N^(-(3/4):ℝ) ≤ N^(-(1/1000):ℝ) := by
    have : C/(N*η*r) ≤ N^(1/1000:ℝ) := (div_le_self C0 (by linarith)).trans (by linarith)
    calc _ ≤ N^(1/1000:ℝ)/N^(1/120:ℝ)+N^(-(3/4):ℝ) := by gcongr
      _ ≤ N^(-(1/200):ℝ)+N^(-(1/200):ℝ) := add_le_add (by scale [n1]) (by scale [n1])
      _ = 2*N^(-(1/200):ℝ) := by ring
      _ ≤ _ := by
        have b : 2 ≤ N^(1/1000:ℝ) := by linarith
        scale [b,n1]
  have main := st s z W F σ hσ η (R^3) r ηp (by scale [n1,hi]) (by scale [n1,hi])
    (by rw [rpow_neg np.le, ← div_eq_inv_mul, le_div_iff₀ (by positivity),mul_comm]
        exact flat.trans (by scale [])) low root (by
      rw [show (R^3)^(1/3:ℝ) = R by scale []]
      exact up.trans ((add_le_add cost le_rfl).trans cost₂))
  rw [show (R^3)^(1/3:ℝ) = R by scale []] at main
  refine main.trans ((add_le_add (up.trans (add_le_add (cost.trans cost₁) le_rfl)) le_rfl).trans ?_)
  rw [add_div,add_div]
  linarith [show 0 ≤ 1/(N*η*r) by positivity]

/-- An upper bound extends to smaller widths. -/
lemma Upper.next {x : ℝ} (hd : 1 < (d:ℝ)) (step : Step d O) (hx : 1/24 ≤ x) (h : Upper d O x) : Upper d O (5/4*x) := by
  obtain ⟨C',C'0,law⟩ := law_of_upper hd step h one_pos
  obtain ⟨K,C,K0,C0,h⟩ := h
  refine ⟨max K 4,C+C',by positivity,by positivity,?_⟩
  filter_upwards [h,law] with n h law s z W F σ hσ v lo lo' hi r low root
  have np := size_pos n
  have vp : 0 < v := lt_of_lt_of_le (by positivity) lo'
  have rp := root.1
  have extra {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a/(size n*v*r) ≤ b/(size n*v*r) := by gcongr
  rcases le_total v (size n^(-(1/24):ℝ)) with top | top
  · refine (measureReal_mono fun A hA => ?_).trans ((law s z W F σ hσ v lo lo' top r low root).trans
      (add_le_add (extra C'0 (by linarith)) le_rfl))
    have hA : max K 4*v^(1/3:ℝ) < trace d s z F σ v A := hA
    have b : 4*v^(1/3:ℝ) ≤ max K 4*v^(1/3:ℝ) := by gcongr; exact le_max_right _ _
    have : 2 < trace d s z F σ v A/r := (lt_div_iff₀ rp).2 (by linarith [root_cube hd vp low root])
    exact lt_of_lt_of_le (by linarith : 1 < trace d s z F σ v A/r-1) (le_abs_self _)
  · have wide : size n^(-x) ≤ v := (rpow_le_rpow_of_exponent_le (one_le_size n) (by linarith)).trans top
    refine (measureReal_mono fun A hA => ?_).trans ((h s z W F σ hσ v wide lo' hi r low root).trans
      (add_le_add (extra C0 (by linarith)) le_rfl))
    exact (mul_le_mul_of_nonneg_right (le_max_left K 4) (rpow_nonneg vp.le _)).trans_lt hA

/-- Twelve extensions of the upper bound and a final step at tolerance ε. -/
theorem sharp (hd : 1 < (d:ℝ)) (start : Start d O) (step : Step d O) : Sharp d O := by
  intro ε hε
  have all (k : ℕ) : 1/24 ≤ (5/4:ℝ)^k*(1/24) ∧ Upper d O ((5/4)^k*(1/24)) := by
    induction k with
    | zero => simpa [Start] using start
    | succ k ih => rw [pow_succ',mul_assoc]; exact ⟨by linarith [ih.1],ih.2.next hd step ih.1⟩
  obtain ⟨C,C0,law⟩ := law_of_upper hd step (all 12).2 hε
  refine ⟨C,C0,law.mono fun n law s z W F σ hσ η lo =>
    law s z W F σ hσ η (le_trans ?_ lo) lo⟩
  exact Real.rpow_le_rpow_of_exponent_le (one_le_size n) (by norm_num)

end SparseEdge.TraceLaw.Noisy
