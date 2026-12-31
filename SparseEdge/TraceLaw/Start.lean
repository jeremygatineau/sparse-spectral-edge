module

public import SparseEdge.Coarse.Edge
public import SparseEdge.Matrix.Bits
public import SparseEdge.Resolvent.Frobenius
public import SparseEdge.TraceLaw.Window

@[expose] public section


/-! # The start of the chain of widths

At a width `v` between `n^(-1/24)` and `n^(-1/30)` the trace is at most `10 v^(1/3)`, up to the probability
`n^(-3/4)` (`coarse_start`). The coarse cubic equation bounds the mean at a shift on the unit circle and without
tilt. The tilt changes few entries, and Chebyshev's inequality gives the probability. The passage to the centered
matrix at the actual shift is a perturbation of bounded Hilbert-Schmidt norm. We write `v = t³`. -/
noncomputable section
open MeasureTheory ProbabilityTheory Matrix Finset Filter Function Topology Real
open scoped NNReal Matrix.Norms.Frobenius
namespace SparseEdge.TraceLaw
open MicroLaw Resolvent
open MicroLaw.Signed MicroLaw.Signed.NoisyClose MicroLaw.Drift MicroLaw.Replace Green Green.Micro
  SingularValues
variable {d : ℝ≥0}

/-- An upper bound of the natural size `v^(1/3)` for the trace at all widths `v` between `n^(-x)` and `n^(-1/30)`. -/
def Upper (d : ℝ≥0) (O x : ℝ) : Prop :=
  ∃ K C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ s z, Window n O s z → ∀ v, size n^(-x) ≤ v → size n^(-(3/4):ℝ) ≤ v →
    v ≤ size n^(-(1/30):ℝ) → ∀ r, -v^(2/3:ℝ) ≤ drift n d s z → Root d v (drift n d s z) r →
      (fullLaw n d s).real {A | K*v^(1/3:ℝ) < trace d s z v A} ≤ C/(size n*v*r)+size n^(-(3/4):ℝ)

/-! ### The count at a unit shift -/

/-- If one bit changes `f` by at most `L`, then the mean is Lipschitz in the edge probability. -/
lemma avg_lip {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ)
    (p q : unitInterval) (hp : p.val ≤ q.val) (L : ℝ)
    (h : ∀ e A, |f (update A e true) - f (update A e false)| ≤ L) :
    |avg q.val f - avg p.val f| ≤ Fintype.card ι * L * (q.val-p.val) := by
  rcases hp.eq_or_lt with eq|lt
  · simp [eq]
  obtain ⟨c,hc,e⟩ := exists_hasDerivAt_eq_slope (fun r => avg r f) _ lt
    (continuous_iff_continuousAt.mpr (fun r => (avg_deriv f r).continuousAt)).continuousOn
    (fun r _ => avg_deriv f r)
  have c0 := p.2.1.trans hc.1.le
  have c1 := hc.2.le.trans q.2.2
  rw [← div_le_iff₀ (sub_pos.mpr lt),← abs_of_pos (sub_pos.mpr lt),← abs_div,← e]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => ?_).trans (show ∑ _ : ι, L ≤ _ by simp))
  rw [← avg_sub]
  refine (avg_abs c0 c1 _).trans ((avg_mono c0 c1 (g := fun _ => L*1) fun A => by simpa using h i A).trans_eq ?_)
  rw [avg_mul,avg_one,mul_one]

/-- The mean count changes little between two edge probabilities, since one entry changes one row. -/
lemma shift_trace {n : ℕ} {u : ℝ} (hu : 0 < u) (D : ℝ) (v : ℂ) (p q : unitInterval) (h : p.val ≤ q.val) :
    let f (A : Sample n) := normTrace n u (shifted D v A)
    |(∫ A, f A ∂bernoulliMatrix n q) - ∫ A, f A ∂bernoulliMatrix n p| ≤ n^2 * (1/((n:ℝ)*u)) * (q.val-p.val) := by
  intro f
  rw [matrix_avg,matrix_avg,show (n:ℝ)^2 = Fintype.card (Fin n × Fin n) by simp [sq]]
  refine avg_lip _ p q h _ fun e A => ?_
  simp only [f,normTrace]
  rw [← sub_div,abs_div,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)*u)]
  refine div_le_div_of_nonneg_right (reg_row hu (k := e.1) fun i hi => funext fun j => ?_) (by positivity)
  have ne : (i,j) ≠ e := fun a => hi (congrArg Prod.fst a)
  simp only [shifted,Matrix.of_apply,update_of_ne ne]

/-- The mean without tilt. -/
lemma start_mean (hd : 1 < (d:ℝ)) : ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, ‖z‖ = 1 → ∀ t : ℝ, 0 < t →
    size n^(-(1/72):ℝ) ≤ t → t ≤ size n^(-(1/90):ℝ) →
      ∫ A, normTrace (size n) (t^3) (shifted d z A) ∂matrixLaw d (n+1) ≤ 2*t := by
  obtain ⟨Ω,m,P,hP,⟨model⟩⟩ := exists_bernoulliModel d
  obtain ⟨δ,δ0,disc⟩ := coarse_discrepancy model hd (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [(tendsto_add_atTop_nat 1).eventually disc,size_large (by norm_num : (0:ℝ) < 1/30) (1/δ)]
    with n disc big z hz t t0 lo hi
  have np := size_pos n
  let b := sizeMean model z (n+1) (t^3)
  have bp : 0 < b := mean_pos model _ _ (by positivity)
  have a := (abs_le.1 (disc z hz (t^3) (by positivity) (by scale [big,hi]) (by
    change 1/size n ≤ _; scale [lo]))).1
  change -(1/2:ℝ) ≤ (t^3-coeff d*b^3)/(t^3+b^3) at a
  rw [le_div_iff₀ (by positivity)] at a
  have l : b ≤ 2*t := by
    refine le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) ?_
    nlinarith [mul_le_mul_of_nonneg_right (one_le_coeff hd) (pow_pos bp 3).le,pow_pos t0 3]
  rw [← Green.model_mean model]
  simp only [b,sizeMean,model.resolventMean_eq z (pow_pos t0 3)] at l
  exact (le_add_of_nonneg_left (by positivity : 0 ≤ t^3)).trans l

/-- The normalized count at a unit shift, for all tilts of the window. -/
lemma start_tail (hd : 1 < (d:ℝ)) : ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, ‖z‖ = 1 → ∀ t : ℝ, 0 < t →
    size n^(-(1/72):ℝ) ≤ t → t ≤ size n^(-(1/90):ℝ) → ∀ s ∈ Set.Icc 0 (size n^(1/8:ℝ)),
      (fullLaw n d s).real {A | 4*t < normTrace (size n) (t^3) (shifted d z A)} ≤ size n^(-(3/4):ℝ) := by
  have dp := zero_lt_one.trans hd
  filter_upwards [start_mean hd,size_large (by norm_num : (0:ℝ) < 1/8) (d:ℝ)] with n mean dn z hz t t0 lo hi s ⟨s0,s1⟩
  have np := size_pos n
  have n1 := one_le_size n
  have dn' : (d:ℝ) ≤ size n := by scale [dn,n1]
  have up : 0 < t^3 := by positivity
  let f (A : Sample (n+1)) := normTrace (size n) (t^3) (shifted d z A)
  have mean : ∫ A, f A ∂matrixLaw d (n+1) ≤ 2*t := mean z hz t t0 lo hi
  -- the mean under the tilt
  have eq : (edgeProb d (n+1)).val = d/size n := min_eq_left ((div_le_one np).2 dn')
  have shift : |(∫ A, f A ∂matrixLaw d (n+1))-∫ A, f A ∂fullLaw n d s| ≤ _ :=
    shift_trace (n := n+1) up d z (tilt d s (n+1)) (edgeProb d (n+1)) (eq ▸ tilt_le dp dn' s0)
  have few : (d:ℝ)/size n-(tilt d s (n+1) : ℝ) ≤ d*s/(size n*√(size n)) := by
    have := (tilt_expansion dp dn' s0).1
    change 0 ≤ size n*(tilt d s (n+1)).val/d-(1-s/√(size n)) at this
    have sn := Real.sqrt_pos.mpr np
    field_simp at this ⊢
    linarith
  have m : ∫ A, f A ∂fullLaw n d s ≤ 3*t := by
    have : size n^2*(1/(size n*t^3))*((edgeProb d (n+1)).val-(tilt d s (n+1) : ℝ)) ≤ t := by
      rw [eq]
      calc _ ≤ size n^2*(1/(size n*t^3))*(size n^(1/8:ℝ)*size n^(1/8:ℝ)/(size n*√(size n))) := by
            refine mul_le_mul_of_nonneg_left (few.trans ?_) (by positivity); gcongr
        _ ≤ _ := by scale [lo,n1]
    linarith [(abs_le.1 (shift.trans this)).1]
  -- Chebyshev
  have vp : variance f (fullLaw n d s) ≤ 1/(size n*(t^3)^2) :=
    variance_rows d z up (measurable_id (α := Sample (n+1)))
      (fun _ => Measure.pi fun _ => bernoulliMeasure true false (tilt d s (n+1))) Measure.map_id
  have cheb := meas_ge_le_variance_div_sq (show MemLp f 2 (fullLaw n d s) from MemLp.of_discrete) t0
  refine (measureReal_mono fun A hA => ?_).trans ((ENNReal.toReal_mono ENNReal.ofReal_ne_top cheb).trans ?_)
  · have hA : 4*t < f A := hA
    exact (by linarith : t ≤ f A-∫ A, f A ∂fullLaw n d s).trans (le_abs_self _)
  · rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))]
    calc _ ≤ 1/(size n*(t^3)^2)/t^2 := by gcongr
      _ ≤ _ := by scale [lo,n1]

/-! ### Perturbation of the matrix -/

/-- The trace of the centered matrix at a nearby shift. -/
lemma start_transfer (hd : 1 < (d:ℝ)) {n : ℕ} (dn : (d:ℝ) ≤ size n) {s u : ℝ} (hs : 0 ≤ s) (hu : 0 < u) (z v : ℂ)
    (A : Sample (n+1)) :
    trace d s z u A ≤ 1/(size n*u)+2*normTrace (size n) u (shifted d v A)+8*(size n*‖z-v‖^2+d)/(size n*u^3) := by
  have dp := zero_lt_one.trans hd
  have np := size_pos n
  let b := (d/size n-(tilt d s (n+1) : ℝ))/√d
  let C : Matrix (Fin (n+1)) (Fin (n+1)) ℂ := Matrix.of fun _ _ => (b:ℂ)
  let D : Matrix (Fin (n+1)) (Fin (n+1)) ℂ := diagonal fun _ => v-z
  have eq : tiltedQ d s z A = shifted d v A+(D+C) := by
    ext i j : 1
    by_cases h : i = j
    all_goals simp [D,C,b,tiltedQ,shifted,size,h]
    ring
  have cs : ‖C‖^2 ≤ d := by
    have h1 : 0 ≤ b := div_nonneg (sub_nonneg.mpr (tilt_le dp dn hs)) (sqrt_nonneg _)
    have h2 : b ≤ d/size n/√d := div_le_div_of_nonneg_right (sub_le_self _ (tilt d s (n+1)).2.1) (sqrt_nonneg _)
    simp only [C,frobenius_sq,of_apply,Complex.norm_real,Real.norm_eq_abs,sq_abs,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    calc _ ≤ size n*(size n*(d/size n/√d)^2) := by change size n*(size n*b^2) ≤ _; gcongr
      _ = d := by rw [div_pow,Real.sq_sqrt dp.le]; field_simp
  have ds : ‖D‖^2 = size n*‖z-v‖^2 := by
    rw [frobenius_sq]; simp [D,diagonal_apply,apply_ite norm,ite_pow,norm_sub_rev z v,size]
  have a := (abs_le.1 (rank_core d s z A hu)).2
  have t := reg_transfer hu (shifted d v A) (D+C)
  rw [← eq] at t
  have e : reg u (shifted d v A) = size n*u*normTrace (size n) u (shifted d v A) := by
    rw [reg_normTrace hu _ np,mul_assoc]
  have X := (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le D C) 2).trans add_sq_le
  rw [ds] at X
  have X' : 4*‖D+C‖^2/u^2 ≤ 8*(size n*‖z-v‖^2+d)/u^2 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  rw [e] at t
  change reg u _/(size n*u) ≤ _
  rw [div_le_iff₀ (by positivity)]
  refine (sub_le_iff_le_add.1 a).trans ?_
  calc _ ≤ 1+(2*(size n*u*normTrace (size n) u (shifted d v A))+8*(size n*‖z-v‖^2+d)/u^2) := by linarith
    _ = _ := by field_simp; ring

/-- **The start of the chain.** -/
theorem coarse_start (hd : 1 < (d:ℝ)) (O : ℝ) : Upper d O (1/24) := by
  refine ⟨10,0,le_rfl,?_⟩
  have dp := zero_lt_one.trans hd
  filter_upwards [start_tail hd,size_large (by norm_num : (0:ℝ) < 1/8) (8*(O^2+d))] with n tail big
    s z W v lo _ hi r _ _
  have np := size_pos n
  have n1 := one_le_size n
  obtain ⟨t,t0,rfl⟩ : ∃ t, 0 < t ∧ v = t^3 :=
    ⟨v^(1/3:ℝ),rpow_pos_of_pos ((rpow_pos_of_pos np _).trans_le lo) _,by
      have := (rpow_pos_of_pos np (-(1/24):ℝ)).trans_le lo; scale []⟩
  rw [zero_div,zero_add]
  refine (measureReal_mono fun A hA => ?_).trans
    (tail (unitDir z) (unit_dir z) t t0 (by scale [lo]) (by scale [hi]) s W.tilt)
  have dn : (d:ℝ) ≤ size n := by
    have : (d:ℝ) ≤ size n^(1/8:ℝ) := by linarith [sq_nonneg O]
    scale [this,n1]
  have near : size n*‖z-unitDir z‖^2 ≤ O^2 := by
    have b := pow_le_pow_left₀ (norm_nonneg _) ((circle_gap z).trans W.shift) 2
    rw [div_pow,sq_sqrt np.le,le_div_iff₀ np] at b; linarith
  have tr := start_transfer hd dn W.tilt.1 (by positivity : 0 < t^3) z (unitDir z) A
  have hA : 10*(t^3)^(1/3:ℝ) < trace d s z (t^3) A := hA
  rw [show (t^3)^(1/3:ℝ) = t by scale []] at hA
  have e1 : 1/(size n*t^3) ≤ t := by scale [lo,n1]
  have e2 : 8*(size n*‖z-unitDir z‖^2+d)/(size n*(t^3)^3) ≤ t := by
    calc _ ≤ size n^(1/8:ℝ)/(size n*(t^3)^3) := by gcongr; linarith
      _ ≤ _ := by scale [lo,n1]
  change 4*t < normTrace (size n) (t^3) (shifted d (unitDir z) A)
  linarith

end SparseEdge.TraceLaw
