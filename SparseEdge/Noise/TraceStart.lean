module

public import SparseEdge.Noise.TraceChain
public import SparseEdge.TraceLaw.Start

@[expose] public section


/-! # Starting the chain in the presence of Gaussian noise

A uniform eighth moment of the squared Frobenius norm controls the cost
of adding the noise at the initial widths. -/
noncomputable section
open MeasureTheory Filter Real Matrix Finset
open scoped NNReal Matrix.Norms.Frobenius
namespace SparseEdge.TraceLaw.Noisy
open MicroLaw Resolvent MicroLaw.Signed MicroLaw.Drift Green Green.Micro SingularValues

lemma frobenius_moment (n : ℕ) (F : Noise) (t : ℝ) :
    Bd (std _) (fun g : Gauss n F => (‖perturb F t g‖^2)^8)
      (momC 8*(n*(n*t^2))^8) := by
  let v := fun (l : Fin n × Fin n) (p : Fin n × Fin n × Fin F.c) =>
    if p.1 = l.1 then (if p.2.1 = l.2 then (t:ℂ)*F.e p.2.2 else 0) else 0
  have a := bd_square v 7
  have e (g : Gauss n F) : ‖perturb F t g‖^2 =
      ∑ l, ‖∑ p, (g p:ℂ)*v l p‖^2 := by
    rw [frobenius_sq]
    simp [v, Drift.perturb, Noise.mat, Fintype.sum_prod_type, mul_ite, sum_ite_irrel,
      Finset.mul_sum, mul_left_comm (t:ℂ)]
  have b : ∑ l, ∑ p, ‖v l p‖^2 = n*(n*t^2) := by
    simp [v, Fintype.sum_prod_type, apply_ite norm, ite_pow, sum_ite_irrel,
      mul_pow, ← Finset.mul_sum, F.unit,mul_assoc]
  simp_rw [e]
  rw [b] at a
  exact a

lemma noise_tail {n : ℕ} (d : ℝ≥0) (s : ℝ) (F : Noise) {σ : ℝ}
    (hσ : σ ∈ Set.Icc 0 (size n^(1/8:ℝ))) :
    (law n d s F).real {x | size n^(3/4:ℝ) < ‖perturb F (size n^(-(3/4):ℝ)*√σ) x.2‖^2} ≤
      momC 8/size n := by
  set N := size n
  have np := size_pos n
  let t := N^(-(3/4):ℝ)*√σ
  have m := (frobenius_moment (n+1) F t).comp (measurePreserving_snd (μ := fullLaw n d s))
  have mk := mul_meas_ge_le_integral_of_nonneg (μ := law n d s F) (Eventually.of_forall
    (fun x => show 0 ≤ (‖perturb F t x.2‖^2)^8 by positivity)) m.integrable ((N^(3/4:ℝ))^8)
  have bound := mk.trans ((integral_mono m.integrable m.integrable.abs (fun _ => le_abs_self _)).trans m.le)
  refine (measureReal_mono ?_).trans (((le_div_iff₀' (by positivity)).mpr bound).trans ?_)
  · intro x hx
    change N^(3/4:ℝ) < ‖Drift.perturb F t x.2‖^2 at hx
    exact pow_le_pow_left₀ (by positivity) hx.le 8
  change momC 8*(N*(N*t^2))^8/(N^(3/4:ℝ))^8 ≤ _
  rw [mul_div_assoc, ← mul_one_div (momC 8) N]
  refine mul_le_mul_of_nonneg_left ?_ (momC_nonneg 8)
  unfold t
  rw [mul_pow _ (√σ),sq_sqrt hσ.1]
  have h := hσ.2
  have h0 := hσ.1
  calc _ ≤ (N*(N*((N^(-(3/4):ℝ))^2*N^(1/8:ℝ))))^8/(N^(3/4:ℝ))^8 := by gcongr
    _ ≤ _ := by scale []

variable {d : ℝ≥0}
open ProbabilityTheory MicroLaw.Replace MicroLaw.Signed.NoisyClose
/-- Keep the full Chebyshev exponent in the uncentered estimate of TraceLaw.Start. -/
lemma unit_tail (hd : 1 < (d:ℝ)) : ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, ‖z‖ = 1 → ∀ t : ℝ, 0 < t →
    size n^(-(1/72):ℝ) ≤ t → t ≤ size n^(-(1/90):ℝ) → ∀ s ∈ Set.Icc 0 (size n^(1/8:ℝ)),
      (fullLaw n d s).real {A | 4*t < normTrace (size n) (t^3) (shifted d z A)} ≤ size n^(-(8/9):ℝ) := by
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

/-- The initial interval with the Chebyshev exponent, uniform in the noise intensity. -/
theorem start_tail (hd : 1 < (d:ℝ)) (O : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ s z, Window n O s z →
    ∀ (F : Noise) (σ : ℝ), σ ∈ Set.Icc 0 (size n^(1/8:ℝ)) →
    ∀ v, size n^(-(1/24):ℝ) ≤ v → v ≤ size n^(-(1/30):ℝ) →
      (law n d s F).real {A | 24*v^(1/3:ℝ) < trace d s z F σ v A} ≤
        (momC 8+1)*size n^(-(8/9):ℝ) := by
  have dp := zero_lt_one.trans hd
  filter_upwards [unit_tail hd,size_large (by norm_num : (0:ℝ) < 1/8) (8*(O^2+d))] with n tail big
    s z W F σ hσ v lo hi
  have np := size_pos n
  have n1 := one_le_size n
  obtain ⟨t,t0,rfl⟩ : ∃ t, 0 < t ∧ v = t^3 :=
    ⟨v^(1/3:ℝ),rpow_pos_of_pos ((rpow_pos_of_pos np _).trans_le lo) _,by
      have := (rpow_pos_of_pos np (-(1/24):ℝ)).trans_le lo; scale []⟩

  have tail := tail (unitDir z) (unit_dir z) t t0 (by scale [lo]) (by scale [hi]) s W.tilt
  rw [← (measurePreserving_fst (ν := std (Fin (n+1) × Fin (n+1) × Fin F.c))).measureReal_preimage
    (Set.toFinite _).measurableSet.nullMeasurableSet] at tail
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add (noise_tail d s F hσ) tail).trans ?_))
  swap
  · rw [add_mul,one_mul,div_eq_mul_one_div]
    exact add_le_add (mul_le_mul_of_nonneg_left (by scale [n1]) (momC_nonneg 8)) le_rfl
  intro x hx
  by_cases bad : size n^(3/4:ℝ) < ‖perturb F (size n^(-(3/4):ℝ)*√σ) x.2‖^2
  · exact Or.inl bad
  right
  let A := x.1
  have dn : (d:ℝ) ≤ size n := by
    have : (d:ℝ) ≤ size n^(1/8:ℝ) := by linarith [sq_nonneg O]
    scale [this,n1]
  have near : size n*‖z-unitDir z‖^2 ≤ O^2 := by
    have b := pow_le_pow_left₀ (norm_nonneg _) ((circle_gap z).trans W.shift) 2
    rw [div_pow,sq_sqrt np.le,le_div_iff₀ np] at b; linarith
  have tr := start_transfer hd dn W.tilt.1 (by positivity : 0 < t^3) z (unitDir z) A

  let X := perturb F (size n^(-(3/4):ℝ)*√σ) x.2
  have hA : 10*t < TraceLaw.trace d s z (t^3) A := by
    have h : 24*(t^3)^(1/3:ℝ) < trace d s z F σ (t^3) x := hx
    rw [show (t^3)^(1/3:ℝ) = t by scale []] at h
    have transfer : trace d s z F σ (t^3) x ≤
        2*TraceLaw.trace d s z (t^3) A+4*‖X‖^2/(size n*(t^3)^3) := by
      refine (div_le_div_of_nonneg_right
        (reg_transfer (by positivity : 0 < t^3) (core d (tilt d s (n+1)) z A) X) (by positivity : 0 ≤ size n*t^3)).trans_eq ?_
      unfold TraceLaw.trace normTrace
      field_simp
    have small : ‖X‖^2/(size n*(t^3)^3) ≤ t :=
      (div_le_div_of_nonneg_right (le_of_not_gt bad) (by positivity)).trans (by scale [lo,n1])
    linarith [show 4*‖X‖^2/(size n*(t^3)^3) ≤ 4*t by rw [mul_div_assoc]; gcongr]
  have e1 : 1/(size n*t^3) ≤ t := by scale [lo,n1]
  have e2 : 8*(size n*‖z-unitDir z‖^2+d)/(size n*(t^3)^3) ≤ t := by
    calc _ ≤ size n^(1/8:ℝ)/(size n*(t^3)^3) := by gcongr; linarith
      _ ≤ _ := by scale [lo,n1]
  change 4*t < normTrace (size n) (t^3) (shifted d (unitDir z) A)
  linarith

/-- The base case for the induction over widths. -/
theorem start (hd : 1 < (d:ℝ)) (O : ℝ) : Start d O := by
  refine ⟨24,0,by norm_num,le_rfl,?_⟩
  filter_upwards [start_tail hd O,size_large (by norm_num : (0:ℝ) < 1/8) (momC 8+1)]
    with n h big s z W F σ hσ v lo _ hi r _ _
  rw [zero_div,zero_add]
  refine (h s z W F σ hσ v lo hi).trans ?_
  have np := size_pos n
  exact (mul_le_mul_of_nonneg_right big (by positivity)).trans (by scale [one_le_size n])

/-- The uniform sharp trace bound, conditional only on the noisy two-width proposition. -/
theorem sharp_of_step {O : ℝ} (hd : 1 < (d:ℝ)) (step : Step d O) : Sharp d O :=
  sharp hd (start hd O) step

end SparseEdge.TraceLaw.Noisy
