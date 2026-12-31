module

public import SparseEdge.Perron.Limit
public import SparseEdge.Radius.Limit

@[expose] public section


/-! # The random edge is a function of one configuration

The limit laws of the graph are mixtures of Ginibre edge laws over a Gaussian parameter. By `excess_ae` each
configuration of the limit contains its parameter.

* `randomEdge_excess`, `randomEdge_param`: under the limit law of the random edge the function `param` of a configuration
  is the limit of its regularized counts, has the law N(0,1/d), and is the same for all points of the circle.
* `perron_excess`: in the joint limit with the Perron root P_n = √n(ρ(A)/d-1), the limit P of P_n is the parameter of
  every single configuration, P = w_r+√c·param.
* `third_moment`, `randomEdge_moment`: the third moment of R(κ) is at most a constant times κ⁴, also under the
  mixture, with a constant that does not depend on the degree. Hence Pr(R(1) > x) ≤ C x⁻³, `randomEdge_tail`. -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SparseEdge.Radius
open MicroLaw MicroLaw.Process MicroLaw.Replace MicroLaw.Closing Perron Walks

/-! ### Almost sure properties of mixtures -/

lemma measurableSet_lim {α : Type*} [MeasurableSpace α] {f : ℕ → α → ℝ} {g : α → ℝ} (hf : ∀ n, Measurable (f n))
    (hg : Measurable g) : MeasurableSet {x | Tendsto (fun n => f n x) atTop (𝓝 (g x))} := by
  simpa only [Pi.sub_apply, tendsto_sub_nhds_zero_iff] using
    measurableSet_tendsto (l := atTop) (𝓝 (0:ℝ)) fun n => (hf n).sub hg

/-- The convergence of the regularized counts is a measurable event, because the integers suffice. -/
lemma measurableSet_excess {α : Type*} [MeasurableSpace α] {f : α → Cloud} {g : α → ℝ} (hf : Measurable f)
    (hg : Measurable g) : MeasurableSet {x | Tendsto (excess (f x)) atTop (𝓝 (g x))} := by
  have e : {x | Tendsto (excess (f x)) atTop (𝓝 (g x))} =
      {x | Tendsto (fun n : ℕ => excess (f x) n) atTop (𝓝 (g x))} :=
    Set.ext fun x => ⟨fun h => h.comp tendsto_natCast_atTop_atTop, tendsto_of_nat (trace_mono (f x))⟩
  rw [e]
  exact measurableSet_lim (fun n => (measurable_excess _).comp hf) hg

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {d : ℝ} {v : Γ → ℂ}

/-- An almost sure property of all Ginibre edge laws holds for each configuration of the limit law of the random edge. -/
lemma randomEdge_ae (r : Γ) {p : Cloud → Prop} (hp : MeasurableSet {w | p w})
    (h : ∀ θ, ∀ᵐ w ∂(ginibreEdge (symmetry (v r)) θ : Measure Cloud), p w) :
    ∀ᵐ y ∂(randomEdge d v : Measure (Γ → Cloud)), p (y r) := by
  let K : Kernel ℝ (Γ → Cloud) := ⟨_, edges_measurable v (d/(d-1))⟩
  refine Measure.ae_comp_of_ae_ae (κ := K) (measurable_pi_apply r hp) (.of_forall fun P => ?_)
  exact (Measure.quasiMeasurePreserving_eval
    (μ := fun r => (ginibreEdge (symmetry (v r)) (P/√(d/(d-1))) : Measure Cloud)) r).ae (h _)

/-- **Each configuration of the limit determines a number**, the limit of its regularized counts. -/
theorem randomEdge_excess (d : ℝ) (v : Γ → ℂ) : ∀ᵐ y ∂(randomEdge d v : Measure (Γ → Cloud)), ∀ r,
    Tendsto (excess (y r)) atTop (𝓝 (param (y r)/3)) := by
  refine ae_all_iff.2 fun r => randomEdge_ae r (measurableSet_excess measurable_id (measurable_param.div_const 3))
    fun θ => ?_
  filter_upwards [excess_ae (symmetry_kind (v r)) θ] with w hw
  rwa [param_eq hw]

/-- The parameters of the mixture, for all points of the circle together, are the random edge. -/
theorem randomEdge_param_joint (d : ℝ) (v : Γ → ℂ) :
    (randomEdge d v : Measure (Γ → Cloud)).map (fun y r => param (y r)) =
      (gaussianReal 0 (1/(d-1)).toNNReal).map fun P _ => P/√(d/(d-1)) := by
  have m : Measurable fun (y : Γ → Cloud) r => param (y r) :=
    Measurable.of_eval fun r => measurable_param.comp (measurable_pi_apply r)
  have m' : Measurable fun (P : ℝ) (_ : Γ) => P/√(d/(d-1)) := by fun_prop
  refine (Measure.map_bind (edges_measurable v _).aemeasurable m.aemeasurable).trans ?_
  rw [← Measure.bind_dirac_eq_map _ m']
  refine congrArg _ (funext fun P => ?_)
  have e : (fun (y : Γ → Cloud) r => param (y r)) =ᵐ[Measure.pi fun r =>
      (ginibreEdge (symmetry (v r)) (P/√(d/(d-1))) : Measure Cloud)] fun _ _ => P/√(d/(d-1)) := by
    refine (ae_all_iff.2 fun r => (Measure.quasiMeasurePreserving_eval
      (μ := fun r => (ginibreEdge (symmetry (v r)) (P/√(d/(d-1))) : Measure Cloud)) r).ae
      (param_ae (symmetry_kind (v r)) _)).mono fun y hy => funext hy
  rw [Measure.map_congr e, Measure.map_const, measure_univ, one_smul]

/-- The normalized random edge P/√c has the law N(0,1/d). -/
lemma gaussian_ratio (hd : 1 < d) :
    (gaussianReal 0 (1/(d-1)).toNNReal).map (fun P => P/√(d/(d-1))) = gaussianReal 0 (1/d).toNNReal := by
  rw [gaussianReal_map_div_const, zero_div]
  congr 1
  have d1 : 0 < d-1 := sub_pos.2 hd
  have d0 : 0 < d := by linarith
  refine NNReal.coe_injective ?_
  rw [NNReal.coe_div, Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
  change 1/(d-1)/√(d/(d-1))^2 = _
  rw [Real.sq_sqrt (by positivity)]
  field_simp

/-- **The law of the parameter** of one configuration of the limit is N(0,1/d). -/
theorem randomEdge_param (hd : 1 < d) (v : Γ → ℂ) (r : Γ) :
    (randomEdge d v : Measure (Γ → Cloud)).map (fun y => param (y r)) = gaussianReal 0 (1/d).toNNReal := by
  have m : Measurable fun (y : Γ → Cloud) r => param (y r) :=
    Measurable.of_eval fun r => measurable_param.comp (measurable_pi_apply r)
  have := congrArg (Measure.map fun x : Γ → ℝ => x r) (randomEdge_param_joint d v)
  rw [Measure.map_map (measurable_pi_apply r) m, Measure.map_map (measurable_pi_apply r) (by fun_prop)] at this
  exact this.trans (gaussian_ratio hd)

/-- **All points of the circle see the same parameter.** -/
theorem randomEdge_param_eq (d : ℝ) (v : Γ → ℂ) : ∀ᵐ y ∂(randomEdge d v : Measure (Γ → Cloud)), ∀ r s,
    param (y r) = param (y s) := by
  have m : Measurable fun (y : Γ → Cloud) r => param (y r) :=
    Measurable.of_eval fun r => measurable_param.comp (measurable_pi_apply r)
  have S : MeasurableSet {x : Γ → ℝ | ∀ r s, x r = x s} := by
    simp only [Set.ofPred_forall]
    exact .iInter fun r => .iInter fun s => measurableSet_eq_fun (measurable_pi_apply r) (measurable_pi_apply s)
  refine (ae_map_iff m.aemeasurable S).1 ?_
  rw [randomEdge_param_joint]
  exact (ae_map_iff (by fun_prop) S).2 (.of_forall fun _ _ _ => rfl)

/-- **The Perron root is a function of one configuration, in the limit.** Under the joint limit law of the
configurations at the shifts of `perron_edge` and of P_n = √n(ρ(A)/d-1), almost surely every single configuration
determines the limit P of P_n: (R(κ)-κ^(4/3))/κ^(2/3) → (P-w_r)/(3√c). -/
theorem perron_excess (d : ℝ) (v : Γ → ℂ) (w : Γ → ℝ) :
    ∀ᵐ y ∂(randomEdgeOf d v w (doubled d : Measure (ℝ × ℝ)) : Measure (State Γ)), ∀ r,
      Tendsto (excess (y.1 r)) atTop (𝓝 ((y.2-w r)/√(d/(d-1))/3)) := by
  refine ae_all_iff.2 fun r => ?_
  let K : Kernel (ℝ × ℝ) (State Γ) := ⟨_, joint_measurable v w (d/(d-1))⟩
  have S := measurableSet_excess (f := fun y : State Γ => y.1 r) (g := fun y => (y.2-w r)/√(d/(d-1))/3)
    ((measurable_pi_apply r).comp measurable_fst) (by fun_prop)
  refine Measure.ae_comp_of_ae_ae (κ := K) S ?_
  have diag : ∀ᵐ x ∂(doubled d : Measure (ℝ × ℝ)), x.1 = x.2 :=
    (ae_map_iff (by fun_prop) (measurableSet_eq_fun measurable_fst measurable_snd)).2 (.of_forall fun _ => rfl)
  filter_upwards [diag] with x hx
  have a := (Measure.quasiMeasurePreserving_eval
    (μ := fun r => (ginibreEdge (symmetry (v r)) ((x.1-w r)/√(d/(d-1))) : Measure Cloud)) r).ae
    (excess_ae (symmetry_kind (v r)) ((x.1-w r)/√(d/(d-1))))
  have b : ∀ᵐ s ∂(Measure.dirac x.2 : Measure ℝ), s = x.2 := (ae_dirac_iff (measurableSet_singleton _)).2 rfl
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae a, Measure.quasiMeasurePreserving_snd.ae b] with y h1 h2
  rwa [h2, ← hx]

/-! ### The third moment -/

/-- The bound on third moments with its dependence on the parameter. -/
theorem third_moment {N : Noise} {ϑ : ℝ} (h : Kind N ϑ) (θ : ℝ) {κ : ℝ} (hκ : 1 ≤ κ) :
    Integrable (fun w => w.trace κ^3) (ginibreEdge N θ : Measure Cloud) ∧
      ∫ w, w.trace κ^3 ∂(ginibreEdge N θ : Measure Cloud) ≤ 2*(1+2*(|θ|+10)^2)*κ^4 := by
  obtain ⟨C, -, -, hC⟩ := gaussLaw_moment h one_pos θ
  obtain ⟨i, z⟩ := loop_zero h θ hκ
  refine ⟨(hC κ hκ).1, (integral_mono (hC κ hκ).1
    ((integrable_const (2*(1+2*(|θ|+10)^2)*κ^4)).sub (i.const_mul 2)) fun w => ?_).trans_eq ?_⟩
  · have := loop_cubic h (1/1) (θ/1) le_rfl zero_le_one hκ w
    simpa [loop] using this
  · refine (integral_sub (integrable_const _) (i.const_mul 2)).trans ?_
    rw [integral_const_mul 2, z]; simp

/-- **The third moment under the limit law of the graph**, with a constant that does not depend on the degree. -/
theorem randomEdge_moment (hd : 1 < d) (v : Γ → ℂ) (r : Γ) {κ : ℝ} (hκ : 1 ≤ κ) :
    ∫⁻ y, .ofReal ((y r).trace κ^3) ∂(randomEdge d v : Measure (Γ → Cloud)) ≤ .ofReal (810*κ^4) := by
  have d1 : 0 < d-1 := sub_pos.2 hd
  have mt : Measurable fun w : Cloud => ENNReal.ofReal (w.trace κ^3) :=
    ((Cloud.continuous_trace κ).pow 3).measurable.ennreal_ofReal
  have nn (w : Cloud) : 0 ≤ w.trace κ^3 := pow_nonneg (w.integral_nonneg (weight_nonneg κ)) 3
  let f (θ : ℝ) := 2*(1+2*(2*θ^2+200))*κ^4
  have each (θ : ℝ) :
      ∫⁻ w, .ofReal (w.trace κ^3) ∂(ginibreEdge (symmetry (v r)) θ : Measure Cloud) ≤ .ofReal (f θ) := by
    obtain ⟨i, b⟩ := third_moment (symmetry_kind (v r)) θ hκ
    rw [← ofReal_integral_eq_lintegral_ofReal i (.of_forall nn)]
    refine ENNReal.ofReal_le_ofReal (b.trans ?_)
    simp only [f]
    gcongr
    nlinarith [sq_nonneg (|θ|-10), sq_abs θ]
  have sq : Integrable (fun θ : ℝ => θ^2) (gaussianReal 0 (1/d).toNNReal) :=
    (memLp_id_gaussianReal' 2 (by simp)).integrable_sq
  have var : ∫ θ, θ^2 ∂gaussianReal 0 (1/d).toNNReal ≤ 1 := by
    have := variance_id_gaussianReal (μ := 0) (v := (1/d).toNNReal)
    rw [variance_of_integral_eq_zero aemeasurable_id (by simp)] at this
    simp only [id] at this
    rw [this, Real.coe_toNNReal _ (by positivity)]
    exact (div_le_one (by linarith)).2 hd.le
  have int : Integrable f (gaussianReal 0 (1/d).toNNReal) :=
    (((integrable_const 1).add (((sq.const_mul 2).add (integrable_const 200)).const_mul 2)).const_mul 2).mul_const (κ^4)
  calc _ = ∫⁻ P, ∫⁻ y, .ofReal ((y r).trace κ^3) ∂(Measure.pi fun r =>
          (ginibreEdge (symmetry (v r)) (P/√(d/(d-1))) : Measure Cloud)) ∂gaussianReal 0 (1/(d-1)).toNNReal :=
        Measure.lintegral_bind (edges_measurable v _).aemeasurable (mt.comp (measurable_pi_apply r)).aemeasurable
    _ ≤ ∫⁻ P, .ofReal (f (P/√(d/(d-1)))) ∂gaussianReal 0 (1/(d-1)).toNNReal := by
        refine lintegral_mono fun P => le_trans (le_of_eq ?_) (each _)
        exact (measurePreserving_eval (fun r => (ginibreEdge (symmetry (v r)) (P/√(d/(d-1))) : Measure Cloud)) r
          ).lintegral_comp mt
    _ = ∫⁻ θ, .ofReal (f θ) ∂gaussianReal 0 (1/d).toNNReal := by
        rw [← gaussian_ratio hd, lintegral_map (by fun_prop) (by fun_prop)]
    _ = .ofReal (∫ θ, f θ ∂gaussianReal 0 (1/d).toNNReal) :=
        (ofReal_integral_eq_lintegral_ofReal int (.of_forall fun θ => by positivity)).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e : ∫ θ, f θ ∂gaussianReal 0 (1/d).toNNReal =
            (802+8*∫ θ, θ^2 ∂gaussianReal 0 (1/d).toNNReal)*κ^4 := by
          have : f = fun θ => (802+8*θ^2)*κ^4 := by funext θ; simp only [f]; ring
          rw [this, integral_mul_const, integral_add (integrable_const _) (sq.const_mul 8), integral_const_mul]
          simp
        rw [e]
        gcongr
        linarith

/-- **The tail of the regularized count under the limit law of the graph.** -/
theorem randomEdge_tail (hd : 1 < d) (v : Γ → ℂ) (r : Γ) {x : ℝ} (hx : 0 < x) :
    (randomEdge d v : Measure (Γ → Cloud)).real {y | x < (y r).trace 1} ≤ 810/x^3 := by
  have m : Measurable fun y : Γ → Cloud => ENNReal.ofReal ((y r).trace 1^3) :=
    (((Cloud.continuous_trace 1).pow 3).measurable.comp (measurable_pi_apply r)).ennreal_ofReal
  have a := (mul_meas_ge_le_lintegral₀ (μ := (randomEdge d v : Measure (Γ → Cloud))) m.aemeasurable
    (.ofReal (x^3))).trans (randomEdge_moment hd v r le_rfl)
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  refine (measure_mono (t := {y | ENNReal.ofReal (x^3) ≤ .ofReal ((y r).trace 1^3)}) fun y hy => ?_).trans ?_
  · exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hx.le (le_of_lt hy) 3)
  · rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.le_div_iff_mul_le (.inl (by simpa using by positivity))
      (.inl ENNReal.ofReal_ne_top), mul_comm]
    simpa using a

end SparseEdge.Radius
