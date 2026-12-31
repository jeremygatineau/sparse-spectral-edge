module

public import SparseEdge.Noise.ConditionalBound

@[expose] public section


/-! # Pointwise generator estimate, including the initial time

At time zero the square-root scale is singular. The uniform cubic remainder
gives convergence of the Gaussian difference quotient even with a moving
base point. The usual derivative of the centering supplies the other term. -/

open MeasureTheory ProbabilityTheory Matrix Finset Function Filter Topology
open scoped Matrix.Norms.Frobenius ContDiff
noncomputable section
namespace SparseEdge.MicroLaw.Replace
open SingularValues Resolvent Drift

section derivative
variable {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : I → E) (u : ι → E) (m : E) {f : E → ℝ} {q : E → E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {C : ℝ}

/-- The Gaussian term at a moving base point has the expected right derivative. -/
lemma heat_initial (hf : Expansion f q C) {X : ℝ → E} {v : E} (hx : HasDerivAt X v 0) :
    HasDerivWithinAt (fun t => heat e f (X t, √t))
      ((∑ i, q (X 0) (e i) (e i)) + fderiv ℝ f (X 0) v) (Set.Ici 0) 0 := by
  let D (t : ℝ) (Q : E) := t⁻¹ * (heat e f (Q, √t) - f Q)
  let S (Q : E) := ∑ i, q Q (e i) (e i)
  let K := C * ∫ g, ‖noise e g‖^3 ∂std I
  have z : Tendsto (fun t : ℝ => √t*K) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  have lim : TendstoUniformly D S (𝓝[>] 0) := by
    refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
    filter_upwards [self_mem_nhdsWithin, z.eventually (gt_mem_nhds hε)] with t (ht : 0 < t) h
    intro Q
    refine lt_of_le_of_lt ?_ h
    rw [dist_comm, Real.dist_eq, show D t Q-S Q = t⁻¹*(heat e f (Q, √t)-f Q-t*S Q) by
      unfold D; field_simp, abs_mul, abs_of_pos (inv_pos.2 ht), inv_mul_le_iff₀ ht, ← mul_assoc]
    exact noise_step e hf.smooth hf.bound hf.rest Q ht
  have c : Continuous (heat e f) := continuous_iff_continuousAt.2 fun p =>
    (heat_deriv e hf.smooth hf.slope hf.bound p).choose_spec.1.continuousAt
  have cs : Continuous S := lim.continuous (Eventually.frequently (.of_forall fun t =>
    continuous_const.mul ((c.comp (continuous_id.prodMk continuous_const)).sub hf.smooth.continuous)))
  have l : Tendsto (fun t => D t (X t)) (𝓝[>] 0) (𝓝 (S (X 0))) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have h := half_pos hε
    have ct : Tendsto (fun t => S (X t)) (𝓝 0) (𝓝 (S (X 0))) :=
      (cs.tendsto _).comp hx.continuousAt.tendsto
    filter_upwards [Metric.tendstoUniformly_iff.mp lim _ h,
      (tendsto_nhdsWithin_of_tendsto_nhds ct).eventually (Metric.ball_mem_nhds _ h)] with t h1 h2
    exact lt_of_le_of_lt (dist_triangle _ (S (X t)) _) (by
      rw [← add_halves ε]
      exact add_lt_add (by rw [dist_comm]; exact h1 _) h2)
  have h := ((hf.smooth.differentiable one_ne_zero).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hx)
  have h' := (hasDerivWithinAt_iff_tendsto_slope.mp (h.hasDerivWithinAt (s := Set.Ici 0)))
  rw [Set.Ici_sdiff_left] at h'
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.Ici_sdiff_left]
  refine (l.add h').congr' (Eventually.of_forall fun t => ?_)
  simp [D, slope_def_field, heat, div_eq_inv_mul]
  ring

/-- On the positive half-line the same formula covers the initial right
derivative and ordinary derivatives at positive times. -/
theorem point_generator_closed (hf : Expansion f q C) {P : ℝ → ℝ} {γ s : ℝ} (hs : 0 ≤ s)
    (hP : HasDerivAt P (-γ) s) (A : ι → Bool) :
    HasDerivWithinAt (fun t => heat e f (coins u m (P t) A, √t))
      ((∫ g, defect e u f q γ A (point e u m (P s) s A g) ∂std I) +
        γ * ∑ k, across (fun B => heat e f (coins u m (P s) B, √s)) k A) (Set.Ici 0) s := by
  rcases hs.eq_or_lt with rfl | h
  · have mean : HasDerivAt (fun t => coins u m (P t) A) (γ • ∑ k, u k) 0 := by
      refine (HasDerivAt.fun_sum fun k _ =>
        ((hP.const_sub (if A k then (1:ℝ) else 0)).smul_const (u k))).const_add m |>.congr_deriv ?_
      simp [smul_sum]
    refine (heat_initial e hf mean).congr_deriv ?_
    have jumps (k : ι) : jump f (u k) (A k) (coins u m (P 0) A) =
        across (fun B => f (coins u m (P 0) B)) k A := by
      have hv := point_true e u m (p := P 0) (s := 0) A k 0
      simp [point] at hv
      cases b : A k
      · rw [show update A k false = A by rw [← b, update_eq_self]] at hv
        simp [jump, across, show update A k false = A by rw [← b, update_eq_self], hv]
      · rw [show update A k true = A by rw [← b, update_eq_self]] at hv
        simp [jump, across, show update A k true = A by rw [← b, update_eq_self], hv]
    simp [point, heat, defect, jumps, smul_eq_mul]
    ring
  · exact (point_generator e u m hf h hP A).hasDerivWithinAt

end derivative

section sample
variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {J : Γ → Type*} [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)]
  {n : Type*} [Fintype n] [DecidableEq n] {η : ∀ r, J r → ℝ} {F : (Slot J → ℝ) → ℝ} {L ρ : ℝ}

variable {w σ υ ξ ξ' R : ℝ} (he : ∀ r j, 0 < η r j) (hF : Tame F L ρ)
  (hρ : 0 ≤ ρ) (hw : 0 ≤ w) (hσ : 0 ≤ σ)
include he hF hρ hw hσ

/-- At one time, the sample estimates control the absolute generator. -/
theorem generator_bound {ν ε β π μ s D g p γ : ℝ}
    (hν : σ*Fintype.card n ≤ ν) (ν1 : ν ≤ 1)
    (hε : w*σ ≤ ε) (hξ : ξ*w ≤ ε) (hR : 0 ≤ R) (hυ : 0 < υ) (wide : ∀ r j, η r j ≤ υ)
    (off : w^2*(σ^2+∑ l : Σ r, J r, (ξ^2+2*(υ/η l.1 l.2*(ξ*ξ')))) ≤ 1/32)
    (Z : Γ → Noise) (base : Space Γ n)
    (bounds : 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ γ ∧ γ ≤ g ∧ γ*w^2 ≤ 1 ∧ |1-γ*w^2| ≤ β ∧
      g*(Fintype.card (n × n)*p) ≤ D)
    (typical : ev (basis n Z) (dir Γ w (w*σ)) base p s
      ((Low η (ρ+3) \ Regular η υ ξ ξ' R).indicator fun _ => 1) ≤ π)
    (corr : ev (basis n Z) (dir Γ w (w*σ)) base p s (skew η Z) ≤ μ) :
    avg p (fun A => |∫ y, defect (basis n Z) (dir Γ w (w*σ)) (fun Q => F (coords η Q)) (quadJ η F) γ A
      (point (basis n Z) (dir Γ w (w*σ)) base p s A y) ∂std _|) ≤
      rate η L ρ*(μ+ν+β+(1+D)*ε+R/υ^2+π) := by
  have ε0 : 0 ≤ ε := le_trans (by positivity) hε
  have K0 : 0 ≤ rate η L ρ := by
    have := hF.nonneg; have := (mass_le he hρ).1; unfold rate; positivity
  set K := rate η L ρ
  let b : Space Γ n → ℝ := (Low η (ρ+3) \ Regular η υ ξ ξ' R).indicator fun _ => 1
  have fb : Fine (basis n Z) (dir Γ w (w*σ)) base p s b := .open ((low_open he _).sdiff (regular_closed he hυ))
  have fs : Fine (basis n Z) (dir Γ w (w*σ)) base p s (skew η Z) :=
    .sum _ fun a => .sum _ fun c => .of_cont (weighted_cont he Z a c) (weighted_bound he Z a c).choose_spec

  refine defect_mean (basis n Z) (dir Γ w (w*σ)) base bounds.1 bounds.2.1
    bounds.2.2.1 (c := K*ε*g)
    (φ := fun Q => K*(ν+β+ε+R/υ^2)+(K*skew η Z Q+K*b Q))
    ((Fine.const _).add ((fs.mul K).add (fb.mul K))) (fun A Q => ?_) ?_
  · obtain ⟨-, -, g0, g1, gw, hβ, -⟩ := bounds
    have h1 := sample_hess he hF hρ hw hσ hν ν1 hβ Z Q
    have h2 := sample_cost he hF hρ hw hσ (hν.trans ν1) hε hξ hR hυ wide off g0 gw A Q
    have h3 : K*ε*(γ*∑ k, if A k then (1:ℝ) else 0) ≤ K*ε*(g*∑ k, if A k then (1:ℝ) else 0) := by
      have : (0:ℝ) ≤ ∑ k, if A k then 1 else 0 := sum_nonneg fun k _ => by positivity
      gcongr
    refine (add_le_add h1 (h2.trans (add_le_add le_rfl h3))).trans_eq ?_
    simp only [b]; ring
  · rw [ev_add (Fine.const _) ((fs.mul K).add (fb.mul K)), ev_add (fs.mul K) (fb.mul K), ev_const,
      ev_mul, ev_mul]
    have e1 := mul_le_mul_of_nonneg_left corr K0
    have e2 := mul_le_mul_of_nonneg_left typical K0
    have e3 := mul_le_mul_of_nonneg_left bounds.2.2.2.2.2.2 (mul_nonneg K0 ε0)
    change _+(_+K*ev _ _ _ _ _ b)+_ ≤ K*_
    linarith

end sample

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {J : Γ → Type*} [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)]
  {η : ∀ r, J r → ℝ}

/-- Gaussian mean of the test at fixed bits. -/
def noisyMean (d a : ℝ) (z : Γ → ℂ) (Z : Γ → Noise) (n : ℕ)
    (η : ∀ r, J r → ℝ) (F : (Slot J → ℝ) → ℝ) (s : ℝ) (A : Fin n × Fin n → Bool) : ℝ :=
  ∫ g, F (coords η (draw d a z Z n s (fun i j => A (i,j)) g)) ∂std _

/-- Fixed-size generator comparison on the closed time interval. The derivative
is taken within the positive half-line, so it is a right derivative at zero. -/
theorem noisy_generator {d a T s ε υ ξ ξ' R π μ L ρ : ℝ} {n : ℕ}
    (hd : 0 < d) (hn : d < n) (ha : 0 < a) (n1 : 1 ≤ (n:ℝ))
    (scale : a^2*(n*√n) = 1) (hs : s ∈ Set.Icc 0 T) (he : ∀ r j, 0 < η r j) {F : (Slot J → ℝ) → ℝ} (hF : Tame F L ρ) (hρ : 0 ≤ ρ)
    (hε : 1/√(d*n) ≤ ε) (hξ : ξ/(√d*a) ≤ ε) (R0 : 0 ≤ R) (υ0 : 0 < υ) (wide : ∀ r j, η r j ≤ υ)
    (off : 1/(d*a^2)*(a^2/n+∑ l : Σ r, J r, (ξ^2+2*(υ/η l.1 l.2*(ξ*ξ')))) ≤ 1/32) (z : Γ → ℂ) (Z : Γ → Noise)
    (typical : noisy d a z Z n s ((Low η (ρ+3) \ Regular η υ ξ ξ' R).indicator fun _ => 1) ≤ π)
    (corr : noisy d a z Z n s (skew η Z) ≤ μ) :
    ∃ V : (Fin n × Fin n → Bool) → ℝ,
      (∀ A, HasDerivWithinAt (fun t => noisyMean d a z Z n η F t A) (V A) (Set.Ici 0) s) ∧
      avg (tilt d s n) (fun A => |V A - ((tilt d s n : ℝ)*(1-tilt d s n)/√n) *
        ∑ k, across (noisyMean d a z Z n η F s) k A|) ≤
        rate η L ρ*(μ+a*√n+(T/√n+(T^2+2*d)/n)+(1+d^2)*ε+R/υ^2+π) := by
  have n0 : 0 < (n:ℝ) := by linarith
  have sd := Real.sqrt_pos.2 hd
  have sn := Real.sqrt_pos.2 n0
  have dd := Real.sq_sqrt hd.le
  have nn := Real.sq_sqrt n0.le
  have s1 : 1 ≤ √(n:ℝ) := Real.one_le_sqrt.2 n1
  have w2 : (1/(√d*a))^2 = 1/(d*a^2) := by rw [div_pow, mul_pow, dd, one_pow]
  have dP := tilt_deriv hd hn.le
  simp only [noisy_ev hd ha z Z (Nat.cast_pos.1 n0)] at typical corr
  have hν : a/√n*Fintype.card (Fin n) ≤ a*√n := by
    rw [Fintype.card_fin]; exact le_of_eq (by field_simp; rw [nn])
  have ν1 : a*√n ≤ 1 := by
    refine abs_le_of_sq_le_sq' ?_ zero_le_one |>.2
    rw [mul_pow, nn, one_pow, ← scale]; gcongr; exact le_mul_of_one_le_right n0.le s1
  have hε' : 1/(√d*a)*(a/√n) ≤ ε := by
    rwa [Real.sqrt_mul hd.le, show 1/(√d*√n) = 1/(√d*a)*(a/√n) by field_simp] at hε
  have hξ' : ξ*(1/(√d*a)) ≤ ε := by rwa [mul_one_div]
  have off' : (1/(√d*a))^2*((a/√n)^2+∑ l : Σ r, J r, (ξ^2+2*(υ/η l.1 l.2*(ξ*ξ')))) ≤ 1/32 := by
    rwa [w2, div_pow, nn]

  let e := basis (Fin n) Z
  let u := dir (n := Fin n) Γ (1/(√d*a)) (1/(√d*a)*(a/√n))
  let m := baseQ d a z n
  let f := fun Q : Space Γ (Fin n) => F (coords η Q)
  let γ := (tilt d s n : ℝ)*(1-tilt d s n)/√n
  let D A := ∫ g, defect e u f (quadJ η F) γ A (point e u m (tilt d s n) s A g) ∂std _
  refine ⟨fun A => D A + γ * ∑ k, across (noisyMean d a z Z n η F s) k A, ?_, ?_⟩
  · intro A
    have mean (t : ℝ) (B : Fin n × Fin n → Bool) :
        noisyMean d a z Z n η F t B = heat e f (coins u m (tilt d t n) B, √t) := by
      unfold noisyMean
      change _ = ∫ g, f (point e u m (tilt d t n) t B g) ∂std _
      exact integral_congr_ae (.of_forall fun g =>
        congrArg f (draw_point hd ha z Z (Nat.cast_pos.1 n0) t B g).symm)
    have func (t : ℝ) : noisyMean d a z Z n η F t =
        fun B => heat e f (coins u m (tilt d t n) B, √t) := funext (mean t)
    simp_rw [func]
    exact point_generator_closed e u m (joint_expansion (n := Fin n) hF he).2.choose_spec hs.1 (dP s) A
  change avg (tilt d s n) (fun A => |D A + γ * ∑ k, across (noisyMean d a z Z n η F s) k A -
    γ * ∑ k, across (noisyMean d a z Z n η F s) k A|) ≤ _
  simp only [add_sub_cancel_right]
  refine generator_bound he hF hρ (n := Fin n) (w := 1/(√d*a)) (σ := a/√n) (g := d*a^2)
    (γ := γ) (by positivity) (by positivity)
    hν ν1 hε' hξ' R0 υ0 wide off' Z (baseQ d a z n) ?_ typical corr
  unfold γ
  set q := (tilt d s n : ℝ)
  have q0 : 0 ≤ q := (tilt d s n).2.1
  have q1 : q ≤ 1 := (tilt d s n).2.2
  have hq : q ≤ d/n := tilt_le hd hn.le hs.1
  have g0 : 0 ≤ q*(1-q) := mul_nonneg q0 (by linarith)
  have e : d/n/√n = d*a^2 := by field_simp; linarith
  have g1 : q*(1-q)/√n ≤ d*a^2 := by
    rw [← e]; gcongr; exact (mul_le_of_le_one_right q0 (by linarith)).trans hq
  refine ⟨q0, q1, by positivity, g1, ?_, ?_, ?_⟩
  · rw [w2, mul_one_div]; exact (div_le_one (by positivity)).2 g1
  · have : q*(1-q)/√n*(1/(√d*a))^2 = n*q/d*(1-q) := by
      rw [w2]; field_simp; linear_combination -(q*(1-q))*scale
    rw [this]; exact tilt_match hd hn.le hs.1 hs.2
  · rw [Fintype.card_prod, Fintype.card_fin]; push_cast
    calc _ ≤ d*a^2*(n*n*(d/n)) := by gcongr
      _ = d^2*(a^2*(n*1)) := by field_simp
      _ ≤ d^2*(a^2*(n*√n)) := by gcongr
      _ = _ := by rw [scale, mul_one]

end SparseEdge.MicroLaw.Replace
