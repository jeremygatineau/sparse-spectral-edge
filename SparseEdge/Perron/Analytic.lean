module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Calculus.MeanValue
public import SparseEdge.Perron.Statement
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section


/-! # Two truncated expansions of the determinant

For a real matrix S let D(x) = det(1-xS) (`cdet`) and G(x) = 1ᵀadj(1-xS)1 - nD(x) (`cwalk`). Near zero

    D(x) = exp(-∑ xʲ Tr Sʲ/j),   G(x) = D(x) ∑ xʲ 1ᵀSʲ1.

If both sums are cut after finitely many terms, D(x)·exp(∑_{j≤K} xʲ Tr Sʲ/j) - 1 is O(xᴷ⁺¹) and
G(x) - D(x) ∑_{j≤k} xʲ 1ᵀSʲ1 is O(xᵏ⁺¹). Both are entire functions. By the Schwarz lemma a bound M on the disk of radius
R gives the bound M(r/R)ᴷ⁺¹ on the disk of radius r < R (`cdet_tail`, `cwalk_tail`). So no zeros of random analytic
functions have to be followed in a weak limit. -/
open Finset Matrix Filter Topology Asymptotics
noncomputable section
namespace SparseEdge.Perron
open SingularValues Walks

variable {n : ℕ}

/-- The determinant det(1-xS). -/
def cdet (S : Matrix (Fin n) (Fin n) ℝ) (x : ℂ) : ℂ := (1-x•cx S).det

/-- The sum of the entries of a complex matrix. -/
def ctotal (M : Matrix (Fin n) (Fin n) ℂ) : ℂ := ∑ i, ∑ j, M i j

/-- The sum of the entries of the adjugate of 1-xS, minus n det(1-xS). -/
def cwalk (S : Matrix (Fin n) (Fin n) ℝ) (x : ℂ) : ℂ := ctotal (1-x•cx S).adjugate-n*cdet S x

/-- The truncated exponent ∑_{j≤K} xʲ Tr Sʲ/j. -/
def ctrace (S : Matrix (Fin n) (Fin n) ℝ) (K : ℕ) (x : ℂ) : ℂ :=
  ∑ j ∈ range K, x^(j+1)*(cx S^(j+1)).trace/(j+1:ℕ)

/-- The truncated sum over walks ∑_{j≤k} xʲ 1ᵀSʲ1. -/
def csum (S : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (x : ℂ) : ℂ := ∑ j ∈ range k, x^(j+1)*ctotal (cx S^(j+1))

lemma ctotal_add (M N : Matrix (Fin n) (Fin n) ℂ) : ctotal (M+N) = ctotal M+ctotal N := by
  simp [ctotal, sum_add_distrib]

lemma ctotal_smul (c : ℂ) (M : Matrix (Fin n) (Fin n) ℂ) : ctotal (c•M) = c*ctotal M := by
  simp [ctotal, mul_sum]

lemma ctotal_sum (s : Finset ℕ) (M : ℕ → Matrix (Fin n) (Fin n) ℂ) : ctotal (∑ i ∈ s, M i) = ∑ i ∈ s, ctotal (M i) := by
  simp only [ctotal, Matrix.sum_apply]
  exact (sum_congr rfl fun i _ => sum_comm).trans sum_comm

lemma ctotal_one : ctotal (1 : Matrix (Fin n) (Fin n) ℂ) = n := by simp [ctotal, Matrix.one_apply]

lemma cx_pow (S : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) : cx S^j = cx (S^j) :=
  (map_pow (Complex.ofRealHom.mapMatrix) S j).symm

lemma ctotal_cx (S : Matrix (Fin n) (Fin n) ℝ) : ctotal (cx S) = (total S : ℝ) := by
  simp [ctotal, total]

@[fun_prop] lemma ctotal_continuous : Continuous (ctotal (n := n)) := by unfold ctotal; fun_prop

lemma cdet_zero (S : Matrix (Fin n) (Fin n) ℝ) : cdet S 0 = 1 := by simp [cdet]

lemma pencil_continuous (S : Matrix (Fin n) (Fin n) ℝ) : Continuous fun x : ℂ => 1-x•cx S := by fun_prop

lemma cdet_continuous (S : Matrix (Fin n) (Fin n) ℝ) : Continuous (cdet S) := (pencil_continuous S).matrix_det

lemma cdet_near (S : Matrix (Fin n) (Fin n) ℝ) : ∀ᶠ x in 𝓝 (0:ℂ), cdet S x ≠ 0 :=
  (cdet_continuous S).continuousAt.eventually_ne (by simp [cdet_zero])

lemma differentiable_entries (S : Matrix (Fin n) (Fin n) ℝ) (i j) : Differentiable ℂ fun x : ℂ => (1-x•cx S) i j := by
  simp only [Matrix.sub_apply, Matrix.smul_apply]; fun_prop

lemma differentiable_det {M : ℂ → Matrix (Fin n) (Fin n) ℂ} (h : ∀ i j, Differentiable ℂ fun x => M x i j) :
    Differentiable ℂ fun x => (M x).det := by
  simp only [Matrix.det_apply]
  fun_prop

lemma cdet_differentiable (S : Matrix (Fin n) (Fin n) ℝ) : Differentiable ℂ (cdet S) :=
  differentiable_det (differentiable_entries S)

lemma cwalk_differentiable (S : Matrix (Fin n) (Fin n) ℝ) : Differentiable ℂ (cwalk S) := by
  unfold cwalk ctotal
  refine .sub (.fun_sum fun i _ => .fun_sum fun j _ => ?_) (by have := cdet_differentiable S; fun_prop)
  simp only [Matrix.adjugate_apply]
  refine differentiable_det fun a b => ?_
  simp only [Matrix.updateRow_apply]
  split_ifs
  · fun_prop
  · exact differentiable_entries S a b

lemma ctrace_differentiable (S : Matrix (Fin n) (Fin n) ℝ) (K : ℕ) : Differentiable ℂ (ctrace S K) := by
  unfold ctrace; fun_prop

lemma csum_differentiable (S : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : Differentiable ℂ (csum S k) := by
  unfold csum; fun_prop

/-! ### The resolvent near zero -/

/-- The geometric sum with its remainder. -/
lemma resolvent_expand {S : Matrix (Fin n) (Fin n) ℝ} {x : ℂ} (h : cdet S x ≠ 0) (k : ℕ) :
    (1-x•cx S)⁻¹ = ∑ j ∈ range k, x^j•cx S^j+x^k•(cx S^k*(1-x•cx S)⁻¹) := by
  have u : IsUnit (1-x•cx S).det := isUnit_iff_ne_zero.2 h
  have e := Matrix.mul_nonsing_inv _ u
  rw [sub_mul, one_mul, sub_eq_iff_eq_add] at e
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, add_assoc]
    nth_rw 1 [ih]
    congr 1
    nth_rw 1 [e]
    rw [mul_add, mul_one, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_succ, ← mul_assoc, ← pow_succ]

lemma resolvent_continuousAt (S : Matrix (Fin n) (Fin n) ℝ) : ContinuousAt (fun x : ℂ => (1-x•cx S)⁻¹) 0 := by
  have e : (fun x : ℂ => (1-x•cx S)⁻¹) = fun x => (cdet S x)⁻¹•(1-x•cx S).adjugate := by
    funext x; rw [Matrix.inv_def, Ring.inverse_eq_inv']; rfl
  rw [e]
  exact ((cdet_continuous S).continuousAt.inv₀ (by simp [cdet_zero])).smul
    (pencil_continuous S).matrix_adjugate.continuousAt

lemma hasDerivAt_det_one_add (M : Matrix (Fin n) (Fin n) ℂ) : HasDerivAt (fun h : ℂ => (1+h•M).det) M.trace 0 := by
  let q := (det (1 + (Polynomial.X : Polynomial ℂ) • M.map Polynomial.C)).divX.divX
  rw [show (fun h : ℂ => (1+h•M).det) = fun h => 1+M.trace*h+q.eval h*h^2 from
    funext fun h => Matrix.det_one_add_smul h M]
  have := (((hasDerivAt_id (0:ℂ)).const_mul M.trace).const_add 1).add
    ((q.hasDerivAt 0).mul ((hasDerivAt_id (0:ℂ)).pow 2))
  refine (this.congr_deriv (by simp)).congr_of_eventuallyEq (.of_forall fun h => ?_)
  simp

/-- Jacobi's formula at a regular point. -/
lemma cdet_hasDerivAt {S : Matrix (Fin n) (Fin n) ℝ} {x : ℂ} (h : cdet S x ≠ 0) :
    HasDerivAt (cdet S) (-cdet S x*(cx S*(1-x•cx S)⁻¹).trace) x := by
  have u : IsUnit (1-x•cx S).det := isUnit_iff_ne_zero.2 h
  have e (y : ℂ) : cdet S y = cdet S x*(1+(y-x)•(-(cx S*(1-x•cx S)⁻¹))).det := by
    rw [mul_comm]
    simp only [cdet]
    rw [← Matrix.det_mul]
    congr 1
    rw [add_mul, one_mul, smul_mul_assoc, neg_mul, mul_assoc, Matrix.nonsing_inv_mul _ u, mul_one, smul_neg, sub_smul]
    abel
  have d := (hasDerivAt_det_one_add (-(cx S*(1-x•cx S)⁻¹)))
  rw [← sub_self x] at d
  have := (d.comp_sub_const x x).const_mul (cdet S x)
  exact (this.congr_of_eventuallyEq (.of_forall e)).congr_deriv (by rw [Matrix.trace_neg]; ring)

/-! ### The tails -/

/-- The Schwarz lemma for an entire function with a zero of order k+1. -/
lemma schwarz_tail {f : ℂ → ℂ} {r R B : ℝ} {k : ℕ} (hf : Differentiable ℂ f) (hr : 0 < r) (hR : r < R)
    (hb : ∀ x, ‖x‖ < R → ‖f x‖ ≤ B) (ho : f =O[𝓝 0] fun x => x^(k+1)) {x : ℂ} (hx : ‖x‖ ≤ r) :
    ‖f x‖ ≤ B*(r/R)^(k+1) := by
  have R0 := hr.trans hR
  have f0 : f 0 = 0 := by
    have := ho.eq_zero_imp.self_of_nhds
    exact this (by simp)
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hb 0 (by simpa))
  have := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (f := f) (c := 0) (z := x) (R₁ := R) (R₂ := B) (n := k)
    hf.differentiableOn (fun y hy => by simpa [f0] using hb y (by simpa using hy)) ?_
    (by simpa using hx.trans_lt hR)
  · simp only [f0, dist_zero_right] at this
    refine this.trans ?_
    gcongr
  · simp only [f0, sub_zero, ← norm_pow]
    exact (ho.trans_isLittleO (isLittleO_pow_pow k.lt_succ_self)).norm_right

/-- **The determinant is the exponential of the traces**, up to the tail. -/
theorem cdet_tail (S : Matrix (Fin n) (Fin n) ℝ) (K : ℕ) {r R B : ℝ} (hr : 0 < r) (hR : r < R)
    (hb : ∀ x, ‖x‖ < R → ‖cdet S x*Complex.exp (ctrace S K x)-1‖ ≤ B) {x : ℂ} (hx : ‖x‖ ≤ r) :
    ‖cdet S x*Complex.exp (ctrace S K x)-1‖ ≤ B*(r/R)^(K+1) := by
  have df := (cdet_differentiable S).mul (ctrace_differentiable S K).cexp
  refine schwarz_tail (f := fun x => cdet S x*Complex.exp (ctrace S K x)-1) (df.sub_const 1) hr hR hb ?_ hx
  let g (x : ℂ) : ℂ := cdet S x*Complex.exp (ctrace S K x)*(-(cx S^(K+1)*(1-x•cx S)⁻¹).trace)
  have der (x : ℂ) (h : cdet S x ≠ 0) :
      HasDerivAt (fun x => cdet S x*Complex.exp (ctrace S K x)) (x^K*g x) x := by
    have dL : HasDerivAt (ctrace S K) (∑ j ∈ range K, x^j*(cx S^(j+1)).trace) x := by
      unfold ctrace
      refine .fun_sum fun j _ => ?_
      have := ((hasDerivAt_pow (j+1) x).mul_const (cx S^(j+1)).trace).div_const ((j+1:ℕ):ℂ)
      convert this using 1
      have : ((j+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast j.succ_ne_zero
      field_simp
      simp [mul_comm]
    have := (cdet_hasDerivAt h).mul dL.cexp
    convert this using 1
    have e : (cx S*(1-x•cx S)⁻¹).trace = ∑ j ∈ range K, x^j*(cx S^(j+1)).trace+
        x^K*(cx S^(K+1)*(1-x•cx S)⁻¹).trace := by
      nth_rw 1 [resolvent_expand h K]
      simp only [mul_add, mul_sum, mul_smul_comm, Matrix.trace_add, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
        ← mul_assoc, ← pow_succ']
    rw [e]
    simp only [g]
    ring
  have cg : ContinuousAt g 0 := by
    refine (df.continuous.continuousAt).mul (ContinuousAt.neg ?_)
    exact (Continuous.matrix_trace continuous_id).continuousAt.comp
      (continuousAt_const.mul (resolvent_continuousAt S))
  have near : ∀ᶠ x in 𝓝 (0:ℂ), cdet S x ≠ 0 ∧ ‖g x‖ < ‖g 0‖+1 :=
    (cdet_near S).and (cg.norm.eventually_lt_const (lt_add_one _))
  obtain ⟨ρ, ρ0, hρ⟩ := Metric.eventually_nhds_iff_ball.1 near
  refine .of_bound (‖g 0‖+1) ?_
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) ρ0] with y hy
  have sub {z : ℂ} (hz : z ∈ Metric.closedBall (0:ℂ) ‖y‖) : z ∈ Metric.ball (0:ℂ) ρ := by
    simp only [Metric.mem_closedBall, Metric.mem_ball, dist_zero_right] at *
    exact hz.trans_lt hy
  have := (convex_closedBall (0:ℂ) ‖y‖).norm_image_sub_le_of_norm_hasDerivWithin_le (C := ‖y‖^K*(‖g 0‖+1))
    (fun z hz => (der z (hρ z (sub hz)).1).hasDerivWithinAt) (fun z hz => by
      rw [norm_mul, norm_pow]
      have hz' : ‖z‖ ≤ ‖y‖ := by simpa using hz
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz' _) (hρ z (sub hz)).2.le (norm_nonneg _) (by positivity))
    (Metric.mem_closedBall_self (norm_nonneg y)) (by simp : y ∈ Metric.closedBall (0:ℂ) ‖y‖)
  have z0 : cdet S 0*Complex.exp (ctrace S K 0) = 1 := by simp [cdet_zero, ctrace]
  rw [z0, sub_zero] at this
  refine this.trans_eq ?_
  rw [norm_pow, pow_succ]; ring

/-- **The adjugate is the determinant times the sum over walks**, up to the tail. -/
theorem cwalk_tail (S : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) {r R B : ℝ} (hr : 0 < r) (hR : r < R)
    (hb : ∀ x, ‖x‖ < R → ‖cwalk S x-cdet S x*csum S k x‖ ≤ B) {x : ℂ} (hx : ‖x‖ ≤ r) :
    ‖cwalk S x-cdet S x*csum S k x‖ ≤ B*(r/R)^(k+1) := by
  refine schwarz_tail (f := fun x => cwalk S x-cdet S x*csum S k x)
    ((cwalk_differentiable S).sub ((cdet_differentiable S).mul (csum_differentiable S k))) hr hR hb ?_ hx
  let g (x : ℂ) : ℂ := cdet S x*ctotal (cx S^(k+1)*(1-x•cx S)⁻¹)
  have cg : ContinuousAt g 0 := (cdet_continuous S).continuousAt.mul
    (ctotal_continuous.continuousAt.comp (continuousAt_const.mul (resolvent_continuousAt S)))
  have e : (fun x => cwalk S x-cdet S x*csum S k x) =ᶠ[𝓝 0] fun x => x^(k+1)*g x := by
    filter_upwards [cdet_near S] with x h
    have a : (1-x•cx S).adjugate = cdet S x•(1-x•cx S)⁻¹ := by
      rw [Matrix.inv_def, Ring.inverse_eq_inv', smul_smul, cdet, mul_inv_cancel₀ (show (1-x•cx S).det ≠ 0 from h),
        one_smul]
    rw [cwalk, a, ctotal_smul, resolvent_expand h (k+1), ctotal_add, ctotal_sum, sum_range_succ']
    simp only [ctotal_smul, pow_zero, ctotal_one, one_mul, csum, g]
    ring
  refine e.trans_isBigO ?_
  have := (isBigO_refl (fun x : ℂ => x^(k+1)) (𝓝 0)).mul (cg.tendsto.isBigO_one ℂ)
  simpa only [mul_one] using this

end SparseEdge.Perron
