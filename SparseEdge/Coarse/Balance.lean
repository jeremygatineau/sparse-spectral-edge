module

public import SparseEdge.Coarse.FourthMoment
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # the mean equations at one vertex

Let `b = η + E Im G_kk`, `q = |z|²`, `a = 1/d`, and let `j` be the mean contribution of a vertex to the
radial derivative of the logarithmic potential (`expectedSlope`). For `n^{-1/24} ≤ η ≤ 1/4`

  `b² ≈ (q²-a)/q (1 - q + qη/b)`  up to `C b³`,   `q(1-j) ≈ b²`  up to `C b⁴`,

and `b³` is at most a multiple of `(1-q)b + qη + Cη⁴` (`Coarse.response`; the three estimates are the fields
of `Response`). The proof expands `V/(q+UV)` in the inputs `U`, `V` of the vertex. All Taylor errors are
fourth moments of `U` and `V` (`kernels`), and these are at most `C b⁴`. The means of `V`, `UV`, `V²` and
`UV²` are known from `Coarse/Moments`, and elimination of the unknown moments leaves the three estimates
(`Response.of_means`). -/
noncomputable section
namespace SparseEdge.Green
open SingularValues MeasureTheory ProbabilityTheory Real Finset Resolvent
open scoped NNReal
variable {n : ℕ} {η q u v b C : ℝ} {d : ℝ≥0} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] (M : BernoulliModel P d) (z : ℂ) (k : Fin (n+1))

/-- The Taylor errors of `t = v/(q+uv)` are fourth powers of the inputs. -/
private lemma kernels (hu : 0 < u) (hv : 0 < v) (hq : 1/2 ≤ q) :
    let t := v/(q+u*v)
    |v^2-q^2*t^2| ≤ 4*(u^4+v^4) ∧ |u*v^2-q*(v-q*t)| ≤ 2*(u^4+v^4) ∧
      |u*v-q*(1-q/(q+u*v))| ≤ u^4+v^4 ∧ b*(u^2*v) ≤ b^4+(u^4+v^4) := by
  intro t
  have qp : 0 < q := by linarith
  have uv := mul_pos hu hv
  have s2 : u^2*v^2 ≤ (u^4+v^4)/2 := by linarith only [sq_nonneg (u^2-v^2)]
  have s3 : u*v^3 ≤ u^4+v^4 := by
    linarith only [s2,sq_nonneg (u*v-v^2),sq_nonneg (u^2),sq_nonneg (v^2)]
  have inv : 1/(q+u*v) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have e : v-q*t = 1/(q+u*v)*(u*v^2) := by unfold t; field_simp; ring
  have small : v-q*t ≤ 2*(u*v^2) := e ▸ mul_le_mul_of_nonneg_right inv (by positivity)
  have pos : 0 ≤ v-q*t := e ▸ by positivity
  have t0 : 0 ≤ q*t := by unfold t; positivity
  refine ⟨?_,?_,?_,?_⟩
  · rw [show v^2-q^2*t^2 = (v-q*t)*(v+q*t) by ring, abs_of_nonneg (by positivity)]
    linarith only [mul_le_mul small (show v+q*t ≤ 2*v by linarith) (by positivity) (by positivity), s3]
  · rw [show u*v^2-q*(v-q*t) = (v-q*t)*(u*v) by unfold t; field_simp; ring, abs_of_nonneg (by positivity)]
    linarith only [sq_nonneg (v-q*t-u*v), mul_le_mul (show v-q*t ≤ v by linarith) small pos hv.le, s2, s3,
      show 0 ≤ u^4+v^4 by positivity]
  · rw [show u*v-q*(1-q/(q+u*v)) = 1/(q+u*v)*(u^2*v^2) by field_simp; ring, abs_of_nonneg (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right inv (show 0 ≤ u^2*v^2 by positivity), s2]
  · linarith only [sq_nonneg (b*v-u^2), sq_nonneg (b^2-v^2), sq_nonneg (u^2), sq_nonneg (b^2), sq_nonneg (v^2)]

private lemma cauchy (hu : 0 < u) (hv : 0 < v) (hq : 0 < q) (x : ℝ) :
    2*x*(u*v) ≤ x^2*(v-q*(v/(q+u*v))) + q*u + u^2*v := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < q+u*v)
  field_simp
  linarith only [mul_nonneg hu.le (sq_nonneg (x*v-(q+u*v)))]

/-- The mean equations for the size `b` and the slope `j` at `|z|² = q`. The estimates hold uniformly down to
`b = η`. -/
structure Response (a C q η b j : ℝ) : Prop where
  pos : 0 < η
  lower : η ≤ b
  small : b^3 ≤ C*(1+b^2)*((1-q)*b+q*η+C*η^4)
  cubic : b ≤ 1 → |b^2 - (q^2-a)/q*((1-q)+q*η/b)| ≤ C*b^3
  slope : |q*(1-j)-b^2| ≤ C*b^4

/-- Elimination of the unknown moments `W = E V²` and `G = E(V-qT)`. -/
private lemma Response.of_means {a W G J : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (cp : 1 ≤ C) (hq : 1/2 ≤ q) (hq' : q ≤ 2) (ep : 0 < η) (eb : η ≤ b)
    (cs : ∀ x : ℝ, 0 ≤ x → x*b^2 ≤ x^2*G + C*b*(1+b^2))
    (g : |G-((1-q)*b+q*η)| ≤ C*η^4) (w : |q^2*(W-b^2)-a*W| ≤ C*b^4)
    (m : |b*W-q*G| ≤ C*b^4) (j : |q*(1-J)-b^2| ≤ C*b^4) :
    Response a (100*C) q η b J := by
  have bp := ep.trans_le eb
  have qp : 0 < q := by linarith
  have hp : 0 < C := by linarith
  have h1 : C*η^4 ≤ C*b^4 := by gcongr
  refine ⟨ep,eb,?_,?_,j.trans (by nlinarith [show 0 ≤ C*b^4 by positivity])⟩
  · have h := cs (2*C*(1+b^2)/b) (by positivity)
    have l : b^3 ≤ 4*C*(1+b^2)*G := by
      field_simp at h
      linarith only [h]
    have gp : 0 ≤ G := nonneg_of_mul_nonneg_right ((pow_pos bp 3).le.trans l) (by positivity)
    exact l.trans (mul_le_mul (by gcongr; linarith)
      (by linarith only [(abs_le.mp g).2,show 0 ≤ C*η^4 by positivity]) gp (by positivity))
  intro bb
  have le : |q^2-a| ≤ 5 := by rw [abs_le]; constructor <;> nlinarith
  have h : |q^2*b^3-(q^2-a)*q*((1-q)*b+q*η)| ≤ 16*C*b^4 := by
    rw [show q^2*b^3-(q^2-a)*q*((1-q)*b+q*η) =
      (q^2-a)*(b*W-q*G)+(q^2-a)*(q*(G-((1-q)*b+q*η)))-b*(q^2*(W-b^2)-a*W) by ring]
    size [le, m, w, g.trans h1, (abs_of_pos qp).trans_le hq', (abs_of_pos bp).trans_le bb]
    linarith
  rw [← mul_le_mul_iff_right₀ (by positivity : 0 < q^2*b)]
  nth_rw 1 [← abs_of_pos (by positivity : 0 < q^2*b)]
  rw [← abs_mul, show q^2*b*(b^2-(q^2-a)/q*((1-q)+q*η/b)) = q^2*b^3-(q^2-a)*q*((1-q)*b+q*η) by field_simp]
  refine h.trans ?_
  linarith only [mul_le_mul_of_nonneg_right (show 16 ≤ 100*q^2 by nlinarith) (show 0 ≤ C*b^4 by positivity)]

/-- The mean of the radial derivative at one vertex. -/
def expectedSlope (η : ℝ) := ∫ ω, pairedRoot k d z η (M.A _ ω) ∂P

omit [IsProbabilityMeasure P] in
private lemma dist_mean {α : Type*} [MeasurableSpace α] [Finite α] [MeasurableSingletonClass α] {μ : Measure α}
    [IsFiniteMeasure μ] {F G H : α → ℝ} (h : ∀ A, |F A-G A| ≤ H A) : |∫ A, F A ∂μ-∫ A, G A ∂μ| ≤ ∫ A, H A ∂μ :=
  (FiniteMean.sub (P := μ) F G) ▸ FiniteMean.abs_le h

/-- The mean equations hold as soon as the fourth moment of the input is at most `C b⁴`. -/
theorem Coarse.response (co : Coarse d n η) (es : η ≤ 1/4) (cp : 0 ≤ C)
    (hq : 1/2 ≤ ‖z‖^2) (hq' : ‖z‖^2 ≤ 2)
    (four : (∫ ω, lowerInput k d z η (M.A _ ω)^4 ∂P) ≤ C*sizeMean M z (n+1) η ^ 4) :
    Response (1/(d:ℝ)) (100*(1000*(1+C+perturb d))) (‖z‖^2) η (sizeMean M z (n+1) η)
      (expectedSlope M z k η) := by
  rw [sizeMean_eq M z co.pos k] at four ⊢
  replace four := (model_mean M fun A => lowerInput k d z η A^4).symm.trans_le four
  rw [show expectedSlope M z k η = ∫ A, pairedRoot k d z η A ∂matrixLaw d (n+1) from model_mean M _]
  let μ := matrixLaw d (n+1)
  let U := upperInput k d z η
  let V := lowerInput k d z η
  let X := fun A => imagDiag η (shifted d z A) k
  let T := ideal k d z η
  let J := pairedRoot k d z η
  set q := ‖z‖^2
  set b := rootMean k d z η with hb
  set P₀ := perturb d
  let H := fun A => q/(q+U A*V A)
  have ep := co.pos
  have qp : 0 < q := by linarith
  have eb : η ≤ b := (co.size_mem z k fun _ _ => false).1
  have bp := ep.trans_le eb
  have p0 : 0 ≤ P₀ := perturb_nonneg d
  have a1 : |1/(d:ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_one (zero_lt_one.trans co.degree)).mpr co.degree.le
  have qa : |q| ≤ 2 := (abs_of_pos qp).trans_le hq'
  have low (i : ℕ) (h : 4 ≤ i) : η^i ≤ η^4 := pow_le_pow_of_le_one ep.le co.unit h
  have pow (i : ℕ) (h : 4 ≤ i) : η^i ≤ b^4 := (low i h).trans (pow_le_pow_left₀ ep.le eb 4)
  -- the inputs are positive and have the same law
  have up (A) : 0 < U A := ep.trans_le (input_pos ep).1
  have vp (A) : 0 < V A := ep.trans_le (input_pos ep).2
  have swap (f : ℝ → ℝ) : ∫ A, f (U A) ∂μ = ∫ A, f (V A) ∂μ := inputs_exchange f
  have fourth : ∫ A, U A^4 ∂μ+∫ A, V A^4 ∂μ ≤ 2*(C*b^4) := by linarith [swap (· ^ 4)]
  -- the entries of the resolvent are close to functions of the inputs
  have zz : (∫ A, loss k d z η A ∂μ)/η^2 ≤ P₀*η^9 := co.perturbation k z
  have near (A) := near_inputs (k := k) (d := d) (z := z) ep A
  have eX : ∫ A, X A ∂μ = b-η := by rw [hb, rootMean, add_sub_cancel_left]
  have dT : |∫ A, X A ∂μ-∫ A, T A ∂μ| ≤ P₀*η^9 :=
    (dist_mean fun A => (near A).1).trans ((integral_div _ _).trans_le zz)
  have dT2 : |∫ A, X A^2 ∂μ-∫ A, T A^2 ∂μ| ≤ 2*P₀*η^8 := by
    refine (dist_mean fun A => (?_ : _ ≤ 2/η*(loss k d z η A/η^2))).trans ?_
    · obtain ⟨t0, t1⟩ := ideal_bounds (k := k) (d := d) (z := z) ep A
      obtain ⟨x0, x1⟩ := And.intro (imagDiag_nonneg ep (shifted d z A) k) (imagDiag_le ep _ k)
      rw [sq_sub_sq]
      size [(near A).1, (abs_of_nonneg t0).trans_le t1, (abs_of_nonneg x0).trans_le x1]
      exact le_of_eq (by ring)
    · mean_simp
      grw [zz]
      exact le_of_eq (by field_simp)
  have dJ : |∫ A, J A ∂μ-∫ A, H A ∂μ| ≤ 2*(P₀*η^9) := by
    refine (dist_mean fun A => (near A).2.trans (mul_le_mul_of_nonneg_right
      (by nlinarith [norm_nonneg z] : ‖z‖ ≤ 2) ((abs_nonneg _).trans (near A).1))).trans ?_
    mean_simp
    grw [zz]
  -- the Taylor errors
  have hs (A) : |V A^2-q^2*T A^2| ≤ 4*(U A^4+V A^4) ∧ |U A*V A^2-q*(V A-q*T A)| ≤ 2*(U A^4+V A^4) ∧
      |U A*V A-q*(1-H A)| ≤ U A^4+V A^4 ∧ b*(U A^2*V A) ≤ b^4+(U A^4+V A^4) := kernels (up A) (vp A) hq
  have kV := dist_mean (μ := μ) fun A => (hs A).1
  have kUV := dist_mean (μ := μ) fun A => (hs A).2.1
  have kH := dist_mean (μ := μ) fun A => (hs A).2.2.1
  mean_simp at kV kUV kH
  have hV : |∫ A, V A ∂μ-b| ≤ 3*η^23 := co.lower_mean z k
  have hUV : |∫ A, U A*V A ∂μ-b^2| ≤ 32*η^22 := co.product_mean z k
  have hV2 : |∫ A, V A^2 ∂μ-b^2-1/(d:ℝ)*∫ A, X A^2 ∂μ| ≤ 39*η^22 := co.square_mean z k
  have hUV2 : |∫ A, U A*V A^2 ∂μ-b*∫ A, V A^2 ∂μ| ≤ 20*η^22+∫ A, V A^4 ∂μ := co.mixed_mean z k
  refine Response.of_means (W := ∫ A, V A^2 ∂μ) (G := ∫ A, V A ∂μ-q*∫ A, T A ∂μ) (by positivity)
    ((le_abs_self _).trans a1) (by linarith) hq hq' ep eb ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have c := FiniteMean.mono (P := μ) fun A => cauchy (up A) (vp A) qp x
    mean_simp [swap fun x => x] at c
    have r : ∫ A, U A^2*V A ∂μ ≤ (1+2*C)*b^3 := by
      apply le_of_mul_le_mul_left _ bp
      rw [← integral_const_mul]
      integrate fun A => (hs A).2.2.2
      linarith
    have l : b^2 ≤ 2*∫ A, U A*V A ∂μ := by
      have := pow_le_pow_left₀ ep.le es 20
      have := mul_le_mul_of_nonneg_right (show 64*η^20 ≤ 1 by norm_num at this ⊢; linarith) (sq_nonneg η)
      linarith only [this, pow_le_pow_left₀ ep.le eb 2, (abs_le.mp hUV).1, show η^22 = η^20*η^2 by ring]
    have v : ∫ A, V A ∂μ ≤ 6*b := by
      linarith only [bp, (pow_le_of_le_one ep.le co.unit (show 23 ≠ 0 by decide)).trans eb, (abs_le.mp hV).2]
    have e : 2*(6*b)+(1+2*C)*b^3 ≤ 1000*(1+C+P₀)*b*(1+b^2) := by termwise
    change _ ≤ x^2*(∫ A, V A ∂μ-q*∫ A, T A ∂μ)+_+_ at c
    linarith only [c, r, e, mul_le_mul_of_nonneg_left l hx,
      mul_le_mul hq' v (integral_nonneg fun A => (vp A).le) zero_le_two]
  · rw [show ∀ v t : ℝ, v-q*t-((1-q)*b+q*η) = (v-b)+q*((b-η)-t) by intros; ring, ← eX]
    size [hV, qa, dT]
    grw [low 23 (by decide), low 9 (by decide)]
    termwise
  · rw [show ∀ w x t : ℝ, q^2*(w-b^2)-1/(d:ℝ)*w = q^2*(w-b^2-1/(d:ℝ)*x)+1/(d:ℝ)*(q^2*(x-t))
      -1/(d:ℝ)*(w-q^2*t) by intros; ring]
    size [hV2, qa, a1, dT2, kV]
    grw [fourth, pow 22 (by decide), pow 8 (by decide)]
    termwise
  · rw [show ∀ w g y : ℝ, b*w-q*g = (y-q*g)-(y-b*w) by intros; ring]
    size [kUV, hUV2]
    grw [fourth, four, pow 22 (by decide)]
    termwise
  · rw [show ∀ j h l : ℝ, q*(1-j)-b^2 = (l-b^2)-(l-q*(1-h))-q*(j-h) by intros; ring]
    size [kH, hUV, qa, dJ]
    grw [fourth, pow 22 (by decide), pow 9 (by decide)]
    termwise

end SparseEdge.Green
