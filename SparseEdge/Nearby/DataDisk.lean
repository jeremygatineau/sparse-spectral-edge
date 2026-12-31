module

public import SparseEdge.Nearby.DataPencil

@[expose] public section


/-! # From most points to the whole disk

Let F(w) = T (Q - l w)⁻¹ and v a number with ‖v‖ ≤ 1. Suppose that outside a set E of small area ‖F(w)‖² is
close to ‖F(0)‖² - 2 Re v̄w and ‖F(w)F(w)*‖² is close to c, and that the smoothed zeros at the widths 1 and T
have a small mass on a large disk. Then on a smaller disk F exists everywhere, Tr F(w)F(w')* is close to
‖F(0)‖² - v̄w - v w̄' and Tr F(w₁)F(w₂)*F(w₃)F(w₄)* is close to c, uniformly (`disk_data`). The area of E only
has to be a small power of 1/T.

Idea: F is nearly constant, F(w) = F(0) + G(w) with ‖G(w)‖ small. This gives the fourth moment. The second
moment is ‖F(0)‖² + ⟨G(w), F(0)⟩ + conj ⟨G(w'), F(0)⟩ + ⟨G(w), G(w')⟩. The function Φ(w) = ⟨G(w), F(0)⟩ + v̄w
is analytic with Φ(0) = 0 and a small real part outside E, so everywhere by the sub-mean property, and Φ is
small by the inequality of Borel and Carathéodory. -/

open MeasureTheory Filter Topology Metric Set Matrix SparseEdge.Resolvent
open scoped Real ENNReal Matrix.Norms.Frobenius ComplexConjugate
noncomputable section
namespace SparseEdge.Nearby
open Eigen

section fixed
variable {n : ℕ}

/-- Four nearly equal matrices have nearly the same fourth moment. -/
lemma quart_near {F₀ : Matrix (Fin n) (Fin n) ℂ} {F : Fin 4 → Matrix (Fin n) (Fin n) ℂ} {B η : ℝ} (B1 : 1 ≤ B)
    (h0 : ‖F₀*F₀ᴴ‖ ≤ B^2) (h : ∀ i, ‖F i*(F i)ᴴ‖ ≤ B^2) (hG : ∀ i, ‖F i-F₀‖ ≤ η) :
    ‖(F 0*(F 1)ᴴ*F 2*(F 3)ᴴ).trace-(F₀*F₀ᴴ*F₀*F₀ᴴ).trace‖ ≤ 4*B^3*η := by
  have B0 : 0 ≤ B := by linarith
  have mix {X Y : Matrix (Fin n) (Fin n) ℂ} (hX : ‖X*Xᴴ‖ ≤ B^2) (hY : ‖Y*Yᴴ‖ ≤ B^2) : ‖X*Yᴴ‖ ≤ B^2 := by
    refine le_of_sq_le_sq ((mixed_le X Y).trans ?_) (by positivity)
    rw [sq (B^2)]; gcongr
  have tri {X Y Z : Matrix (Fin n) (Fin n) ℂ} (hX : ‖X*Xᴴ‖ ≤ B^2) (hY : ‖Y*Yᴴ‖ ≤ B^2) (hZ : ‖Z*Zᴴ‖ ≤ B^2) :
      ‖X*Yᴴ*Z‖ ≤ B^3 := by
    refine le_of_sq_le_sq ((cost_right Z (X*Yᴴ)).trans ?_) (by positivity)
    calc _ ≤ B^2*(B^2)^2 := by gcongr; exact mix hX hY
      _ = _ := by ring
  have one {G X Y Z : Matrix (Fin n) (Fin n) ℂ} (hG : ‖G‖ ≤ η) (hX : ‖X*Xᴴ‖ ≤ B^2) (hY : ‖Y*Yᴴ‖ ≤ B^2)
      (hZ : ‖Z*Zᴴ‖ ≤ B^2) : ‖(G*(X*Yᴴ*Z)ᴴ).trace‖ ≤ B^3*η := by
    refine (trace_le _ _).trans ?_
    rw [mul_comm]; gcongr; exact tri hX hY hZ
  have a0 := one (hG 0) (h 3) (h 2) (h 1)
  have a1 := one (hG 1) (h 2) (h 3) h0
  have a2 := one (hG 2) h0 h0 (h 3)
  have a3 := one (hG 3) h0 h0 h0
  have t1 : ((F 0-F₀)*(F 1)ᴴ*F 2*(F 3)ᴴ).trace = ((F 0-F₀)*(F 3*(F 2)ᴴ*F 1)ᴴ).trace := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have t2 : (F₀*(F 1-F₀)ᴴ*F 2*(F 3)ᴴ).trace = star ((F 1-F₀)*(F 2*(F 3)ᴴ*F₀)ᴴ).trace := by
    rw [← trace_star]
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
    rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
  have t3 : (F₀*F₀ᴴ*(F 2-F₀)*(F 3)ᴴ).trace = ((F 2-F₀)*(F₀*F₀ᴴ*F 3)ᴴ).trace := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc, trace_mul_comm]; simp only [Matrix.mul_assoc]
  have t4 : (F₀*F₀ᴴ*F₀*(F 3-F₀)ᴴ).trace = star ((F 3-F₀)*(F₀*F₀ᴴ*F₀)ᴴ).trace := trace_star _ _
  have e : F 0*(F 1)ᴴ*F 2*(F 3)ᴴ-F₀*F₀ᴴ*F₀*F₀ᴴ = (F 0-F₀)*(F 1)ᴴ*F 2*(F 3)ᴴ+F₀*(F 1-F₀)ᴴ*F 2*(F 3)ᴴ+
      F₀*F₀ᴴ*(F 2-F₀)*(F 3)ᴴ+F₀*F₀ᴴ*F₀*(F 3-F₀)ᴴ := by
    simp only [conjTranspose_sub, sub_mul, mul_sub]; abel
  rw [← trace_sub, e, trace_add, trace_add, trace_add, t1, t2, t3, t4]
  refine (norm_add_le _ _).trans ((add_le_add_left ((norm_add_le _ _).trans
    (add_le_add_left (norm_add_le _ _) _)) _).trans ?_)
  rw [norm_star, norm_star]
  linarith

end fixed

/-- **The data on the whole disk.** -/
theorem disk_data {c ρ ε : ℝ} (c0 : 0 ≤ c) (hρ : 0 ≤ ρ) (hε : 0 < ε) : ∃ R δ : ℝ, ρ ≤ R ∧ 0 < δ ∧
    ∀ (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℂ) (l v : ℂ) (T q : ℝ) (E : Set ℂ), l ≠ 0 → ‖v‖ ≤ 1 → 1 ≤ T*δ →
    0 ≤ q → q ≤ δ → q^40*T^4 ≤ δ → MeasurableSet E → volume E ≤ .ofReal (π*q) → ‖field T Q l 0‖^2 ≤ 2*T →
    |quart T Q l 0-c| ≤ δ →
    (∀ w ∈ closedBall 0 R, w ∉ E → (pencil Q l w).det ≠ 0 ∧
      |‖field T Q l w‖^2-‖field T Q l 0‖^2+2*(conj v*w).re| ≤ δ ∧ |quart T Q l w-c| ≤ δ) →
    pencilMass 1 Q l (closedBall 0 R) ≤ .ofReal δ → pencilMass T Q l (closedBall 0 R) ≤ .ofReal δ →
    (∀ w ∈ closedBall 0 ρ, (pencil Q l w).det ≠ 0) ∧
    (∀ w ∈ closedBall 0 ρ, ∀ w' ∈ closedBall 0 ρ, ‖(field T Q l w*(field T Q l w')ᴴ).trace-
      (((‖field T Q l 0‖^2 : ℝ) : ℂ)-conj v*w-v*conj w')‖ ≤ ε) ∧
    ∀ w : Fin 4 → ℂ, (∀ i, w i ∈ closedBall 0 ρ) → ‖(field T Q l (w 0)*(field T Q l (w 1))ᴴ*field T Q l (w 2)*
      (field T Q l (w 3))ᴴ).trace-c‖ ≤ ε := by
  obtain ⟨R₁, δ₁, R₁0, δ₁0, inv⟩ := inverse_exists (ρ+82) (by positivity)
  let B := 2*(c+1)+1
  have B1 : 1 ≤ B := by simp only [B]; linarith
  have B0 : 0 ≤ B := by linarith
  let R := max R₁ (ρ+82)
  have R0 : 0 ≤ R := R₁0.trans (le_max_left _ _)
  -- the errors
  let η : ℝ → ℝ := fun δ => √((1+B)^4*δ)*(ρ+41)
  let M : ℝ → ℝ := fun δ => 2*((δ+η δ^2)/2)+(2*η δ+ρ+41)*δ
  obtain ⟨δ, δ0, δ1, δ2, e1, e2⟩ : ∃ δ > 0, δ ≤ 1/2 ∧ (2*R+3)*δ ≤ δ₁ ∧ 4*M δ*ρ+η δ^2 ≤ ε ∧ 4*B^3*η δ+δ ≤ ε := by
    have z : η 0 = 0 := by simp [η]
    have cη : Continuous η := by fun_prop
    have lim {f : ℝ → ℝ} (cf : Continuous f) (f0 : f 0 = 0) {e : ℝ} (he : 0 < e) : ∀ᶠ δ in 𝓝[>] 0, f δ ≤ e :=
      (((cf.tendsto' 0 0 f0).mono_left nhdsWithin_le_nhds).eventually_lt_const he).mono fun _ h => h.le
    obtain ⟨δ, h⟩ := ((lim continuous_id rfl (by norm_num : (0:ℝ) < 1/2)).and ((lim (f := fun δ => (2*R+3)*δ)
      (by fun_prop) (by simp) δ₁0).and ((lim (f := fun δ => 4*M δ*ρ+η δ^2) (by fun_prop) (by simp [M, z]) hε).and
      ((lim (f := fun δ => 4*B^3*η δ+δ) (by fun_prop) (by simp [z]) hε).and self_mem_nhdsWithin)))).exists
    exact ⟨δ, h.2.2.2.2, h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  refine ⟨R, δ, by simp only [R]; exact (by linarith : ρ ≤ ρ+82).trans (le_max_right _ _), δ0,
    fun n Q l v T q E hl hv hT q0 qδ qT mE hE hF0 hC0 off μ1 μT => ?_⟩
  have T0 : 0 < T := by by_contra h; nlinarith
  have T1 : 1 ≤ T := by nlinarith
  have hR {t : ℝ} (ht : t ≤ 82) : closedBall (0:ℂ) (ρ+t) ⊆ closedBall 0 R :=
    closedBall_subset_closedBall ((by linarith : ρ+t ≤ ρ+82).trans (le_max_right _ _))
  have sub1 {t : ℝ} {w : ℂ} (hw : w ∈ closedBall 0 t) : closedBall w 1 ⊆ closedBall 0 (t+1) := fun x hx => by
    have := norm_sub_norm_le x w
    have := mem_closedBall_iff_norm.1 hx
    have := mem_closedBall_zero_iff.1 hw
    exact mem_closedBall_zero_iff.2 (by linarith)
  have nF (w : ℂ) : ‖field T Q l w‖^2 = T^2*‖(pencil Q l w)⁻¹‖^2 := by
    rw [field, norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg T0.le]
  have vw (w : ℂ) : |(conj v*w).re| ≤ ‖w‖ := (Complex.abs_re_le_norm _).trans (by
    rw [norm_mul, Complex.norm_conj]; exact mul_le_of_le_one_left (norm_nonneg _) hv)
  -- the inverse exists and is bounded
  have ex : ∀ w ∈ closedBall 0 (ρ+82), (pencil Q l w).det ≠ 0 ∧ ‖(pencil Q l w)⁻¹‖^2 ≤ 1 := by
    refine inv n Q l hl E (hE.trans (ENNReal.ofReal_le_ofReal (by nlinarith [Real.pi_pos])))
      (fun w hw hwE => ?_) (((measure_mono (closedBall_subset_closedBall (le_max_left _ _))).trans μ1).trans
        (ENNReal.ofReal_le_ofReal (by nlinarith)))
    have hw := closedBall_subset_closedBall (le_max_left _ (ρ+82)) hw
    obtain ⟨d, g, -⟩ := off w hw hwE
    refine ⟨d, ?_⟩
    have a := abs_le.1 (vw w)
    have b := (abs_le.1 g).2
    have hw := mem_closedBall_zero_iff.1 hw
    rw [nF w] at b
    have : T^2*‖(pencil Q l w)⁻¹‖^2 ≤ T*(2*R+3) := by nlinarith
    have : T*(T*‖(pencil Q l w)⁻¹‖^2) ≤ T*(2*R+3) := by linarith
    have := le_of_mul_le_mul_left this T0
    have : T*‖(pencil Q l w)⁻¹‖^2 ≤ T*((2*R+3)*δ) := by nlinarith
    exact (le_of_mul_le_mul_left this T0).trans δ2
  have det {t : ℝ} (ht : t ≤ 82) {w : ℂ} (hw : w ∈ closedBall 0 (ρ+t)) : (pencil Q l w).det ≠ 0 :=
    (ex w (closedBall_subset_closedBall (by linarith) hw)).1
  -- the fourth moment is bounded
  have qb : ∀ w ∈ closedBall 0 (ρ+42), quart T Q l w ≤ B^4 := by
    have it := iterate_mean (m := quart T Q l) (R := ρ+82) (A := c+1) (M := T^4) mE (by positivity) (by positivity) q0
      (qδ.trans δ1) hE (quart_cont fun w hw => (ex w hw).1)
      (fun w hw hwE => by linarith [(abs_le.1 (off w (hR le_rfl hw) hwE).2.2).2]) (fun w hw => ?_)
      (fun w hw => quart_sub fun x hx => (ex x (hw hx)).1) 40
    · intro w hw
      have := it w (by convert hw using 2; push_cast; ring)
      calc _ ≤ B := by simp only [B]; linarith
        _ ≤ B^4 := le_self_pow₀ B1 (by norm_num)
    · calc quart T Q l w ≤ (‖field T Q l w‖*‖(field T Q l w)ᴴ‖)^2 := by unfold quart; gcongr; exact norm_mul_le _ _
        _ = (T^2*‖(pencil Q l w)⁻¹‖^2)^2 := by rw [frobenius_norm_conjTranspose, ← nF]; ring
        _ ≤ (T^2*1)^2 := by gcongr; exact (ex w hw).2
        _ = _ := by ring
  -- the inverse is nearly constant
  have near : ∀ w ∈ closedBall 0 (ρ+41), ‖field T Q l w-field T Q l 0‖ ≤ η δ := by
    refine fun w hw => field_osc (fun x hx => det (by norm_num) hx) (fun x hx => ?_) hw
    have s := sub1 hx
    rw [add_assoc] at s; norm_num at s
    exact Real.le_sqrt_of_sq_le (deriv_small T0 B0 δ0.le (fun y hy => det (by norm_num) (s hy))
        (fun y hy => qb y (s hy))
      ((measure_mono (s.trans (hR (by norm_num)))).trans μT))
  have big {w : ℂ} (hw : w ∈ closedBall 0 ρ) {t : ℝ} (ht : 0 ≤ t) : w ∈ closedBall 0 (ρ+t) :=
    closedBall_subset_closedBall (by linarith) hw
  have half (w : ℂ) (hw : w ∈ closedBall 0 (ρ+42)) : ‖field T Q l w*(field T Q l w)ᴴ‖ ≤ B^2 :=
    le_of_sq_le_sq ((qb w hw).trans_eq (by ring)) (by positivity)
  have h0 := half 0 (mem_closedBall_self (by positivity))
  have η0 : 0 ≤ η δ := (norm_nonneg _).trans (near 0 (mem_closedBall_self (by positivity)))
  refine ⟨fun w hw => (ex w (big hw (by norm_num))).1, ?_, fun w hw => ?_⟩
  rotate_left
  · have a := quart_near (F₀ := field T Q l 0) (F := fun i => field T Q l (w i)) B1 h0
      (fun i => half _ (big (hw i) (by norm_num))) fun i => near _ (big (hw i) (by norm_num))
    have b : (field T Q l 0*(field T Q l 0)ᴴ*field T Q l 0*(field T Q l 0)ᴴ).trace = (quart T Q l 0 : ℂ) := by
      have := trace_self (field T Q l 0*(field T Q l 0)ᴴ)
      rwa [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc] at this
    have d : ‖(quart T Q l 0 : ℂ)-c‖ ≤ δ := by rw [← Complex.ofReal_sub, Complex.norm_real]; exact hC0
    rw [b] at a
    calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ (quart T Q l 0 : ℂ) _
      _ ≤ 4*B^3*η δ+δ := add_le_add a d
      _ ≤ ε := e2
  -- the analytic function Φ
  set F := field T Q l
  let Φ : ℂ → ℂ := fun w => ((F w-F 0)*(F 0)ᴴ).trace+conj v*w
  have dΦ : DifferentiableOn ℂ Φ (closedBall 0 (ρ+41)) := by
    have d : DifferentiableOn ℂ F (closedBall 0 (ρ+41)) := field_diff fun w hw => det (by norm_num) hw
    exact (trace_diff ((d.sub_const _).mul_const _)).add (by fun_prop)
  have Φ0 : Φ 0 = 0 := by simp [Φ]
  have re : ∀ w, ‖F w‖^2 = ‖F 0‖^2+2*((F w-F 0)*(F 0)ᴴ).trace.re+‖F w-F 0‖^2 := fun w => by
    have a := trace_self (F w)
    have b : F w*(F w)ᴴ = F 0*(F 0)ᴴ+(F w-F 0)*(F 0)ᴴ+F 0*(F w-F 0)ᴴ+(F w-F 0)*(F w-F 0)ᴴ := by
      simp only [conjTranspose_sub, sub_mul, mul_sub]; abel
    rw [b, trace_add, trace_add, trace_add, trace_self, trace_self, trace_star (F w-F 0) (F 0)] at a
    have := congrArg Complex.re a
    simp only [Complex.add_re, Complex.ofReal_re, Complex.star_def, Complex.conj_re] at this
    linarith
  have M0 : 0 < M δ := by simp only [M]; positivity
  have small : ∀ w ∈ closedBall 0 (ρ+1), |(Φ w).re| ≤ M δ := by
    have it := iterate_mean (m := fun w => |(Φ w).re|) (R := ρ+41) (A := (δ+η δ^2)/2) (M := (2*η δ+ρ+41)*T^4) mE
      (by positivity) (by positivity) q0 (qδ.trans δ1) hE
      (Complex.continuous_re.comp_continuousOn dΦ.continuousOn).abs (fun w hw hwE => ?_) (fun w hw => ?_)
      (fun w hw => ?_) 40
    · intro w hw
      refine (it w (by convert hw using 2; push_cast; ring)).trans ?_
      simp only [M]
      have : q^40*((2*η δ+ρ+41)*T^4) ≤ (2*η δ+ρ+41)*δ := by
        calc _ = (2*η δ+ρ+41)*(q^40*T^4) := by ring
          _ ≤ _ := by gcongr
      linarith
    · have g := (off w (hR (by norm_num) hw) hwE).2.1
      rw [re w] at g
      have n := pow_le_pow_left₀ (norm_nonneg _) (near w hw) 2
      have := sq_nonneg ‖F w-F 0‖
      have g := abs_le.1 g
      simp only [Φ, Complex.add_re]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · have n0 : ‖F 0‖ ≤ 2*T := le_of_sq_le_sq (hF0.trans (by nlinarith)) (by positivity)
      have a : ‖Φ w‖ ≤ η δ*(2*T)+(ρ+41) := by
        refine (norm_add_le _ _).trans (add_le_add ((trace_le _ _).trans ?_) ?_)
        · gcongr; exact near w hw
        · rw [norm_mul, Complex.norm_conj]
          exact (mul_le_of_le_one_left (norm_nonneg _) hv).trans (mem_closedBall_zero_iff.1 hw)
      have t : T ≤ T^4 := le_self_pow₀ T1 (by norm_num)
      calc _ ≤ _ := (Complex.abs_re_le_norm _).trans a
        _ ≤ η δ*(2*T^4)+(ρ+41)*T^4 := by gcongr; exact le_mul_of_one_le_right (by positivity) (T1.trans t)
        _ = _ := by ring
    · have K := isCompact_closedBall w 1
      have i := (dΦ.mono hw).continuousOn.integrableOn_compact (μ := volume) K
      have e := congrArg Complex.re (disk_mean (dΦ.mono hw))
      rw [Complex.re_ofReal_mul, ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ i] at e
      calc _ = |∫ x in closedBall w 1, (Φ x).re| := by
            rw [show ∫ x in closedBall w 1, (Φ x).re = π*(Φ w).re from e, abs_mul, abs_of_pos Real.pi_pos]
        _ ≤ _ := abs_integral_le_integral_abs
  have phi : ∀ w ∈ closedBall 0 ρ, ‖Φ w‖ ≤ 2*M δ*ρ := fun w hw => by
    have nw := mem_closedBall_zero_iff.1 hw
    have b := Complex.borelCaratheodory_zero (f := Φ) (R := ρ+1) (z := w) M0
      (dΦ.mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))))
      (fun x hx => (le_abs_self _).trans (small x (ball_subset_closedBall hx))) (by positivity)
      (mem_ball_zero_iff.2 (by linarith)) Φ0
    refine b.trans ((div_le_self (by positivity) (by linarith)).trans (by gcongr))
  intro w hw w' hw'
  have e : (F w*(F w')ᴴ).trace-(((‖F 0‖^2 : ℝ) : ℂ)-conj v*w-v*conj w') =
      Φ w+star (Φ w')+((F w-F 0)*(F w'-F 0)ᴴ).trace := by
    have b : F w*(F w')ᴴ = F 0*(F 0)ᴴ+(F w-F 0)*(F 0)ᴴ+F 0*(F w'-F 0)ᴴ+(F w-F 0)*(F w'-F 0)ᴴ := by
      simp only [conjTranspose_sub, sub_mul, mul_sub]; abel
    rw [b, trace_add, trace_add, trace_add, trace_self, trace_star (F w'-F 0) (F 0)]
    simp only [Φ, star_add, Complex.star_def, map_mul, Complex.conj_conj]
    ring
  have b := trace_le (F w-F 0) (F w'-F 0)
  have n := near w (big hw (by norm_num))
  have n' := near w' (big hw' (by norm_num))
  have c := mul_le_mul n n' (norm_nonneg _) η0
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  rw [norm_star]
  have := phi w hw
  have := phi w' hw'
  linarith

end SparseEdge.Nearby
