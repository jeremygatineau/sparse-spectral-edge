module

public import SparseEdge.Ginibre.Error

@[expose] public section


/-! # The error of the smoothed count has a small second moment

For a test function f, |z| = 1, T large and all κ ≥ 1 the error ξ_κ = μ_κ(f) - π⁻¹ ∫ ∂̄f Y_w²/z'_w dw of the model
satisfies

    E |ξ_κ|² ≤ C (1+|p|) (κ^(-2/3) + κ^(8/3)/T²)                                                (`error_second`),

where C depends only on c and f. The bound holds for real and for circular noise. It follows from the second moment at
the width one (`gap_second`) and the first two moments of Y_w (`model_low`). No truncation of ξ_κ is needed. In the
statement the slope l of the pencil may be multiplied by a number θ in [1/2, 2], if 1/z'_w is replaced by θ/(z+θw/T).
For θ = √(1+p/T) the slope θl does not depend on p (`rate_zero`). -/

open MeasureTheory Matrix Finset Metric
open scoped Real Laplacian Matrix.Norms.Frobenius ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.Ginibre
open Resolvent MicroLaw MicroLaw.Process Eigen

/-- The arithmetic of the powers of κ = r³. -/
lemma power_bound {V D P r κ T J₁ J₂ X : ℝ} (V0 : 0 ≤ V) (D0 : 0 ≤ D) (P1 : 1 ≤ P) (r1 : 1 ≤ r) (T0 : 0 < T)
    (kr : κ = r^3) (h₁ : J₁ ≤ V*(κ*(D*(r*√P)))) (h₂ : J₂ ≤ V*(κ^2*(D*(r*√P)^2)))
    (hX : X ≤ 2*V*((1/T+(κ^2)⁻¹)^2*J₂+2*(κ^2)⁻¹*(J₁+4*(κ^2)⁻¹*J₂))) :
    X ≤ 24*V^2*D*(P*((r^2)⁻¹+r^8/T^2)) := by
  subst kr
  have r0 : 0 < r := by linarith
  have s : √P ≤ P := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have q : √P^2 = P := Real.sq_sqrt (by linarith)
  have b₁ : J₁ ≤ V*D*P*r^4 := h₁.trans (by
    calc _ = V*D*r^4*√P := by ring
      _ ≤ V*D*r^4*P := by gcongr
      _ = _ := by ring)
  have b₂ : J₂ ≤ V*D*P*r^8 := h₂.trans (le_of_eq (by rw [mul_pow r, q]; ring))
  have sq : (1/T+((r^3)^2)⁻¹)^2 ≤ 2*(1/T^2+(r^12)⁻¹) := by
    have : 2*(1/T^2+(r^12)⁻¹)-(1/T+((r^3)^2)⁻¹)^2 = (1/T-((r^3)^2)⁻¹)^2 := by field_simp; ring
    nlinarith [sq_nonneg (1/T-((r^3)^2)⁻¹)]
  have small : (r^4)⁻¹ ≤ (r^2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ r1 (by norm_num))
  have W : 0 ≤ V*D*P := by positivity
  calc X ≤ 2*V*((1/T+((r^3)^2)⁻¹)^2*J₂+2*((r^3)^2)⁻¹*(J₁+4*((r^3)^2)⁻¹*J₂)) := hX
    _ ≤ 2*V*(2*(1/T^2+(r^12)⁻¹)*(V*D*P*r^8)+2*((r^3)^2)⁻¹*(V*D*P*r^4+4*((r^3)^2)⁻¹*(V*D*P*r^8))) := by
      have : (1/T+((r^3)^2)⁻¹)^2*J₂ ≤ 2*(1/T^2+(r^12)⁻¹)*(V*D*P*r^8) :=
        (mul_le_mul_of_nonneg_left b₂ (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right sq (by positivity))
      gcongr
    _ = 2*V*(V*D*P)*(2*(r^8/T^2)+10*(r^4)⁻¹+2*(r^2)⁻¹) := by field_simp; ring
    _ ≤ 2*V*(V*D*P)*(12*((r^2)⁻¹+r^8/T^2)) := by
      gcongr
      have : 0 ≤ r^8/T^2 := by positivity
      linarith
    _ = _ := by ring

/-- The factor θ ≤ 2 changes the bound of `gap_second` by a factor 4. -/
lemma theta_bound {V κ T θ J₁ J₂ X : ℝ} (V0 : 0 ≤ V) (n₁ : 0 ≤ J₁) (n₂ : 0 ≤ J₂) (T0 : 0 < T) (k0 : 0 < κ) (θ0 : 0 < θ)
    (θ2 : θ ≤ 2) (hX : X ≤ 2*V*((1/(T/θ)+θ/κ^2)^2*J₂+2*(θ/κ^2)*(J₁+4*(θ/κ^2)*J₂))) :
    X/4 ≤ 2*V*((1/T+(κ^2)⁻¹)^2*J₂+2*(κ^2)⁻¹*(J₁+4*(κ^2)⁻¹*J₂)) := by
  have e : (1/(T/θ)+θ/κ^2)^2*J₂+2*(θ/κ^2)*(J₁+4*(θ/κ^2)*J₂)
      = θ^2*((1/T+(κ^2)⁻¹)^2*J₂)+θ*(2*(κ^2)⁻¹*J₁)+θ^2*(8*((κ^2)⁻¹)^2*J₂) := by field_simp; ring
  have s : θ^2 ≤ 4 := by nlinarith
  have a := mul_le_mul_of_nonneg_right s (show 0 ≤ (1/T+(κ^2)⁻¹)^2*J₂ by positivity)
  have b := mul_le_mul_of_nonneg_right (show θ ≤ 4 by linarith) (show 0 ≤ 2*(κ^2)⁻¹*J₁ by positivity)
  have c := mul_le_mul_of_nonneg_right s (show 0 ≤ 8*((κ^2)⁻¹)^2*J₂ by positivity)
  rw [e] at hX
  have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add a b) c) (show 0 ≤ 2*V by positivity)
  rw [div_le_iff₀ four_pos]
  linarith

/-- A bound for the integral of the weights that does not depend on T. -/
def testSize (f : ℂ → ℝ) : ℝ := ∫ w, (2*‖dbar f w‖+|(Δ f) w|)

section
variable {f : ℂ → ℝ} (tf : Test f)
include tf

lemma testSize_integrable : Integrable fun w => 2*‖dbar f w‖+|(Δ f) w| :=
  ((tf.dbar_continuous.norm.integrable_of_hasCompactSupport (dbar_compact tf).norm).const_mul 2).add
    (tf.laplacian_continuous.abs.integrable_of_hasCompactSupport tf.laplacian_compact.norm)

lemma weight_size {ρ T : ℝ} (hρ : 0 ≤ ρ) (hf : tsupport f ⊆ closedBall 0 ρ) (hT : 2*ρ < T) {z v : ℂ} (hz : ‖z‖ = 1)
    (hv : ‖v‖ = 1) : ∫ w, weight (fun w => v*drift f z T w) (fun w => v.re/2*(Δ f) w) w ≤ testSize f := by
  refine integral_mono_of_nonneg (.of_forall fun w => weight_nonneg _ _ w) (testSize_integrable tf)
    (.of_forall fun w => ?_)
  have a : |v.re/2| ≤ 1 := by
    rw [abs_div, abs_two]
    have := Complex.abs_re_le_norm v
    linarith
  simp only [weight, norm_mul, hv, one_mul, abs_mul]
  exact add_le_add (drift_le tf hf hz hρ hT w) (mul_le_of_le_one_left (abs_nonneg _) a)

/-- The weights of the model at the matrix Q/κ. -/
lemma model_weights {T θ κ ρ : ℝ} (hρ : 0 < ρ) (hf : tsupport f ⊆ closedBall 0 ρ) (hT : 2*ρ < T/θ) {z : ℂ} (hz : ‖z‖ = 1)
    (p : ℝ) (m : ℕ) (v : ℂ) : Weights (Fin m) (fun w => v*drift f z (T/θ) w) (fun w => v.re/2*(Δ f) w)
      ((scalar T p m : ℂ)/κ) (θ*rate z T p m/κ) (T/θ) := by
  have hl : θ*rate z T p m/κ = -(conj z*((scalar T p m/κ)/(T/θ) : ℝ)) := by
    simp only [rate]; push_cast; rw [div_div_eq_mul_div]; ring
  have := weights (n := Fin m) tf (L := scalar T p m/κ) hρ hf hT hz v
  rw [← hl] at this
  simpa only [Complex.ofReal_div] using this

/-- The components of the error are bounded. -/
lemma part_nice {T θ κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hf : tsupport f ⊆ closedBall 0 ρ) (hT : 2*ρ < T/θ) {z : ℂ}
    (hz : ‖z‖ = 1) (p : ℝ) (m : ℕ) (v : ℂ) : Nice fun Q : Matrix (Fin m) (Fin m) ℂ =>
      (π*(v*splitError κ Q (θ*rate z T p m) (modelShift z T θ) f).re)^2 := by
  have a := ((model_weights tf (κ := κ) hρ hf hT hz p m v).smooth_gap (by linarith) (θ/κ^2)).nice
  have b := nice_pow (a.comp (g := fun Q => κ⁻¹ • Q) (by fun_prop)) 2
  simp only [error_gap tf hκ hf (show ρ < T/θ by linarith) hz v] at b
  exact b

omit tf in
/-- One component of the error at fixed p. -/
theorem part_second_uniform {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ) {B : ℝ} (_B0 : 0 ≤ B) : ∃ C T₀, 1 ≤ C ∧ 1 ≤ T₀ ∧
    ∀ (f : ℂ → ℝ), Test f → tsupport f ⊆ closedBall 0 ρ → testSize f ≤ B →
    ∀ (N : Noise) (ϑ : ℝ) (m : ℕ) (T p κ θ : ℝ) (z v : ℂ), Kind N ϑ → T₀ ≤ T → Param c T p m z → 1 ≤ κ →
      1/2 ≤ θ → θ ≤ 2 → ‖v‖ = 1 → expect N (scalar T p m) T (fun Q : Matrix (Fin m) (Fin m) ℂ =>
        (π*(v*splitError κ Q (θ*rate z T p m) (modelShift z T θ) f).re)^2)
          ≤ C*((1+|p|)*(κ^(-(2/3):ℝ)+κ^(8/3:ℝ)/T^2)) := by
  obtain ⟨D, T₀, D1, T1, low⟩ := model_low hc (show 0 ≤ 2*ρ by linarith)
  have D0 : 0 ≤ D := by linarith
  refine ⟨1+96*B^2*D, T₀+4*ρ+1, by linarith [show 0 ≤ 96*B^2*D by positivity], by linarith,
    fun f tf hf size N ϑ m T p κ θ z v hN hT h hκ θ1 θ2 hv => ?_⟩
  have k0 : 0 < κ := by linarith
  have T0 : 0 < T := by linarith
  have θ0 : 0 < θ := by linarith
  have hT' : 2*ρ < T/θ := by rw [lt_div_iff₀ θ0]; nlinarith
  set L := scalar T p m
  set l := θ*rate z T p m
  set g := fun w => v*drift f z (T/θ) w
  set φ := fun w => v.re/2*(Δ f) w
  have W : Weights (Fin m) g φ ((L:ℂ)/κ) (l/κ) (T/θ) := model_weights tf hρ hf hT' h.unit p m v
  set V := ∫ w, weight g φ w
  have V0 : 0 ≤ V := integral_nonneg (weight_nonneg g φ)
  have VS : V ≤ B := (weight_size tf hρ.le hf hT' h.unit hv).trans size
  -- the moments of y at the points of the support
  have shift (w : ℂ) (F : Matrix (Fin m) (Fin m) ℂ → ℝ) : expect N ((L:ℂ)/κ-l/κ*w) (T/κ^2) F
      = expect N (L*tilt z T (θ*w)) T fun Q => F (κ⁻¹ • Q) := by
    rw [← expect_scale k0, ← level_tilt]; congr 1; simp only [l]; ring
  have sup {w : ℂ} (hw : weight g φ w ≠ 0) : ‖θ*w‖ ≤ 2*ρ := by
    have : ‖w‖ ≤ ρ := by
      by_contra c
      have : w ∉ tsupport f := fun h => c (mem_closedBall_zero_iff.1 (hf h))
      exact hw (by simp [weight, g, φ, drift, Test.dbar_zero this, Test.laplacian_zero this])
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg θ0.le]
    gcongr
  have e (Q : Matrix (Fin m) (Fin m) ℂ) : reg κ Q = κ*(reg κ Q/κ) := (mul_div_cancel₀ _ k0.ne').symm
  have h₁ := expect_average_le W.weight_cont W.weight_supp (l/κ) (weight_nonneg g φ) (nice_y (n := Fin m)) y_nonneg N
    ((L:ℂ)/κ) (T/κ^2) (e := κ*(D*(κ^(1/3:ℝ)*√(1+|p|)))) fun w hw => by
      rw [shift]
      simp only [kk_scale _ k0]
      rw [funext e, expect_mul]
      exact mul_le_mul_of_nonneg_left (low N ϑ m T p κ z _ hN (by linarith) h (sup hw) hκ).1 k0.le
  have h₂ := expect_average_le W.weight_cont W.weight_supp (l/κ) (weight_nonneg g φ) (nice_pow (nice_y (n := Fin m)) 2)
    (fun Q => sq_nonneg _) N ((L:ℂ)/κ) (T/κ^2) (e := κ^2*(D*(κ^(1/3:ℝ)*√(1+|p|))^2)) fun w hw => by
      rw [shift]
      simp only [kk_scale _ k0]
      have e2 (Q : Matrix (Fin m) (Fin m) ℂ) : reg κ Q^2 = κ^2*(reg κ Q/κ)^2 := by rw [← mul_pow, ← e]
      rw [funext e2, expect_mul]
      exact mul_le_mul_of_nonneg_left (low N ϑ m T p κ z _ hN (by linarith) h (sup hw) hκ).2 (sq_nonneg κ)
  have n₁ : 0 ≤ expect N ((L:ℂ)/κ) (T/κ^2) (average (weight g φ) (fun Q : Matrix (Fin m) (Fin m) ℂ => kk Q 1) (l/κ)) :=
    integral_nonneg fun _ => average_nonneg W.weight_cont W.weight_supp _ (weight_nonneg g φ) y_nonneg _
  have n₂ : 0 ≤ expect N ((L:ℂ)/κ) (T/κ^2) (average (weight g φ) (fun Q : Matrix (Fin m) (Fin m) ℂ => kk Q 1^2) (l/κ)) :=
    integral_nonneg fun _ => average_nonneg W.weight_cont W.weight_supp _ (weight_nonneg g φ) (fun _ => sq_nonneg _) _
  have main := W.gap_second hN (by positivity) (a := θ/κ^2) (by positivity)
  have u : T/θ*(θ/κ^2) = T/κ^2 := by field_simp
  rw [u] at main
  rw [expect_scale k0 _ _ (fun Q => gap g φ (l/κ) (θ/κ^2) Q^2)] at main
  simp only [g, φ, error_gap tf k0 hf (show ρ < T/θ by linarith) h.unit v l] at main
  set r := κ^(1/3:ℝ)
  have kr : κ = r^3 := by simp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul k0.le]; norm_num
  have r1 : 1 ≤ r := Real.one_le_rpow hκ (by norm_num)
  have e1 : κ^(-(2/3):ℝ) = (r^2)⁻¹ := by
    simp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul k0.le, ← Real.rpow_neg k0.le]; norm_num
  have e2 : κ^(8/3:ℝ) = r^8 := by simp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul k0.le]; norm_num
  rw [e1, e2]
  have H := power_bound V0 D0 (by linarith [abs_nonneg p] : 1 ≤ 1+|p|) r1 T0 kr h₁ h₂
    (theta_bound V0 n₁ n₂ T0 k0 θ0 θ2 main)
  have : 24*V^2*D ≤ 24*B^2*D := by gcongr
  have := mul_le_mul_of_nonneg_right this (show 0 ≤ (1+|p|)*((r^2)⁻¹+r^8/T^2) by positivity)
  have : 0 ≤ (1+|p|)*((r^2)⁻¹+r^8/T^2) := by positivity
  linarith

theorem part_second {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ) (hf : tsupport f ⊆ closedBall 0 ρ) : ∃ C T₀, 1 ≤ C ∧ 1 ≤ T₀ ∧
    ∀ (N : Noise) (ϑ : ℝ) (m : ℕ) (T p κ θ : ℝ) (z v : ℂ), Kind N ϑ → T₀ ≤ T → Param c T p m z → 1 ≤ κ →
      1/2 ≤ θ → θ ≤ 2 → ‖v‖ = 1 → expect N (scalar T p m) T (fun Q : Matrix (Fin m) (Fin m) ℂ =>
        (π*(v*splitError κ Q (θ*rate z T p m) (modelShift z T θ) f).re)^2)
          ≤ C*((1+|p|)*(κ^(-(2/3):ℝ)+κ^(8/3:ℝ)/T^2)) := by
  obtain ⟨C, T, c, t, h⟩ := part_second_uniform hc hρ (abs_nonneg (testSize f))
  exact ⟨C, T, c, t, h f tf hf (le_abs_self _)⟩

omit tf in
/-- The square of the error as a sum over its two components. -/
lemma error_parts (x : ℂ) : ‖x‖^2 = (π^2)⁻¹*((π*(1*x).re)^2+(π*(Complex.I*x).re)^2) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have := Real.pi_pos
  simp; field_simp

omit tf in
/-- **Fixed p.** The second moment of the error ξ_κ for the slope θl with 1/2 ≤ θ ≤ 2. The slope is that
of the model for θ = 1. The constants depend only on c, ρ and f. -/
theorem error_second_uniform {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ) {B : ℝ} (B0 : 0 ≤ B) : ∃ C T₀, 1 ≤ C ∧ 1 ≤ T₀ ∧
    ∀ (f : ℂ → ℝ), Test f → tsupport f ⊆ closedBall 0 ρ → testSize f ≤ B →
    ∀ (N : Noise) (ϑ : ℝ) (m : ℕ) (T p κ θ : ℝ) (z : ℂ), Kind N ϑ → T₀ ≤ T → Param c T p m z → 1 ≤ κ →
      1/2 ≤ θ → θ ≤ 2 → expect N (scalar T p m) T (fun Q : Matrix (Fin m) (Fin m) ℂ =>
        ‖splitError κ Q (θ*rate z T p m) (modelShift z T θ) f‖^2) ≤ C*((1+|p|)*(κ^(-(2/3):ℝ)+κ^(8/3:ℝ)/T^2)) := by
  obtain ⟨C, T₀, C1, T1, H⟩ := part_second_uniform hc hρ B0
  refine ⟨C, T₀+4*ρ, C1, by linarith, fun f tf hf size N ϑ m T p κ θ z hN hT h hκ θ1 θ2 => ?_⟩
  have k0 : 0 < κ := by linarith
  have T0 : 0 < T := by linarith
  have T2 : 2*ρ < T/θ := by rw [lt_div_iff₀ (by linarith)]; nlinarith
  have a := H f tf hf size N ϑ m T p κ θ z 1 hN (by linarith) h hκ θ1 θ2 (by simp)
  have b := H f tf hf size N ϑ m T p κ θ z Complex.I hN (by linarith) h hκ θ1 θ2 (by simp)
  have n1 := part_nice tf k0 hρ hf T2 h.unit p m 1
  have n2 := part_nice tf k0 hρ hf T2 h.unit p m Complex.I
  have sum := expect_add (N := N) (ζ := scalar T p m) (u := T) n1 n2
  simp only [error_parts]
  rw [expect_mul, sum, inv_mul_le_iff₀ (by positivity)]
  have : 2 ≤ π^2 := by nlinarith [Real.two_le_pi]
  have : 0 ≤ C*((1+|p|)*(κ^(-(2/3):ℝ)+κ^(8/3:ℝ)/T^2)) := by positivity
  nlinarith

theorem error_second {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ) (hf : tsupport f ⊆ closedBall 0 ρ) : ∃ C T₀, 1 ≤ C ∧ 1 ≤ T₀ ∧
    ∀ (N : Noise) (ϑ : ℝ) (m : ℕ) (T p κ θ : ℝ) (z : ℂ), Kind N ϑ → T₀ ≤ T → Param c T p m z → 1 ≤ κ →
      1/2 ≤ θ → θ ≤ 2 → expect N (scalar T p m) T (fun Q : Matrix (Fin m) (Fin m) ℂ =>
        ‖splitError κ Q (θ*rate z T p m) (modelShift z T θ) f‖^2) ≤ C*((1+|p|)*(κ^(-(2/3):ℝ)+κ^(8/3:ℝ)/T^2)) := by
  obtain ⟨C, T, c, t, h⟩ := error_second_uniform hc hρ (abs_nonneg (testSize f))
  exact ⟨C, T, c, t, h f tf hf (le_abs_self _)⟩

end
end SparseEdge.Ginibre
