module

public import Mathlib.MeasureTheory.Measure.DiracProba
public import SparseEdge.Gauss.Frame
public import SparseEdge.Matrix.Tilt
public import SparseEdge.Noise.FlowWeight
public import SparseEdge.Noise.Hessian

@[expose] public section


/-! # The interpolated law of the tilted matrices

`noisy d a z Z n s φ` is the mean of `φ` over the matrices `a⁻¹ (A-E A)/√d-z/a+√s G_r` at all shifts `z r` and the
score. Here `A` is a Bernoulli matrix with the tilted parameter `p(s) = tilt d s n`, and the Gaussian matrices
`G_r` are independent. By `noisy_ev` this is the interpolation of `Noise/Flow`. At time 0 it is the sparse
law, by `noisyW_zero`. At time `T` it is the tilted law with smooth means of the counts, by `noisyW_end`. The
parameter decreases so that the variance is preserved up to a small error, by `tilt_match`. In `noisyW` the coins
carry a weight. -/
open MeasureTheory ProbabilityTheory Matrix Finset Function Filter Topology
open scoped Matrix.Norms.Frobenius ContDiff
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.MicroLaw.Replace
open SingularValues Resolvent Drift

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {J : Γ → Type*} [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)]
  {η : ∀ r, J r → ℝ}

/-! ### Independence of the noises of the shifts -/

lemma std_curry (Z : Γ → Noise) (n : Type*) [Fintype n] :
    (std (Coord Γ n Z)).map (MeasurableEquiv.piCurry fun _ _ => ℝ) =
      Measure.pi fun r : Γ => std (n × n × Fin (Z r).c) := by
  have := Measure.infinitePi_map_piCurry (ι := Γ) (κ := fun r => n × n × Fin (Z r).c) (X := fun _ _ => ℝ)
    fun _ _ => gaussianReal 0 1
  simp only [Measure.infinitePi_eq_pi] at this
  exact this

/-- The noises at different shifts are independent. -/
lemma std_prod (Z : Γ → Noise) (n : Type*) [Fintype n] (f : ∀ r, (n × n × Fin (Z r).c → ℝ) → ℝ) :
    ∫ g, ∏ r, f r (fun k => g ⟨r,k⟩) ∂std (Coord Γ n Z) = ∏ r, ∫ g, f r g ∂std _ := by
  have h := integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun r : Γ => std (n × n × Fin (Z r).c)) f
  rw [← std_curry, integral_map_equiv] at h
  exact h

lemma noise_basis (Z : Γ → Noise) {n : Type*} [Fintype n] [DecidableEq n] (g : Coord Γ n Z → ℝ) :
    noise (basis n Z) g = ((fun r => (Z r).mat fun k => g ⟨r,k⟩), 0) := by
  unfold noise
  refine Prod.ext (funext fun r => ?_) (by simp [Prod.snd_sum, basis])
  rw [Prod.fst_sum, Finset.sum_apply, Fintype.sum_sigma, Fintype.sum_eq_single r fun s h => sum_eq_zero fun k _ => by
    simp [basis, Pi.single_eq_of_ne h.symm]]
  simp [basis, mat_basis]

/-! ### The tilted matrices -/

/-- The deterministic part of the compensated matrices. -/
def baseQ (d a : ℝ) (z : Γ → ℂ) (n : ℕ) : Space Γ (Fin n) :=
  (fun r => (a:ℂ)⁻¹ • Matrix.of fun i j => (((d/n)/√d : ℝ) : ℂ)-if i = j then z r else 0, 0)

/-- One sample: the matrices at all shifts divided by a, with noise of variance s, and the score. -/
def draw (d a : ℝ) (z : Γ → ℂ) (Z : Γ → Noise) (n : ℕ) (s : ℝ) (A : Sample n) (g : Coord Γ (Fin n) Z → ℝ) :
    Space Γ (Fin n) :=
  (fun r => (a:ℂ)⁻¹ • tiltedQ d s (z r) A+(√s:ℂ) • (Z r).mat fun k => g ⟨r,k⟩, score d (tilt d s n) A)

/-- Expectations under the interpolated law at time s, with both noises. -/
def noisy (d a : ℝ) (z : Γ → ℂ) (Z : Γ → Noise) (n : ℕ) (s : ℝ) (φ : Space Γ (Fin n) → ℝ) : ℝ :=
  ∫ A, ∫ g, φ (draw d a z Z n s A g) ∂std _ ∂bernoulliMatrix n (tilt d s n)

/-- The same expectations with a weight which depends on the coins only. -/
def noisyW (d a : ℝ) (z : Γ → ℂ) (Z : Γ → Noise) (n : ℕ) (s : ℝ) (W : (Fin n × Fin n → Bool) → ℝ)
    (φ : Space Γ (Fin n) → ℝ) : ℝ :=
  ∫ A, W (fun k => A k.1 k.2)*∫ g, φ (draw d a z Z n s A g) ∂std _ ∂bernoulliMatrix n (tilt d s n)

lemma noisyW_one (d a : ℝ) (z : Γ → ℂ) (Z : Γ → Noise) (n : ℕ) (s : ℝ) (φ : Space Γ (Fin n) → ℝ) :
    noisyW d a z Z n s (fun _ => 1) φ = noisy d a z Z n s φ := by
  simp only [noisyW, noisy, one_mul]

lemma draw_point {d a : ℝ} (hd : 0 < d) (ha : 0 < a) (z : Γ → ℂ) (Z : Γ → Noise) {n : ℕ} (hn : 0 < n) (s : ℝ)
    (A : Fin n × Fin n → Bool) (g : Coord Γ (Fin n) Z → ℝ) :
    point (basis (Fin n) Z) (dir Γ (1/(√d*a)) (1/(√d*a)*(a/√n))) (baseQ d a z n) (tilt d s n) s A g
      = draw d a z Z n s (fun i j => A (i,j)) g := by
  have sd := Real.sqrt_pos.2 hd
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have sn := Real.sqrt_pos.2 n0
  unfold point coins
  rw [noise_basis]
  refine Prod.ext (funext fun r => ?_) ?_
  · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, draw]
    congr 1
    ext i j
    rw [Matrix.add_apply, Matrix.sum_apply, sum_eq_single (i,j)]
    · simp only [baseQ, dir, tiltedQ, shifted, Matrix.smul_apply, Matrix.of_apply, Matrix.add_apply,
        single_apply_same, Complex.real_smul, smul_eq_mul]
      push_cast
      have : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
      have : ((√d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sd.ne'
      split_ifs <;> field_simp <;> push_cast <;> ring
    · intro k _ hk
      have : ¬(k.1 = i ∧ k.2 = j) := fun h => hk (Prod.ext h.1 h.2)
      simp [dir, Matrix.smul_apply, this]
    · simp
  · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_eq_mul, draw, dir, baseQ, zero_add, mul_zero, add_zero]
    unfold score
    rw [← sum_mul, sum_sub_distrib, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.sum_prod_type,
      nsmul_eq_mul, Real.sqrt_mul n0.le]
    push_cast
    field_simp

/-- **The interpolated law** is the interpolation of `Noise/Flow` with the directions `dir` and `basis`. -/
lemma noisyW_wev {d a : ℝ} (hd : 0 < d) (ha : 0 < a) (z : Γ → ℂ) (Z : Γ → Noise) {n : ℕ} (hn : 0 < n) (s : ℝ)
    (W : (Fin n × Fin n → Bool) → ℝ) (φ : Space Γ (Fin n) → ℝ) : noisyW d a z Z n s W φ =
      wev (basis (Fin n) Z) (dir Γ (1/(√d*a)) (1/(√d*a)*(a/√n))) (baseQ d a z n) (tilt d s n) s W φ := by
  unfold noisyW wev
  rw [matrix_avg]
  congr 1; funext A
  exact congrArg (W A*·) (integral_congr_ae (Eventually.of_forall fun g =>
    congrArg φ (draw_point hd ha z Z hn s A g).symm))

lemma noisy_ev {d a : ℝ} (hd : 0 < d) (ha : 0 < a) (z : Γ → ℂ) (Z : Γ → Noise) {n : ℕ} (hn : 0 < n) (s : ℝ)
    (φ : Space Γ (Fin n) → ℝ) : noisy d a z Z n s φ =
      ev (basis (Fin n) Z) (dir Γ (1/(√d*a)) (1/(√d*a)*(a/√n))) (baseQ d a z n) (tilt d s n) s φ := by
  rw [← noisyW_one, noisyW_wev hd ha z Z hn, wev_one]

/-- At time 0 the law is sparse. -/
lemma noisyW_zero (d a : ℝ) (z : Γ → ℂ) (Z : Γ → Noise) (n : ℕ) (W : (Fin n × Fin n → Bool) → ℝ)
    (g : ℝ → ℝ) (F : ∀ r, (J r → ℝ) → ℝ)
    (hd : 0 < d) (hn : d < n) :
    noisyW d a z Z n 0 W (fun Q => joint g F (coords η Q)) =
      ∫ w, W (fun k => w k.1 k.2)*(g (score d (d/n) w)*∏ r, F r (fun j => reg (η r j) (((a:ℂ)⁻¹) • shifted d (z r) w)))
        ∂bernoulliMatrix n (edgeProb d.toNNReal n) := by
  have n0 : (0:ℝ) < n := hd.trans hn
  have t : (tilt d 0 n : ℝ) = d/n := by
    simp only [tilt, dite_eq_left (And.intro hd hn.le), zero_div, neg_zero, Real.exp_zero, mul_one, sub_add_cancel]
  have e : edgeProb d.toNNReal n = tilt d 0 n := by
    refine Subtype.ext ?_
    rw [t]
    change min ((d.toNNReal : ℝ)/n) 1 = _
    rw [Real.coe_toNNReal _ hd.le, min_eq_left ((div_le_one n0).2 hn.le)]
  rw [e]; unfold noisyW
  refine integral_congr_ae (Eventually.of_forall fun A => congrArg (W _*·) ?_)
  have q : ∀ r, tiltedQ d 0 (z r) A = shifted d (z r) A := fun r => by
    unfold tiltedQ; rw [t]; ext i j; simp
  simp only [draw, joint, coords, Sum.elim_inl, Sum.elim_inr, q, t, Real.sqrt_zero, Complex.ofReal_zero, zero_smul,
    add_zero]
  simp

/-- At time `T` the law is tilted and the counts are averaged over the Gaussian matrices. -/
lemma noisyW_end (d a : ℝ) (z : Γ → ℂ) (Z : Γ → Noise) (n : ℕ) (T : ℝ) (W : (Fin n × Fin n → Bool) → ℝ)
    (g : ℝ → ℝ) (F : ∀ r, (J r → ℝ) → ℝ) :
    noisyW d a z Z n T W (fun Q => joint g F (coords η Q)) =
      ∫ w, W (fun k => w k.1 k.2)*(g (score d (tilt d T n) w)*∏ r, smoothMean (Z r) (η r) (F r) (tiltedQ d T (z r) w) a T)
        ∂bernoulliMatrix n (tilt d T n) := by
  unfold noisyW
  refine integral_congr_ae (Eventually.of_forall fun A => congrArg (W _*·) ?_)
  simp only [draw, joint, coords, Sum.elim_inl, Sum.elim_inr]
  rw [integral_const_mul]; congr 1
  exact std_prod Z (Fin n) fun r g => F r fun j => reg (η r j) ((a:ℂ)⁻¹ • tiltedQ d T (z r) A+(√T:ℂ) • (Z r).mat g)

/-! ### The probability along the interpolation -/

lemma tilt_formula {d : ℝ} (hd : 0 < d) {n : ℕ} (hn : d ≤ n) (s : ℝ) :
    (tilt d s n : ℝ) = d*Real.exp (-(s/√n))/(n-d+d*Real.exp (-(s/√n))) := by
  simp only [tilt, dite_eq_left (And.intro hd hn)]

/-- The parameter solves the logistic equation. -/
lemma tilt_deriv {d : ℝ} (hd : 0 < d) {n : ℕ} (hn : d ≤ n) (s : ℝ) :
    HasDerivAt (fun s => (tilt d s n : ℝ)) (-((tilt d s n : ℝ)*(1-tilt d s n)/√n)) s := by
  have h := sub_nonneg.2 hn
  have n0 := hd.trans_le hn
  have sn := Real.sqrt_pos.2 n0
  have e0 := Real.exp_pos (-(s/√n))
  have de : HasDerivAt (fun s => d*Real.exp (-(s/√n))) (d*(Real.exp (-(s/√n))*(-(1/√n)))) s :=
    (((hasDerivAt_id' s).div_const √n).fun_neg.exp).const_mul d
  have den : (n:ℝ)-d+d*Real.exp (-(s/√n)) ≠ 0 := by positivity
  have q := de.fun_div (de.const_add ((n:ℝ)-d)) den
  have f : (fun s => (tilt d s n : ℝ)) = fun s => d*Real.exp (-(s/√n))/(n-d+d*Real.exp (-(s/√n))) :=
    funext (tilt_formula hd hn)
  rw [f]
  refine q.congr_deriv ?_
  rw [tilt_formula hd hn s]
  field_simp
  ring

/-- The variance added by the Gaussian noise agrees with the variance removed from the entries. -/
lemma tilt_match {d s T : ℝ} (hd : 0 < d) {n : ℕ} (hn : d ≤ n) (h0 : 0 ≤ s) (hs : s ≤ T) :
    |1-n*(tilt d s n : ℝ)/d*(1-tilt d s n)| ≤ T/√n+(T^2+2*d)/n := by
  have n0 := hd.trans_le hn
  have sn := Real.sqrt_pos.2 n0
  obtain ⟨l, u⟩ := tilt_expansion hd hn h0
  have p0 : 0 ≤ (tilt d s n : ℝ) := (tilt d s n).2.1
  have p1 := tilt_le hd hn h0
  set p := (tilt d s n : ℝ)
  set x := (n:ℝ)*p/d
  have x0 : 0 ≤ x := by positivity
  have x1 : x ≤ 1 := by
    simp only [x]; rw [div_le_one hd, mul_comm]; exact (le_div_iff₀ n0).1 p1
  have a : s/√n ≤ T/√n := by gcongr
  have b : (s^2+d)/n ≤ (T^2+d)/n := by gcongr
  have c : x*p ≤ d/n := (mul_le_of_le_one_left p0 x1).trans p1
  have e : (T^2+2*d)/n = (T^2+d)/n+d/n := by ring
  have : 0 ≤ (T^2+d)/n := by positivity
  rw [e, abs_le]
  constructor <;> nlinarith [mul_nonneg x0 p0]

/-- The powers of the scale `x = n^(-1/4)`. -/
lemma scale_power {n : ℕ} (hn : 0 < n) : 0 < (n:ℝ)^(-(1/4) : ℝ) ∧ (n:ℝ)^(-(1/4) : ℝ) ≤ 1 ∧
    (n:ℝ) = 1/((n:ℝ)^(-(1/4) : ℝ))^4 := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have a4 : ((n:ℝ)^(-(1/4) : ℝ))^4 = (n:ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul n0.le]; norm_num [Real.rpow_neg_one]
  exact ⟨Real.rpow_pos_of_pos n0 _, Real.rpow_le_one_of_one_le_of_nonpos n1 (by norm_num), by rw [a4]; simp⟩

end SparseEdge.MicroLaw.Replace
