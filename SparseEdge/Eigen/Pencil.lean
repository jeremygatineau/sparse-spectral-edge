module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import SparseEdge.Eigen.LogDet
public import SparseEdge.Eigen.Logarithm
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section


/-! # Pencils satisfy the formula of Girko

For a square matrix Q, l ≠ 0 and κ > 0 let N be the zeros of w ↦ det(Q - l w), counted with multiplicity, μ the measure
with density (|l|²/π) Tr(X₁X₂) and Λ the regularized logarithm. Then N = μ - (2π)⁻¹ Δ Λ in the sense of distributions
(`girko_pencil`). -/

open MeasureTheory Matrix Finset Filter Topology Metric SparseEdge.Resolvent
open scoped Real Laplacian
noncomputable section
namespace SparseEdge.Eigen
variable {N : Type*} [Fintype N] [DecidableEq N] {κ : ℝ} {l : ℂ}

/-- The zeros of w ↦ det(Q - l w) with multiplicity: the eigenvalues of Q/l. -/
def pencilZeros (Q : Matrix N N ℂ) (l : ℂ) : Multiset ℂ := (l⁻¹ • Q).charpoly.roots

/-- The density (|l|²/π) Tr(X₁X₂) of the smoothed zeros. -/
def pencilDensity (κ : ℝ) (l : ℂ) (Q : Matrix N N ℂ) : ℝ := Complex.normSq l/π*pairTrace κ Q

/-- The smoothed zeros of the pencil. -/
def pencilMass (κ : ℝ) (Q : Matrix N N ℂ) (l : ℂ) : Measure ℂ :=
  volume.withDensity fun w => .ofReal (pencilDensity κ l (pencil Q l w))

/-- The regularized logarithm on the pencil, set to zero at the finitely many zeros of the determinant. -/
def pencilPot (κ : ℝ) (Q : Matrix N N ℂ) (l w : ℂ) : ℝ :=
  if (pencil Q l w).det = 0 then 0 else regLog κ (pencil Q l w)

/-- The determinant of the pencil in terms of its zeros. -/
theorem det_pencil (hl : l ≠ 0) (Q : Matrix N N ℂ) (w : ℂ) :
    (pencil Q l w).det = (-l)^Fintype.card N*((pencilZeros Q l).map fun x => w-x).prod := by
  have e : pencil Q l w = (-l) • (Matrix.scalar N w-l⁻¹ • Q) := by
    ext i j
    by_cases h : i = j <;> simp [pencil, h, mul_sub, hl]; ring
  rw [e, det_smul, ← Matrix.eval_charpoly, pencilZeros,
    Polynomial.Splits.eval_eq_prod_roots_of_monic (IsAlgClosed.splits (l⁻¹ • Q).charpoly) (charpoly_monic _)]

theorem mem_pencilZeros (hl : l ≠ 0) (Q : Matrix N N ℂ) (w : ℂ) : w ∈ pencilZeros Q l ↔ (pencil Q l w).det = 0 := by
  rw [det_pencil hl, mul_eq_zero, Multiset.prod_eq_zero_iff, Multiset.mem_map]
  simp [hl, sub_eq_zero]

lemma pencilPot_eq (κ : ℝ) {Q : Matrix N N ℂ} {w : ℂ} (h : (pencil Q l w).det ≠ 0) :
    pencilPot κ Q l w = regLog κ (pencil Q l w) := ite_eq_right h

/-! ### Sums of logarithms -/

lemma log_sum_integrable (Z : Multiset ℂ) : LocallyIntegrable fun w : ℂ => (Z.map fun x => Real.log ‖w-x‖).sum := by
  induction Z using Multiset.induction with
  | empty => simpa using (locallyIntegrable_zero : LocallyIntegrable (fun _ : ℂ => (0:ℝ)) volume)
  | cons x Z h => simpa using! (log_integrable x).add h

lemma integral_log_sum {f : ℂ → ℝ} (tf : Test f) (Z : Multiset ℂ) :
    ∫ w, (Z.map fun x => Real.log ‖w-x‖).sum*(Δ f) w = 2*π*(Z.map f).sum := by
  have i {g : ℂ → ℝ} (h : LocallyIntegrable g) : Integrable fun w => g w*(Δ f) w :=
    h.integrable_smul_right_of_hasCompactSupport tf.laplacian_continuous tf.laplacian_compact
  induction Z using Multiset.induction with
  | empty => simp
  | cons x Z h =>
    simp only [Multiset.map_cons, Multiset.sum_cons, add_mul]
    rw [integral_add (i (log_integrable x)) (i (log_sum_integrable Z)), tf.integral_log, h]; ring

/-- The regularized logarithm is the smooth part minus the logarithm of the determinant. -/
lemma pencilPot_ae (hκ : 0 < κ) (hl : l ≠ 0) (Q : Matrix N N ℂ) : ∀ᵐ w : ℂ, pencilPot κ Q l w =
    smoothLog κ (pencil Q l w)-Fintype.card N*Real.log ‖l‖-((pencilZeros Q l).map fun x => Real.log ‖w-x‖).sum := by
  have fin : volume {w | w ∈ pencilZeros Q l} = 0 := by
    have : {w | w ∈ pencilZeros Q l} = ↑(pencilZeros Q l).toFinset := by ext w; simp
    rw [this]; exact (pencilZeros Q l).toFinset.finite_toSet.measure_zero _
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 fin] with w hw
  have d : (pencil Q l w).det ≠ 0 := fun h => hw ((mem_pencilZeros hl Q w).2 h)
  have L := log_norm_det hκ d
  have p : ((pencilZeros Q l).map fun x => ‖w-x‖).prod ≠ 0 := by
    rw [Ne, Multiset.prod_eq_zero_iff, Multiset.mem_map]
    rintro ⟨x, hx, h⟩
    exact hw (by rwa [sub_eq_zero.1 (norm_eq_zero.1 h)])
  have m : Real.log ((pencilZeros Q l).map fun x => ‖w-x‖).prod =
      ((pencilZeros Q l).map fun x => Real.log ‖w-x‖).sum := by
    rw [Real.log_multiset_prod, Multiset.map_map]
    · rfl
    · intro x hx h; exact p (Multiset.prod_eq_zero (h ▸ hx))
  have n : ‖((pencilZeros Q l).map fun x => w-x).prod‖ = ((pencilZeros Q l).map fun x => ‖w-x‖).prod := by
    have := map_multiset_prod (normHom : ℂ →*₀ ℝ) ((pencilZeros Q l).map fun x => w-x)
    rw [Multiset.map_map] at this; exact this
  rw [det_pencil hl, norm_mul, norm_pow, norm_neg, n, Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.2 hl)) p,
    Real.log_pow, m] at L
  rw [pencilPot_eq κ d]; linarith

/-! ### The formula of Girko -/

lemma density_laplacian (hκ : 0 < κ) (Q : Matrix N N ℂ) (w : ℂ) :
    pencilDensity κ l (pencil Q l w) = (2*π)⁻¹*(Δ fun w => smoothLog κ (pencil Q l w)) w := by
  rw [laplacian_smoothLog Q l w hκ, pencilDensity]; field_simp

lemma density_nonneg (hκ : 0 < κ) (Q : Matrix N N ℂ) : 0 ≤ pencilDensity κ l Q :=
  mul_nonneg (div_nonneg (Complex.normSq_nonneg l) Real.pi_pos.le) (pairTrace_nonneg hκ Q)

lemma density_continuous (hκ : 0 < κ) : Continuous (pencilDensity κ l : Matrix N N ℂ → ℝ) := by
  have g : Continuous (Resolvent.gram κ : Matrix N N ℂ → _) := by unfold Resolvent.gram; fun_prop
  have k : Continuous (K κ : Matrix N N ℂ → _) := by
    have e (Q : Matrix N N ℂ) : K κ Q = (Resolvent.gram κ Q).det⁻¹ • (Resolvent.gram κ Q).adjugate := by
      unfold K; rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [funext e]
    exact (g.matrix_det.inv₀ fun Q => (gram_unit hκ Q).ne_zero).smul g.matrix_adjugate
  exact continuous_const.mul (continuous_const.mul (Complex.continuous_re.comp
    ((k.comp continuous_id.matrix_conjTranspose).matrix_mul k).matrix_trace))

lemma smoothLog_integrable (hκ : 0 < κ) (Q : Matrix N N ℂ) : LocallyIntegrable fun w => smoothLog κ (pencil Q l w) :=
  (smoothLog_smooth Q l hκ).continuous.locallyIntegrable

lemma pencil_density_continuous (hκ : 0 < κ) (Q : Matrix N N ℂ) :
    Continuous fun w => pencilDensity κ l (pencil Q l w) := by
  have p : Continuous (pencil Q l) := by unfold pencil; fun_prop
  exact (density_continuous hκ).comp p

lemma pencilPot_integrable (hκ : 0 < κ) (hl : l ≠ 0) (Q : Matrix N N ℂ) : LocallyIntegrable (pencilPot κ Q l) := by
  have i := ((smoothLog_integrable (l := l) hκ Q).sub (locallyIntegrable_const
    (Fintype.card N*Real.log ‖l‖))).sub (log_sum_integrable (pencilZeros Q l))
  refine i.congr ?_
  filter_upwards [pencilPot_ae hκ hl Q] with w hw using hw.symm

lemma integral_pencilPot {f : ℂ → ℝ} (tf : Test f) (hκ : 0 < κ) (hl : l ≠ 0) (Q : Matrix N N ℂ) :
    ∫ w, pencilPot κ Q l w*(Δ f) w =
      (∫ w, smoothLog κ (pencil Q l w)*(Δ f) w)-2*π*((pencilZeros Q l).map f).sum := by
  have i {g : ℂ → ℝ} (h : LocallyIntegrable g) : Integrable fun w => g w*(Δ f) w :=
    h.integrable_smul_right_of_hasCompactSupport tf.laplacian_continuous tf.laplacian_compact
  have i1 := i (smoothLog_integrable (l := l) hκ Q)
  have i2 := i (locallyIntegrable_const (μ := volume) (Fintype.card N*Real.log ‖l‖))
  have i3 := i (log_sum_integrable (pencilZeros Q l))
  have i12 : Integrable fun w => smoothLog κ (pencil Q l w)*(Δ f) w-Fintype.card N*Real.log ‖l‖*(Δ f) w := i1.sub i2
  calc _ = ∫ w, (smoothLog κ (pencil Q l w)*(Δ f) w-Fintype.card N*Real.log ‖l‖*(Δ f) w)-
        ((pencilZeros Q l).map fun x => Real.log ‖w-x‖).sum*(Δ f) w :=
      integral_congr_ae (by filter_upwards [pencilPot_ae hκ hl Q] with w hw; rw [hw]; ring)
    _ = _ := by
      rw [integral_sub i12 i3, integral_sub i1 i2, integral_const_mul, tf.integral_laplacian,
        integral_log_sum tf]
      ring

/-- The smoothed zeros by parts. -/
lemma integral_pencilMass {f : ℂ → ℝ} (tf : Test f) (hκ : 0 < κ) (Q : Matrix N N ℂ) :
    ∫ w, f w ∂pencilMass κ Q l = (2*π)⁻¹*∫ w, smoothLog κ (pencil Q l w)*(Δ f) w := by
  rw [pencilMass, integral_withDensity_eq_integral_toReal_smul
    (pencil_density_continuous hκ Q).measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top), tf.by_parts (smoothLog_smooth Q l hκ), ← integral_const_mul]
  congr 1; funext w
  rw [ENNReal.toReal_ofReal (density_nonneg hκ _), density_laplacian hκ, smul_eq_mul]; ring

/-- **The formula of Girko for a pencil.** -/
theorem girko_pencil (hκ : 0 < κ) (hl : l ≠ 0) (Q : Matrix N N ℂ) :
    Girko (pencilZeros Q l) (pencilMass κ Q l) (pencilPot κ Q l) where
  nonneg w := by unfold pencilPot; split_ifs; exacts [le_rfl, regLog_nonneg κ _]
  integrable := pencilPot_integrable hκ hl Q
  finite R := by
    have : IsLocallyFiniteMeasure (pencilMass κ Q l) :=
      IsLocallyFiniteMeasure.withDensity_ofReal (pencil_density_continuous hκ Q)
    exact (isCompact_closedBall 0 R).measure_lt_top
  green f tf := by
    rw [integral_pencilPot tf hκ hl, integral_pencilMass tf hκ]
    have := Real.pi_pos
    field_simp; ring

/-! ### Random pencils -/

section
variable {Ω : Type*} [MeasurableSpace Ω] {Q : Ω → Matrix N N ℂ} (mQ : Measurable Q)
include mQ

omit [Fintype N] in
lemma measurable_pencil_entry (l : ℂ) (i j : N) : Measurable fun p : Ω × ℂ => pencil (Q p.1) l p.2 i j := by
  have a : Measurable fun ω => Q ω i j := (measurable_pi_apply j).comp ((measurable_pi_apply i).comp mQ)
  have q : Measurable fun p : Ω × ℂ => Q p.1 i j := a.comp measurable_fst
  have r : Measurable fun p : Ω × ℂ => l*p.2*(1 : Matrix N N ℂ) i j := (measurable_snd.const_mul l).mul_const _
  exact q.sub r

omit [Fintype N] in
lemma measurable_pencil (l : ℂ) : Measurable fun p : Ω × ℂ => pencil (Q p.1) l p.2 :=
  measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => measurable_pencil_entry mQ l i j

lemma measurable_pencilMass (hκ : 0 < κ) (l : ℂ) : Measurable fun ω => pencilMass κ (Q ω) l := by
  have m : Measurable fun p : Ω × ℂ => pencilDensity κ l (pencil (Q p.1) l p.2) :=
    (density_continuous hκ).measurable.comp (measurable_pencil mQ l)
  exact measurable_withDensity m.ennreal_ofReal

lemma measurable_pencilPot (hκ : 0 < κ) (l : ℂ) : Measurable fun p : Ω × ℂ => pencilPot κ (Q p.1) l p.2 := by
  have m := measurable_pencil mQ l
  have g : Continuous (Resolvent.gram κ : Matrix N N ℂ → _) := by unfold Resolvent.gram; fun_prop
  have cd : Continuous fun A : Matrix N N ℂ => A.det := continuous_id.matrix_det
  have cs : Continuous fun A : Matrix N N ℂ => (Resolvent.gram κ A).det.re := Complex.continuous_re.comp g.matrix_det
  have d : Measurable fun p : Ω × ℂ => (pencil (Q p.1) l p.2).det := cd.measurable.comp m
  have s : Measurable fun p : Ω × ℂ => smoothLog κ (pencil (Q p.1) l p.2) := (cs.measurable.comp m).log.div_const 2
  have e : (fun p : Ω × ℂ => pencilPot κ (Q p.1) l p.2) = fun p => if (pencil (Q p.1) l p.2).det = 0 then 0 else
      smoothLog κ (pencil (Q p.1) l p.2)-Real.log ‖(pencil (Q p.1) l p.2).det‖ := by
    funext p
    unfold pencilPot
    split_ifs with h
    · rfl
    · rw [log_norm_det hκ h]; ring
  rw [e]
  exact Measurable.ite (d (measurableSet_singleton 0)) measurable_const (s.sub d.norm.log)
end

end SparseEdge.Eigen
