module

public import SparseEdge.Eigen.Bounds
public import SparseEdge.Eigen.Pencil
public import Mathlib.Analysis.Complex.ExponentialBounds
public import SparseEdge.Nearby.DataMean
public import SparseEdge.Nearby.DataTrace

@[expose] public section


/-! # A pencil without zeros

Let Z = μ - (2π)⁻¹ Δ Λ with Λ, μ ≥ 0. If Λ ≤ A on half of one disk and μ ≤ A on a large disk, then for small A
there are no zeros in a given disk and Λ ≤ C A there (`no_zeros`). For the regularized logarithm of a pencil
Δ_w = Q - l w at width one, Λ is at most ‖Δ_w⁻¹‖²/2 and at least log(1+‖Δ_w⁻¹‖²)/2. So a bound for Δ_w⁻¹ at
most points and a small mass of the smoothed zeros imply that Δ_w is invertible with ‖Δ_w⁻¹‖ ≤ 1 at every
point (`inverse_exists`). -/

open MeasureTheory Filter Topology Metric Set Matrix SparseEdge.Resolvent
open scoped Real ENNReal Matrix.Norms.Frobenius
noncomputable section
namespace SparseEdge.Nearby
open Eigen

/-- **Few smoothed zeros and a small potential exclude zeros.** -/
theorem no_zeros (ρ : ℝ) (hρ : 0 ≤ ρ) : ∃ (q : ℂ) (C R : ℝ), 0 < C ∧ 0 ≤ R ∧
    ∀ (Z : Multiset ℂ) (μ : Measure ℂ) (Λ : ℂ → ℝ), Girko Z μ Λ → ∀ A, 0 ≤ A → C*A < 1 →
      ENNReal.ofReal (π/2) ≤ volume {w ∈ closedBall q 1 | Λ w ≤ A} → μ (closedBall 0 R) ≤ .ofReal A →
      (∀ z ∈ Z, ρ < ‖z‖) ∧ ∀ᵐ w : ℂ, ‖w‖ ≤ ρ → Λ w ≤ C*A := by
  obtain ⟨C₁, R₁, C₁0, R₁0, card⟩ := card_bound (ρ+1) (by positivity)
  obtain ⟨q, C₂, R₂, C₂0, R₂0, loc⟩ := local_bounds (max R₁ (ρ+1)) (R₁0.trans (le_max_left _ _))
  have k0 := kerMass_pos
  let C := C₁*(C₂+1)+kerMass⁻¹*(Real.exp 4*C₂)+1
  refine ⟨q, C, max R₁ R₂, by positivity, R₁0.trans (le_max_left _ _), fun Z μ Λ g A A0 hA hV hμ => ?_⟩
  have I := (loc Z μ Λ g A A0 hV ((measure_mono (closedBall_subset_closedBall (le_max_right _ _))).trans hμ)).1
  have sub {t : ℝ} (ht : t ≤ max R₁ (ρ+1)) : ∫ x in closedBall 0 t, Λ x ≤ C₂*A := (g.setIntegral_mono ht).trans I
  have few := card Z μ Λ g ((C₂+1)*A) (by positivity) (((measure_mono (closedBall_subset_closedBall
    (le_max_left _ _))).trans hμ).trans (ENNReal.ofReal_le_ofReal (by nlinarith)))
    ((sub (le_max_left _ _)).trans (by nlinarith))
  have p1 : 0 ≤ kerMass⁻¹*(Real.exp 4*C₂)*A := by positivity
  have CA : C*A = C₁*((C₂+1)*A)+kerMass⁻¹*(Real.exp 4*C₂)*A+A := by simp only [C]; ring
  have none : Z.filter (fun z => ‖z‖ ≤ ρ+1) = 0 := by
    rw [← Multiset.card_eq_zero]
    have : ((Z.filter fun z => ‖z‖ ≤ ρ+1).card : ℝ) < 1 := by linarith
    exact_mod_cast Nat.lt_one_iff.1 (by exact_mod_cast this)
  have far : ∀ z ∈ Z, ρ+1 < ‖z‖ := fun z hz => not_le.1 fun h => Multiset.filter_eq_nil.1 none z hz h
  refine ⟨fun z hz => by linarith [far z hz], ?_⟩
  filter_upwards [g.value_le one_pos] with w hw h
  have z : (Z.map fun z => pole 1 (z-w)).sum = 0 := Multiset.sum_eq_zero fun y hy => by
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hy
    exact pole_zero one_pos (by linarith [far z hz, norm_sub_norm_le z w])
  have b : ∫ x, Λ x*ker 1 (x-w) ≤ Real.exp 4*(C₂*A) := by
    calc _ ≤ ∫ x, (closedBall 0 (ρ+1)).indicator (fun x => Real.exp 4*Λ x) x := by
          refine integral_mono (integrable_mul_ker g.integrable one_pos w) ((integrable_indicator_iff
            measurableSet_closedBall).2 ((g.integrable.integrableOn_isCompact (isCompact_closedBall _ _)).const_mul _))
            fun x => ?_
          by_cases hx : x ∈ closedBall (0:ℂ) (ρ+1)
          · rw [indicator_of_mem hx, mul_comm]
            exact mul_le_mul_of_nonneg_right ((ker_le one_pos _).trans (by simp)) (g.nonneg x)
          · rw [indicator_of_notMem hx, ker_zero one_pos (.inr ?_), mul_zero]
            have := norm_sub_norm_le x w
            rw [mem_closedBall_zero_iff, not_le] at hx; linarith
      _ ≤ _ := by
          rw [integral_indicator measurableSet_closedBall, integral_const_mul]
          gcongr; exact sub (le_max_right _ _)
  rw [z, mul_zero, add_zero] at hw
  have : Λ w ≤ kerMass⁻¹*(Real.exp 4*C₂)*A := by
    rw [mul_assoc, inv_mul_eq_div, le_div_iff₀ k0]; linarith
  have : 0 ≤ C₁*((C₂+1)*A) := by positivity
  linarith

/-! ### The regularized logarithm at width one -/

section matrix
variable {n : ℕ} {Δ : Matrix (Fin n) (Fin n) ℂ}

lemma regLog_le (h : Δ.det ≠ 0) : regLog 1 Δ ≤ ‖Δ⁻¹‖^2/2 := by
  rw [inv_norm h, regLog]
  gcongr with i
  have := eigen_pos h i
  exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by simp)

lemma le_regLog (h : Δ.det ≠ 0) : 1+‖Δ⁻¹‖^2 ≤ Real.exp (2*regLog 1 Δ) := by
  have p := eigen_pos h
  rw [inv_norm h, regLog, mul_div_cancel₀ _ two_ne_zero, Real.exp_sum]
  have e (i : Fin n) : Real.exp (Real.log (1+1^2/(isHermitian_conjTranspose_mul_self Δ).eigenvalues i)) =
      1+((isHermitian_conjTranspose_mul_self Δ).eigenvalues i)⁻¹ := by
    have := p i
    rw [Real.exp_log (by positivity)]; simp
  simp only [e]
  have (s : Finset (Fin n)) : 1+∑ i ∈ s, ((isHermitian_conjTranspose_mul_self Δ).eigenvalues i)⁻¹ ≤
      ∏ i ∈ s, (1+((isHermitian_conjTranspose_mul_self Δ).eigenvalues i)⁻¹) := by
    induction s using Finset.induction with
    | empty => simp
    | insert i s h I =>
      rw [Finset.sum_insert h, Finset.prod_insert h]
      have a := inv_pos.2 (p i)
      have b := Finset.sum_nonneg fun j (_ : j ∈ s) => (inv_pos.2 (p j)).le
      nlinarith
  exact this _

/-! ### The inverse of the pencil -/

variable {Q : Matrix (Fin n) (Fin n) ℂ} {l : ℂ}

/-- The derivative of the inverse of a pencil. -/
lemma inverse_deriv {w : ℂ} (h : (pencil Q l w).det ≠ 0) :
    HasDerivAt (fun w => (pencil Q l w)⁻¹) (l • ((pencil Q l w)⁻¹*(pencil Q l w)⁻¹)) w := by
  have a : HasDerivAt (fun w => pencil Q l w) (-(l • (1 : Matrix (Fin n) (Fin n) ℂ))) w := by
    have : HasDerivAt (fun w => l*w) l w := by simpa using (hasDerivAt_id w).const_mul l
    exact (this.smul_const _).const_sub Q
  obtain ⟨u, hu⟩ := (isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h)
  have e : ((u⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) = (pencil Q l w)⁻¹ := by
    rw [coe_units_inv, hu]
  simp only [nonsing_inv_eq_ringInverse] at e ⊢
  refine ((hasFDerivAt_ringInverse (𝕜 := ℂ) u).comp_hasDerivAt_of_eq w a hu).congr_deriv ?_
  simp [e]

/-- **The inverse exists on the disk and is bounded**, if it is small at most points and there are few
smoothed zeros. -/
theorem inverse_exists (ρ : ℝ) (hρ : 0 ≤ ρ) : ∃ R δ : ℝ, 0 ≤ R ∧ 0 < δ ∧
    ∀ (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℂ) (l : ℂ),
    l ≠ 0 → ∀ E : Set ℂ, volume E ≤ .ofReal (π/2) →
    (∀ w ∈ closedBall 0 R, w ∉ E → (pencil Q l w).det ≠ 0 ∧ ‖(pencil Q l w)⁻¹‖^2 ≤ δ) →
    pencilMass 1 Q l (closedBall 0 R) ≤ .ofReal δ →
    ∀ w ∈ closedBall 0 ρ, (pencil Q l w).det ≠ 0 ∧ ‖(pencil Q l w)⁻¹‖^2 ≤ 1 := by
  obtain ⟨q, C, R, C0, R0, h⟩ := no_zeros (ρ+1) (by positivity)
  let δ := (1/3)/C
  have δ0 : 0 < δ := by positivity
  have Cδ : C*δ = 1/3 := by simp only [δ]; field_simp
  refine ⟨max R (‖q‖+1), δ, R0.trans (le_max_left _ _), δ0, fun n Q l hl E hE off hμ => ?_⟩
  have g := girko_pencil one_pos hl Q
  have half : ENNReal.ofReal (π/2) ≤ volume {w ∈ closedBall q 1 | pencilPot 1 Q l w ≤ δ} := by
    have s : closedBall q 1 \ E ⊆ {w ∈ closedBall q 1 | pencilPot 1 Q l w ≤ δ} := fun w hw => by
      obtain ⟨d, b⟩ := off w (by
        have := norm_sub_norm_le w q
        have := mem_closedBall_iff_norm.1 hw.1
        exact mem_closedBall_zero_iff.2 ((by linarith : ‖w‖ ≤ ‖q‖+1).trans (le_max_right _ _))) hw.2
      refine ⟨hw.1, ?_⟩
      rw [pencilPot_eq 1 d]; exact (regLog_le d).trans (by linarith)
    refine le_trans ?_ ((le_measure_sdiff).trans (measure_mono s))
    have : volume (closedBall q 1) = .ofReal π := by
      rw [← disk_area q, ofReal_measureReal measure_closedBall_lt_top.ne]
    rw [this]
    refine le_trans (le_of_eq ?_) (tsub_le_tsub_left hE _)
    rw [← ENNReal.ofReal_sub _ (by positivity)]; congr 1; ring
  obtain ⟨far, small⟩ := h _ _ _ g δ δ0.le (by rw [Cδ]; norm_num) half
    ((measure_mono (closedBall_subset_closedBall (le_max_left _ _))).trans hμ)
  have det (w : ℂ) (hw : ‖w‖ ≤ ρ+1) : (pencil Q l w).det ≠ 0 := fun d =>
    absurd (far w ((mem_pencilZeros hl Q w).2 d)) (not_lt.2 hw)
  intro w hw
  have hw := mem_closedBall_zero_iff.1 hw
  refine ⟨det w (by linarith), ?_⟩
  -- a continuous function that is at most one almost everywhere on an open set
  by_contra c
  have cont : ContinuousOn (fun w => ‖(pencil Q l w)⁻¹‖^2) (ball 0 (ρ+1)) := fun x hx =>
    ((inverse_deriv (det x (mem_ball_zero_iff.1 hx).le)).continuousAt.norm.pow 2).continuousWithinAt
  have op := cont.isOpen_inter_preimage isOpen_ball (isOpen_Ioi (a := (1:ℝ)))
  have pos := op.measure_pos volume ⟨w, mem_ball_zero_iff.2 (by linarith), not_le.1 c⟩
  refine pos.ne' (measure_mono_null (fun x hx => ?_) (ae_iff.1 small))
  intro b
  have nx := (mem_ball_zero_iff.1 hx.1).le
  have b := b nx
  rw [pencilPot_eq 1 (det x nx), Cδ] at b
  have e := (le_regLog (det x nx)).trans (Real.exp_le_exp.2 (by linarith : _ ≤ (2/3:ℝ)))
  have : Real.exp (2/3) ≤ 2 := by
    rw [← Real.le_log_iff_exp_le two_pos]; exact (Real.log_two_gt_d9.trans' (by norm_num)).le
  have : 1 < ‖(pencil Q l x)⁻¹‖^2 := hx.2
  linarith

end matrix

end SparseEdge.Nearby
