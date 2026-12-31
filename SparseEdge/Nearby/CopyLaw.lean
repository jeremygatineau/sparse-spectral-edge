module

public import SparseEdge.Nearby.CopyDraw
public import SparseEdge.Nearby.CopyGenerator

@[expose] public section


/-! # Agreement of the Gaussian row and interpolation laws for correlated copies -/
open MeasureTheory ProbabilityTheory Matrix Finset Function Filter Topology
open scoped Matrix.Norms.Frobenius ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.Nearby.Shared.Copies
open Green SingularValues Resolvent MicroLaw MicroLaw.Drift MicroLaw.Replace MicroLaw.Replace.Decor

variable {Γ Λ : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype Λ] [DecidableEq Λ]
  {n : ℕ} {d a s b : ℝ} (o : Λ → Γ) (Z : Γ → Noise)
  {B V : Γ → Matrix Λ Λ ℝ} (hV : ∀ r, B r = (V r)ᵀ * V r)
  (diag : ∀ r i, B r i i = b) (hb : 0 ≤ b) (hs : b ≤ s)

/-- The same law as in the derivative, including at a singular initial covariance. -/
theorem mean_eq (hd : 0 < d) (ha : 0 < a) (hn : 0 < n) (z : Λ → ℂ)
    {φ : Space Λ (Fin n) → ℝ} (hφ : Measurable φ) {K : ℝ} (hK : ∀ Q, |φ Q| ≤ K) :
    mean o Z (atTime o hV diag hb hs) d a s z n φ =
      sharedEv o d a z Z n (initial o Z n V) b s φ := by
  let P := atTime o hV diag hb hs
  let F (X : JointSample Γ (ref Λ Z) n) := φ (matrices o Z P d a s z n X.1 X.2)
  have hi : Integrable F (jointLaw d s (ref Λ Z) n) :=
    .of_bound (hφ.comp (matrices_meas o Z P d a s z)).aestronglyMeasurable K (.of_forall fun _ => hK _)
  change (∫ X, F X ∂jointLaw d s (ref Λ Z) n) = _
  rw [integral_prod F hi, matrix_avg]
  unfold sharedEv copyEv
  congr 1
  funext A
  let Y (p : ((Λ × Index Z n) → ℝ) × (Index Z n → ℝ)) :=
    point (Shared.basis o (Fin n) Z) (dir Λ (1/(√d*a)) (1/(√d*a)*(a/√n)))
      (baseQ d a z n + noise (initial o Z n V) p.1) (tilt d s n) (s-b) A p.2
  have cy : Continuous Y := by
    have := noise_continuous (initial o Z n V)
    have := noise_continuous (Shared.basis o (Fin n) Z)
    unfold Y point coins
    fun_prop
  have iy : Integrable (fun p => φ (Y p)) ((std _).prod (std _)) :=
    .of_bound (hφ.comp cy.measurable).aestronglyMeasurable K (.of_forall fun _ => hK _)
  refine (integral_congr_ae (.of_forall fun g => congrArg φ (draw_eq o Z hV diag hb hs hd ha hn z A g))).trans ?_
  exact (integral_pull (std_split (split Z Λ n)) iy.aestronglyMeasurable).trans (integral_prod _ iy)

variable {J : Λ → Type*} [∀ l, Fintype (J l)] [∀ l, DecidableEq (J l)] {η : ∀ l, J l → ℝ}

lemma skew_control (he : ∀ l j, 0 < η l j) :
    Measurable (Shared.skew (n := Fin n) o η Z) ∧ ∃ K, ∀ Q : Space Λ (Fin n), |Shared.skew o η Z Q| ≤ K := by
  choose C hC using fun i j => term_bound (n := Fin n) o he Z i j
  refine ⟨Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    (term_cont o he Z i j).measurable, ∑ i, ∑ j, C i j, fun Q => ?_⟩
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => hC i j Q))

end SparseEdge.Nearby.Shared.Copies
