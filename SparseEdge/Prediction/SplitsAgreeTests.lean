module

public import SparseEdge.Prediction.SplitsTreeReplace

@[expose] public section


/-! # Tests which decide the agreement of joint counts

If the counts and the auxiliary numbers of two families are tight, then smooth tests with compact support decide whether
their joint laws agree (`agreement_of_smooth`). For several copies a product of tests, one for each copy, is such a test
(`prodTest`). -/
open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Prediction
open Eigen

variable {ι I : Type} [Fintype ι]

/-- A product of tests, one for each copy. -/
def prodTest (G : ι → (I → ℝ) → ℝ) (y : ι × I → ℝ) : ℝ := ∏ i, G i fun q => y (i, q)

lemma prodTest_smooth [Fintype I] {G : ι → (I → ℝ) → ℝ} (hG : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (G i) ∧ HasCompactSupport (G i)) :
    ContDiff ℝ (⊤ : ℕ∞) (prodTest G) ∧ HasCompactSupport (prodTest G) := by
  classical
  refine ⟨contDiff_prod fun i _ => (hG i).1.comp (by fun_prop), ?_⟩
  rcases isEmpty_or_nonempty I with e | e
  · exact HasCompactSupport.of_compactSpace _
  · exact support_reindex (A := Labels Unit ι I) (B := ι × I)
      ⟨fun l => (l.1.2, l.2), fun q => (((), q.1), q.2), fun _ => rfl, fun _ => rfl⟩
      (copies_test (Γ := Unit) (f := fun i y => G i fun q => y ((), q)) (fun i => (hG i).1.comp (by fun_prop))
        fun i => support_reindex (Equiv.punitProd I).symm (hG i).2).2

section smooth
variable {Γ J : Type*} [Fintype Γ] [Fintype J]
  {Ω Ω' : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ω' n)]
  {P : ∀ n, Measure (Ω n)} {P' : ∀ n, Measure (Ω' n)}
  [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (P' n)]
  {D D' : ℕ → ℕ} {Q : ∀ n, Γ → Ω n → Matrix (Fin (D n)) (Fin (D n)) ℂ}
  {Q' : ∀ n, Γ → Ω' n → Matrix (Fin (D' n)) (Fin (D' n)) ℂ}
  {l l' : ℕ → Γ → ℂ} {X : ∀ n, Ω n → J → ℝ} {X' : ∀ n, Ω' n → J → ℝ}

omit [Fintype Γ] [Fintype J] [∀ n, IsProbabilityMeasure (P n)] in
private lemma measurable_joint (mX : ∀ n, Measurable (X n)) (mQ : ∀ n i, Measurable (Q n i)) {A : Type} {w : A → ℂ}
    {κ : A → ℝ} (hκ : ∀ i, 0 < κ i) (n : ℕ) :
    Measurable fun ω => (Sum.elim (X n ω) (counts w κ Q l n ω) : J ⊕ Γ × A → ℝ) := Measurable.of_eval fun i => by
  rcases i with j | q
  · exact (measurable_pi_apply j).comp (mX n)
  · exact (Pencil.reg_continuous (hκ q.2)).measurable.comp ((mQ n q.1).sub_const _)

/-- **Smooth tests with compact support are enough** for the agreement of the counts, jointly with auxiliary numbers. -/
theorem agreement_of_smooth (mX : ∀ n, Measurable (X n)) (mX' : ∀ n, Measurable (X' n))
    (mQ : ∀ n i, Measurable (Q n i)) (mQ' : ∀ n i, Measurable (Q' n i))
    (tX : ∀ j, BoundedInLaw P fun n ω => X n ω j) (tX' : ∀ j, BoundedInLaw P' fun n ω => X' n ω j)
    (tQ : ∀ i w κ, 0 < κ → BoundedInLaw P fun n ω => Resolvent.reg κ (pencil (Q n i ω) (l n i) w))
    (tQ' : ∀ i w κ, 0 < κ → BoundedInLaw P' fun n ω => Resolvent.reg κ (pencil (Q' n i ω) (l' n i) w))
    (same : ∀ {A : Type} [Fintype A] (w : A → ℂ) (κ : A → ℝ), (∀ i, 0 < κ i) → ∀ F : (J ⊕ Γ × A → ℝ) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) F → HasCompactSupport F → Tendsto (fun n =>
        ∫ ω, F (Sum.elim (X n ω) (counts w κ Q l n ω)) ∂P n-
        ∫ ω, F (Sum.elim (X' n ω) (counts w κ Q' l' n ω)) ∂P' n) atTop (𝓝 0)) :
    Bulk.EdgeFamily.Agreement P P' Q Q' l l' X X' := by
  intro A _ w κ hκ F _ _
  let Φ : C(ℝ × (J ⊕ Γ × A → ℝ), (J → ℝ) × (Γ × A → ℝ)) :=
    ⟨fun p => (fun j => p.2 (.inl j), fun k => p.2 (.inr k)), by fun_prop⟩
  refine joint_tests (H := fun _ _ => 0) (H' := fun _ _ => 0) (X := fun n ω => Sum.elim (X n ω) (counts w κ Q l n ω))
    (X' := fun n ω => Sum.elim (X' n ω) (counts w κ Q' l' n ω)) (fun _ => measurable_const) (fun _ => measurable_const)
    (measurable_joint mX mQ hκ) (measurable_joint mX' mQ' hκ)
    (fun ε hε => ⟨0, by simp [hε.le]⟩) (fun ε hε => ⟨0, by simp [hε.le]⟩)
    (by rintro (i | i); exacts [tX i, tQ _ _ _ (hκ _)]) (by rintro (i | i); exacts [tX' i, tQ' _ _ _ (hκ _)]) ?_
    (F.compContinuous Φ)
  intro G hG cG τ
  have h := (Complex.continuous_ofReal.tendsto _).comp (same w κ hκ G hG cG)
  simpa [Function.comp_def, Complex.ofReal_sub, ← integral_complex_ofReal] using h

end smooth

end SparseEdge.Prediction
