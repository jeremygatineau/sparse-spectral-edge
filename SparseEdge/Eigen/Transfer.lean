module

public import SparseEdge.Eigen.SplitLimit
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section


/-! # Transfer with auxiliary vectors and selected counts

The common list of offsets may contain repetitions and can mix complex offsets
and arbitrary positive widths. The same auxiliary information is kept throughout.
The estimates on each family are marginal. No product assumption is made.
-/

open MeasureTheory Filter Topology Metric Set SparseEdge.Resolvent
open scoped BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Eigen

variable {ι : Type*} [Fintype ι] {Ω Ω' : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ω' n)]
  {P : ∀ n, Measure (Ω n)} {P' : ∀ n, Measure (Ω' n)}
  [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (P' n)]
  {N N' : ℕ → Type*} [∀ n, Fintype (N n)] [∀ n, DecidableEq (N n)] [∀ n, Fintype (N' n)] [∀ n, DecidableEq (N' n)]
  {Q : ∀ n, ι → Ω n → Matrix (N n) (N n) ℂ} {Q' : ∀ n, ι → Ω' n → Matrix (N' n) (N' n) ℂ}
  {l l' : ℕ → ι → ℂ} {H : ∀ n, Ω n → ℝ} {H' : ∀ n, Ω' n → ℝ} {W : ∀ n, ι → Ω n → ℝ} {W' : ∀ n, ι → Ω' n → ℝ}
  {z : ι → ℂ} {t t' : ℕ → ℂ} {a a' : ℕ → ι → ℂ}
  {J : Type*} [Fintype J] {X : ∀ n, Ω n → J → ℝ} {X' : ∀ n, Ω' n → J → ℝ}

/-- The vector of all counts for a list. -/
def counts {A : Type} (w : A → ℂ) (κ : A → ℝ)
    (Q : ∀ n, ι → Ω n → Matrix (N n) (N n) ℂ) (l : ℕ → ι → ℂ)
    (n : ℕ) (ω : Ω n) (q : ι × A) := reg (κ q.2) (pencil (Q n q.1 ω) (l n q.1) (w q.2))

private lemma upgrade {K : Type*} [Fintype K] {Y : ∀ n, Ω n → K → ℝ} {Y' : ∀ n, Ω' n → K → ℝ}
    (mX : ∀ n, Measurable (X n)) (mX' : ∀ n, Measurable (X' n))
    (mY : ∀ n, Measurable (Y n)) (mY' : ∀ n, Measurable (Y' n))
    (tX : ∀ j, BoundedInLaw P fun n ω => X n ω j) (tX' : ∀ j, BoundedInLaw P' fun n ω => X' n ω j)
    (tY : ∀ j, BoundedInLaw P fun n ω => Y n ω j) (tY' : ∀ j, BoundedInLaw P' fun n ω => Y' n ω j)
    (same : ∀ F : (J → ℝ) × (K → ℝ) →ᵇ ℝ, ∀ L, LipschitzWith L F → Tendsto (fun n =>
      ∫ ω, F (X n ω, Y n ω) ∂P n-∫ ω, F (X' n ω, Y' n ω) ∂P' n) atTop (𝓝 0))
    (G : (J → ℝ) × (K → ℝ) →ᵇ ℝ) : Tendsto (fun n =>
      ∫ ω, G (X n ω, Y n ω) ∂P n-∫ ω, G (X' n ω, Y' n ω) ∂P' n) atTop (𝓝 0) := by
  let join (p : (J → ℝ) × (K → ℝ)) : J ⊕ K → ℝ := Sum.elim p.1 p.2
  have lip : LipschitzWith 1 join := LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one, one_mul, Prod.dist_eq]
    refine (dist_pi_le_iff (by positivity)).2 ?_
    rintro (i | i)
    · exact (dist_le_pi_dist x.1 y.1 i).trans (le_max_left _ _)
    · exact (dist_le_pi_dist x.2 y.2 i).trans (le_max_right _ _)
  let Φ : C(ℝ × (J ⊕ K → ℝ), (J → ℝ) × (K → ℝ)) :=
    ⟨fun p => (fun j => p.2 (.inl j), fun k => p.2 (.inr k)), by fun_prop⟩
  refine joint_tests (H := fun _ _ => 0) (H' := fun _ _ => 0)
    (X := fun n ω => join (X n ω, Y n ω)) (X' := fun n ω => join (X' n ω, Y' n ω))
    (fun _ => measurable_const) (fun _ => measurable_const)
    (fun n => lip.continuous.measurable.comp ((mX n).prodMk (mY n)))
    (fun n => lip.continuous.measurable.comp ((mX' n).prodMk (mY' n)))
    (fun ε hε => ⟨0, by simp [hε.le]⟩) (fun ε hε => ⟨0, by simp [hε.le]⟩)
    (by rintro (i|i); exact tX i; exact tY i) (by rintro (i|i); exact tX' i; exact tY' i) ?_ (G.compContinuous Φ)
  intro F hf cf τ
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) cf hf (by simp)
  obtain ⟨B,hB⟩ := cf.exists_bound_of_continuous hf.continuous
  let T := BoundedContinuousFunction.ofNormedAddCommGroup (F ∘ join)
    (hf.continuous.comp lip.continuous) B (fun _ => hB _)
  have h := (Complex.continuous_ofReal.tendsto _).comp (same T _ (hL.comp lip))
  simpa [Function.comp_def, T, Complex.ofReal_sub, ← integral_complex_ofReal] using h

theorem compareCounts_of_lipschitz (h : SplitInput P Q l H W z t a)
    (h' : SplitInput P' Q' l' H' W' z t' a')
    (mX : ∀ n, Measurable (X n)) (mX' : ∀ n, Measurable (X' n))
    (tX : ∀ j, BoundedInLaw P fun n ω => X n ω j) (tX' : ∀ j, BoundedInLaw P' fun n ω => X' n ω j)
    (same : ∀ {A : Type} [Fintype A] (w : A → ℂ) (κ : A → ℝ), (∀ i, 0 < κ i) →
      ∀ F : (J → ℝ) × (ι × A → ℝ) →ᵇ ℝ, ∀ L, LipschitzWith L F → Tendsto (fun n =>
        ∫ ω, F (X n ω, counts w κ Q l n ω) ∂P n-
        ∫ ω, F (X' n ω, counts w κ Q' l' n ω) ∂P' n) atTop (𝓝 0)) :
    CompareCounts P P' Q Q' l l' X X' := by
  intro A _ w κ hκ G
  exact upgrade mX mX' (h.measurable_counts w κ) (h'.measurable_counts w κ) tX tX'
    (fun q => h.tight_count q.1 (w q.2) (hκ q.2))
    (fun q => h'.tight_count q.1 (w q.2) (hκ q.2)) (same w κ hκ) G

/-- Retain any finite list of counts jointly with all the zeros and the auxiliary vector. -/
theorem zeros_and_counts (h : SplitInput P Q l H W z t a)
    (h' : SplitInput P' Q' l' H' W' z t' a')
    (mX : ∀ n, Measurable (X n)) (mX' : ∀ n, Measurable (X' n))
    (same : CompareCounts P P' Q Q' l l' X X') {A : Type} [Fintype A]
    (w : A → ℂ) (κ : A → ℝ) (hκ : ∀ i, 0 < κ i)
    {m : ℕ} (r : Fin m → ι) (f : Fin m → ℂ → ℝ) (tf : ∀ i, Test (f i))
    (F : ((J → ℝ) × (ι × A → ℝ)) × (Fin m → ℝ) →ᵇ ℝ) {L : NNReal} (hF : LipschitzWith L F) :
    Tendsto (fun n => ∫ ω, F ((X n ω, counts w κ Q l n ω),
      fun i => ((pencilZeros (Q n (r i) ω) (l n (r i))).map (f i)).sum) ∂P n-
      ∫ ω, F ((X' n ω, counts w κ Q' l' n ω),
        fun i => ((pencilZeros (Q' n (r i) ω) (l' n (r i))).map (f i)).sum) ∂P' n) atTop (𝓝 0) := by
  refine zeros_same_aux (X := fun n ω => (X n ω, counts w κ Q l n ω))
    (X' := fun n ω => (X' n ω, counts w κ Q' l' n ω))
    (fun n => (mX n).prodMk (h.measurable_counts w κ n))
    (fun n => (mX' n).prodMk (h'.measurable_counts w κ n)) h h' ?_ r f tf F hF
  intro B _ v s hs G
  let Φ : C((J → ℝ) × (ι × (A ⊕ B) → ℝ), ((J → ℝ) × (ι × A → ℝ)) × (ι × B → ℝ)) :=
    ⟨fun x => ((x.1, fun i => x.2 (i.1,.inl i.2)), fun i => x.2 (i.1,.inr i.2)), by fun_prop⟩
  exact same (Sum.elim w v) (Sum.elim κ s) (by rintro (i|i); exact hκ i; exact hs i) (G.compContinuous Φ)

end SparseEdge.Eigen
