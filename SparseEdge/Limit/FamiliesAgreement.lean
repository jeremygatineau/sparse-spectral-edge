module

public import SparseEdge.Limit.EdgeWindow
public import SparseEdge.Limit.WindowTransfer

@[expose] public section


/-! # Deriving the marginal requirements of the marked comparison

All estimates use the prescribed one-window laws. Agreement on bounded
Lipschitz count tests implies the smooth scalar comparison needed to
obtain the model estimates. The same agreement then transports a simple
zero limit to the other side. -/
open MeasureTheory ProbabilityTheory Filter Topology Metric
open scoped NNReal BoundedContinuousFunction ComplexConjugate
noncomputable section
namespace SparseEdge.Limit.EdgeWindow
open Eigen Assembly WindowPencil

variable {Γ J : Type*} [Fintype Γ] [Fintype J]
  {Ω Ω' : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ω' n)]
  {P : ∀ n, Measure (Ω n)} {P' : ∀ n, Measure (Ω' n)}
  [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (P' n)]
  {d d' : ℕ → ℕ} {Q : ∀ n, Γ → Ω n → Matrix (Fin (d n)) (Fin (d n)) ℂ}
  {Q' : ∀ n, Γ → Ω' n → Matrix (Fin (d' n)) (Fin (d' n)) ℂ}
  {l l' : ℕ → Γ → ℂ} {H : ∀ n, Ω n → ℝ} {H' : ∀ n, Ω' n → ℝ} {W : ∀ n, Γ → Ω n → ℝ}
  {W' : ∀ n, Γ → Ω' n → ℝ} {z : Γ → ℂ} {t t' : ℕ → ℂ} {a a' : ℕ → Γ → ℂ}
  {X : ∀ n, Ω n → J → ℝ} {X' : ∀ n, Ω' n → J → ℝ}
  {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν] {E : Ξ → Measure ℂ}

omit [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (P' n)] in
lemma same_counts_zero
    (same : ∀ {A : Type} [Fintype A] (w : A → ℂ) (κ : A → ℝ), (∀ i, 0 < κ i) →
      ∀ F : (J → ℝ) × (Γ × A → ℝ) →ᵇ ℝ, ∀ L, LipschitzWith L F → Tendsto (fun n =>
        ∫ ω, F (X n ω, counts w κ Q l n ω) ∂P n-
        ∫ ω, F (X' n ω, counts w κ Q' l' n ω) ∂P' n) atTop (𝓝 0)) :
    SameCounts P P' Q Q' l l' (fun _ _ => 0) (fun _ _ => 0) := by
  intro k w κ hκ _ F hf cf τ
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) cf hf (by simp)
  obtain ⟨B,b⟩ := cf.exists_bound_of_continuous hf.continuous
  let T := BoundedContinuousFunction.ofNormedAddCommGroup (F ∘ (Prod.snd (α := J → ℝ)))
    (hf.continuous.comp continuous_snd) B (fun x => b x.2)
  have h := (Complex.continuous_ofReal.tendsto _).comp (same w κ hκ T _ (hL.comp LipschitzWith.prod_snd))
  simpa [Function.comp_def,T,Complex.ofReal_sub,← integral_complex_ofReal] using! h

lemma TestLimit.pull {Z : ∀ n, Ω n → Multiset ℂ} (h : TestLimit Z P ν E)
    {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) {G : ∀ n, Ω' n → Ω (s n)}
    (hg : ∀ n, MeasurePreserving (G n) (P' n) (P (s n))) :
    TestLimit (fun n ω => Z (s n) (G n ω)) P' ν E := by
  intro k f tf
  have t := h f tf
  let V (n) (x : Ω n) (j : Fin k) := statistic (f j) (Z n x)
  have m (n) : AEMeasurable (V (s n) ∘ G n) (P' n) :=
    (t.forall_aemeasurable _).comp_quasiMeasurePreserving (hg n).quasiMeasurePreserving
  refine ⟨m,t.aemeasurable_limit,(t.tendsto.comp hs).congr fun n => Subtype.ext ?_⟩
  change (P (s n)).map (V (s n)) = (P' n).map (V (s n) ∘ G n)
  have ma : AEMeasurable (V (s n)) ((P' n).map (G n)) := by
    rw [(hg n).map_eq]; exact t.forall_aemeasurable _
  rw [← AEMeasurable.map_map_of_aemeasurable ma (hg n).measurable.aemeasurable,(hg n).map_eq]

variable (h : SplitInput P Q l H W z t a) (h' : SplitInput P' Q' l' H' W' z t' a')
  (mX : ∀ n, Measurable (X n)) (mX' : ∀ n, Measurable (X' n))
  (same : CompareCounts P P' Q Q' l l' X X') (i : Γ)
  (lim : TestLimit (fun n ω => pencilZeros (Q n i ω) (l n i)) P ν E)
include h h' mX mX' same lim

lemma compared_limit :
    TestLimit (fun n ω => pencilZeros (Q' n i ω) (l' n i)) P' ν E := by
  intro k f tf
  have graph := lim f tf
  let Y (n) (ω : Ω' n) (j : Fin k) := statistic (f j) (pencilZeros (Q' n i ω) (l' n i))
  have my (n) : Measurable (Y n) := Measurable.of_eval fun j =>
    measurable_roots (h'.measurable_pencil n i) (measurable_const (a := l' n i)) _ (tf j)
  refine ⟨fun n => (my n).aemeasurable,graph.aemeasurable_limit,
    tendsto_iff_forall_lipschitz_integral_tendsto.2 ?_⟩
  rintro F ⟨C,hC⟩ ⟨L,hL⟩
  let G : (J → ℝ) × (Fin k → ℝ) →ᵇ ℝ := ⟨⟨fun x => F x.2,hL.continuous.comp continuous_snd⟩,
    C,fun x y => hC x.2 y.2⟩
  have merge := zeros_same_aux mX mX' h h' same (fun _ => i) f tf G
    (hL.comp (LipschitzWith.prod_snd (α := J → ℝ) (β := Fin k → ℝ)))
  have u := tendsto_iff_forall_lipschitz_integral_tendsto.1 graph.tendsto F ⟨C,hC⟩ ⟨L,hL⟩
  have b := u.sub merge
  rw [sub_zero] at b
  refine b.congr fun n => ?_
  simp only [ProbabilityMeasure.coe_mk]
  rw [integral_map (graph.forall_aemeasurable n) hL.continuous.aestronglyMeasurable,
    integral_map (my n).aemeasurable hL.continuous.aestronglyMeasurable]
  exact sub_sub_cancel _ _

theorem matched_coordinate (finite : ∀ x, IsLocallyFiniteMeasure (E x))
    (simple : ∀ᵐ x ∂ν, ∀ z, E x {z} ≤ 1)
    {R : ℝ} (hr : 0 < R) (clear : ∀ᵐ x ∂ν, E x (sphere 0 R) = 0)
    (g : MarkFamily) (cg : ∀ k, Continuous (g k)) (sym : SymmetricMarks g) :
    MarkedCoordinate P P' (Probe.record Q l X) (Probe.record Q' l' X')
      (fun x => markedTest g R (x.2 i)) := by
  have other : TestLimit (fun n ω => pencilZeros (Q' n i ω) (l' n i)) P' ν E := compared_limit h h' mX mX' same i lim
  exact .marks i R g cg sym
    (probable h i hr fun _ he => separation lim finite simple hr clear he)
    (probable h' i hr fun _ he => separation other finite simple hr clear he)

end SparseEdge.Limit.EdgeWindow
