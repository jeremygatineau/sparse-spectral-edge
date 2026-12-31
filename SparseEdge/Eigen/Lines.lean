module

public import SparseEdge.Eigen.Transfer
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section


/-! # Cramér–Wold comparison with two auxiliary coordinates

The laws need not converge. Tightness only enters to extract pairs of
weak limits. Equality of the projections identifies their joint law.
-/
open MeasureTheory Filter Topology Set
open scoped NNReal BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Eigen

variable {J : Type*} [Fintype J]
  {Ω Ω' : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ω' n)]
  {P : ∀ n, Measure (Ω n)} {P' : ∀ n, Measure (Ω' n)}
  [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (P' n)]

theorem compare_lines {X : ∀ n, Ω n → Fin 2 → ℝ} {Y : ∀ n, Ω' n → Fin 2 → ℝ}
    {U : ∀ n, Ω n → J → ℝ} {V : ∀ n, Ω' n → J → ℝ}
    (mX : ∀ n, Measurable (X n)) (mY : ∀ n, Measurable (Y n))
    (mU : ∀ n, Measurable (U n)) (mV : ∀ n, Measurable (V n))
    (tX : ∀ j, BoundedInLaw P fun n ω => X n ω j) (tY : ∀ j, BoundedInLaw P' fun n ω => Y n ω j)
    (tU : ∀ j, BoundedInLaw P fun n ω => U n ω j) (tV : ∀ j, BoundedInLaw P' fun n ω => V n ω j)
    (same : ∀ s t : ℝ, ∀ F : ℝ × (J → ℝ) →ᵇ ℝ, ∀ L, LipschitzWith L F → Tendsto (fun n =>
      ∫ ω, F (s*X n ω 0+t*X n ω 1, U n ω) ∂P n-
      ∫ ω, F (s*Y n ω 0+t*Y n ω 1, V n ω) ∂P' n) atTop (𝓝 0))
    (G : (Fin 2 → ℝ) × (J → ℝ) →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, G (X n ω, U n ω) ∂P n-∫ ω, G (Y n ω, V n ω) ∂P' n) atTop (𝓝 0) := by
  classical
  let A n (ω : Ω n) := Sum.elim (X n ω) (U n ω)
  let B n (ω : Ω' n) := Sum.elim (Y n ω) (V n ω)
  have ma (n) : Measurable (A n) := Measurable.of_eval fun i => by
    cases i <;> exact (measurable_pi_apply _).comp (by first | exact mX n | exact mU n)
  have mb (n) : Measurable (B n) := Measurable.of_eval fun i => by
    cases i <;> exact (measurable_pi_apply _).comp (by first | exact mY n | exact mV n)
  have ta := tight_pi (P := P) ma fun i => by cases i; exacts [tX _, tU _]
  have tb := tight_pi (P := P') mb fun i => by cases i; exacts [tY _, tV _]
  let law n : ProbabilityMeasure (Fin 2 ⊕ J → ℝ) := ⟨(P n).map (A n), inferInstance⟩
  let law' n : ProbabilityMeasure (Fin 2 ⊕ J → ℝ) := ⟨(P' n).map (B n), inferInstance⟩
  have ta' : IsTightMeasureSet {((μ : ProbabilityMeasure (Fin 2 ⊕ J → ℝ)) : Measure _) | μ ∈ range law} :=
    ta.subset (by rintro _ ⟨_,⟨n,rfl⟩,rfl⟩; exact ⟨n,rfl⟩)
  have tb' : IsTightMeasureSet {((μ : ProbabilityMeasure (Fin 2 ⊕ J → ℝ)) : Measure _) | μ ∈ range law'} :=
    tb.subset (by rintro _ ⟨_,⟨n,rfl⟩,rfl⟩; exact ⟨n,rfl⟩)
  refine tendsto_iff_ultrafilter _ _ _ |>.2 fun W hW => ?_
  obtain ⟨ρ, -, hρ⟩ := (isCompact_closure_of_isTightMeasureSet ta').ultrafilter_le_nhds (W.map law)
    (le_principal_iff.2 (univ_mem' fun n => subset_closure ⟨n, rfl⟩ : law ⁻¹' closure (range law) ∈ W))
  obtain ⟨σ, -, hσ⟩ := (isCompact_closure_of_isTightMeasureSet tb').ultrafilter_le_nhds (W.map law')
    (le_principal_iff.2 (univ_mem' fun n => subset_closure ⟨n, rfl⟩ : law' ⁻¹' closure (range law') ∈ W))
  have hρ : Tendsto law W (𝓝 ρ) := hρ
  have hσ : Tendsto law' W (𝓝 σ) := hσ
  have eq : (ρ : Measure (Fin 2 ⊕ J → ℝ)) = σ := by
    refine Measure.ext_of_charFunDual (funext fun L => ?_)
    let s := L (Pi.single (.inl 0) 1)
    let t := L (Pi.single (.inl 1) 1)
    let b : ℝ × (J → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x => x.1+∑ j, x.2 j * L (Pi.single (.inr j) 1)
        map_add' := by intros; simp [add_mul, Finset.sum_add_distrib]; ring
        map_smul' := by intros; simp [mul_add, Finset.mul_sum, mul_assoc] }
    have value (x : Fin 2 → ℝ) (u : J → ℝ) : L (Sum.elim x u) = b (s*x 0+t*x 1,u) := by
      have e := LinearMap.pi_apply_eq_sum_univ (L : (Fin 2 ⊕ J → ℝ) →ₗ[ℝ] ℝ) (Sum.elim x u)
      have a (i : Fin 2 ⊕ J) : (fun j => if i = j then (1:ℝ) else 0) = Pi.single i 1 := by
        funext j; simp [Pi.single_apply,eq_comm]
      simp only [ContinuousLinearMap.coe_coe, a, Fintype.sum_sum_type, Fin.sum_univ_two, Sum.elim_inl,
        Sum.elim_inr] at e
      rw [e]
      simp [b,s,t,mul_comm]
    have part (g : ℝ → ℝ) (lg : LipschitzWith 1 g) (bd : ∀ x, |g x| ≤ 1) :
        ∫ x, g (L x) ∂(ρ : Measure _) = ∫ x, g (L x) ∂(σ : Measure _) := by
      let T := BoundedContinuousFunction.ofNormedAddCommGroup (g ∘ L)
        (lg.continuous.comp L.continuous) 1 (fun _ => bd _)
      let F := BoundedContinuousFunction.ofNormedAddCommGroup (g ∘ b)
        (lg.continuous.comp b.toContinuousLinearMap.continuous) 1 (fun _ => bd _)
      have t1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hρ T
      have t2 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hσ T
      refine sub_eq_zero.mp (tendsto_nhds_unique ((t1.sub t2).congr fun n => ?_)
        ((same s t F _ (lg.comp b.toContinuousLinearMap.lipschitzWith)).mono_left hW))
      change (∫ x, T x ∂(P n).map (A n))-(∫ x, T x ∂(P' n).map (B n)) = _
      rw [integral_map (ma n).aemeasurable T.continuous.aestronglyMeasurable,
        integral_map (mb n).aemeasurable T.continuous.aestronglyMeasurable]
      simp [A,B,T,F,Function.comp_def,value]
    have formula (μ : Measure (Fin 2 ⊕ J → ℝ)) [IsProbabilityMeasure μ] :
        charFunDual μ L = (∫ x, Real.cos (L x) ∂μ : ℝ) + (∫ x, Real.sin (L x) ∂μ : ℝ)*Complex.I := by
      rw [charFunDual_apply]
      have int (g : ℝ → ℝ) (cg : Continuous g) (bd : ∀ t, |g t| ≤ 1) :
          Integrable (fun x => (g (L x) : ℂ)) μ :=
        .of_bound (by fun_prop) 1 (.of_forall fun x => by simpa using bd (L x))
      simp_rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      rw [integral_add (int _ Real.continuous_cos Real.abs_cos_le_one)
        ((int _ Real.continuous_sin Real.abs_sin_le_one).mul_const _), integral_mul_const,
        integral_complex_ofReal,integral_complex_ofReal]
    rw [formula,formula,part _ Real.lipschitzWith_cos Real.abs_cos_le_one,
      part _ Real.lipschitzWith_sin Real.abs_sin_le_one]
  let G' := G.compContinuous (⟨fun x : Fin 2 ⊕ J → ℝ => (fun i => x (.inl i), fun i => x (.inr i)), by fun_prop⟩)
  have m := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hρ G').sub
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hσ G')
  rw [eq,sub_self] at m
  exact m.congr fun n => congr_arg₂ (· - ·)
    (integral_map (ma n).aemeasurable G'.continuous.aestronglyMeasurable)
    (integral_map (mb n).aemeasurable G'.continuous.aestronglyMeasurable)

end SparseEdge.Eigen
