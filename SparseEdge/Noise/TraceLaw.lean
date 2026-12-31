module

public import SparseEdge.Noise.TraceBudget

@[expose] public section


/-! # The uniform trace law for the tilted matrix with Gaussian noise

Averaging the conditional bound over the minor and all vertices
cancels the exchangeable test. This gives the signed exchange,
the two-width estimate, and the trace law by the chain of widths. -/
noncomputable section
open MeasureTheory Matrix Finset Real Filter
open scoped NNReal ComplexConjugate
namespace SparseEdge.TraceLaw.Noisy
open MicroLaw MicroLaw.Drift MicroLaw.Signed MicroLaw.Signed.NoisyClose Green Green.Micro Resolvent SingularValues
variable {n : ℕ} {d : ℝ≥0} {L a T O : ℝ} {S : Trial d n L} {f ψ : ℝ → ℝ}

namespace Trial

lemma Tests.budget_mean (_E : S.Tests a T f ψ) (H : S.Wide) :
    Integrable (S.budget a T) S.μ ∧
    (∫ M, S.budget a T M ∂S.μ) ≤ S.θ*(10^6*a*(1+∫ M in S.good, S.localMoment S.sq T M ∂S.μ)+21) := by
  have i : Avg S.μ (S.good.indicator (S.localMoment S.sq T))
      (∫ M in S.good, S.localMoment S.sq T M ∂S.μ) :=
    ⟨(integrable_indicator_iff S.good_meas).2 (S.finite T),integral_indicator S.good_meas⟩
  have m : MeasurableSet S.tameᶜ :=
    (measurableSet_le S.B₀_measurable measurable_const).compl
  have j : Avg S.μ (S.tameᶜ.indicator 1) (S.μ.real S.tameᶜ) :=
    ⟨(integrable_const _).indicator m,integral_indicator_one m⟩
  have t := (((((Avg.const _ 1).add i).mul (10^6*a)).add (.const _ 20)).add (j.mul (8*L^10))).mul S.θ
  refine ⟨t.i,t.eq.trans_le ?_⟩
  have h : S.μ.real S.tameᶜ ≤ 1/L^100 := by
    simpa only [tame,Set.compl_ofPred,not_le] using H.bound
  have l := S.L1
  have p : 8*L^10*S.μ.real S.tameᶜ ≤ 1 := (mul_le_mul_of_nonneg_left h (by positivity)).trans (by scale)
  exact mul_le_mul_of_nonneg_left (by linarith) S.θ_pos.le

lemma Tests.paid_mean (E : S.Tests a T f ψ) (k : Fin (n+1)) :
    Integrable (S.paidOuter f ψ k) S.prob ∧ (∫ x, S.paidOuter f ψ k x ∂S.prob) ≤
      (∫ x, S.outer f ψ k x ∂S.prob)+S.θ := by
  have i : Avg S.prob ((S.bad k).indicator 1) (S.prob.real (S.bad k)) :=
    ⟨(integrable_const _).indicator (S.bad_meas k),integral_indicator_one (S.bad_meas k)⟩
  have t := (Avg.mk (E.outer_integrable k) rfl).add (i.mul (L^12/S.r^2))
  refine ⟨t.i,t.eq.trans_le (add_le_add le_rfl ?_)⟩
  exact (mul_le_mul_of_nonneg_left (S.site_bad k) (by positivity)).trans E.small_costs.2.2

lemma Tests.one_site (E : S.Tests a T f ψ) (hmom : momC 2 + momC 100 ≤ L) (H : S.Wide)
    (w : Draw n S.F → ℝ) (iw : IntegrableOn w S.good S.μ)
    (hw : ∀ M ∈ S.good, w M ≤ S.term f ψ M-2/L*S.load f ψ M) (k : Fin (n+1)) :
    ∫ M in S.good, w M ∂S.μ ≤
      (∫ x, S.outer f ψ k x ∂S.prob)+S.θ*(10^6*a*(1+∫ M in S.good, S.localMoment S.sq T M ∂S.μ)+100) := by
  obtain ⟨i,p⟩ := E.paid_mean k
  obtain ⟨j,b⟩ := E.budget_mean H
  let g := fun z : Pieces n S.F => S.paidOuter f ψ k (assemble S.F k z)
  have mp : MeasurePreserving (assemble S.F k) (S.μ.prod S.ρ) S.prob := assemble_law _ _ _
  have ig : Integrable g (S.μ.prod S.ρ) := (mp.integrable_comp i.aestronglyMeasurable).2 i
  have eq : ∫ M, ∫ y, g (M,y) ∂S.ρ ∂S.μ = ∫ x, S.paidOuter f ψ k x ∂S.prob :=
    (integral_prod _ ig).symm.trans (integral_preserved mp i.aestronglyMeasurable)
  have h : ∫ M in S.good, w M ∂S.μ ≤ (∫ M, ∫ y, g (M,y) ∂S.ρ ∂S.μ)+(∫ M, S.budget a T M ∂S.μ) := by
    rw [← integral_indicator S.good_meas, ← integral_add ig.integral_prod_left j]
    refine integral_mono_ae ((integrable_indicator_iff S.good_meas).2 iw) (ig.integral_prod_left.add j) ?_
    filter_upwards [ig.prod_right_ae] with M hi using E.all_minors hmom H k w hw M hi
  rw [eq] at h
  linarith only [h,b,p,S.θ_pos]

/-- Exchange the vertex with its minor, summing over every possible deleted label. -/
theorem exchange (S : Trial d n L) (hmom : momC 2 + momC 100 ≤ L) (H : S.Wide) : S.Exchange := by
  intro a T f ψ E w iw hw
  have h := sum_le_sum (s := univ) fun k _ => E.one_site hmom H w iw hw k
  rw [sum_add_distrib, ← integral_finsetSum _ fun k _ => E.outer_integrable k] at h
  simp only [outer_sum,integral_zero,zero_add,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  exact le_of_mul_le_mul_left h (size_pos n)

end Trial

/-- The noisy two-width proposition at any positive separation exponent. -/
theorem trace_step_at (hd : 1 < (d:ℝ)) (O : ℝ) {α : ℝ} (ha : 0 < α) : StepAt d O α :=
  step_at_of_balance hd (fun S m h => ⟨S.sq,Trial.Exchange.balance (S := S) (S.exchange m h)⟩) ha

/-- The noisy two-width proposition with separation exponent 1/1000. -/
theorem trace_step (hd : 1 < (d:ℝ)) (O : ℝ) : Step d O :=
  trace_step_at hd O (by norm_num)

/-- **The noisy trace law**, uniformly in the tilt, strength and field of the noise,
the spectral shift and all admissible widths, including negative drift. -/
theorem trace_law (hd : 1 < (d:ℝ)) (O : ℝ) : Sharp d O :=
  sharp_of_step hd (trace_step hd O)

end SparseEdge.TraceLaw.Noisy
