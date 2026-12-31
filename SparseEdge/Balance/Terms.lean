module

public import SparseEdge.Balance.Exchange
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The terms of the balance, to order ν³/T

Each term of `Bounds.expansion` is replaced by a function of the minor, up to a `Small` function:

* `zeroth_small`: the zeroth-order factor is ν³√k_α times the cubic drift; the cube comes from `product`;
* `coordinate_small`: the increment of coordinate β contributes (C_α-B_α)Θ_β/k_β, the covariance functional;
* `triple_small`: (C_α-B_α)A_βC_β has the mean 1/(d-1)·B_αB_β², which is the value of the covariance.

The proofs decompose a function into fields of `Moments`, multiplied by ratios of the minor. -/
noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate
namespace SparseEdge.MicroLaw.Balance
open Drift

variable {Ω ι : Type*} [Fintype ι] [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {m : Vertex Ω ι} {z : ι → ℂ} {k o : ι → ℝ} {half : ι → ι}
  {prim : ι → Prop} {T ν M d : ℝ} {F : Pt ι → ℂ} {L ε : ℝ} {f : Ω → ℝ}

namespace Bounds
variable (h : Bounds P m z k o half prim T ν M d)
include h

/-- A pointwise bound on the good samples. -/
lemma ex_le (hF : ∀ p, ‖F p‖ ≤ L) {u : Ω → ℝ} (u0 : ∀ ω, 0 ≤ u ω) (hf : ∀ ω, m.g ω = 1 → |f ω| ≤ u ω) :
    ‖ex P m F f‖ ≤ L*∫ ω, u ω ∂P := by
  rw [← integral_const_mul]
  refine FiniteMean.norm_le fun ω => ?_
  have L0 := (norm_nonneg _).trans (hF (m.y ω))
  rcases h.g01 ω with g|g <;> rw [g]
  · simpa using mul_nonneg L0 (u0 ω)
  · rw [one_mul]; size [hF _, (Complex.norm_real _).trans_le (hf ω g)]; exact le_rfl

/-- A function which is at most ε on the good samples is small. -/
lemma small_of_le (e : 0 ≤ ε) (hf : ∀ ω, m.g ω = 1 → |f ω| ≤ ε) : Small P m T f ε := fun F L hF => by
  simpa using h.ex_le hF.val (fun _ => e) hf

/-- Multiplication by a trace of the minor gains a factor ν. -/
lemma mul_trace (H : Small P m T f ε) (α : ι) : Small P m T (fun ω => m.B α ω*f ω) (10*ν*ε) := by
  have p := h.pos
  refine ((H.mul_rt h.T1 α).smul (c := ν*√(k α)) (ε' := 2*ν) ?_).congr (fun ω _ => ?_) (le_of_eq (by ring))
  · rw [abs_of_nonneg (by positivity)]; nlinarith [(h.sqrtk α).2.1]
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [h.minor_trace]; ring

/-- The conditional means of C and AC, to leading order. -/
lemma pair_small (β γ : ι) : Small P m T (fun ω => m.C γ ω-m.B γ ω) (9*(M*(ν^2/T))) ∧
    Small P m T (fun ω => m.A β ω*m.C γ ω-m.B β ω*m.B γ ω) (91*(M*(ν^3/T))) := by
  obtain ⟨p, t, s, M1, -⟩ := h.facts
  have a : Small P m T (fun ω => m.C γ ω-m.B γ ω) (9*(M*(ν^2/T))) := by
    have w1 : M*(ν^3/T) ≤ M*(ν^2/T) := by scale
    have w2 : T*ν^3 ≤ M*(ν^2/T) := by scale
    refine ((h.mean γ).add (h.small_of_le (f := fun ω => T*ν^3*√(k γ)*(1-rt T (m.y ω) γ)) (ε := 8*(T*ν^3))
      (by positivity) fun ω g => ?_)).congr (fun ω _ => ?_) (by linarith)
    · obtain ⟨r1, r2⟩ := h.big ω g γ
      have r3 : |1-rt T (m.y ω) γ| ≤ 4 := abs_le.mpr ⟨by linarith, by linarith⟩
      size [(abs_of_nonneg (Real.sqrt_nonneg _)).trans_le (h.sqrtk γ).2.1]
      exact le_of_eq (by ring)
    · simp only [Pi.add_apply]; rw [h.minor_trace]; ring
  refine ⟨a, ((h.indep₁ β γ).add (h.mul_trace a β)).congr (fun ω _ => ?_) (le_of_eq (by ring))⟩
  simp only [Pi.add_apply]; ring

/-- The product of three resolvent entries. -/
lemma triple_small (α β γ : ι) : Small P m T
    (fun ω => m.A β ω*(m.C α ω*m.C γ ω)-d/(d-1)*(m.B β ω*(m.B α ω*m.B γ ω))) (6001*(M^6*(ν^3/T))) := by
  obtain ⟨p, t, s, M1, -⟩ := h.facts
  have w : M*(ν^4/T) ≤ M^6*(ν^3/T) := by scale
  refine ((h.indep₂ α β γ).add (h.mul_trace (h.product α γ) β)).congr (fun ω _ => ?_) ?_
  · simp only [Pi.add_apply]; ring
  · linarith [show 10*ν*(600*(M^6*(ν^2/T))) = 6000*(M^6*(ν^3/T)) by ring]

/-- **The cubic.** -/
lemma zeroth_small (α : ι) : Small P m T
    (fun ω => zeroth m z k T ν α ω-ν^3*√(k α)*cubic T (o α) (d/(d-1)*k α) ((m.y ω).1 α)) (6100*(M^6*(ν^3/T))) := by
  obtain ⟨p, t, s, M1, -⟩ := h.facts
  obtain ⟨-, q0, q1, o1, q2, q3⟩ := h.unit α
  obtain ⟨κ0, κ1⟩ := h.coef α
  have s2 := (h.sqrtk α).2.2
  have w1 : M*(ν^3/T) ≤ M^6*(ν^3/T) := by scale
  have w2 : M^4*ν^5 ≤ M^6*(ν^3/T) := by scale
  have w3 : M*ν^2*(9*(M*(ν^2/T))) ≤ 9*(M^6*(ν^3/T)) := by scale
  have w4 : 8/3*(ν/T)*(M*(ν^2/T)) ≤ M^6*(ν^3/T) := by scale
  unfold zeroth
  set q := 1/‖z α‖^2
  set κ := ν/(√(k α)*T)
  have rest := h.small_of_le (f := fun ω => m.C α ω*(q-1+o α*ν^2)-(q-1)*(q+1)*(m.A α ω*m.C α ω*m.C α ω))
    (ε := 7*(M^4*ν^5)) (by positivity) fun ω g => by
      obtain ⟨P0, P1, -, C1, -⟩ := h.products g α
      have q4 : |q+1| ≤ 7/3 := abs_le.mpr ⟨by linarith, by linarith⟩
      size [(abs_of_nonneg P0).trans_le P1]
      have : M^3*ν^5 ≤ M^4*ν^5 := by scale [p, M1]
      linarith [show 0 ≤ M^4*ν^5 by positivity]
  have c3 : |o α*ν^2| ≤ M*ν^2 := by size; exact le_rfl
  have c4 : |2*q^2| ≤ 4 := by rw [abs_of_nonneg (by positivity)]; nlinarith
  have c7 : |κ*q| ≤ 8/3*(ν/T) := by size [(abs_of_pos κ0).trans_le κ1, (abs_of_pos q0).trans_le q1]; linarith
  have K : 0 ≤ M^6*(ν^3/T) := by positivity
  refine ((((((h.mean α).add rest).sub ((h.pair_small α α).1.smul c3)).add ((h.lin₂ α α).smul c4)).sub
    (h.triple_small α α α)).add ((h.lin₀ α).smul c7)).congr (fun ω _ => ?_) (by linarith)
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [h.minor_trace α ω, show cubic T (o α) (d/(d-1)*k α) ((m.y ω).1 α) =
    T-(T+o α)*rt T (m.y ω) α-d/(d-1)*k α*rt T (m.y ω) α^3 from rfl]
  linear_combination -(d/(d-1)*ν^3*√(k α)*rt T (m.y ω) α^3)*s2

/-- **The covariance functional** appears in the increment of coordinate β. -/
lemma coordinate_small (α β : ι) : Small P m T
    (fun ω => ((m.x ω).1 β-(m.y ω).1 β)*(m.C α ω-m.B α ω)-(m.C α ω-m.B α ω)*m.Θ β ω/k β) (2000*(M^6*(ν^3/T))) := by
  obtain ⟨p, t, s, M1, -⟩ := h.facts
  obtain ⟨-, q0, q1, -⟩ := h.unit β
  have kb := (h.width β).1
  have w1 : M*(ν^3/T) ≤ M^6*(ν^3/T) := by scale
  let δ (ω : Ω) := (m.x ω).1 β-(m.y ω).1 β-(m.Θ β ω-(conj (z β)*m.v β ω).re*(1/‖z β‖^2))/k β
  have dδ (ω : Ω) : δ ω = (m.x ω).1 β-(m.y ω).1 β-(m.Θ β ω-(conj (z β)*m.v β ω).re*(1/‖z β‖^2))/k β := rfl
  -- the second-order remainder, at regular samples and at samples with large H
  have rest : Small P m T (fun ω => (m.C α ω-m.B α ω)*δ ω) (1960*(M^6*(ν^3/T))) := fun F L hF => by
    have L0 := hF.nonneg
    refine (h.ex_le hF.val (u := fun ω => 480*(M^5*ν)*m.second T ν ω) (fun ω => ?_) fun ω g => ?_).trans ?_
    · have := (h.sizes ω).2.1; positivity
    · obtain ⟨-, E0, -, -, -, -, E1⟩ := h.sizes ω
      have D : |δ ω| ≤ 480*(M^4*m.second T ν ω) := by
        have M4 : 1 ≤ M^4 := one_le_pow₀ M1
        by_cases q : 16*m.H T ω < 1
        · exact ((h.shift_order g q).2 β).trans (by gcongr; norm_num)
        · have r : √(m.H T ω) ≤ 4*m.H T ω := by
            rw [Real.sqrt_le_left (by linarith)]; nlinarith
          have w : M^2*ν^2 ≤ 1/16 := by scale [p, h.fine, M1]
          have kb' : |k β| ≤ 3 := by rw [abs_of_pos (by linarith)]; exact (h.width β).2
          have θ : |(m.Θ β ω-(conj (z β)*m.v β ω).re*(1/‖z β‖^2))/k β| ≤ 1/8+3*√(m.H T ω) := by
            rw [abs_div, abs_of_pos (by linarith : 0 < k β), div_le_iff₀ (by linarith)]
            size [(h.products g β).2.2.1, (h.linear g β).2, (abs_of_pos q0).trans_le q1]
            nlinarith [Real.sqrt_nonneg (m.H T ω)]
          have := Size.sub (h.near β ω) θ
          have : m.second T ν ω ≤ M^4*m.second T ν ω := le_mul_of_one_le_left E0.le M4
          linarith
      size [(h.products g α).2.2.2.2]; exact le_of_eq (by ring)
    · rw [integral_const_mul]
      have := mul_le_mul_of_nonneg_left h.H_int.2.2 (by positivity : 0 ≤ L*(480*(M^5*ν)))
      linarith [show L*(M^5*ν*(M*(ν^2/T))) = L*(M^6*(ν^3/T)) by ring,
        show 0 ≤ L*(M^6*(ν^3/T)) by positivity]
  have c : |1/‖z β‖^2/k β| ≤ 8/3 := by
    rw [abs_of_pos (by positivity), div_le_iff₀ (by linarith)]; linarith
  have K : 0 ≤ M^6*(ν^3/T) := by positivity
  refine (rest.sub (((h.lin₁ α β).sub (h.mul_trace (h.lin₀ β) α)).smul c)).congr (fun ω _ => ?_) ?_
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dδ]; ring
  · linarith [show 10*ν*(M*(ν^2/T)) = 10*(M*(ν^3/T)) by ring]

end Bounds
end SparseEdge.MicroLaw.Balance
