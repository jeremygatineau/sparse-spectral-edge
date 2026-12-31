module

public import SparseEdge.Walks.PathMeanExchange

@[expose] public section


/-! # The integrated certificate

The remaining estimates use only the two orders of the integrated
budget. We keep the covariance functional, tame tests and final identity
of the bounded-increment calculation unchanged. -/
noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate
namespace SparseEdge.MicroLaw.Balance
open Drift

variable {Ω ι : Type*} [Fintype ι] [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {m : Vertex Ω ι} {z : ι → ℂ} {k o : ι → ℝ} {half : ι → ι}
  {prim : ι → Prop} {T ν M d : ℝ} {F : Pt ι → ℂ} {L ε : ℝ} {f : Ω → ℝ}

namespace MeanBounds
variable (h : MeanBounds P m z k o half prim T ν M d)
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
    refine (h.ex_le hF.val (u := fun ω => 480*(M^5*ν)*m.pathSecond T ν ω) (fun ω => ?_) fun ω g => ?_).trans ?_
    · have := (h.sizes ω).2.1; positivity
    · obtain ⟨-, E0, -, -, -, -, E1⟩ := h.sizes ω
      have D : |δ ω| ≤ 480*(M^4*m.pathSecond T ν ω) := by
        have M4 : 1 ≤ M^4 := one_le_pow₀ M1
        by_cases q : 16*m.pathH T ω < 1
        · exact ((h.shift_order g q).2 β).trans (by gcongr; norm_num)
        · have r : √(m.pathH T ω) ≤ 4*m.pathH T ω := by
            rw [Real.sqrt_le_left (by linarith)]; nlinarith
          have w : M^2*ν^2 ≤ 1/16 := by scale [p, h.fine, M1]
          have kb' : |k β| ≤ 3 := by rw [abs_of_pos (by linarith)]; exact (h.width β).2
          have θ : |(m.Θ β ω-(conj (z β)*m.v β ω).re*(1/‖z β‖^2))/k β| ≤ 1/8+3*√(m.pathH T ω) := by
            rw [abs_div, abs_of_pos (by linarith : 0 < k β), div_le_iff₀ (by linarith)]
            size [(h.products g β).2.2.1, (h.linear g β).2, (abs_of_pos q0).trans_le q1]
            nlinarith [Real.sqrt_nonneg (m.pathH T ω)]
          have := Size.sub (h.near β ω) θ
          have : m.pathSecond T ν ω ≤ M^4*m.pathSecond T ν ω := le_mul_of_one_le_left E0.le M4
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

end MeanBounds
end SparseEdge.MicroLaw.Balance
noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate
namespace SparseEdge.MicroLaw.Balance
open Drift

variable {Ω ι : Type*} [Fintype ι] [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

variable {P : Measure Ω} [IsProbabilityMeasure P] {m : Vertex Ω ι} {z : ι → ℂ} {k o : ι → ℝ} {half : ι → ι}
  {prim : ι → Prop} {T ν M d D₁ : ℝ} {G : Pt ι → ℂ} {L : ℝ}

namespace MeanBounds
variable (h : MeanBounds P m z k o half prim T ν M d)
include h

/-- The denominator in `Om`. -/
lemma normalizer (α β : ι) : 0 < ν^3*√(k α)*k β ∧ (ν^3*√(k α)*k β)⁻¹ ≤ 4/ν^3 := by
  have p := pow_pos h.pos 3
  have a := (h.sqrtk α).1
  have b := (h.width β).1
  have e : 1/4 ≤ √(k α)*k β := by nlinarith
  have : 0 < ν^3*√(k α)*k β := by rw [mul_assoc]; positivity
  refine ⟨this, ?_⟩
  rw [inv_le_comm₀ this (by positivity), inv_div, mul_assoc]
  nlinarith

/-- The bound of `Om` at any function. -/
lemma crude (hG : ∀ p, ‖G p‖ ≤ L) (α β : ι) : ‖Om P m k ν α β G‖ ≤ 4*M^3*L := by
  obtain ⟨n0, n1⟩ := h.normalizer α β
  have p := h.pos
  have M0 := h.one
  have a := h.ex_le hG (f := fun ω => (m.C α ω-m.B α ω)*m.Θ β ω) (u := fun _ => M^3*ν^3) (fun _ => by positivity)
    fun ω g => by size [(h.products g α).2.2.2.2, (h.products g β).2.2.1]; exact le_of_eq (by ring)
  unfold Om
  rw [FiniteMean.const] at a
  size [(Complex.norm_real _).trans_le ((Real.norm_of_nonneg (inv_nonneg.mpr n0.le)).trans_le n1)]
  exact le_of_eq (by field_simp)

/-- The gated first moments of the minor below the cutoff. -/
lemma minor_moment (hG : Test T G L) (hc : ∀ p, ‖G p‖ ≤ L*cut T p) (γ : ι)
    (fm : ∫ ω, cut T (m.x ω)*|(m.x ω).1 γ| ∂P ≤ D₁) :
    ∫ ω, ‖G (m.y ω)‖*(m.g ω*|(m.y ω).1 γ|) ∂P ≤ L*(D₁+13*M^3) := by
  obtain ⟨p, t, s, M1, -⟩ := h.facts
  have L0 := hG.nonneg
  have T0 := h.T0
  have r (p : Pt ι) : p.1 γ = T*(rt T p γ-1) := by unfold rt ratio; field_simp; ring
  have tr := h.transfer hG.norm (a := fun ω => |(m.x ω).1 γ|) (c := fun ω => |(m.y ω).1 γ|) (n := 4*T) (R := 0)
    (by positivity) le_rfl (fun ω b => ?_) (fun ω g => ?_) fun ω g q _ => ?_
  · have e : ex P m (fun p => ((‖G p‖ : ℝ) : ℂ)) (fun ω => |(m.y ω).1 γ|) =
        ((∫ ω, ‖G (m.y ω)‖*(m.g ω*|(m.y ω).1 γ|) ∂P : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]; change ∫ _, _ ∂P = _; push_cast; rfl
    have e' : ∫ ω, ((‖G (m.x ω)‖ : ℝ) : ℂ)*((|(m.x ω).1 γ| : ℝ) : ℂ) ∂P =
        ((∫ ω, ‖G (m.x ω)‖*|(m.x ω).1 γ| ∂P : ℝ) : ℂ) := by rw [← integral_complex_ofReal]; push_cast; rfl
    rw [e, e', ← Complex.ofReal_sub, Complex.norm_real] at tr
    have full : ∫ ω, ‖G (m.x ω)‖*|(m.x ω).1 γ| ∂P ≤ L*D₁ := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left fm L0)
      rw [← integral_const_mul]
      refine FiniteMean.mono fun ω => ?_
      rw [← mul_assoc]; gcongr; exact hc _
    have w : M^3*ν*T ≤ M^3/80 := by scale
    have := mul_le_mul_of_nonneg_left w L0
    linarith [(abs_le.mp tr).1, show 0 ≤ L*M^3 by positivity]
  · obtain ⟨b1, b2⟩ := b γ
    rw [abs_abs, r]; exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  · obtain ⟨b1, b2⟩ := h.big ω g γ
    rw [abs_abs, r]; exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  · have σ0 := (h.sizes ω).1
    have a : |(m.x ω).1 γ-(m.y ω).1 γ| ≤ 12*(M^2*m.pathFirst T ν ω) :=
      ((norm_le_pi_norm (m.x ω-m.y ω).1 γ).trans (norm_fst_le _)).trans (h.shift_order g q).1
    refine ((abs_abs_sub_abs_le _ _).trans a).trans ?_
    nlinarith [show 0 < M^2*m.pathFirst T ν ω by positivity]

/-- **Covariance.** -/
theorem covariance (hG : Test T G L) (hc : ∀ p, ‖G p‖ ≤ L*cut T p) (D0 : 0 ≤ D₁)
    (fm : ∀ γ, ∫ ω, cut T (m.x ω)*|(m.x ω).1 γ| ∂P ≤ D₁) (α : ι) {β : ι} (hb : prim β) :
    ‖Om P m k ν α β G-(1/(d-1) : ℝ)*∫ ω, G (m.x ω) ∂P‖ ≤ L*(30000*(M^6*(D₁+1)/T)) := by
  obtain ⟨p, t, s, M1, -⟩ := h.facts
  have L0 := hG.nonneg
  have T0 := h.T0
  have d1 : 0 < d-1 := by linarith [h.hd]
  obtain ⟨n0, n1⟩ := h.normalizer α β
  have mom (γ : ι) := h.minor_moment hG hc γ (fm γ)
  set K := D₁+13*M^3 with hK
  have K0 : 0 ≤ K := by positivity
  have ptw {f : Ω → ℝ} {c : ℝ} {γ γ' : ι} (c0 : 0 ≤ c)
      (hf : ∫ ω, ‖G (m.y ω)‖*(m.g ω*|f ω|) ∂P ≤ c*∫ ω, ‖G (m.y ω)‖*(m.g ω*(|(m.y ω).1 γ|+|(m.y ω).1 γ'|)) ∂P) :
      ‖ex P m G f‖ ≤ L*(2*c*K) := by
    refine (FiniteMean.norm_le (g := fun ω => ‖G (m.y ω)‖*(m.g ω*|f ω|)) fun ω => ?_).trans (hf.trans ?_)
    · rcases h.g01 ω with g|g <;> simp [g]
    · simp only [mul_add]
      rw [FiniteMean.add]
      have := mul_le_mul_of_nonneg_left (add_le_add (mom γ) (mom γ')) c0
      linarith
  have c1 : |1/(d-1)| ≤ M := by
    have : 1/(d-1) = d/(d-1)-1 := by field_simp; ring
    rw [abs_of_pos (by positivity)]; linarith [h.hc]
  -- the logarithmic derivative, the product, the cubic of the ratios
  have f₁ : ‖ex P m G (fun ω => (m.C α ω-m.B α ω)*(m.Θ β ω-m.A β ω*m.C β ω))‖ ≤ L*(2*(M*ν*(M*(ν^2/T)))*K) := by
    refine ptw (γ := half β) (γ' := β) (by positivity) ?_
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left (h.half (fun p => ‖G p‖) (fun _ => norm_nonneg _) β hb)
      (by positivity : 0 ≤ M*ν)).trans_eq (by ring))
    rw [← integral_const_mul]
    refine FiniteMean.mono fun ω => ?_
    rcases h.g01 ω with g|g <;> rw [g]
    · simp
    · rw [one_mul, one_mul, mul_left_comm, abs_sub_comm (m.A β ω*m.C β ω)]
      gcongr
      exact Size.mul (h.products g α).2.2.2.2 le_rfl
  have f₂ : ‖ex P m G (fun ω => (m.C α ω-m.B α ω)*(m.A β ω*m.C β ω)-1/(d-1)*(m.B α ω*(m.B β ω*m.B β ω)))‖ ≤
      L*(6911*(M^6*(ν^3/T))) := by
    have w : ν*(M*(ν^3/T)) ≤ M^6*(ν^3/T) := by scale
    refine ((h.triple_small α β β).sub (h.mul_trace (h.pair_small β β).2 α)).congr (fun ω _ => ?_) (by linarith) hG
    simp only [Pi.sub_apply]; field_simp; ring
  have f₃ : ‖ex P m G (fun ω => rt T (m.y ω) α*rt T (m.y ω) β^2-1)‖ ≤ L*(2*(25/T)*K) := by
    refine ptw (γ := α) (γ' := β) (by positivity) ?_
    rw [← integral_const_mul]
    refine FiniteMean.mono fun ω => ?_
    rcases h.g01 ω with g|g <;> rw [g]
    · simp
    · obtain ⟨b1, b2⟩ := h.big ω g β
      have e : rt T (m.y ω) α*rt T (m.y ω) β^2-1 =
          (m.y ω).1 α/T*rt T (m.y ω) β^2+(m.y ω).1 β/T*(rt T (m.y ω) β+1) := by unfold rt ratio; ring
      have r1 : |rt T (m.y ω) β| ≤ 5 := abs_le.mpr ⟨by linarith, b2⟩
      have r2 : |rt T (m.y ω) β+1| ≤ 25 := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [one_mul, one_mul, mul_left_comm, e]
      gcongr
      size [Size.div le_rfl T0]
      exact le_of_eq (by ring)
  have f₄ := h.move hG
  have e : ex P m G (fun ω => (m.C α ω-m.B α ω)*m.Θ β ω) =
      ex P m G (fun ω => (m.C α ω-m.B α ω)*(m.Θ β ω-m.A β ω*m.C β ω))+
      ex P m G (fun ω => (m.C α ω-m.B α ω)*(m.A β ω*m.C β ω)-1/(d-1)*(m.B α ω*(m.B β ω*m.B β ω)))+
      (1/(d-1)*(ν^3*√(k α)*k β)) • (ex P m G (fun ω => rt T (m.y ω) α*rt T (m.y ω) β^2-1)+ex P m G 1) := by
    rw [← map_add, ← map_add, ← map_smul, ← map_add]
    congr 1; funext ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, h.minor_trace]
    linear_combination (1/(d-1)*ν^3*√(k α)*rt T (m.y ω) α*rt T (m.y ω) β^2)*(h.sqrtk β).2.2
  have e' : Om P m k ν α β G-(1/(d-1) : ℝ)*∫ ω, G (m.x ω) ∂P =
      ((ν^3*√(k α)*k β)⁻¹ : ℝ)*(ex P m G (fun ω => (m.C α ω-m.B α ω)*(m.Θ β ω-m.A β ω*m.C β ω))+
      ex P m G (fun ω => (m.C α ω-m.B α ω)*(m.A β ω*m.C β ω)-1/(d-1)*(m.B α ω*(m.B β ω*m.B β ω))))+
      (1/(d-1) : ℝ)*(ex P m G (fun ω => rt T (m.y ω) α*rt T (m.y ω) β^2-1)-(∫ ω, G (m.x ω) ∂P-ex P m G 1)) := by
    unfold Om
    rw [e, Complex.real_smul, mul_add, ← mul_assoc _ _ (_+_), ← Complex.ofReal_mul,
      show (ν^3*√(k α)*k β)⁻¹*(1/(d-1)*(ν^3*√(k α)*k β)) = 1/(d-1) by
        generalize ν^3*√(k α)*k β = n at n0; field_simp]
    ring
  rw [e']
  size [(Complex.norm_real _).trans_le ((Real.norm_of_nonneg (inv_nonneg.mpr n0.le)).trans_le n1),
    (Complex.norm_real _).trans_le c1]
  set u := M^6*(D₁+1)/T
  have D1 : 0 < D₁+1 := by linarith
  have K1 : K ≤ 13*(M^3*(D₁+1)) := by nlinarith [one_le_pow₀ (n := 3) M1]
  have D2 : 1 ≤ D₁+1 := by linarith
  have w1 : 4/ν^3*(2*(M*ν*(M*(ν^2/T)))*(13*(M^3*(D₁+1)))) ≤ 104*u := by scale [p, T0, M1, D1]
  have w2 : 4/ν^3*(6911*(M^6*(ν^3/T))) ≤ 27644*u := by scale [p, T0, M1, D2]
  have w3 : M*(2*(25/T)*(13*(M^3*(D₁+1)))) ≤ 650*u := by scale [T0, M1, D1]
  have w4 : M*(250*(M^3*ν)) ≤ 250*u := by scale [p, t, s, M1, D2]
  calc _ = L*(4/ν^3*(2*(M*ν*(M*(ν^2/T)))*K)+4/ν^3*(6911*(M^6*(ν^3/T)))+M*(2*(25/T)*K)+M*(250*(M^3*ν))) := by ring
    _ ≤ L*(104*u+27644*u+650*u+250*u) := by grw [K1, w1, w2, w3, w4]
    _ ≤ _ := by linarith [show 0 ≤ L*u by positivity]

end MeanBounds
end SparseEdge.MicroLaw.Balance
noncomputable section
open MeasureTheory Finset Filter Topology
open scoped ComplexConjugate
namespace SparseEdge.MicroLaw.Balance
open Drift

variable {Ω ι : Type*} [Fintype ι]

variable [DecidableEq ι] [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {m : Vertex Ω ι} {z : ι → ℂ} {k o : ι → ℝ} {half : ι → ι}
  {prim : ι → Prop} {T ν M d ρ : ℝ} {φ F : Pt ι → ℂ} {D : Pt ι → Pt ι →L[ℝ] ℂ} {L : ℝ}

namespace MeanBounds
variable (h : MeanBounds P m z k o half prim T ν M d)
include h

omit [DecidableEq ι] in
/-- The mean of the cubic, on the minor. -/
lemma cubic_move (hF : Test T F L) (α : ι) :
    ‖∫ ω, F (m.x ω)*(cubic T (o α) (d/(d-1)*k α) ((m.x ω).1 α) : ℂ) ∂P-
      ex P m F (fun ω => cubic T (o α) (d/(d-1)*k α) ((m.y ω).1 α))‖ ≤ L*(10^5*(M^4/T)) := by
  obtain ⟨p, t, s, M1, -⟩ := h.facts
  have T0 := h.T0
  have L0 := hF.nonneg
  have MT : T ≤ M*T := le_mul_of_one_le_left T0.le M1
  have MT' : M ≤ M*T := le_mul_of_one_le_right (by linarith) h.T1
  have o1 : |o α| ≤ M := by linarith [h.off α]
  have b1 : |d/(d-1)*k α| ≤ M*3 := by
    have k0 := (h.width α).1
    have c0 : 0 ≤ d/(d-1) := div_nonneg (by linarith [h.hd]) (by linarith [h.hd])
    exact Size.mul ((abs_of_nonneg c0).trans_le h.hc) (abs_le.mpr ⟨by linarith, (h.width α).2⟩)
  have cub (p : Pt ι) : cubic T (o α) (d/(d-1)*k α) (p.1 α) =
    T-(T+o α)*rt T p α-d/(d-1)*k α*rt T p α^3 := rfl
  have five (p : Pt ι) (a : 1/8 ≤ rt T p α) (b : rt T p α ≤ 5) : |rt T p α| ≤ 5 := abs_le.mpr ⟨by linarith, b⟩
  have top (p : Pt ι) (r : |rt T p α| ≤ 5) : |cubic T (o α) (d/(d-1)*k α) (p.1 α)| ≤ 400*(M*T) := by
    rw [cub]; size; linarith
  have tr := h.transfer hF (a := fun ω => cubic T (o α) (d/(d-1)*k α) ((m.x ω).1 α))
    (c := fun ω => cubic T (o α) (d/(d-1)*k α) ((m.y ω).1 α)) (n := 400*(M*T)) (R := 0) (by positivity) le_rfl
    (fun ω b => top _ (five _ (by linarith [(b α).1]) (by linarith [(b α).2])))
    (fun ω g => top _ (five _ (h.big ω g α).1 (h.big ω g α).2)) fun ω g q b => ?_
  · refine tr.trans ?_
    have w : 250*(M^3*ν)*(400*(M*T)) ≤ 10^5*(M^4/T) := by scale
    rw [add_zero]; gcongr
  · have rx := five (m.x ω) (by linarith [(b α).1]) (by linarith [(b α).2])
    have ry := five _ (h.big ω g α).1 (h.big ω g α).2
    have σ0 := (h.sizes ω).1
    have δ : |(m.x ω).1 α-(m.y ω).1 α| ≤ 12*(M^2*m.pathFirst T ν ω) :=
      ((norm_le_pi_norm (m.x ω-m.y ω).1 α).trans (norm_fst_le _)).trans (h.shift_order g q).1
    have e : cubic T (o α) (d/(d-1)*k α) ((m.x ω).1 α)-cubic T (o α) (d/(d-1)*k α) ((m.y ω).1 α) =
        -(((m.x ω).1 α-(m.y ω).1 α)/T*(T+o α+d/(d-1)*k α*(rt T (m.x ω) α^2+rt T (m.x ω) α*rt T (m.y ω) α+
          rt T (m.y ω) α^2))) := by
      rw [cub, cub, show ((m.x ω).1 α-(m.y ω).1 α)/T = rt T (m.x ω) α-rt T (m.y ω) α by unfold rt ratio; ring]
      ring
    rw [e]
    size [Size.div δ T0]
    calc _ ≤ 12*(M^2*m.pathFirst T ν ω)/T*(227*(M*T)) := by gcongr; linarith
      _ = 2724*(M*(M^2*m.pathFirst T ν ω)) := by field_simp; ring
      _ ≤ 2724*((M*T)*(M^2*m.pathFirst T ν ω)) := by gcongr
      _ ≤ _ := by linarith [show 0 ≤ (M*T)*(M^2*m.pathFirst T ν ω) by positivity]

/-- **The identity for smooth tests.** -/
theorem ten (hρ : |ρ| ≤ M) (score : Paired P m T ν (M^3) ρ) (hφ : Smooth T φ D L) (α : ι) :
    ‖(∫ ω, (cubic T (o α) (d/(d-1)*k α) ((m.x ω).1 α) : ℂ)*φ (m.x ω) ∂P)+
      ∑ β, Om P m k ν α β (fun p => D p (dir β))+
      (ρ : ℝ)*∫ ω, (rt T (m.x ω) α : ℂ)*D (m.x ω) scoreDir ∂P‖ ≤ L*(2*10^5*(M^8/T)) := by
  obtain ⟨p, t, s, M1, -⟩ := h.facts
  have T0 := h.T0
  have L0 := hφ.nonneg
  have dS := hφ.dir scoreDir scoreDir_norm
  have s1 := (h.sqrtk α).1
  have N0 : 0 < ν^3*√(k α) := by positivity
  -- the balance on the minor
  set W := ex P m φ (fun ω => cubic T (o α) (d/(d-1)*k α) ((m.y ω).1 α))+
    ∑ β, Om P m k ν α β (fun p => D p (dir β))+ρ • ex P m (fun p => D p scoreDir) (fun ω => rt T (m.y ω) α)
  have key : ‖W‖ ≤ L*(40300*(M^7/T)) := by
    have e₀ : ‖ex P m φ (zeroth m z k T ν α)-(ν^3*√(k α)) • ex P m φ
        (fun ω => cubic T (o α) (d/(d-1)*k α) ((m.y ω).1 α))‖ ≤ L*(6100*(M^6*(ν^3/T))) := by
      rw [← map_smul, ← map_sub]; exact h.zeroth_small α hφ.toTest
    have e₁ (β : ι) : ‖ex P m (fun p => D p (dir β)) (fun ω => ((m.x ω).1 β-(m.y ω).1 β)*(m.C α ω-m.B α ω))-
        (ν^3*√(k α)) • Om P m k ν α β (fun p => D p (dir β))‖ ≤ L*(2000*(M^6*(ν^3/T))) := by
      have kb := (h.width β).1
      have e : (ν^3*√(k α)) • Om P m k ν α β (fun p => D p (dir β)) =
          ex P m (fun p => D p (dir β)) ((k β)⁻¹ • fun ω => (m.C α ω-m.B α ω)*m.Θ β ω) := by
        rw [Om, map_smul, ← Complex.real_smul, smul_smul]
        congr 1; field_simp [show k β ≠ 0 by linarith]
      rw [e, ← map_sub]
      refine (h.coordinate_small α β).congr (fun ω _ => ?_) le_rfl (hφ.dir (dir β) (dir_norm β))
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have e₂ : ‖ex P m (fun p => D p scoreDir) (fun ω => ((m.x ω).2-(m.y ω).2)*(m.C α ω-m.B α ω))-
        (ν^3*√(k α)) • ρ • ex P m (fun p => D p scoreDir) (fun ω => rt T (m.y ω) α)‖ ≤ L*(M^3*(ν^3/T)) := by
      rw [← map_smul, ← map_smul, ← map_sub]
      refine (score α).congr (fun ω _ => ?_) le_rfl dS
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h.minor_trace]; ring
    have r := norm_sub_le_of_le (norm_sub_le_of_le (norm_sub_le_of_le (h.expansion hφ α) e₀)
      (norm_sum_le_of_le univ fun β _ => e₁ β)) e₂
    rw [show _-_-_-_ = (ν^3*√(k α)) • W by
      simp only [W, smul_add, smul_sum, sum_sub_distrib]; abel, norm_smul, Real.norm_of_nonneg N0.le,
      sum_const, card_univ, nsmul_eq_mul] at r
    have q : ν^3*(1/2)*‖W‖ ≤ ν^3*√(k α)*‖W‖ := by gcongr
    have w1 : M^6*(ν^3/T) ≤ M^7*(ν^3/T) := by scale
    have w2 : M^3*(ν^3/T) ≤ M^7*(ν^3/T) := by scale
    have r := q.trans r
    grw [h.card, w2, show M*(L*(2000*(M^6*(ν^3/T)))) = L*(2000*(M^7*(ν^3/T))) by ring, w1] at r
    refine le_of_mul_le_mul_left (r.trans ?_) (by positivity : 0 < ν^3*(1/2))
    have K : 0 ≤ L*(M^7*(ν^3/T)) := by positivity
    linarith [show ν^3*(1/2)*(L*(40300*(M^7/T))) = 20150*(L*(M^7*(ν^3/T))) by ring]
  -- return to the full matrix
  have c := h.cubic_move hφ.toTest α
  have e := h.move (dS.mul_rt h.T1 α)
  have e' : ex P m (fun p => (rt T p α : ℂ)*D p scoreDir) 1 =
      ex P m (fun p => D p scoreDir) (fun ω => rt T (m.y ω) α) := by
    change ∫ _, _ ∂P = ∫ _, _ ∂P
    congr 1; funext ω; simp; ring
  rw [e'] at e
  have r := norm_add_le_of_le (norm_add_le_of_le key c) (Size.norm_mul ((Complex.norm_real ρ).trans_le hρ) e)
  refine (congrArg _ ?_).trans_le (r.trans ?_)
  · simp only [W, Complex.real_smul, mul_comm (φ _)]; ring
  · have w1 : M^7/T ≤ M^8/T := by scale
    have w2 : M^4/T ≤ M^8/T := by scale
    have w3 : M*(5*L*(250*(M^3*ν))) ≤ 1250*(L*(M^8/T)) := by
      have w : M*(M^3*ν) ≤ M^8/T := by scale
      linarith [mul_le_mul_of_nonneg_left w L0]
    grw [w1, w2, w3]
    linarith [show 0 ≤ L*(M^8/T) by positivity]

/-- The certificate, given first moments below the cutoff at the indices `q`. -/
theorem identity_of_moment (hρ : |ρ| ≤ M) (score : Paired P m T ν (M^3) ρ) {D₁ : ℝ} (D0 : 0 ≤ D₁) (q : ι → Prop)
    (hq : ∀ β, q β → prim β)
    (fm : ∀ α, q α → ∀ γ, ∫ ω, cut T (m.x ω)*|(m.x ω).1 γ| ∂P ≤ D₁) :
    Identity P m.x k o q T (d/(d-1)) (1/(d-1)) ρ (2*10^5*M^8*(D₁+1)/T) (8*M^3) (Om P m k ν) := by
  have t := h.T0
  have M1 := h.one
  refine ⟨Om_add, fun α φ L hφ hb => ?_, fun α β g L hg hb => ?_, fun α β g L ha hb' hc hv hd => ?_⟩
  · have L0 := hφ.nonneg
    refine (h.ten hρ score (smooth_of_tame hφ hb) α).trans ?_
    gcongr
    have : 0 ≤ M^8*D₁/T := by positivity
    linarith [show 2*10^5*M^8*(D₁+1)/T = 2*10^5*(M^8*D₁/T)+2*10^5*(M^8/T) by ring]
  · have L0 := (norm_nonneg _).trans (hg 0)
    refine (h.crude hg α β).trans ?_
    linarith [show 0 ≤ M^3*L by positivity]
  · have L0 := (norm_nonneg _).trans (hd 0)
    have G : Test T g L := ⟨L0, fun p => (hv p).trans (mul_le_of_le_one_right L0 (cut_mem T p).2),
      lipschitz_of_fderiv (hc.differentiable (by norm_num)) hd, fun p hp => cut_box fun e => hp (by
        simpa [e] using hv p)⟩
    refine (h.covariance G hv D0 (fm α ha) α (hq β hb')).trans ?_
    gcongr
    have : M^6*(D₁+1)/T ≤ M^8*(D₁+1)/T := by gcongr; norm_num
    have : 0 ≤ M^8*(D₁+1)/T := by positivity
    linarith [show 2*10^5*M^8*(D₁+1)/T = 2*10^5*(M^8*(D₁+1)/T) by ring]

omit h in
/-- **Certificate.** Here ρ is the correlation of the statistic with the traces. The first moments are supplied
by the sign test, so the constant depends on the number of indices only. -/
theorem _root_.SparseEdge.MicroLaw.Balance.meanCertificate (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {m : Vertex Ω ι} {z : ι → ℂ} {k o : ι → ℝ} {half : ι → ι} {prim : ι → Prop}
      {T ν M d ρ e D : ℝ}, MeanBounds P m z k o half prim T ν M d → |ρ| ≤ M → Paired P m T ν (M^3) ρ →
      K*M^16/T ≤ e → 8*M^3 ≤ D →
      Identity P m.x k o prim T (d/(d-1)) (1/(d-1)) ρ e D (Om P m k ν) := by
  obtain ⟨K,K1,hK⟩ := cut_tame ι
  refine ⟨2*10^5*(40000*K+201), by linarith, fun {Ω _ _ _ P _ m z k o half prim T ν M d ρ e D} h hρ score he hD => ?_⟩
  have t := h.T0
  have M1 := h.one
  have M0 : 0 < M := by linarith
  have a := h.identity_of_moment hρ score (D₁ := 0) le_rfl (fun _ => False) (fun _ q => q.elim) (fun _ q => q.elim)
  have M38 : M*(8*M^3) ≤ 8*M^8 := by scale
  have M18 : M ≤ M^8 := le_self_pow₀ M1 (by norm_num)
  have O8 : 1 ≤ M^8 := one_le_pow₀ M1
  have e0 : 2*10^5*M^8*(0+1)/T ≤ 2500*M^8 := by
    rw [div_le_iff₀ t]; nlinarith [h.large, show 0 ≤ M^8 by positivity]
  have fm (γ : ι) : ∫ ω, cut T (m.x ω)*|(m.x ω).1 γ| ∂P ≤ (40000*K+200)*M^8 := by
    refine (first_moment P (χ := fun ω => cut T (m.x ω)) (V := fun ω => (m.x ω).1 γ) (T := T) (fun _ => cut_mem T _)
      (fun ω q => ?_) t (a.sign (hK T h.T1).1 γ)).trans ?_
    · have := cut_box q γ; rw [abs_of_nonneg (by linarith)]; exact this.2
    have o1 : |o γ| ≤ M := by linarith [h.off γ]
    have ck : |d/(d-1)*k γ| ≤ M*3 := by
      have c0 : 0 ≤ d/(d-1) := div_nonneg (by linarith [h.hd]) (by linarith [h.hd])
      exact Size.mul ((abs_of_nonneg c0).trans_le h.hc) (abs_le.mpr ⟨by linarith [(h.width γ).1], (h.width γ).2⟩)
    have cd := mul_le_mul_of_nonneg_right h.card (by positivity : 0 ≤ 8*M^3)
    have w := mul_le_mul_of_nonneg_left (add_le_add e0 (cd.trans M38)) (by linarith : 0 ≤ 12*K)
    linarith [show 0 ≤ K*M^8 by positivity]
  have b := h.identity_of_moment hρ score (D₁ := (40000*K+200)*M^8) (by positivity) prim (fun _ q => q) (fun _ _ => fm)
  have w : 2*10^5*M^8*((40000*K+200)*M^8+1)/T ≤ 2*10^5*(40000*K+201)*M^16/T := by
    rw [div_le_div_iff_of_pos_right t]
    linarith [mul_le_mul_of_nonneg_left O8 (by positivity : 0 ≤ 2*10^5*M^8)]
  exact ⟨b.add, fun α φ L hφ hb => (b.ten α φ L hφ hb).trans (mul_le_mul_of_nonneg_left (w.trans he) hφ.nonneg),
    fun α β g L hg hb => (b.crude α β g L hg hb).trans (mul_le_mul_of_nonneg_right hD ((norm_nonneg _).trans (hg 0))),
    fun α β g L ha hb hc hv hd => (b.cov α β g L ha hb hc hv hd).trans
      (mul_le_mul_of_nonneg_left (w.trans he) ((norm_nonneg _).trans (hd 0)))⟩

end MeanBounds
end SparseEdge.MicroLaw.Balance
