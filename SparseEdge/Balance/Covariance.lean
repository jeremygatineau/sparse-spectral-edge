module

public import SparseEdge.Balance.Terms
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The covariance functional

`Om α β G` is the gated mean of (C_α-B_α)Θ_β against G, divided by ν³√k_αk_β. For a test G below the cutoff and
a primary index β its value is 1/(d-1)·E G(x), up to 1/T times a first moment (`covariance`):
Θ_β may be replaced by A_βC_β at a cost |y| (field `half`), the mean of (C_α-B_α)A_βC_β is 1/(d-1)·B_αB_β²,
and the normalized product r_αr_β² of the ratios is 1+O(|y|/T). -/
noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate
namespace SparseEdge.MicroLaw.Balance
open Drift

variable {Ω ι : Type*} [Fintype ι] [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- The normalized covariance functional. -/
def Om (P : Measure Ω) [IsFiniteMeasure P] (m : Vertex Ω ι) (k : ι → ℝ) (ν : ℝ) (α β : ι) (G : Pt ι → ℂ) : ℂ :=
  ((ν^3*√(k α)*k β)⁻¹ : ℝ)*ex P m G (fun ω => (m.C α ω-m.B α ω)*m.Θ β ω)

variable {P : Measure Ω} [IsProbabilityMeasure P] {m : Vertex Ω ι} {z : ι → ℂ} {k o : ι → ℝ} {half : ι → ι}
  {prim : ι → Prop} {T ν M d D₁ : ℝ} {G : Pt ι → ℂ} {L : ℝ}

omit [Fintype ι] in
/-- `Om` is additive in the function. -/
lemma Om_add (α β : ι) (f g : Pt ι → ℂ) : Om P m k ν α β (fun p => f p+g p) = Om P m k ν α β f+Om P m k ν α β g := by
  unfold Om
  rw [← mul_add]
  change _*∫ _, _ ∂P = _*(∫ _, _ ∂P+∫ _, _ ∂P)
  rw [← FiniteMean.add]
  simp only [add_mul]

namespace Bounds
variable (h : Bounds P m z k o half prim T ν M d)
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
    have a : |(m.x ω).1 γ-(m.y ω).1 γ| ≤ 12*(M^2*m.first T ν ω) :=
      ((norm_le_pi_norm (m.x ω-m.y ω).1 γ).trans (norm_fst_le _)).trans (h.shift_order g q).1
    refine ((abs_abs_sub_abs_le _ _).trans a).trans ?_
    nlinarith [show 0 < M^2*m.first T ν ω by positivity]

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

end Bounds
end SparseEdge.MicroLaw.Balance
