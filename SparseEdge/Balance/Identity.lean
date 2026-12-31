module

public import SparseEdge.Balance.Covariance
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The refined identity from the exact relations and the moments

`Bounds.ten` adds up the terms of the exchange identity: the mean of φ·cubic, the covariance functional applied to
the derivatives of φ and the score term cancel up to O(1/T). Together with `Bounds.covariance` this is the structure
`Drift.Identity`. The covariance needs first moments below the cutoff. They follow from the same identity, tested
with the sign of one coordinate (`Drift.Identity.sign`), so the final constant in `certificate` depends on the number
of indices only. -/
noncomputable section
open MeasureTheory Finset Filter Topology
open scoped ComplexConjugate
namespace SparseEdge.MicroLaw.Balance
open Drift

variable {Ω ι : Type*} [Fintype ι]

/-! ### Smooth functions as tests -/

omit [Fintype ι] in
/-- The box is closed. -/
lemma box_closed (T : ℝ) : IsClosed {p : Pt ι | Box T p} := by
  have c (α : ι) : Continuous fun p : Pt ι => rt T p α := by unfold rt ratio; fun_prop
  simp only [Box, Set.ofPred_forall]
  exact isClosed_iInter fun α => (isClosed_le continuous_const (c α)).inter (isClosed_le (c α) continuous_const)

omit [Fintype ι] in
/-- The derivative of a function supported in the box vanishes outside the box. -/
lemma box_deriv {T : ℝ} {φ : Pt ι → ℂ} (hb : Boxed T φ) {p : Pt ι} (h : fderiv ℝ φ p ≠ 0) : Box T p := by
  by_contra q
  have n : φ =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [(box_closed T).isOpen_compl.mem_nhds q] with y hy
    by_contra r; exact hy (hb y r)
  exact h (by rw [n.fderiv_eq]; simp)

lemma lipschitz_of_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : Pt ι → E} {L : ℝ}
    (hd : Differentiable ℝ φ) (h : ∀ p, ‖fderiv ℝ φ p‖ ≤ L) (p q : Pt ι) : ‖φ p-φ q‖ ≤ L*‖p-q‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hd x) (fun x _ => h x) (Set.mem_univ q) (Set.mem_univ p)

/-- The C² functions of `Drift.Identity` are smooth tests. -/
lemma smooth_of_tame {T : ℝ} {φ : Pt ι → ℂ} {L : ℝ} (hφ : Tame φ L) (hb : Boxed T φ) : Smooth T φ (fderiv ℝ φ) L := by
  have L0 := hφ.nonneg
  have d1 : Differentiable ℝ φ := hφ.smooth.differentiable (by norm_num)
  have d2 : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.smooth.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  refine ⟨⟨L0, hφ.val, lipschitz_of_fderiv d1 hφ.deriv, hb⟩, hφ.deriv, fun p q => ?_, fun u hu => ⟨L0, fun p => ?_,
    fun p q => ?_, fun p hp => box_deriv hb fun e => hp (by simp [e])⟩⟩
  · have t := (convex_closedBall p ‖q-p‖).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := fun x => φ x-fderiv ℝ φ p x) (C := L*‖q-p‖) (x := p) (y := q)
      (fun x _ => (d1 x).sub (fderiv ℝ φ p).differentiableAt)
      (fun x hx => by
        rw [fderiv_fun_sub (d1 x) (fderiv ℝ φ p).differentiableAt, ContinuousLinearMap.fderiv]
        exact (lipschitz_of_fderiv d2 hφ.deriv2 x p).trans
          (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hx) L0))
      (Metric.mem_closedBall_self (norm_nonneg _)) (by simp [dist_eq_norm])
    rw [map_sub, sub_sub_sub_comm]
    exact t.trans_eq (by ring)
  · simpa using (fderiv ℝ φ p).le_of_opNorm_le_of_le (hφ.deriv p) hu
  · simpa using (fderiv ℝ φ p-fderiv ℝ φ q).le_of_opNorm_le_of_le (lipschitz_of_fderiv d2 hφ.deriv2 p q) hu

/-! ### The refined identity -/

variable [DecidableEq ι] [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {m : Vertex Ω ι} {z : ι → ℂ} {k o : ι → ℝ} {half : ι → ι}
  {prim : ι → Prop} {T ν M d ρ : ℝ} {φ F : Pt ι → ℂ} {D : Pt ι → Pt ι →L[ℝ] ℂ} {L : ℝ}

namespace Bounds
variable (h : Bounds P m z k o half prim T ν M d)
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
    have δ : |(m.x ω).1 α-(m.y ω).1 α| ≤ 12*(M^2*m.first T ν ω) :=
      ((norm_le_pi_norm (m.x ω-m.y ω).1 α).trans (norm_fst_le _)).trans (h.shift_order g q).1
    have e : cubic T (o α) (d/(d-1)*k α) ((m.x ω).1 α)-cubic T (o α) (d/(d-1)*k α) ((m.y ω).1 α) =
        -(((m.x ω).1 α-(m.y ω).1 α)/T*(T+o α+d/(d-1)*k α*(rt T (m.x ω) α^2+rt T (m.x ω) α*rt T (m.y ω) α+
          rt T (m.y ω) α^2))) := by
      rw [cub, cub, show ((m.x ω).1 α-(m.y ω).1 α)/T = rt T (m.x ω) α-rt T (m.y ω) α by unfold rt ratio; ring]
      ring
    rw [e]
    size [Size.div δ T0]
    calc _ ≤ 12*(M^2*m.first T ν ω)/T*(227*(M*T)) := by gcongr; linarith
      _ = 2724*(M*(M^2*m.first T ν ω)) := by field_simp; ring
      _ ≤ 2724*((M*T)*(M^2*m.first T ν ω)) := by gcongr
      _ ≤ _ := by linarith [show 0 ≤ (M*T)*(M^2*m.first T ν ω) by positivity]

/-- **The identity for smooth tests.** -/
theorem ten (hρ : |ρ| ≤ M) (score : Paired P m T ν M ρ) (hφ : Smooth T φ D L) (α : ι) :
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
        (ν^3*√(k α)) • ρ • ex P m (fun p => D p scoreDir) (fun ω => rt T (m.y ω) α)‖ ≤ L*(M*(ν^3/T)) := by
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
    have w2 : M*(ν^3/T) ≤ M^7*(ν^3/T) := by scale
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
theorem identity_of_moment (hρ : |ρ| ≤ M) (score : Paired P m T ν M ρ) {D₁ : ℝ} (D0 : 0 ≤ D₁) (q : ι → Prop)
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
theorem _root_.SparseEdge.MicroLaw.Balance.certificate (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {m : Vertex Ω ι} {z : ι → ℂ} {k o : ι → ℝ} {half : ι → ι} {prim : ι → Prop}
      {T ν M d ρ e D : ℝ}, Bounds P m z k o half prim T ν M d → |ρ| ≤ M → Paired P m T ν M ρ →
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

end Bounds
end SparseEdge.MicroLaw.Balance
