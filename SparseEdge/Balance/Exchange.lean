module

public import SparseEdge.Balance.Point
public import SparseEdge.Entrance.Waves
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The exchange identities on the minor

All vertices are alike. Hence E F(x)(X-b) = 0 and E F(x)X_αX_β = E F(x)Δ_αβ for every test F of the full matrix,
where Δ is the normalized trace of a product of two resolvents. This file moves both identities to the minor.

* `transfer`: a statistic of the full matrix can be replaced by its version on the minor, at a cost O(ν).
* `product`: by the second identity, E[C_αC_β | minor] = B_αB_β+cut_αβ/d becomes E[C_αC_β] ≈ d/(d-1)·E[B_αB_β].
* `expansion`: the first identity to second order, with the pointwise estimates of `Balance/Point`. -/
noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate
namespace SparseEdge.MicroLaw.Balance
open Drift

variable {Ω ι : Type*} [Fintype ι] [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {m : Vertex Ω ι} {z : ι → ℂ} {k o : ι → ℝ} {half : ι → ι}
  {prim : ι → Prop} {T ν M d : ℝ} {F φ : Pt ι → ℂ} {D : Pt ι → Pt ι →L[ℝ] ℂ} {L : ℝ}

omit [Fintype ι] in
/-- An identity for all real functions F holds for complex F. -/
lemma complex_test {w : Ω → ℝ} (e : ∀ F : Pt ι → ℝ, ∫ ω, F (m.x ω)*m.s ω*w ω ∂P = 0) (F : Pt ι → ℂ) :
    ∫ ω, F (m.x ω)*((m.s ω*w ω : ℝ) : ℂ) ∂P = 0 := by
  have i (f : Ω → ℂ) : Integrable f P := .of_finite
  refine Complex.ext ?_ ?_
  · refine (Complex.reCLM.integral_comp_comm (i _)).symm.trans (Eq.trans ?_ (e fun p => (F p).re))
    congr 1; funext ω; simp [mul_assoc]
  · refine (Complex.imCLM.integral_comp_comm (i _)).symm.trans (Eq.trans ?_ (e fun p => (F p).im))
    congr 1; funext ω; simp [mul_assoc]

/-- A C² test: the derivative D is a test in each direction, and Taylor's formula holds to second order. -/
structure Smooth (T : ℝ) (φ : Pt ι → ℂ) (D : Pt ι → Pt ι →L[ℝ] ℂ) (L : ℝ) : Prop extends Test T φ L where
  grad : ∀ p, ‖D p‖ ≤ L
  taylor : ∀ p q, ‖φ q-φ p-D p (q-p)‖ ≤ L*‖q-p‖^2
  dir : ∀ u, ‖u‖ ≤ 1 → Test T (fun p => D p u) L

namespace Bounds
variable (h : Bounds P m z k o half prim T ν M d)
include h

/-- **Transfer.** Compare a statistic a of the full matrix with a statistic c of the minor. -/
lemma transfer (hF : Test T F L) {a c : Ω → ℝ} {n R : ℝ} (n0 : 0 ≤ n) (R0 : 0 ≤ R)
    (ha : ∀ ω, Box T (m.x ω) → |a ω| ≤ n) (hc : ∀ ω, m.g ω = 1 → |c ω| ≤ n)
    (near : ∀ ω, m.g ω = 1 → 16*m.H T ω < 1 → Box T (m.x ω) → |a ω-c ω| ≤ n*(36*(M^2*m.first T ν ω))+R) :
    ‖∫ ω, F (m.x ω)*(a ω : ℂ) ∂P-ex P m F c‖ ≤ L*(250*(M^3*ν)*n+R) := by
  obtain ⟨p, t, s, M1, -⟩ := h.facts
  have L0 := hF.nonneg
  have pt (ω : Ω) : ‖F (m.x ω)*(a ω : ℂ)-F (m.y ω)*((m.g ω*c ω : ℝ) : ℂ)‖ ≤
      36*(L*n)*m.H T ω+(48*L*n*M^2*m.first T ν ω+L*R) := by
    have σ0 := (h.sizes ω).1
    refine h.glue (by positivity) (by positivity) ?_ ?_ ?_ ?_ ?_
    · by_cases b : F (m.x ω) = 0
      · rw [b, zero_mul, norm_zero]; positivity
      · size [hF.val _, (Complex.norm_real _).trans_le (ha ω (hF.box _ b))]; exact le_rfl
    · intro b
      rw [show F (m.x ω) = 0 from by_contra fun q => b (hF.box _ q), zero_mul]
    · intro g
      have := Real.sqrt_nonneg (m.H T ω)
      rw [g, one_mul]
      size [hF.val _, (Complex.norm_real _).trans_le (hc ω g)]
      exact le_mul_of_one_le_right (by positivity) (by linarith)
    · intro g; simp [g]
    · intro g q _
      have e : F (m.x ω)*(a ω : ℂ)-F (m.y ω)*((m.g ω*c ω : ℝ) : ℂ) =
          F (m.x ω)*((a ω-c ω : ℝ) : ℂ)+(F (m.x ω)-F (m.y ω))*(c ω : ℂ) := by
        rw [g]; push_cast; ring
      have x1 : ‖F (m.x ω)*((a ω-c ω : ℝ) : ℂ)‖ ≤ L*(n*(36*(M^2*m.first T ν ω))+R) := by
        by_cases b : F (m.x ω) = 0
        · rw [b, zero_mul, norm_zero]; positivity
        · size [hF.val _, (Complex.norm_real _).trans_le (near ω g q (hF.box _ b))]; exact le_rfl
      have x2 := (hF.lip (m.x ω) (m.y ω)).trans (mul_le_mul_of_nonneg_left (h.shift_order g q).1 L0)
      rw [e]
      size [x1, x2, (Complex.norm_real _).trans_le (hc ω g)]
      linarith
  obtain ⟨i1, i2, -⟩ := h.H_int
  change ‖_-∫ ω, _ ∂P‖ ≤ _
  rw [← FiniteMean.sub]
  integrate pt
  have w : M*(ν^2/T) ≤ M^3*ν/80 := by scale
  have j1 := mul_le_mul_of_nonneg_left (i1.trans (mul_le_mul_of_nonneg_left w zero_le_three))
    (by positivity : 0 ≤ 36*(L*n))
  have j2 := mul_le_mul_of_nonneg_left i2 (by positivity : 0 ≤ 48*L*n*M^2)
  linarith [show 0 ≤ L*n*(M^3*ν) by positivity]

/-- The mean of a test of the full matrix, on the minor. -/
lemma move (hF : Test T F L) : ‖∫ ω, F (m.x ω) ∂P-ex P m F 1‖ ≤ L*(250*(M^3*ν)) := by
  simpa using h.transfer hF (a := 1) (c := 1) (n := 1) (R := 0) zero_le_one le_rfl (by simp) (by simp)
    fun ω _ _ _ => by have := (h.sizes ω).1; simp; positivity

/-- **The product formula.** -/
theorem product (α β : ι) :
    Small P m T (fun ω => m.C α ω*m.C β ω-d/(d-1)*(m.B α ω*m.B β ω)) (600*(M^6*(ν^2/T))) := by
  intro F L hF
  obtain ⟨p, t, s, M1, -⟩ := h.facts
  have L0 := hF.nonneg
  have d1 : 0 < d-1 := by linarith [h.hd]
  have full (a : Ω → ℝ) (ha : ∀ ω, m.s ω = 1 → |a ω| ≤ M^2*ν^2) (ω : Ω) : |m.s ω*a ω| ≤ M^2*ν^2 := by
    rcases h.s01 ω with u|u <;> rw [u]
    · rw [zero_mul, abs_zero]; positivity
    · rw [one_mul]; exact ha ω u
  have two {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ M*ν) (hb : 0 ≤ b ∧ b ≤ M*ν) : |a*b| ≤ M^2*ν^2 := by
    size [(abs_of_nonneg ha.1).trans_le ha.2, (abs_of_nonneg hb.1).trans_le hb.2]; exact le_of_eq (by ring)
  have W := h.transfer hF (a := fun ω => m.s ω*(m.X α ω*m.X β ω)) (c := fun ω => m.C α ω*m.C β ω) (n := M^2*ν^2)
    (R := 0) (by positivity) le_rfl (fun ω _ => full _ (fun ω u => two (h.fullX ω u α) (h.fullX ω u β)) ω)
    (fun ω g => two (h.goodC ω g α) (h.goodC ω g β)) fun ω g q b => by
      have u := (h.caps q b).2
      rw [u, one_mul, show m.X α ω*m.X β ω-m.C α ω*m.C β ω =
        (m.X α ω-m.C α ω)*m.X β ω+m.C α ω*(m.X β ω-m.C β ω) by ring]
      size [(h.root_order g q _).1, (abs_of_nonneg (h.fullX ω u β).1).trans_le (h.fullX ω u β).2,
        (h.products g α).2.2.2.1]
      exact le_of_eq (by ring)
  have V := h.transfer hF (a := fun ω => m.s ω*m.full α β ω) (c := m.cut α β) (n := M^2*ν^2)
    (R := M*(ν^2/T)) (by positivity) (by positivity) (fun ω _ => full _ (fun ω u => h.fullΔ ω u α β) ω)
    (fun ω g => h.goodΔ ω g α β) fun ω g q b => by
      have u := (h.caps q b).2
      have := (h.sizes ω).1
      rw [u, one_mul]
      exact (h.trans ω g u α β).trans (le_add_of_nonneg_left (by positivity))
  have E : ∫ ω, F (m.x ω)*((m.s ω*(m.X α ω*m.X β ω) : ℝ) : ℂ) ∂P =
      ∫ ω, F (m.x ω)*((m.s ω*m.full α β ω : ℝ) : ℂ) ∂P := by
    have := complex_test (P := P) (m := m) (w := fun ω => m.X α ω*m.X β ω-m.full α β ω) (fun F => by
      simp only [mul_sub]; rw [FiniteMean.sub, sub_eq_zero]; exact h.exch₂ F α β) F
    rw [← sub_eq_zero, ← this, ← FiniteMean.sub]
    congr 1; funext ω; push_cast; ring
  have Q := h.prod α β hF
  have e : (fun ω => m.C α ω*m.C β ω-d/(d-1)*(m.B α ω*m.B β ω)) =
      (d/(d-1)) • (fun ω => m.C α ω*m.C β ω-m.B α ω*m.B β ω-m.cut α β ω/d)+
      (1/(d-1)) • (m.cut α β-(fun ω => m.C α ω*m.C β ω)) := by
    funext ω
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [show d ≠ 0 by linarith]; ring
  have c0 : ‖d/(d-1)‖ ≤ M := by rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) d1.le)]; exact h.hc
  have c1 : ‖1/(d-1)‖ ≤ M := by
    have : 1/(d-1) = d/(d-1)-1 := by field_simp; ring
    rw [Real.norm_of_nonneg (by positivity)]; linarith [h.hc]
  have K : ‖ex P m F (m.cut α β)-ex P m F fun ω => m.C α ω*m.C β ω‖ ≤ L*(501*(M^5*(ν^2/T))) := by
    have := norm_sub_le_of_le W V
    rw [E, sub_sub_sub_cancel_left] at this
    have w1 : M^5*ν^3 ≤ M^5*(ν^2/T)/80 := by scale
    have w2 : M*(ν^2/T) ≤ M^5*(ν^2/T) := by scale
    refine this.trans ?_
    rw [← mul_add]
    gcongr
    linarith [show 0 ≤ M^5*(ν^2/T) by positivity]
  rw [e, map_add, map_smul, map_smul, map_sub]
  size [c0, c1]
  have w2 : M^2*(ν^2/T) ≤ M^6*(ν^2/T) := by scale
  have := mul_le_mul_of_nonneg_left w2 L0
  linarith [show 0 ≤ L*(M^6*(ν^2/T)) by positivity]

/-- Crude size of the zeroth-order factor. -/
lemma zeroth_le {ω : Ω} (hg : m.g ω = 1) (α : ι) : |zeroth m z k T ν α ω| ≤ 10*(M*ν)*(1+√(m.H T ω)) := by
  obtain ⟨p, t, s, M1, f⟩ := h.facts
  obtain ⟨P0, P1, -, C1, -⟩ := h.products hg α
  obtain ⟨l1, l2⟩ := h.linear hg α
  obtain ⟨-, q0, q1, -⟩ := h.unit α
  obtain ⟨κ0, κ1⟩ := h.coef α
  obtain ⟨B0, B1⟩ := h.goodB ω hg α
  have r := Real.sqrt_nonneg (m.H T ω)
  have w1 : ν/T ≤ M*ν/80 := by scale
  have w2 : M^2*ν^2 ≤ 1/16 := by scale
  have N : 0 ≤ M*ν := by positivity
  unfold zeroth
  size [(abs_of_pos κ0).trans_le κ1, (abs_of_pos q0).trans_le q1, (abs_of_nonneg P0).trans_le P1,
    (abs_of_nonneg B0).trans_le B1]
  nlinarith [mul_nonneg N r, mul_le_mul_of_nonneg_left w2 N, mul_le_mul_of_nonneg_right w1 r]

/-- **The first exchange identity on the minor, to second order.** -/
theorem expansion [DecidableEq ι] (hφ : Smooth T φ D L) (α : ι) :
    ‖ex P m φ (zeroth m z k T ν α)+
      ∑ β, ex P m (fun p => D p (dir β)) (fun ω => ((m.x ω).1 β-(m.y ω).1 β)*(m.C α ω-m.B α ω))+
      ex P m (fun p => D p scoreDir) (fun ω => ((m.x ω).2-(m.y ω).2)*(m.C α ω-m.B α ω))‖ ≤
      L*(12000*(M^6*(ν^3/T))) := by
  obtain ⟨p, t, s, M1, f⟩ := h.facts
  have L0 := hφ.nonneg
  let b (ω : Ω) : ℂ := φ (m.y ω)*((m.g ω*zeroth m z k T ν α ω : ℝ) : ℂ)+
    ((m.g ω*(m.C α ω-m.B α ω) : ℝ) : ℂ)*D (m.y ω) (m.x ω-m.y ω)
  have dec : ex P m φ (zeroth m z k T ν α)+
      ∑ β, ex P m (fun p => D p (dir β)) (fun ω => ((m.x ω).1 β-(m.y ω).1 β)*(m.C α ω-m.B α ω))+
      ex P m (fun p => D p scoreDir) (fun ω => ((m.x ω).2-(m.y ω).2)*(m.C α ω-m.B α ω)) = ∫ ω, b ω ∂P := by
    change ∫ ω, _ ∂P+∑ β, ∫ ω, _ ∂P+∫ ω, _ ∂P = _
    rw [← FiniteMean.sum, ← FiniteMean.add, ← FiniteMean.add]
    congr 1; funext ω
    have q (A : Pt ι →L[ℝ] ℂ) (u : Pt ι) : A u = ∑ β, (u.1 β : ℂ)*A (dir β)+(u.2 : ℂ)*A scoreDir := by
      have : u = ∑ β, u.1 β • dir β+u.2 • scoreDir := by
        refine Prod.ext ?_ ?_
        · funext γ; simp [dir, scoreDir, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
        · simp [dir, scoreDir, Prod.snd_sum]
      conv_lhs => rw [this]
      simp only [map_add, map_sum, map_smul, Complex.real_smul]
    simp only [b]
    rw [q (D (m.y ω)) (m.x ω-m.y ω), mul_add, mul_sum, add_assoc]
    congr 2
    · refine sum_congr rfl fun β _ => ?_
      simp only [Prod.fst_sub, Pi.sub_apply]; push_cast; ring
    · simp only [Prod.snd_sub]; push_cast; ring
  have pt (ω : Ω) : ‖φ (m.x ω)*((m.s ω*(m.X α ω-m.b α ω) : ℝ) : ℂ)-b ω‖ ≤
      36*(20*L*(M*ν))*m.H T ω+2400*L*M^5*ν*m.second T ν ω := by
    obtain ⟨σ0, E0, σ1, E1, σE, -⟩ := h.sizes ω
    have r := Real.sqrt_nonneg (m.H T ω)
    have N : 0 ≤ M*ν := by positivity
    refine h.glue (by positivity) (by positivity) ?_ ?_ ?_ ?_ ?_
    · by_cases q : φ (m.x ω) = 0
      · rw [q, zero_mul, norm_zero]; positivity
      have x : |m.s ω*(m.X α ω-m.b α ω)| ≤ 20*(M*ν) := by
        rcases h.s01 ω with u|u <;> rw [u]
        · rw [zero_mul, abs_zero]; positivity
        obtain ⟨X0, X1⟩ := h.fullX ω u α
        obtain ⟨b0, b1⟩ := hφ.box _ q α
        have b2 : |rt T (m.x ω) α| ≤ 4 := abs_le.mpr ⟨by linarith, b1⟩
        rw [one_mul, h.full_trace]
        size [(abs_of_nonneg X0).trans_le X1, b2,
          (abs_of_nonneg (Real.sqrt_nonneg _)).trans_le (h.sqrtk α).2.1]
        nlinarith
      size [hφ.val _, (Complex.norm_real _).trans_le x]; exact le_of_eq (by ring)
    · intro b
      rw [show φ (m.x ω) = 0 from by_contra fun q => b (hφ.box _ q), zero_mul]
    · intro g
      have δ : ‖m.x ω-m.y ω‖ ≤ 10 :=
        max_le ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun β => h.near β ω)
          ((h.goodS ω g).trans (by linarith [show M*ν^2 ≤ 10 by scale]))
      simp only [b, g, one_mul]
      size [hφ.val _, (Complex.norm_real _).trans_le (h.zeroth_le g α),
        (Complex.norm_real _).trans_le (h.products g α).2.2.2.2, (D (m.y ω)).le_of_opNorm_le_of_le (hφ.grad _) δ]
      nlinarith [mul_nonneg (mul_nonneg L0 N) r]
    · intro g; simp [b, g]
    · intro g q w
      obtain ⟨δ, -⟩ := h.shift_order g q
      obtain ⟨-, W0, W1, W2⟩ := h.root_order g q α
      have e : φ (m.x ω)*((m.s ω*(m.X α ω-m.b α ω) : ℝ) : ℂ) = φ (m.x ω)*((m.X α ω-m.b α ω : ℝ) : ℂ) := by
        by_cases q : φ (m.x ω) = 0
        · rw [q, zero_mul, zero_mul]
        · rw [w (hφ.box _ q), one_mul]
      have r : φ (m.x ω)*((m.X α ω-m.b α ω : ℝ) : ℂ)-b ω =
          (φ (m.x ω)-φ (m.y ω)-D (m.y ω) (m.x ω-m.y ω))*((m.X α ω-m.b α ω : ℝ) : ℂ)+
          φ (m.y ω)*((m.X α ω-m.b α ω-zeroth m z k T ν α ω : ℝ) : ℂ)+
          D (m.y ω) (m.x ω-m.y ω)*((m.X α ω-m.b α ω-(m.C α ω-m.B α ω) : ℝ) : ℂ) := by
        simp only [b, g, one_mul]; push_cast; ring
      rw [e, r]
      size [(hφ.taylor _ _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) δ 2) L0),
        (Complex.norm_real _).trans_le W0, (Complex.norm_real _).trans_le W1, (Complex.norm_real _).trans_le W2,
        hφ.val _, (D (m.y ω)).le_of_opNorm_le_of_le (hφ.grad _) δ]
      have := mul_le_mul_of_nonneg_left σE (by positivity : 0 ≤ L*(M^5*ν))
      linarith [show 0 ≤ L*(M^5*ν)*m.second T ν ω by positivity]
  obtain ⟨i1, -, i2⟩ := h.H_int
  have X := complex_test (P := P) (m := m) (h.exch · α) φ
  rw [dec, ← norm_neg, ← zero_sub, ← X, ← FiniteMean.sub]
  integrate pt
  have w : M*ν*(M*(ν^2/T)) ≤ M^6*(ν^3/T) := by scale
  have w' : L*(M^5*ν*(M*(ν^2/T))) = L*(M^6*(ν^3/T)) := by ring
  have j1 := mul_le_mul_of_nonneg_left i1 (by positivity : 0 ≤ 36*(20*L*(M*ν)))
  have j2 := mul_le_mul_of_nonneg_left i2 (by positivity : 0 ≤ 2400*L*M^5*ν)
  have j3 := mul_le_mul_of_nonneg_left w L0
  linarith [show 0 ≤ L*(M^6*(ν^3/T)) by positivity]

end Bounds
end SparseEdge.MicroLaw.Balance
