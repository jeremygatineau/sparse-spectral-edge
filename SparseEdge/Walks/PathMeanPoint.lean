module

public import SparseEdge.Balance.Close

@[expose] public section


/-! # Balance with a square-integrable statistic increment

This version of the vertex bounds in Balance/Point adds the squared
gated increment to the exceptional-event and Ward budget. In particular the
increment need not have any deterministic bound, even on good minors.
The other Schur estimates keep their constants. -/
noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate
namespace SparseEdge.MicroLaw.Balance
open Drift

variable {Ω ι : Type*} [Fintype ι] {m : Vertex Ω ι} {z : ι → ℂ} {k o : ι → ℝ} {T ν M d : ℝ}


variable [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- The exchange and Schur hypotheses with an integrated bound on the statistic. -/
structure MeanBounds (P : Measure Ω) [IsFiniteMeasure P] (m : Vertex Ω ι) (z : ι → ℂ) (k o : ι → ℝ) (half : ι → ι)
    (prim : ι → Prop) (T ν M d : ℝ) : Prop extends Scales z k o T ν M d, Moments P m z k half prim T ν M d where
  full_trace : ∀ α ω, m.b α ω = ν*√(k α)*rt T (m.x ω) α
  minor_trace : ∀ α ω, m.B α ω = ν*√(k α)*rt T (m.y ω) α
  near : ∀ α ω, |(m.x ω).1 α-(m.y ω).1 α| ≤ 10
  g01 : ∀ ω, m.g ω = 0 ∨ m.g ω = 1
  s01 : ∀ ω, m.s ω = 0 ∨ m.s ω = 1
  big : ∀ ω, m.g ω = 1 → Big T (m.y ω)
  goodA : ∀ ω, m.g ω = 1 → ∀ α, 0 ≤ m.A α ω ∧ m.A α ω ≤ M*ν
  goodC : ∀ ω, m.g ω = 1 → ∀ α, 0 ≤ m.C α ω ∧ m.C α ω ≤ M*ν
  goodB : ∀ ω, m.g ω = 1 → ∀ α, 0 ≤ m.B α ω ∧ m.B α ω ≤ M*ν
  goodΘ : ∀ ω α, |m.Θ α ω| ≤ m.A α ω*m.C α ω
  stepSq : ∫ ω, (m.g ω*((m.x ω).2-(m.y ω).2))^2 ∂P ≤ M*ν^4
  goodΔ : ∀ ω, m.g ω = 1 → ∀ α β, |m.cut α β ω| ≤ M^2*ν^2
  fullX : ∀ ω, m.s ω = 1 → ∀ α, 0 ≤ m.X α ω ∧ m.X α ω ≤ M*ν
  fullΔ : ∀ ω, m.s ω = 1 → ∀ α β, |m.full α β ω| ≤ M^2*ν^2
  root : ∀ ω α, m.X α ω = m.C α ω/(‖z α-m.e α ω‖^2+m.A α ω*m.C α ω)
  incr : ∀ ω α, (m.x ω).1 α-(m.y ω).1 α = jump (z α) (m.e α ω) (m.v α ω) (m.A α ω*m.C α ω) (m.Θ α ω)/k α
  exch : ∀ (F : Pt ι → ℝ) α, ∫ ω, F (m.x ω)*m.s ω*(m.X α ω-m.b α ω) ∂P = 0
  exch₂ : ∀ (F : Pt ι → ℝ) α β,
    ∫ ω, F (m.x ω)*m.s ω*(m.X α ω*m.X β ω) ∂P = ∫ ω, F (m.x ω)*m.s ω*m.full α β ω ∂P
  trans : ∀ ω, m.g ω = 1 → m.s ω = 1 → ∀ α β, |m.full α β ω-m.cut α β ω| ≤ M*(ν^2/T)
/-- Exceptional events and the squared mixed errors. -/
def Vertex.pathH (m : Vertex Ω ι) (T : ℝ) (ω : Ω) : ℝ := m.lost T ω+m.g ω*m.Z ω+(m.g ω*((m.x ω).2-(m.y ω).2))^2
/-- The size of first-order quantities. -/
def Vertex.pathFirst (m : Vertex Ω ι) (T ν : ℝ) (ω : Ω) : ℝ := √(m.pathH T ω)+ν^2
/-- The size of second-order quantities. -/
def Vertex.pathSecond (m : Vertex Ω ι) (T ν : ℝ) (ω : Ω) : ℝ := m.pathH T ω+ν^2/T

omit [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
/-- The mixed errors of a good sample. -/
lemma Vertex.pathMixed (m : Vertex Ω ι) (T : ℝ) {ω : Ω} (g : m.g ω = 1) (α : ι) :
    ‖m.e α ω‖^2+‖m.v α ω‖^2 ≤ m.pathH T ω ∧ ‖m.e α ω‖ ≤ √(m.pathH T ω) ∧ ‖m.v α ω‖ ≤ √(m.pathH T ω) := by
  have a : ‖m.e α ω‖^2+‖m.v α ω‖^2 ≤ m.pathH T ω := by
    refine (single_le_sum (f := fun α => ‖m.e α ω‖^2+‖m.v α ω‖^2) (fun _ _ => by positivity) (mem_univ α)).trans ?_
    unfold Vertex.pathH
    rw [g, one_mul]
    exact (le_add_of_nonneg_left (m.lost_nonneg T ω)).trans (le_add_of_nonneg_right (sq_nonneg _))
  exact ⟨a, Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖m.v α ω‖]),
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖m.e α ω‖])⟩

variable {P : Measure Ω} [IsProbabilityMeasure P]
  {half : ι → ι} {prim : ι → Prop} {ω : Ω}

namespace MeanBounds
variable (h : MeanBounds P m z k o half prim T ν M d)
include h

lemma gZ (ω : Ω) : 0 ≤ m.g ω*m.Z ω :=
  mul_nonneg (by rcases h.g01 ω with q|q <;> simp [q]) (sum_nonneg fun _ _ => by positivity)

/-- H is nonnegative. -/
lemma H0 (ω : Ω) : 0 ≤ m.pathH T ω :=
  add_nonneg (add_nonneg (m.lost_nonneg T ω) (h.gZ ω)) (sq_nonneg _)

lemma path_step (ω : Ω) (g : m.g ω = 1) : |(m.x ω).2-(m.y ω).2| ≤ √(m.pathH T ω) :=
  Real.le_sqrt_of_sq_le (by
    rw [sq_abs]
    have q := le_add_of_nonneg_left (a := (m.g ω*((m.x ω).2-(m.y ω).2))^2) (add_nonneg (m.lost_nonneg T ω) (h.gZ ω))
    unfold Vertex.pathH; simpa only [g, one_mul] using q)

/-- If the full matrix is in the box, then the minor is in the larger box. -/
lemma big_of_box (q : Box T (m.x ω)) : Big T (m.y ω) := fun α => by
  have n := abs_le.mp (h.near α ω)
  have t := h.large
  obtain ⟨a, b⟩ := q α
  have e : rt T (m.x ω) α-rt T (m.y ω) α = ((m.x ω).1 α-(m.y ω).1 α)/T := by unfold rt ratio; ring
  have u : ((m.x ω).1 α-(m.y ω).1 α)/T ≤ 1/8 := by rw [div_le_iff₀ h.T0]; linarith
  have l : -(1/8) ≤ ((m.x ω).1 α-(m.y ω).1 α)/T := by rw [le_div_iff₀ h.T0]; linarith
  constructor <;> linarith

/-- If H is small and the full matrix is in the box, the sample passes all caps. -/
lemma caps (q : 16*m.pathH T ω < 1) (b : Box T (m.x ω)) : m.g ω = 1 ∧ m.s ω = 1 := by
  have z0 := h.gZ ω
  have δ0 := sq_nonneg (m.g ω*((m.x ω).2-(m.y ω).2))
  have n (s : Set Ω) : 0 ≤ s.indicator (1 : Ω → ℝ) ω := Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  unfold Vertex.pathH Vertex.lost at q
  refine ⟨(h.g01 ω).resolve_left fun g => ?_, (h.s01 ω).resolve_left fun s => ?_⟩
  · rw [Set.indicator_of_mem (s := {ω | Big T (m.y ω) ∧ m.g ω = 0}) ⟨h.big_of_box b, g⟩, Pi.one_apply] at q
    linarith [n {ω | Box T (m.x ω) ∧ m.s ω = 0}]
  · rw [Set.indicator_of_mem (s := {ω | Box T (m.x ω) ∧ m.s ω = 0}) ⟨b, s⟩, Pi.one_apply] at q
    linarith [n {ω | Big T (m.y ω) ∧ m.g ω = 0}]

/-- The mean of H, and with it of the first- and second-order sizes. -/
lemma H_int : ∫ ω, m.pathH T ω ∂P ≤ 3*(M*(ν^2/T)) ∧ ∫ ω, m.pathFirst T ν ω ∂P ≤ 5*M*ν ∧
    ∫ ω, m.pathSecond T ν ω ∂P ≤ 4*(M*(ν^2/T)) := by
  obtain ⟨p, _, _, _, _⟩ := h.facts
  have ind (s : Set Ω) : ∫ ω, s.indicator 1 ω ∂P = P.real s := integral_indicator_one (Set.toFinite s).measurableSet
  have u : M*ν^4 ≤ M*(ν^2/T)/2 := by scale
  have A : ∫ ω, m.pathH T ω ∂P ≤ 3*(M*(ν^2/T)) := by
    unfold Vertex.pathH Vertex.lost
    mean_simp [ind]
    linarith [h.ward, h.lost, h.lost', h.stepSq, show 0 ≤ M*ν^4 by positivity]
  refine ⟨A, ?_, ?_⟩
  · have pt (ω : Ω) : m.pathFirst T ν ω ≤ 1/ν*m.pathH T ω+(ν+ν^2) := by
      have s := Real.sq_sqrt (h.H0 ω)
      have : 1/ν*m.pathH T ω+ν-√(m.pathH T ω) = ((√(m.pathH T ω)-ν)^2+√(m.pathH T ω)*ν)/ν := by
        nth_rw 1 [← s]; field_simp; ring
      have : 0 ≤ ((√(m.pathH T ω)-ν)^2+√(m.pathH T ω)*ν)/ν := by positivity
      unfold Vertex.pathFirst; linarith
    integrate pt
    have e : 1/ν*(M*(ν^2/T)) ≤ M*ν := by scale
    have f : ν ≤ M*ν := by scale
    have g : ν^2 ≤ M*ν := by scale
    have := mul_le_mul_of_nonneg_left A (by positivity : 0 ≤ 1/ν)
    linarith
  · unfold Vertex.pathSecond
    mean_simp
    have : ν^2/T ≤ M*(ν^2/T) := by scale
    linarith

/-- The relations between the two sizes, as input of `scale`. -/
lemma sizes (ω : Ω) : 0 < m.pathFirst T ν ω ∧ 0 < m.pathSecond T ν ω ∧ ν^2 ≤ m.pathFirst T ν ω ∧ ν^2/T ≤ m.pathSecond T ν ω ∧
    m.pathFirst T ν ω^2 ≤ 2*m.pathSecond T ν ω ∧ √(m.pathH T ω) ≤ m.pathFirst T ν ω ∧ m.pathH T ω ≤ m.pathSecond T ν ω := by
  obtain ⟨p, _, _, _, _⟩ := h.facts
  have H0 := h.H0 ω
  have s := Real.sq_sqrt H0
  have s0 := Real.sqrt_nonneg (m.pathH T ω)
  have q : ν^4 ≤ ν^2/T := by scale
  have : 0 < ν^2/T := by positivity
  unfold Vertex.pathFirst Vertex.pathSecond
  refine ⟨by positivity, by positivity, by linarith, by linarith, ?_, by nlinarith, by linarith⟩
  nlinarith [sq_nonneg (√(m.pathH T ω)-ν^2)]

/-- **Bad samples.** Two functions which live on the box of the full matrix and on the good minors are close if they
are close on the good samples with small H. -/
lemma glue {E : Type*} [NormedAddCommGroup E] {a b : E} {n R : ℝ} (hn : 0 ≤ n) (hR : 0 ≤ R) (ha : ‖a‖ ≤ n)
    (ha0 : ¬ Box T (m.x ω) → a = 0) (hb : m.g ω = 1 → ‖b‖ ≤ n*(1+√(m.pathH T ω))) (hb0 : m.g ω = 0 → b = 0)
    (near : m.g ω = 1 → 16*m.pathH T ω < 1 → (Box T (m.x ω) → m.s ω = 1) → ‖a-b‖ ≤ R) :
    ‖a-b‖ ≤ 36*n*m.pathH T ω+R := by
  have H0 := h.H0 ω
  by_cases q : 16*m.pathH T ω < 1
  · have nH : 0 ≤ 36*n*m.pathH T ω := by positivity
    rcases h.g01 ω with g|g
    · rw [hb0 g, ha0 fun b => by simpa [g] using (h.caps q b).1, sub_zero, norm_zero]; positivity
    · linarith [near g q fun b => (h.caps q b).2]
  · have b' : ‖b‖ ≤ n*(1+√(m.pathH T ω)) := by
      rcases h.g01 ω with g|g
      · rw [hb0 g, norm_zero]; positivity
      · exact hb g
    have r : √(m.pathH T ω) ≤ 4*m.pathH T ω := by rw [Real.sqrt_le_left (by positivity)]; nlinarith
    refine (norm_sub_le _ _).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left r hn, mul_nonneg hn (by linarith : 0 ≤ 16*m.pathH T ω-1)]

/-! ### Regular samples -/

/-- The products at a good sample. -/
lemma products (hg : m.g ω = 1) (α : ι) : 0 ≤ m.A α ω*m.C α ω ∧ m.A α ω*m.C α ω ≤ M^2*ν^2 ∧
    |m.Θ α ω| ≤ M^2*ν^2 ∧ |m.C α ω| ≤ M*ν ∧ |m.C α ω-m.B α ω| ≤ M*ν := by
  obtain ⟨a, a'⟩ := h.goodA ω hg α
  obtain ⟨c, c'⟩ := h.goodC ω hg α
  obtain ⟨b, b'⟩ := h.goodB ω hg α
  have p : m.A α ω*m.C α ω ≤ M^2*ν^2 := (mul_le_mul a' c' c (a.trans a')).trans_eq (by ring)
  exact ⟨by positivity, p, (h.goodΘ ω α).trans p, by rwa [abs_of_nonneg c], abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- The linear terms of the mixed errors at a good sample. -/
lemma linear (hg : m.g ω = 1) (α : ι) : |(conj (z α)*m.e α ω).re| ≤ 9/8*√(m.pathH T ω) ∧
    |(conj (z α)*m.v α ω).re| ≤ 9/8*√(m.pathH T ω) := by
  obtain ⟨a, -, -⟩ := unit_norm (h.unit α).1
  obtain ⟨-, e, v⟩ := m.pathMixed T hg α
  constructor <;> refine (re_conj_le _ _).trans ?_ <;> gcongr

/-- The increment of the trace. -/
lemma trace_incr (ω : Ω) (α : ι) : m.b α ω-m.B α ω =
    ν/(√(k α)*T)*jump (z α) (m.e α ω) (m.v α ω) (m.A α ω*m.C α ω) (m.Θ α ω) := by
  have t := h.T0
  obtain ⟨s, -, s2⟩ := h.sqrtk α
  have k0 : 0 < k α := by linarith [(h.width α).1]
  have i := h.incr ω α
  rw [eq_div_iff k0.ne'] at i
  rw [h.full_trace, h.minor_trace, ← i]
  nth_rw 4 [← s2]
  unfold rt ratio; field_simp; ring

/-- The first- and second-order parts of the products and of the mixed errors. -/
lemma orders (ω : Ω) : √(m.pathH T ω)+M^2*ν^2 ≤ M^2*m.pathFirst T ν ω ∧ m.pathH T ω+M^4*ν^4 ≤ M^4*m.pathSecond T ν ω ∧
    M*ν^2 ≤ M^2*m.pathFirst T ν ω ∧ M^3*ν^4 ≤ M^4*m.pathSecond T ν ω := by
  obtain ⟨p, t, s, M1, -⟩ := h.facts
  obtain ⟨σ0, E0, σ1, E1, -, -, -⟩ := h.sizes ω
  have M2 : 1 ≤ M^2 := one_le_pow₀ M1
  have M4 : 1 ≤ M^4 := one_le_pow₀ M1
  have q : M^4*ν^4 ≤ M^4*(ν^2/T) := by scale [p, t, s, M1]
  refine ⟨?_, ?_, by scale [p, M1, σ0, σ1], by scale [p, t, s, M1, E0, E1]⟩
  · unfold Vertex.pathFirst; nlinarith [Real.sqrt_nonneg (m.pathH T ω)]
  · unfold Vertex.pathSecond; nlinarith [h.H0 ω]

/-- The trace increment at a regular sample. -/
lemma jump_order (hg : m.g ω = 1) (hH : 16*m.pathH T ω < 1) (α : ι) : ‖m.e α ω‖ ≤ 1/4 ∧
    |jump (z α) (m.e α ω) (m.v α ω) (m.A α ω*m.C α ω) (m.Θ α ω)| ≤ 6*(M^2*m.pathFirst T ν ω) ∧
    |jump (z α) (m.e α ω) (m.v α ω) (m.A α ω*m.C α ω) (m.Θ α ω)| ≤ 2 ∧
    |jump (z α) (m.e α ω) (m.v α ω) (m.A α ω*m.C α ω) (m.Θ α ω)-(m.Θ α ω-(conj (z α)*m.v α ω).re)/‖z α‖^2| ≤
      100*(M^4*m.pathSecond T ν ω) := by
  obtain ⟨p, -, -, M1, f⟩ := h.facts
  obtain ⟨H1, e1, v1⟩ := m.pathMixed T hg α
  obtain ⟨P0, P1, -⟩ := h.products hg α
  obtain ⟨a1, a2, -⟩ := h.orders ω
  have r1 : √(m.pathH T ω) ≤ 1/4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have P2 : (m.A α ω*m.C α ω)^2 ≤ M^4*ν^4 := (pow_le_pow_left₀ P0 P1 2).trans_eq (by ring)
  have w : M^2*ν^2 ≤ 1/16 := by scale [p, f, M1]
  obtain ⟨J1, J2⟩ := jump_bounds (v := m.v α ω) (h.unit α).1 (e1.trans r1) P0 (h.goodΘ ω α)
  exact ⟨e1.trans r1, J1.trans (by linarith), J1.trans (by linarith), J2.trans (by unfold cost; linarith)⟩

/-- **The displacement at a regular sample**, to first order and, in each coordinate, to second order. -/
lemma shift_order (hg : m.g ω = 1) (hH : 16*m.pathH T ω < 1) : ‖m.x ω-m.y ω‖ ≤ 12*(M^2*m.pathFirst T ν ω) ∧
    ∀ β, |(m.x ω).1 β-(m.y ω).1 β-(m.Θ β ω-(conj (z β)*m.v β ω).re*(1/‖z β‖^2))/k β| ≤
      204*(M^4*m.pathSecond T ν ω) := by
  obtain ⟨-, -, w1, w2⟩ := h.orders ω
  obtain ⟨σ0, E0, -⟩ := h.sizes ω
  have M0 : 0 < M := by linarith [h.one]
  have n : 0 ≤ 12*(M^2*m.pathFirst T ν ω) := by positivity
  refine ⟨max_le ((pi_norm_le_iff_of_nonneg n).mpr fun β => ?_) ((h.path_step ω hg).trans (by
    have u : m.pathFirst T ν ω ≤ M^2*m.pathFirst T ν ω := le_mul_of_one_le_left σ0.le (one_le_pow₀ h.one)
    linarith [(h.sizes ω).2.2.2.2.2.1])), fun β => ?_⟩
  · have kb := (h.width β).1
    change |(m.x ω).1 β-(m.y ω).1 β| ≤ _
    rw [h.incr ω β, abs_div, abs_of_pos (by linarith : 0 < k β), div_le_iff₀ (by linarith)]
    nlinarith [(h.jump_order hg hH β).2.1]
  · have kb := (h.width β).1
    have K : 0 < M^4*m.pathSecond T ν ω := by positivity
    rw [h.incr ω β, ← sub_div, abs_div, abs_of_pos (by linarith : 0 < k β), div_le_iff₀ (by linarith)]
    trans 102*(M^4*m.pathSecond T ν ω)
    · have J := (h.jump_order hg hH β).2.2.2
      generalize jump _ _ _ _ _ = j at *
      rw [show j-(m.Θ β ω-(conj (z β)*m.v β ω).re*(1/‖z β‖^2)) =
        (j-(m.Θ β ω-(conj (z β)*m.v β ω).re)/‖z β‖^2)+m.Θ β ω*(1/‖z β‖^2-1) by ring]
      size [(h.products hg β).2.2.1, (h.unit β).2.2.2.2.1]
      linarith
    · nlinarith

/-- **The root entry at a regular sample.** Here X-b is found to first and to second order. -/
lemma root_order (hg : m.g ω = 1) (hH : 16*m.pathH T ω < 1) (α : ι) :
    |m.X α ω-m.C α ω| ≤ 18*(M^3*ν*m.pathFirst T ν ω) ∧ |m.X α ω-m.b α ω| ≤ 6*(M*ν) ∧
    |m.X α ω-m.b α ω-(m.C α ω-m.B α ω)| ≤ 19*(M^3*ν*m.pathFirst T ν ω) ∧
    |m.X α ω-m.b α ω-zeroth m z k T ν α ω| ≤ 206*(M^5*ν*m.pathSecond T ν ω) := by
  obtain ⟨p, t, -, M1, -⟩ := h.facts
  obtain ⟨σ0, E0, -, E1, -⟩ := h.sizes ω
  obtain ⟨a1, a2, w1, -⟩ := h.orders ω
  obtain ⟨H1, e1, -⟩ := m.pathMixed T hg α
  obtain ⟨P0, P1, Θ1, C1, -⟩ := h.products hg α
  obtain ⟨z1, q0, q1, -, q2, -⟩ := h.unit α
  obtain ⟨κ0, κ1⟩ := h.coef α
  obtain ⟨e2, J1, J3, J2⟩ := h.jump_order hg hH α
  have κ2 := (abs_of_pos κ0).trans_le κ1
  have w3 : ν/T*(M^2*m.pathFirst T ν ω) ≤ M^3*ν*m.pathFirst T ν ω/80 := by scale [p, t, M1, σ0]
  have w4 : ν/T*(M^4*m.pathSecond T ν ω) ≤ M^5*ν*m.pathSecond T ν ω/80 := by scale [p, t, M1, E0]
  have w5 : ν/T*(M^2*ν^2) ≤ M^5*ν*m.pathSecond T ν ω := by scale [p, t, M1, E0, E1]
  have w6 : ν/T ≤ M*ν/80 := by scale [p, t, M1]
  have P2 : (m.A α ω*m.C α ω)^2 ≤ M^4*ν^4 := (pow_le_pow_left₀ P0 P1 2).trans_eq (by ring)
  have e3 : ‖m.e α ω‖^2 ≤ m.pathH T ω := by linarith [sq_nonneg ‖m.v α ω‖]
  obtain ⟨R1, R2⟩ := reciprocal z1 e2 P0
  have Q := (denom z1 e2 P0).1
  have Q : |1/(‖z α-m.e α ω‖^2+m.A α ω*m.C α ω)| ≤ 4 := by
    rw [abs_of_pos (by positivity), div_le_iff₀ (by linarith)]; linarith
  have X1 : m.X α ω = m.C α ω*(1/(‖z α-m.e α ω‖^2+m.A α ω*m.C α ω)) := by rw [h.root]; ring
  have inc := h.trace_incr ω α
  have B1 := h.goodB ω hg α
  generalize 1/(‖z α-m.e α ω‖^2+m.A α ω*m.C α ω) = i at *
  generalize jump _ _ _ _ _ = j at *
  have x1 : |m.X α ω-m.C α ω| ≤ 18*(M^3*ν*m.pathFirst T ν ω) := by
    rw [X1, show m.C α ω*i-m.C α ω = m.C α ω*((i-1/‖z α‖^2)+(1/‖z α‖^2-1)) by ring]
    size
    have : 16*(‖m.e α ω‖+m.A α ω*m.C α ω)+2*(M*ν^2) ≤ 18*(M^2*m.pathFirst T ν ω) := by linarith
    exact (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq (by ring)
  have S0 : 0 ≤ M^3*ν*m.pathFirst T ν ω := by positivity
  have T0 : 0 ≤ M^5*ν*m.pathSecond T ν ω := by positivity
  have N0 : 0 ≤ M*ν := by positivity
  refine ⟨x1, ?_, ?_, ?_⟩
  · rw [show m.X α ω-m.b α ω = m.C α ω*i-m.B α ω-(m.b α ω-m.B α ω) by rw [X1]; ring, inc]
    size [κ2, J3, (abs_of_nonneg B1.1).trans_le B1.2]
    linarith
  · rw [show m.X α ω-m.b α ω-(m.C α ω-m.B α ω) = (m.X α ω-m.C α ω)-(m.b α ω-m.B α ω) by ring, inc]
    size [κ2, J1]; linarith
  · have e : m.X α ω-m.b α ω-zeroth m z k T ν α ω =
        m.C α ω*(i-1/‖z α‖^2-(2*(conj (z α)*m.e α ω).re-m.A α ω*m.C α ω)/(‖z α‖^2)^2)-
        ν/(√(k α)*T)*(j-(m.Θ α ω-(conj (z α)*m.v α ω).re)/‖z α‖^2)-ν/(√(k α)*T)*(m.Θ α ω*(1/‖z α‖^2)) := by
      unfold zeroth; rw [X1]; linear_combination -inc
    rw [e]
    size [κ2, (abs_of_pos q0).trans_le q1]
    have := mul_le_mul_of_nonneg_left ((add_le_add e3 P2).trans a2) (by positivity : 0 ≤ 200*(M*ν))
    linarith

end MeanBounds
end SparseEdge.MicroLaw.Balance
