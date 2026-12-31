module

public import SparseEdge.Entrance.Tests
public import SparseEdge.Vertex.Scalar
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section


/-! # The balance at one deleted vertex: definitions

Delete one vertex from a sparse matrix. `Vertex` holds the statistics of one sample: x are the coordinates (V,
S) of the full matrix, the traces and a statistic of the graph, and y those of the minor, A and C are the two
Schur parameters, X = C/(|z-e|²+AC) is the diagonal entry of the resolvent at the vertex, B and b are the
normalized traces of the minor and of the full matrix. The indicator g marks a good minor with both list caps, s
marks the diagonal bound for the full matrix.

The balance argument compares X with b against a test of x, and every term with its mean at a fixed minor.
The second comparison is expressed by one predicate: `Small f ε` says that the gated mean of f against any test
of the minor with constant L is at most Lε. The estimates which depend on the law of the entries are the fields
of `Moments`; most of them are statements `Small f ε`. `Bounds` adds the relations between the scales
(`Scales`) and the exact identities of the deletion. The statistic S enters by its symmetry, its increment and
one correlation, `Paired`. The refined identity, called `certificate` in Lean, is derived from `Bounds` and
`Paired` alone in `Balance/Identity`. -/
noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate
namespace SparseEdge.MicroLaw.Balance
open Drift

variable {Ω ι : Type*}

/-- The statistics of the deleted vertex, as functions on the full sample space. -/
structure Vertex (Ω ι : Type*) where
  x : Ω → Pt ι
  y : Ω → Pt ι
  g : Ω → ℝ
  s : Ω → ℝ
  b : ι → Ω → ℝ
  B : ι → Ω → ℝ
  X : ι → Ω → ℝ
  A : ι → Ω → ℝ
  C : ι → Ω → ℝ
  Θ : ι → Ω → ℝ
  full : ι → ι → Ω → ℝ
  cut : ι → ι → Ω → ℝ
  e : ι → Ω → ℂ
  v : ι → Ω → ℂ

/-- The ratio 1+V/T of one coordinate. -/
def rt (T : ℝ) (p : Pt ι) (α : ι) : ℝ := ratio T (p.1 α)

/-- The support of the tests. -/
def Box (T : ℝ) (p : Pt ι) : Prop := ∀ α, 1/4 ≤ rt T p α ∧ rt T p α ≤ 4
/-- A neighbourhood of `Box` which contains the minor if the full matrix is in the box. -/
def Big (T : ℝ) (p : Pt ι) : Prop := ∀ α, 1/8 ≤ rt T p α ∧ rt T p α ≤ 5

variable [Fintype ι]

/-- A Lipschitz test supported in the box, with one constant for its size and its slope. -/
structure Test (T : ℝ) (F : Pt ι → ℂ) (L : ℝ) : Prop where
  nonneg : 0 ≤ L
  val : ∀ p, ‖F p‖ ≤ L
  lip : ∀ p q, ‖F p-F q‖ ≤ L*‖p-q‖
  box : ∀ p, F p ≠ 0 → Box T p

/-- The squared mixed errors at all indices. -/
def Vertex.Z (m : Vertex Ω ι) (ω : Ω) : ℝ := ∑ α, (‖m.e α ω‖^2+‖m.v α ω‖^2)

variable [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- The gated mean of f against a function F of the minor, as a linear map in f. -/
def ex (P : Measure Ω) [IsFiniteMeasure P] (m : Vertex Ω ι) (F : Pt ι → ℂ) : (Ω → ℝ) →ₗ[ℝ] ℂ where
  toFun f := ∫ ω, F (m.y ω)*((m.g ω*f ω : ℝ) : ℂ) ∂P
  map_add' f f' := by
    rw [← FiniteMean.add]; congr 1; funext ω; simp only [Pi.add_apply]; push_cast; ring
  map_smul' c f := by
    rw [RingHom.id_apply, Complex.real_smul, ← integral_const_mul]
    congr 1; funext ω; simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring

/-- The conditional mean of f at a good minor is of order ε, tested against functions of the minor. -/
def Small (P : Measure Ω) [IsFiniteMeasure P] (m : Vertex Ω ι) (T : ℝ) (f : Ω → ℝ) (ε : ℝ) : Prop :=
  ∀ ⦃F : Pt ι → ℂ⦄ ⦃L : ℝ⦄, Test T F L → ‖ex P m F f‖ ≤ L*ε

/-- The scales: the time T, the size ν⁻⁴ and the common loss M. The squared widths are k and the offsets o. -/
structure Scales (z : ι → ℂ) (k o : ι → ℝ) (T ν M d : ℝ) : Prop where
  large : 80 ≤ T
  pos : 0 < ν
  small : T^2*ν ≤ 1
  one : 1 ≤ M
  fine : M*ν ≤ 1/4
  hd : 1 < d
  hc : d/(d-1) ≤ M
  card : (Fintype.card ι : ℝ) ≤ M
  off : ∀ α, |o α|+1 ≤ M
  width : ∀ α, 1/2 ≤ k α ∧ k α ≤ 3
  shift : ∀ α, ‖z α‖^2 = 1+o α*ν^2

/-- **The estimates which depend on the law.** Two exceptional events, the squared mixed errors, the conditional
means of the products of A, B, C, e, v, and the defect at the half width. -/
structure Moments (P : Measure Ω) [IsFiniteMeasure P] (m : Vertex Ω ι) (z : ι → ℂ) (k : ι → ℝ) (half : ι → ι)
    (prim : ι → Prop) (T ν M d : ℝ) : Prop where
  lost : P.real {ω | Big T (m.y ω) ∧ m.g ω = 0} ≤ M*ν^4
  lost' : P.real {ω | Box T (m.x ω) ∧ m.s ω = 0} ≤ M*ν^4
  ward : ∫ ω, m.g ω*m.Z ω ∂P ≤ M*(ν^2/T)
  prod : ∀ α β, Small P m T (fun ω => m.C α ω*m.C β ω-m.B α ω*m.B β ω-m.cut α β ω/d) (M*(ν^2/T))
  mean : ∀ α, Small P m T (fun ω => m.C α ω-m.B α ω-ν^3*√(k α)*T+T*ν^2*m.B α ω) (M*(ν^3/T))
  indep₁ : ∀ β γ, Small P m T (fun ω => (m.A β ω-m.B β ω)*m.C γ ω) (M*(ν^3/T))
  indep₂ : ∀ α β γ, Small P m T (fun ω => (m.A β ω-m.B β ω)*(m.C α ω*m.C γ ω)) (M*(ν^4/T))
  lin₀ : ∀ β, Small P m T (fun ω => (conj (z β)*m.v β ω).re) (M*(ν^2/T))
  lin₁ : ∀ α β, Small P m T (fun ω => m.C α ω*(conj (z β)*m.v β ω).re) (M*(ν^3/T))
  lin₂ : ∀ α β, Small P m T (fun ω => m.C α ω*(conj (z β)*m.e β ω).re) (M*(ν^3/T))
  half : ∀ (w : Pt ι → ℝ), (∀ p, 0 ≤ w p) → ∀ β, prim β →
    ∫ ω, w (m.y ω)*(m.g ω*|m.A β ω*m.C β ω-m.Θ β ω|) ∂P ≤
      M*(ν^2/T)*∫ ω, w (m.y ω)*(m.g ω*(|(m.y ω).1 (half β)|+|(m.y ω).1 β|)) ∂P

/-- **The pairing of the statistic.** The second coordinate S of x is a statistic of the graph, for example the score.
Its increment at the vertex has the correlation ν²ρB with C. For the score ρ = 1/√d. -/
def Paired (P : Measure Ω) [IsFiniteMeasure P] (m : Vertex Ω ι) (T ν M ρ : ℝ) : Prop :=
  ∀ α, Small P m T (fun ω => ((m.x ω).2-(m.y ω).2)*(m.C α ω-m.B α ω)-ν^2*(ρ*m.B α ω)) (M*(ν^3/T))

/-- All facts about the deletion of one vertex which enter the balance. The fields listed here hold for each
sample, except for the exchange identities `exch` and `exch₂`, which express that all vertices are alike. -/
structure Bounds (P : Measure Ω) [IsFiniteMeasure P] (m : Vertex Ω ι) (z : ι → ℂ) (k o : ι → ℝ) (half : ι → ι)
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
  goodS : ∀ ω, m.g ω = 1 → |(m.x ω).2-(m.y ω).2| ≤ M*ν^2
  goodΔ : ∀ ω, m.g ω = 1 → ∀ α β, |m.cut α β ω| ≤ M^2*ν^2
  fullX : ∀ ω, m.s ω = 1 → ∀ α, 0 ≤ m.X α ω ∧ m.X α ω ≤ M*ν
  fullΔ : ∀ ω, m.s ω = 1 → ∀ α β, |m.full α β ω| ≤ M^2*ν^2
  root : ∀ ω α, m.X α ω = m.C α ω/(‖z α-m.e α ω‖^2+m.A α ω*m.C α ω)
  incr : ∀ ω α, (m.x ω).1 α-(m.y ω).1 α = jump (z α) (m.e α ω) (m.v α ω) (m.A α ω*m.C α ω) (m.Θ α ω)/k α
  exch : ∀ (F : Pt ι → ℝ) α, ∫ ω, F (m.x ω)*m.s ω*(m.X α ω-m.b α ω) ∂P = 0
  exch₂ : ∀ (F : Pt ι → ℝ) α β,
    ∫ ω, F (m.x ω)*m.s ω*(m.X α ω*m.X β ω) ∂P = ∫ ω, F (m.x ω)*m.s ω*m.full α β ω ∂P
  trans : ∀ ω, m.g ω = 1 → m.s ω = 1 → ∀ α β, |m.full α β ω-m.cut α β ω| ≤ M*(ν^2/T)

/-! ### Calculus of tests -/

section tests
variable {T : ℝ} {F : Pt ι → ℂ} {L : ℝ}

/-- A test times a ratio is a test. The support in the box makes the product bounded. -/
lemma Test.mul_rt (h : Test T F L) (hT : 1 ≤ T) (α : ι) : Test T (fun p => (rt T p α : ℂ)*F p) (5*L) := by
  have l (p q : Pt ι) : |rt T p α-rt T q α| ≤ ‖p-q‖ := by
    have e : rt T p α-rt T q α = (p.1 α-q.1 α)/T := by unfold rt ratio; ring
    rw [e, abs_div, abs_of_pos (by linarith : 0 < T)]
    exact (div_le_self (abs_nonneg _) hT).trans ((norm_le_pi_norm (p-q).1 α).trans (norm_fst_le _))
  have r (p : Pt ι) (q : F p ≠ 0) : |rt T p α| ≤ 4 := by
    rw [abs_of_nonneg (by linarith [(h.box p q α).1])]; exact (h.box p q α).2
  have L0 := h.nonneg
  have aux (p q : Pt ι) (hp : F p ≠ 0) : ‖(rt T p α : ℂ)*F p-rt T q α*F q‖ ≤ 5*L*‖p-q‖ := by
    have e : (rt T p α : ℂ)*F p-rt T q α*F q = rt T p α*(F p-F q)+((rt T p α-rt T q α : ℝ) : ℂ)*F q := by
      push_cast; ring
    rw [e]
    size [(Complex.norm_real _).trans_le (r p hp), h.lip p q, (Complex.norm_real _).trans_le (l p q), h.val q]
    exact le_of_eq (by ring)
  refine ⟨by linarith, fun p => ?_, fun p q => ?_, fun p hp => h.box p (right_ne_zero_of_mul hp)⟩
  · by_cases q : F p = 0
    · rw [q, mul_zero, norm_zero]; linarith
    · size [(Complex.norm_real _).trans_le (r p q), h.val p]; linarith
  · by_cases hp : F p = 0
    · by_cases hq : F q = 0
      · simp only [hp, hq, mul_zero, sub_self, norm_zero]; positivity
      · rw [norm_sub_rev, norm_sub_rev p]; exact aux q p hq
    · exact aux p q hp

/-- The modulus of a test is a test. -/
lemma Test.norm (h : Test T F L) : Test T (fun p => ((‖F p‖ : ℝ) : ℂ)) L :=
  ⟨h.nonneg, fun p => by simpa using h.val p, fun p q => by
    rw [← Complex.ofReal_sub, Complex.norm_real]; exact (abs_norm_sub_norm_le _ _).trans (h.lip p q),
    fun p hp => h.box p fun q => hp (by simp [q])⟩

variable {P : Measure Ω} [IsFiniteMeasure P] {m : Vertex Ω ι} {f f' : Ω → ℝ} {ε ε' c : ℝ}

/-! ### Calculus of small functions -/

/-- Errors add. -/
lemma Small.add (h : Small P m T f ε) (h' : Small P m T f' ε') : Small P m T (f+f') (ε+ε') := fun F L hF => by
  rw [map_add, mul_add]; exact (norm_add_le _ _).trans (add_le_add (h hF) (h' hF))

/-- Multiplication by a bounded constant. -/
lemma Small.smul (h : Small P m T f ε) (hc : |c| ≤ ε') : Small P m T (c • f) (ε'*ε) := fun F L hF => by
  rw [map_smul, norm_smul, mul_left_comm]
  exact mul_le_mul hc (h hF) (norm_nonneg _) ((abs_nonneg _).trans hc)

/-- Errors of a difference add. -/
lemma Small.sub (h : Small P m T f ε) (h' : Small P m T f' ε') : Small P m T (f-f') (ε+ε') := fun F L hF => by
  rw [map_sub, mul_add]; exact (norm_sub_le _ _).trans (add_le_add (h hF) (h' hF))

/-- Errors of a finite sum add. -/
lemma Small.sum {κ : Type*} {s : Finset κ} {f : κ → Ω → ℝ} {ε : κ → ℝ} (h : ∀ i ∈ s, Small P m T (f i) (ε i)) :
    Small P m T (∑ i ∈ s, f i) (∑ i ∈ s, ε i) := fun F L hF => by
  rw [map_sum, mul_sum]; exact norm_sum_le_of_le _ fun i hi => h i hi hF

/-- Multiplication by a ratio of the minor. -/
lemma Small.mul_rt (h : Small P m T f ε) (hT : 1 ≤ T) (α : ι) :
    Small P m T (fun ω => rt T (m.y ω) α*f ω) (5*ε) := fun F L hF => by
  have e : ex P m F (fun ω => rt T (m.y ω) α*f ω) = ex P m (fun p => (rt T p α : ℂ)*F p) f := by
    change ∫ _, _ ∂P = ∫ _, _ ∂P
    congr 1; funext ω; push_cast; ring
  rw [e]; exact (h (hF.mul_rt hT α)).trans_eq (by ring)

/-- Change of the function on bad samples, and of the bound. -/
lemma Small.congr (h : Small P m T f ε) (e : ∀ ω, m.g ω ≠ 0 → f' ω = f ω) (l : ε ≤ ε') : Small P m T f' ε' :=
  fun F L hF => by
    have : ex P m F f' = ex P m F f := by
      change ∫ _, _ ∂P = ∫ _, _ ∂P
      congr 1; funext ω
      by_cases q : m.g ω = 0
      · simp [q]
      · rw [e ω q]
    rw [this]; exact (h hF).trans (mul_le_mul_of_nonneg_left l hF.nonneg)

end tests
end SparseEdge.MicroLaw.Balance
