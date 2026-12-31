module

public import SparseEdge.Exploration.Diagonal
public import SparseEdge.Matrix.Centered
public import SparseEdge.Matrix.UnitShift
public import SparseEdge.Vertex.Degree
public import SparseEdge.Vertex.Schur
public import SparseEdge.Vertex.Tilted

@[expose] public section


/-! # Means and caps of the Schur data of `Vertex/Centered`

Conditionally on the minor the two lists of the deleted vertex are independent Bernoulli lists
(`vertex_split`), and the mean of the incoming quadratic form is u + α·B with B the count per vertex
over u (`in_mean`). If the diagonal of the resolvent is at most H, then a list of weight `wt` has
both quadratic forms at most u + wt²·H (`forms_le`). The main result `core_diagonals` says that with
high probability the diagonal is at most a subpower times its natural size, for all matrices up to
size N and all widths. -/
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped NNReal ComplexConjugate
namespace SparseEdge.MicroLaw.Signed.NoisyClose
open Drift Green Green.Micro SingularValues Resolvent
open Balance.Site.Data (listDeg form_cap imagBlock_form)
variable {n : ℕ}

section lists
variable {d : ℝ≥0} {p : unitInterval} {u H : ℝ}

/-- The weight of a list: the sum of the absolute values of its centered entries. -/
def wt (d : ℝ≥0) (p : unitInterval) (y : Fin n → Bool) := ∑ i, |coord d p i y|

/-- The weight of a list is nonnegative. -/
lemma wt_nonneg (y : Fin n → Bool) : 0 ≤ wt d p y := sum_nonneg fun _ _ => abs_nonneg _

/-- A centered bit is at most the bit plus p, and at most 1. -/
lemma bit_le (hd : 1 < (d:ℝ)) (b : Bool) :
    |centerBit d p b| ≤ (if b then (1:ℝ) else 0)+p.val ∧ |centerBit d p b| ≤ 1 := by
  have sd : 1 ≤ √(d:ℝ) := Real.one_le_sqrt.mpr hd.le
  have p0 := p.2.1
  have p1 := p.2.2
  unfold centerBit
  rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
  constructor <;> refine (div_le_self (abs_nonneg _) sd).trans ?_ <;> rw [abs_le] <;>
    cases b <;> simp only [ite_true,ite_false,Bool.false_eq_true] <;> constructor <;> linarith

/-- The weight is at most the degree plus d, and at most the length of the list. -/
lemma wt_le (hd : 1 < (d:ℝ)) (hp : n*p.val ≤ d) (y : Fin n → Bool) :
    wt d p y ≤ listDeg y+d ∧ wt d p y ≤ n := by
  constructor
  · refine (sum_le_sum fun i _ => (bit_le hd (y i)).1).trans ?_
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact add_le_add le_rfl hp
  · exact (sum_le_sum fun i _ => (bit_le hd (y i)).2).trans (by simp)

/-- The diagonal of the resolvent is at most H in both blocks. -/
def Low (H u : ℝ) (Q : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ k : Copy n, (res u Q k k).im ≤ H

/-- A list of weight `wt` has both quadratic forms at most u + wt²·H. -/
lemma forms_le (hu : 0 < u) {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℂ} (h : Low H u Q)
    (y : Fin m → Bool) :
    inForm d p (herm Q) u y ≤ u+wt d p y^2*H ∧
    outForm d p (herm Q) u y ≤ u+wt d p y^2*H := by
  have pos := imagBlock_form (n := m) (herm_isHermitian Q) hu
  exact ⟨add_le_add le_rfl (form_cap _ (pos Sum.inl) (fun i => h (.inl i)) _),
    add_le_add le_rfl (form_cap _ (pos Sum.inr) (fun i => h (.inr i)) _)⟩

end lists

variable (d : ℝ≥0)

/-- The mean of the incoming quadratic form over the list. -/
lemma in_mean (p : unitInterval) {u : ℝ} (hu : 0 < u) (Q : Matrix (Fin n) (Fin n) ℂ) :
    (∫ y, inForm d p (herm Q) u y ∂bitLaw (Fin n) p) = u+alpha n d p*normTrace (size n) u Q := by
  have t : ∑ i, imagBlock (herm Q) u Sum.inl i i = ∑ i, imagDiag u Q i := rfl
  have := size_pos n
  rw [show inForm d p (herm Q) u = quadratic d p (imagBlock (herm Q) u Sum.inl) u from rfl,quadratic_mean,quadMean,t,
    normTrace_diag hu,alpha]
  field_simp

/-- The minor, the incoming list and the outgoing list of a vertex are independent. -/
lemma vertex_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [SecondCountableTopology E] (s : ℝ) (k : Fin (n+1))
    (F : Sample n → (Fin n → Bool) → Bool × (Fin n → Bool) → E) :
    let p := tilt d s (n+1)
    ∫ A, F (cutBits k A) (low k A) (out k A) ∂bernoulliMatrix (n+1) p =
      ∫ M, ∫ y, ∫ x, F M y x ∂Green.Micro.fresh n p ∂bitLaw (Fin n) p ∂bernoulliMatrix n p :=
  tilted_split d (fun _ => s) k F

/-- The minor alone has the law of a matrix of size n. -/
lemma split_minor (s : ℝ) (k : Fin (n+1)) (f : Sample n → ℝ) :
    let p := tilt d s (n+1)
    ∫ A, f (cutBits k A) ∂bernoulliMatrix (n+1) p = ∫ b, f b ∂bernoulliMatrix n p :=
  (vertex_split d s k fun b _ _ => f b).trans (by simp)

/-- Diagonal estimate for centered matrices of size at most N at normalization N. -/
def Caps (d : ℝ≥0) (z : ℂ) (c : ℝ) (N : ℕ) : Prop :=
  ∀ m : ℕ, m ≤ N → ∀ p : unitInterval, (N:ℝ)*p.val ≤ d → ∀ u : ℝ, 0 < u →
    (bernoulliMatrix m p).real {A | HighDiag (core d p z A) u N c} ≤ 2*c/N

/-- The centered matrix is an exploration matrix with a constant shift. -/
lemma core_explore {d : ℝ≥0} (N : ℝ) (hN : 0 < N) (p : unitInterval) (z : ℂ) (A : Sample n) :
    exploreShift d N z ((-(N*p.val/√(d:ℝ)) : ℝ) : ℂ) A = core d p z A := by
  ext i j : 1
  have e : ((-(N*p.val/√(d:ℝ)) : ℝ) : ℂ)/(N:ℂ) = ((-(p.val/√(d:ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div]; congr 1; field_simp
  change shifted d z A i j+((-(N*p.val/√(d:ℝ)) : ℝ) : ℂ)/(N:ℂ) = _
  rw [e]
  simp only [shifted,core,of_apply,sub_div,Complex.ofReal_sub,Complex.ofReal_neg]
  ring

/-- **Adaptive diagonals of the centered matrix**, for all sizes up to N. -/
lemma core_diagonals {d : ℝ≥0} (hd : 1 < (d:ℝ)) :
    ∃ c : ℕ → ℝ, Subpower c ∧ ∀ᶠ N : ℕ in atTop, 0 ≤ c N ∧
      ∀ z : ℂ, ‖z-unitDir z‖ ≤ 1/(N:ℝ)^(1/4:ℝ) → Caps d z (c N) N := by
  obtain ⟨c,hc,h⟩ := adaptive_diagonals hd (√(d:ℝ)) (α := 1/4) (by norm_num)
  refine ⟨c,hc,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with N hN np
  refine ⟨hN.1,fun z hz n hn p hp u hu => ?_⟩
  have Np : (0:ℝ) < N := by exact_mod_cast np
  have dp := zero_lt_one.trans hd
  have t : ‖((-((N:ℝ)*p.val/√(d:ℝ)) : ℝ) : ℂ)‖ ≤ √(d:ℝ) := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_nonneg (by have := p.2.1; positivity),
      div_le_iff₀ (Real.sqrt_pos.mpr dp),Real.mul_self_sqrt dp.le]
    exact hp
  have := hN.2 n hn p hp z (unitDir z) _ (unit_dir z) hz t u hu
  simp only [core_explore (N:ℝ) Np] at this
  exact this

end SparseEdge.MicroLaw.Signed.NoisyClose
