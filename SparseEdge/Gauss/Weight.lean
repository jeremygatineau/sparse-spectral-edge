module

public import SparseEdge.Gauss.Forms

@[expose] public section


/-! # Adding indices to a matrix

`grown N u β s Q w` is the matrix Q with new rows and columns, whose diagonal entries are u/(β sᵢ) and whose other
entries are √u times the noise `w`. Its regularized counts `regs` at several widths are measurable in Q and w. -/
open MeasureTheory ProbabilityTheory Matrix Finset
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.MicroLaw
open Resolvent

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {η : ℝ}

/-- The noise matrix is odd in its coordinates. -/
lemma mat_neg (N : Noise) {ι κ : Type*} (g : ι × κ × Fin N.c → ℝ) : N.mat (-g) = -N.mat g := by
  ext i j; simp [Noise.mat, Finset.sum_neg_distrib]

/-- The standard Gaussian law is symmetric. -/
lemma std_neg (I : Type*) [Fintype I] : MeasurePreserving (fun g : I → ℝ => -g) (std I) (std I) := by
  refine measurePreserving_pi _ _ fun i => ⟨measurable_neg, ?_⟩
  have := gaussianReal_map_neg (μ := 0) (v := 1)
  rwa [neg_zero] at this

/-- The matrix after adding the indices i in m with weights (β sᵢ)² to the minor Q. -/
def grown (N : Noise) (u β : ℝ) (s : m → ℝ) (Q : Matrix n n ℂ) (w : Fresh n m N) : Matrix (m ⊕ n) (m ⊕ n) ℂ :=
  fromBlocks (diagonal (fun i => ((u/(β*s i) : ℝ) : ℂ)) + (√u:ℂ) • N.mat w.1) ((√u:ℂ) • N.mat w.2.1)
    ((√u:ℂ) • N.mat w.2.2) Q

/-- Measurability of the count of a random matrix. -/
lemma measurable_reg {α : Type*} [MeasurableSpace α] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : α → Matrix ι ι ℂ} (h : ∀ i j, Measurable fun a => Q a i j) :
    Measurable fun a => reg η (Q a) :=
  (Complex.measurable_im.comp (Finset.measurable_sum _ fun i _ => measurable_res h i i)).const_mul _

/-- The counts at all widths. -/
def regs {J ι : Type*} [Fintype ι] [DecidableEq ι] (η : J → ℝ) (Q : Matrix ι ι ℂ) : J → ℝ := fun j => reg (η j) Q

/-- Measurability of the counts of a random matrix. -/
lemma measurable_regs {J ι α : Type*} [MeasurableSpace α] [Fintype ι] [DecidableEq ι] {η : J → ℝ}
    {Q : α → Matrix ι ι ℂ} (h : Measurable Q) : Measurable fun a => regs η (Q a) :=
  measurable_pi_iff.2 fun _ => measurable_reg fun _ _ => h.eval_matrix

/-- Measurability of the grown matrix. -/
lemma measurable_grown {α : Type*} [MeasurableSpace α] (N : Noise) (u β : ℝ) (s : m → ℝ) {Q : α → Matrix n n ℂ}
    {w : α → Fresh n m N} (hQ : Measurable Q) (hw : Measurable w) :
    Measurable fun a => grown N u β s (Q a) (w a) := .of_eval_matrix _ fun i j => by
  rcases i with i | i <;> rcases j with j | j
  exacts [measurable_const.add ((measurable_noise N hw.fst i j).const_mul _),
    (measurable_noise N hw.snd.fst i j).const_mul _, (measurable_noise N hw.snd.snd i j).const_mul _, hQ.eval_matrix]

end SparseEdge.MicroLaw
