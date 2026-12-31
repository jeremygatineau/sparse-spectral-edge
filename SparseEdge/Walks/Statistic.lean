module

public import SparseEdge.Matrix.Tilt

@[expose] public section


/-! # The growth rate of the number of walks

The main theorem of this part identifies the random parameter P of the edge with the fluctuation of the
growth rate of the number of walks. For a directed graph with adjacency matrix A let `walks A k` be
the number 1ᵀAᵏ1 of walks with k steps and

    `growth d k A` = √n (1ᵀAᵏ1/(d·1ᵀAᵏ⁻¹1) - 1).

The proofs use the centered matrix Ā = A - p·11ᵀ and the sum

    `walkStat d p k A` = √n ∑_{j=1}^k 1ᵀĀʲ1/(n dʲ),

which is close to the growth rate for p = d/n. It has the limiting variance and the covariance with P
`walkVar d k` = ∑_{j=1}^k d⁻ʲ. For k = 1 it is the number of edges, centered and divided by d√n
(`walkStat_one`). -/
open Finset Matrix
noncomputable section
namespace SparseEdge.Walks
open SingularValues

variable {n : ℕ}

/-- The adjacency matrix. -/
def adjacency (A : Sample n) : Matrix (Fin n) (Fin n) ℝ := .of fun i j => if A i j then 1 else 0

/-- The adjacency matrix minus the constant p. -/
def centered (p : ℝ) (A : Sample n) : Matrix (Fin n) (Fin n) ℝ := .of fun i j => (if A i j then 1 else 0)-p

/-- The sum of all entries, 1ᵀM1. -/
def total (M : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∑ i, ∑ j, M i j

/-- The number of walks with k steps. -/
def walks (A : Sample n) (k : ℕ) : ℝ := total (adjacency A^k)

/-- The growth rate of the number of walks at step k, centered and rescaled: P_n^(k). -/
def growth (d : ℝ) (k : ℕ) (A : Sample n) : ℝ := √n*(walks A k/(d*walks A (k-1))-1)

/-- The normalized sum over centered walks with j steps, t_j. -/
def walkMean (d p : ℝ) (j : ℕ) (A : Sample n) : ℝ := total (centered p A^j)/(n*d^j)

/-- The sum over centered walks with 1 to k steps, S_n^(k). -/
def walkStat (d p : ℝ) (k : ℕ) (A : Sample n) : ℝ := √n*∑ j ∈ range k, walkMean d p (j+1) A

/-- The variance of the limit of `walkStat`, and its covariance with P: σ_k = ∑_{j=1}^k d⁻ʲ. -/
def walkVar (d : ℝ) (k : ℕ) : ℝ := ∑ j ∈ range k, (1/d)^(j+1)

/-- With one step the statistic is the score divided by √d. -/
lemma walkStat_one {d : ℝ} (hd : 0 < d) (p : ℝ) (A : Sample n) : walkStat d p 1 A = MicroLaw.score d p A/√d := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [walkStat, walkMean, MicroLaw.score, total]
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have a := Real.mul_self_sqrt n0.le
  have b := Real.mul_self_sqrt hd.le
  have := Real.sqrt_pos.2 n0
  have := Real.sqrt_pos.2 hd
  have e : total (centered p A) = (∑ i, ∑ j, if A i j then (1:ℝ) else 0)-n^2*p := by
    simp [total, centered, sum_sub_distrib, sq, mul_assoc]
  simp only [walkStat, walkMean, MicroLaw.score, range_one, sum_singleton, zero_add, pow_one, e,
    Real.sqrt_mul n0.le]
  field_simp
  rw [Real.sq_sqrt n0.le, Real.sq_sqrt hd.le]

end SparseEdge.Walks
