module

public import SparseEdge.Pencil.Words

@[expose] public section


/-! # Contractions of the noise

Let B_p be the Hermitizations of the unit directions of a noise matrix whose entries g have E g² = t with a real number
t, and P₁, P₂ the projections to the two halves of the index. Then

    Σ_p B_p Y B_p = Tr(P₂Y) P₁ + Tr(P₁Y) P₂ + t (P₁YᵀP₂ + P₂YᵀP₁),
    Σ_p Tr(B_p Y) B_p = P₁YP₂ + P₂YP₁ + t (P₁YᵀP₂ + P₂YᵀP₁).

For circular entries t = 0, for real entries t = 1. -/

open Matrix Finset
open scoped ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.Pencil
open Resolvent MicroLaw MicroLaw.Process

variable {n : Type*} [Fintype n] [DecidableEq n] {N : Noise}

/-- The two entries of the Hermitization of a direction. -/
lemma herm_dir (p : n × n × Fin N.c) : herm (unitDir N p) = N.e p.2.2 • single (.inl p.1) (.inr p.2.1) 1
    +conj (N.e p.2.2) • single (.inr p.2.1) (.inl p.1) 1 := by
  ext a b
  rcases a with a | a <;> rcases b with b | b <;> simp [herm, unitDir, single_apply, and_comm]

/-- The sum over the directions of a quadratic expression in the entry and its conjugate. -/
lemma dir_sum_sym {t : ℝ} (h : ∑ a, N.e a^2 = t) {E : Type*} [AddCommGroup E] [Module ℂ E] (X Y Z W : n → n → E) :
    ∑ p : n × n × Fin N.c, (N.e p.2.2^2 • X p.1 p.2.1+(N.e p.2.2*conj (N.e p.2.2)) • Y p.1 p.2.1
      +(N.e p.2.2*conj (N.e p.2.2)) • Z p.1 p.2.1+conj (N.e p.2.2)^2 • W p.1 p.2.1)
      = ∑ i, ∑ j, (Y i j+Z i j)+(t:ℂ) • ∑ i, ∑ j, (X i j+W i j) := by
  have h' : ∑ a, conj (N.e a)^2 = t := by simp only [← map_pow, ← map_sum, h, Complex.conj_ofReal]
  have u : ∑ a, N.e a*conj (N.e a) = 1 := by rw [← unit_sum N]; exact sum_congr rfl fun a _ => mul_comm _ _
  simp only [Fintype.sum_prod_type, sum_add_distrib, ← sum_smul, h, h', u, one_smul, ← smul_sum, smul_add]
  abel

lemma dir_sum (h : ∑ a, N.e a^2 = 0) {E : Type*} [AddCommGroup E] [Module ℂ E] (X Y Z W : n → n → E) :
    ∑ p : n × n × Fin N.c, (N.e p.2.2^2 • X p.1 p.2.1+(N.e p.2.2*conj (N.e p.2.2)) • Y p.1 p.2.1
      +(N.e p.2.2*conj (N.e p.2.2)) • Z p.1 p.2.1+conj (N.e p.2.2)^2 • W p.1 p.2.1)
      = ∑ i, ∑ j, (Y i j+Z i j) := by simpa using dir_sum_sym (t := 0) (by simpa using h) X Y Z W

/-- The contraction of the noise around a matrix. -/
lemma contract_mid_sym {t : ℝ} (h : ∑ a, N.e a^2 = t) (Y : Big n) :
    ∑ p, herm (unitDir N p)*Y*herm (unitDir N p)
      = (half n true*Y).trace • half n false+(half n false*Y).trace • half n true
        +(t:ℂ) • (half n false*Yᵀ*half n true+half n true*Yᵀ*half n false) := by
  have e (p : n × n × Fin N.c) : herm (unitDir N p)*Y*herm (unitDir N p)
      = N.e p.2.2^2 • (Y (.inr p.2.1) (.inl p.1) • single (.inl p.1) (.inr p.2.1) (1:ℂ))
        +(N.e p.2.2*conj (N.e p.2.2)) • (Y (.inr p.2.1) (.inr p.2.1) • single (.inl p.1) (.inl p.1) (1:ℂ))
        +(N.e p.2.2*conj (N.e p.2.2)) • (Y (.inl p.1) (.inl p.1) • single (.inr p.2.1) (.inr p.2.1) (1:ℂ))
        +conj (N.e p.2.2)^2 • (Y (.inl p.1) (.inr p.2.1) • single (.inr p.2.1) (.inl p.1) (1:ℂ)) := by
    rw [herm_dir]
    simp only [add_mul, mul_add, single_mul_mul_single, mul_one, smul_single, smul_eq_mul]
    rw [show ∀ a b c d : Big n, a+b+(c+d) = a+c+b+d from fun _ _ _ _ => by abel]
    congr 1 <;> [congr 1 <;> [congr 1; skip]; skip] <;> congr 1 <;> ring
  ext a b
  simp only [e, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply (α := ℂ)]
  refine (dir_sum_sym h (E := ℂ) (fun i j => Y (.inr j) (.inl i) • (single (.inl i) (.inr j) (1:ℂ) : Big n) a b)
    (fun i j => Y (.inr j) (.inr j) • (single (.inl i) (.inl i) (1:ℂ) : Big n) a b)
    (fun i j => Y (.inl i) (.inl i) • (single (.inr j) (.inr j) (1:ℂ) : Big n) a b)
    (fun i j => Y (.inl i) (.inr j) • (single (.inr j) (.inl i) (1:ℂ) : Big n) a b)).trans ?_
  rcases a with a | a <;> rcases b with b | b <;>
    simp [half, trace, diagonal_mul, mul_diagonal, single_apply, diagonal_apply, ite_and]

lemma contract_mid (h : ∑ a, N.e a^2 = 0) (Y : Big n) :
    ∑ p, herm (unitDir N p)*Y*herm (unitDir N p)
      = (half n true*Y).trace • half n false+(half n false*Y).trace • half n true := by
  simpa using contract_mid_sym (t := 0) (by simpa using h) Y

/-- The contraction of the noise with a trace. -/
lemma contract_trace_sym {t : ℝ} (h : ∑ a, N.e a^2 = t) (Y : Big n) :
    ∑ p, (herm (unitDir N p)*Y).trace • herm (unitDir N p)
      = half n false*Y*half n true+half n true*Y*half n false
        +(t:ℂ) • (half n false*Yᵀ*half n true+half n true*Yᵀ*half n false) := by
  have e (p : n × n × Fin N.c) : (herm (unitDir N p)*Y).trace • herm (unitDir N p)
      = N.e p.2.2^2 • (Y (.inr p.2.1) (.inl p.1) • single (.inl p.1) (.inr p.2.1) (1:ℂ))
        +(N.e p.2.2*conj (N.e p.2.2)) • (Y (.inr p.2.1) (.inl p.1) • single (.inr p.2.1) (.inl p.1) (1:ℂ))
        +(N.e p.2.2*conj (N.e p.2.2)) • (Y (.inl p.1) (.inr p.2.1) • single (.inl p.1) (.inr p.2.1) (1:ℂ))
        +conj (N.e p.2.2)^2 • (Y (.inl p.1) (.inr p.2.1) • single (.inr p.2.1) (.inl p.1) (1:ℂ)) := by
    rw [herm_dir]
    simp only [add_mul, Matrix.smul_mul, trace_add, trace_smul, trace_single_mul, one_mul, smul_eq_mul]
    module
  ext a b
  simp only [e, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply (α := ℂ)]
  refine (dir_sum_sym h (E := ℂ) (fun i j => Y (.inr j) (.inl i) • (single (.inl i) (.inr j) (1:ℂ) : Big n) a b)
    (fun i j => Y (.inr j) (.inl i) • (single (.inr j) (.inl i) (1:ℂ) : Big n) a b)
    (fun i j => Y (.inl i) (.inr j) • (single (.inl i) (.inr j) (1:ℂ) : Big n) a b)
    (fun i j => Y (.inl i) (.inr j) • (single (.inr j) (.inl i) (1:ℂ) : Big n) a b)).trans ?_
  rcases a with a | a <;> rcases b with b | b <;>
    simp [half, diagonal_mul, mul_diagonal, single_apply, ite_and]

lemma contract_trace (h : ∑ a, N.e a^2 = 0) (Y : Big n) :
    ∑ p, (herm (unitDir N p)*Y).trace • herm (unitDir N p)
      = half n false*Y*half n true+half n true*Y*half n false := by
  simpa using contract_trace_sym (t := 0) (by simpa using h) Y

end SparseEdge.Pencil
