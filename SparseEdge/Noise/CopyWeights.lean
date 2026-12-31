module

public import Mathlib.Analysis.Matrix.Order
public import SparseEdge.Noise.Hessian

@[expose] public section


/-! # Coefficients of correlated Gaussian copies

Factor the fixed covariance once. Adjoin one common coordinate for the
increment from b to s. The resulting coefficients, divided by √s, give
a single-entry noise law on a common coordinate space for all copies.
No inverse of the fixed covariance is used. -/
open Matrix Finset Real
open scoped ComplexConjugate
noncomputable section
namespace SparseEdge.MicroLaw

namespace Noise
variable {κ : Type*} [Fintype κ] (N : Noise)

/-- The allowed real mixing coefficients form a compact set. -/
lemma compact_weights (κ : Type*) [Fintype κ] :
    IsCompact {w : κ → ℝ | ∑ i, w i^2 = 1} := by
  refine (isCompact_Icc (a := fun _ : κ => (-1:ℝ)) (b := fun _ => (1:ℝ))).of_isClosed_subset
    (isClosed_eq (by fun_prop) continuous_const) ?_
  intro w hw
  have bound (i : κ) : |w i| ≤ 1 := (sq_le_one_iff_abs_le_one _).mp
    ((single_le_sum (f := fun i => w i^2) (fun i _ => sq_nonneg _) (mem_univ i)).trans_eq hw)
  exact ⟨fun i => (abs_le.1 (bound i)).1,fun i => (abs_le.1 (bound i)).2⟩

/-- Number the pairs of a mixing index and an original entry coordinate. -/
abbrev index (κ : Type*) [Fintype κ] := Fin (Fintype.card (κ × Fin N.c))

def mixed (w : κ → ℝ) (a : N.index κ) : ℂ :=
  let p := (Fintype.equivFin (κ × Fin N.c)).symm a
  w p.1 • N.e p.2

lemma mixed_apply (w : κ → ℝ) (i : κ) (j : Fin N.c) :
    N.mixed w (Fintype.equivFin (κ × Fin N.c) (i,j)) = (w i : ℂ)*N.e j := by
  simp [mixed, Complex.real_smul]

/-- Mixing preserves the sum of every homogeneous quadratic test. -/
lemma mixed_sum (w : κ → ℝ) (hw : ∑ i, w i^2 = 1) (f : ℂ → ℝ)
    (hom : ∀ (x : ℝ) (z : ℂ), f (x • z) = x^2*f z) :
    ∑ a, f (N.mixed w a) = ∑ j, f (N.e j) := by
  rw [← (Fintype.equivFin (κ × Fin N.c)).sum_comp, Fintype.sum_prod_type]
  simp only [mixed, Equiv.symm_apply_apply, hom, ← mul_sum, ← sum_mul, hw, one_mul]

/-- Use independent copies of the coordinates in a normalized real linear combination. -/
def expand (w : κ → ℝ) (hw : ∑ i, w i^2 = 1) : Noise where
  c := Fintype.card (κ × Fin N.c)
  e := N.mixed w
  unit := (N.mixed_sum w hw (fun z => ‖z‖^2)
    (by intros; simp [mul_pow])).trans N.unit
  iso B := by
    have q (x : ℝ) (z : ℂ) : B (x • z) (x • z) = x^2*B z z := by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
    have inner (z : ℂ) := N.mixed_sum w hw (fun y => B (z*y) (z*y))
      (by intros; rw [mul_smul_comm, q])
    simp_rw [inner]
    rw [N.mixed_sum w hw (fun z => ∑ j, B (z*N.e j) (z*N.e j))
      (by intros; simp only [smul_mul_assoc, q, mul_sum]), N.iso B, N.mixed_sum w hw (fun z => B z z) q]

lemma mixed_adjoint (u v : κ → ℝ) :
    ∑ a, N.mixed u a * conj (N.mixed v a) = ((∑ i, u i*v i : ℝ) : ℂ) := by
  rw [← (Fintype.equivFin (κ × Fin N.c)).sum_comp, Fintype.sum_prod_type, Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [mixed_apply, map_mul, Complex.conj_ofReal, Complex.ofReal_mul,
    mul_mul_mul_comm (u i : ℂ) _ (v i : ℂ), ← mul_sum, Complex.mul_conj',
    ← Complex.ofReal_pow, ← Complex.ofReal_sum, N.unit, Complex.ofReal_one, mul_one]

lemma mixed_transpose (u v : κ → ℝ) :
    ∑ a, N.mixed u a * N.mixed v a = ((∑ i, u i*v i : ℝ) : ℂ)*Replace.twist N := by
  rw [← (Fintype.equivFin (κ × Fin N.c)).sum_comp, Fintype.sum_prod_type, Complex.ofReal_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  simp only [mixed_apply, Complex.ofReal_mul, mul_mul_mul_comm (u i : ℂ) _ (v i : ℂ),
    ← mul_sum, Replace.twist, sq]

lemma twist_expand (w : κ → ℝ) (hw : ∑ i, w i^2 = 1) :
    Replace.twist (N.expand w hw) = Replace.twist N := by
  simp only [sq] at hw
  change (∑ a, N.mixed w a ^ 2) = _
  simp only [sq, N.mixed_transpose, hw, Complex.ofReal_one, one_mul]

end Noise

namespace Copies
variable {ι : Type*} [Fintype ι] {B V : Matrix ι ι ℝ} {b s : ℝ}

open scoped MatrixOrder in
/-- Real Gram representation, valid also for singular and empty matrices. -/
theorem factor (h : B.PosSemidef) : ∃ V : Matrix ι ι ℝ, B = Vᵀ * V := by
  classical
  obtain ⟨V,hV⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  exact ⟨V, by rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hV⟩

/-- The extra coordinate supplies the common Gaussian increment. -/
def raw (V : Matrix ι ι ℝ) (b s : ℝ) (i : ι) : Option ι → ℝ
  | none => √(s-b)
  | some j => V j i

/-- At zero intensity choose a unit vector concentrated on the common coordinate. -/
def weight (V : Matrix ι ι ℝ) (b s : ℝ) (i : ι) (k : Option ι) : ℝ :=
  if s = 0 then (if k.isSome then 0 else 1) else raw V b s i k / √s

lemma raw_cov (hV : B = Vᵀ * V) (hs : b ≤ s) (i j : ι) :
    ∑ k, raw V b s i k * raw V b s j k = B i j + (s-b) := by
  rw [Fintype.sum_option,hV,Matrix.mul_apply]
  simp only [raw, transpose_apply, ← sq, sq_sqrt (sub_nonneg.2 hs)]
  ring

lemma raw_unit (hV : B = Vᵀ * V) (diag : ∀ i, B i i = b) (hs : b ≤ s) (i : ι) :
    ∑ k, raw V b s i k ^ 2 = s := by
  simp only [sq, raw_cov hV hs i i, diag, add_sub_cancel]

lemma weight_unit (hV : B = Vᵀ * V) (diag : ∀ i, B i i = b) (hb : 0 ≤ b) (hs : b ≤ s) (i : ι) :
    ∑ k, weight V b s i k ^ 2 = 1 := by
  by_cases zero : s = 0
  · simp [Fintype.sum_option,weight,zero]
  simp only [weight,ite_eq_right zero, div_pow, ← sum_div, raw_unit hV diag hs, sq_sqrt (hb.trans hs), div_self zero]

lemma scale_weight (hV : B = Vᵀ * V) (diag : ∀ i, B i i = b) (hb : 0 ≤ b) (hs : b ≤ s)
    (i : ι) (k : Option ι) : √s * weight V b s i k = raw V b s i k := by
  by_cases zero : s = 0
  · have e := (raw_unit hV diag hs i).trans zero
    have h := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (raw V b s i j))).1 e k (mem_univ _)
    rw [show √s = 0 by simp [zero], zero_mul]
    exact (sq_eq_zero_iff.mp h).symm
  rw [weight,ite_eq_right zero,mul_div_cancel₀ _ (sqrt_pos.2 ((hb.trans hs).lt_of_ne (Ne.symm zero))).ne']

lemma weight_cov (hV : B = Vᵀ * V) (diag : ∀ i, B i i = b) (hb : 0 ≤ b) (hs : b ≤ s)
    (i j : ι) : s * (∑ k, weight V b s i k * weight V b s j k) = B i j + (s-b) := by
  rw [← raw_cov hV hs i j, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← scale_weight hV diag hb hs i k, ← scale_weight hV diag hb hs j k,
    mul_mul_mul_comm (√s), ← sq, sq_sqrt (hb.trans hs)]

/-- Each copy is a normalized law on the same set of real Gaussian coordinates. -/
def noise (hV : B = Vᵀ * V) (diag : ∀ i, B i i = b) (hb : 0 ≤ b) (hs : b ≤ s)
    (N : Noise) (i : ι) : Noise :=
  N.expand (weight V b s i) (weight_unit hV diag hb hs i)

lemma adjoint (hV : B = Vᵀ * V) (diag : ∀ i, B i i = b) (hb : 0 ≤ b) (hs : b ≤ s)
    (N : Noise) (i j : ι) :
    (s : ℂ) * (∑ a, (noise hV diag hb hs N i).e a * conj ((noise hV diag hb hs N j).e a)) =
      ((B i j + (s-b) : ℝ) : ℂ) := by
  change (s : ℂ) * (∑ a, N.mixed (weight V b s i) a * conj (N.mixed (weight V b s j) a)) = _
  rw [N.mixed_adjoint, ← Complex.ofReal_mul, weight_cov hV diag hb hs]

lemma transpose (hV : B = Vᵀ * V) (diag : ∀ i, B i i = b) (hb : 0 ≤ b) (hs : b ≤ s)
    (N : Noise) (i j : ι) :
    (s : ℂ) * (∑ a, (noise hV diag hb hs N i).e a * (noise hV diag hb hs N j).e a) =
      ((B i j + (s-b) : ℝ) : ℂ) * Replace.twist N := by
  change (s : ℂ) * (∑ a, N.mixed (weight V b s i) a * N.mixed (weight V b s j) a) = _
  rw [N.mixed_transpose, ← mul_assoc, ← Complex.ofReal_mul, weight_cov hV diag hb hs]

/-- The scaled coordinate formula uses the same fixed V for all s ≥ b. -/
lemma scaled_entry (hV : B = Vᵀ * V) (diag : ∀ i, B i i = b) (hb : 0 ≤ b) (hs : b ≤ s)
    (N : Noise) (i : ι) (k : Option ι) (a : Fin N.c) :
    (√s : ℂ) * (noise hV diag hb hs N i).e (Fintype.equivFin (Option ι × Fin N.c) (k,a)) =
      (raw V b s i k : ℂ) * N.e a := by
  change (√s : ℂ) * N.mixed (weight V b s i) _ = _
  rw [N.mixed_apply, ← mul_assoc, ← Complex.ofReal_mul, scale_weight hV diag hb hs]

/-- Extract one matrix of the original entry law from the joint coordinates. -/
def component {α β : Type*} (N : Noise) (g : α × β × N.index (Option ι) → ℝ) (k : Option ι) :
    Matrix α β ℂ :=
  N.mat (fun p => g (p.1,p.2.1,Fintype.equivFin (Option ι × Fin N.c) (k,p.2.2)))

/-- Pathwise decomposition with the same Gaussian input at all intensities.
Only the coefficient of the common matrix depends on s. -/
lemma scaled_mat {α β : Type*} (hV : B = Vᵀ * V) (diag : ∀ i, B i i = b) (hb : 0 ≤ b) (hs : b ≤ s)
    (N : Noise) (i : ι) (g : α × β × N.index (Option ι) → ℝ) :
    (√s : ℂ) • (noise hV diag hb hs N i).mat g =
      (√(s-b) : ℂ) • component N g none + ∑ j, (V j i : ℂ) • component N g (some j) := by
  have split : (√s : ℂ) • (noise hV diag hb hs N i).mat g =
      ∑ k, (raw V b s i k : ℂ) • component N g k := by
    ext x y
    simp only [Matrix.smul_apply, smul_eq_mul, Noise.mat, of_apply, Matrix.sum_apply, component]
    erw [← (Fintype.equivFin (Option ι × Fin N.c)).sum_comp, Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_left_comm, mul_left_comm (raw V b s i k : ℂ)]
    exact congrArg (fun z : ℂ => (g (x,y,Fintype.equivFin (Option ι × Fin N.c) (k,a)) : ℂ)*z)
      (scaled_entry hV diag hb hs N i k a)
  rw [split, Fintype.sum_option]
  simp only [raw]

end Copies
end SparseEdge.MicroLaw
