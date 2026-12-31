module

public import SparseEdge.Eigen.Velocity

@[expose] public section


/-! # Gaussian velocities read through a finite family of spatial tests

A block is a window. All queries in that window share its noise. The numbers
of points and of Gaussian coordinates can differ from block to block. -/
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace SparseEdge.Eigen.Velocity
open MicroLaw

variable {Γ I : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype I] {K J : Γ → Type*}
  [∀ a, Fintype (K a)] [∀ a, Fintype (J a)]

def combine (r : I → Γ) (T : ∀ i, K (r i) → ℂ) (B : ∀ a, Matrix (K a) (J a) ℂ) :
    Matrix I (Σ a, J a) ℂ :=
  of fun i p => if h : r i = p.1 then
    (∑ k, T i k * B (r i) k (h.symm ▸ p.2)) else 0

def blockDraw (r : I → Γ) (T : ∀ i, K (r i) → ℂ) (B : ∀ a, Matrix (K a) (J a) ℂ)
    (g : (Σ a, J a) × Bool → ℝ) (i : I) :=
  ∑ k, T i k * draw (circular (B (r i))) (fun j => g (⟨r i,j.1⟩,j.2)) k

omit [Fintype I] in
lemma combine_draw (r : I → Γ) (T : ∀ i, K (r i) → ℂ) (B : ∀ a, Matrix (K a) (J a) ℂ) :
    draw (circular (combine r T B)) = blockDraw r T B := by
  funext g i
  simp only [draw,mulVec,dotProduct,Fintype.sum_prod_type,Fintype.sum_sigma,circular,combine,of_apply]
  rw [Finset.sum_eq_single (r i)]
  · simp only [↓reduceDIte,Finset.sum_mul,Finset.sum_div,blockDraw,draw,mulVec,dotProduct,
      Fintype.sum_prod_type,circular,of_apply,Finset.mul_sum]
    rw [Finset.sum_comm (f := fun j k => ∑ b : Bool, T i j * _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  · intro a _ ha
    simp [Ne.symm ha]
  simp

def blockCov (r : I → Γ) (T : ∀ i, K (r i) → ℂ) (G : ∀ a, Matrix (K a) (K a) ℂ) :
    Matrix I I ℂ :=
  of fun i j => if h : r i = r j then
    ∑ x, ∑ y, T i x * conj (T j y) * G (r i) x (h.symm ▸ y) else 0

private lemma gram_entry (B : ∀ a, Matrix (K a) (J a) ℂ)
    (a b : Γ) (u : K a → ℂ) (v : K b → ℂ) :
    (∑ p : Σ c, J c,
      (if h : a = p.1 then ∑ x, u x * B a x (h.symm ▸ p.2) else 0) *
      conj (if h : b = p.1 then ∑ y, v y * B b y (h.symm ▸ p.2) else 0)) =
      if h : a = b then ∑ x, ∑ y, u x * conj (v y) * (B a * (B a)ᴴ) x (h.symm ▸ y) else 0 := by
  rw [Fintype.sum_sigma,Finset.sum_eq_single a]
  · by_cases e : a = b
    · subst b
      simp only [↓reduceDIte,map_sum,map_mul,Matrix.mul_apply,conjTranspose_apply,Complex.star_def,
        Finset.sum_mul,Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    simp [e,Ne.symm e]
  · intro c _ hc
    simp [Ne.symm hc]
  simp

omit [Fintype I] in
lemma combine_gram (r : I → Γ) (T : ∀ i, K (r i) → ℂ) (B : ∀ a, Matrix (K a) (J a) ℂ) :
    combine r T B * (combine r T B)ᴴ = blockCov r T (fun a => B a * (B a)ᴴ) := by
  ext i j
  simpa only [combine,blockCov,Matrix.mul_apply,of_apply,conjTranspose_apply,Complex.star_def]
    using gram_entry B _ _ (T i) (T j)

theorem block_law [DecidableEq I] (r : I → Γ) (T : ∀ i, K (r i) → ℂ)
    (B : ∀ a, Matrix (K a) (J a) ℂ) :
    (std _).map (blockDraw r T B) = (std _).map (draw (circular
      (root (blockCov r T (fun a => B a * (B a)ᴴ))))) := by
  rw [← combine_gram,← combine_draw,gram_law]

end SparseEdge.Eigen.Velocity
