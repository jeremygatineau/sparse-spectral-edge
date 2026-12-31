module

public import SparseEdge.Nearby.CopyModel
public import SparseEdge.Gauss.Model

@[expose] public section


/-! # Splitting a correlated Gaussian vector into its fixed and incremental parts -/
open MeasureTheory ProbabilityTheory Matrix Finset Function Filter Topology
open scoped Matrix.Norms.Frobenius ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.Nearby.Shared.Copies
open Green SingularValues Resolvent MicroLaw MicroLaw.Drift MicroLaw.Replace MicroLaw.Replace.Decor

variable {Γ Λ : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype Λ] [DecidableEq Λ]
  {n : ℕ} {d a s b : ℝ} (o : Λ → Γ) (Z : Γ → Noise)

abbrev Index (Z : Γ → Noise) (n : ℕ) := Coord Γ (Fin n) Z

/-- A fixed real Gram factor for each direction. -/
def initial (n : ℕ) (V : Γ → Matrix Λ Λ ℝ) (p : Λ × Index Z n) : Space Λ (Fin n) :=
  (fun l => (V (o l) p.1 l : ℂ) • (Shared.basis o (Fin n) Z p.2).1 l, 0)

def packet (i : Option Λ) (p : Index Z n) : Index (ref Λ Z) n :=
  ⟨p.1, p.2.1, p.2.2.1, Fintype.equivFin (Option Λ × Fin (Z p.1).c) (i,p.2.2.2)⟩

def split (Λ : Type*) [Fintype Λ] [DecidableEq Λ] (n : ℕ) :
    (Λ × Index Z n) ⊕ Index Z n ≃ Index (ref Λ Z) n where
  toFun := Sum.elim (fun p => packet Z (some p.1) p.2) (packet Z none)
  invFun := fun p =>
    let q := (Fintype.equivFin (Option Λ × Fin (Z p.1).c)).symm p.2.2.2
    let x : Index Z n := ⟨p.1, p.2.1, p.2.2.1, q.2⟩
    q.1.elim (Sum.inr x) (fun i => Sum.inl (i,x))
  left_inv := by
    rintro (⟨i,⟨r,x,y,j⟩⟩ | ⟨r,x,y,j⟩) <;> simp [packet] <;> erw [Equiv.symm_apply_apply] <;> rfl
  right_inv := by
    rintro ⟨r,x,y,j⟩
    obtain ⟨⟨i,k⟩,rfl⟩ := (Fintype.equivFin (Option Λ × Fin (Z r).c)).surjective j
    cases i <;> simp [packet]

lemma common_noise (g : Index Z n → ℝ) :
    noise (Shared.basis o (Fin n) Z) g =
      ((fun l => (Z (o l)).mat fun k => g ⟨o l,k⟩),0) := by
  have h := congrArg (tie (n := Fin n) o) (noise_basis Z g)
  simp only [noise, map_sum, map_smul] at h
  exact h

lemma fixed_noise (V : Γ → Matrix Λ Λ ℝ) (g : Λ × Index Z n → ℝ) :
    noise (initial o Z n V) g =
      ((fun l => ∑ j, (V (o l) j l : ℂ) • (Z (o l)).mat fun k => g (j,⟨o l,k⟩)),0) := by
  unfold noise
  rw [Fintype.sum_prod_type]
  refine Prod.ext (funext fun l => ?_) (by simp [Prod.snd_sum, initial])
  rw [Prod.fst_sum, Finset.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  have h := congrArg (fun Q : Space Λ (Fin n) => Q.1 l) (common_noise o Z (fun k => g (j,k)))
  simp only [noise, Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply] at h
  simp only [Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply, initial]
  rw [← h, Finset.smul_sum]
  exact sum_congr rfl fun k _ => smul_comm _ _ _

variable {B V : Γ → Matrix Λ Λ ℝ} (hV : ∀ r, B r = (V r)ᵀ * V r)
  (diag : ∀ r i, B r i i = b) (hb : 0 ≤ b) (hs : b ≤ s)

def atTime : Profile Λ where
  w l := MicroLaw.Copies.weight (V (o l)) b s l
  unit l := MicroLaw.Copies.weight_unit (hV (o l)) (diag (o l)) hb hs l

lemma coins_eq (hd : 0 < d) (ha : 0 < a) (hn : 0 < n) (z : Λ → ℂ) (s : ℝ) (A : Fin n × Fin n → Bool) :
    coins (dir Λ (1/(√d*a)) (1/(√d*a)*(a/√n))) (baseQ d a z n) (tilt d s n) A =
      (fun l => (a:ℂ)⁻¹ • tiltedQ d s (z l) (fun i j => A (i,j)), score d (tilt d s n) fun i j => A (i,j)) := by
  have h := draw_point hd ha z (fun _ => realNoise) hn s A 0
  have zero : ∀ l : Λ, realNoise.mat (fun k : Fin n × Fin n × Fin realNoise.c =>
      (0 : Coord Λ (Fin n) (fun _ => realNoise) → ℝ) ⟨l,k⟩) = 0 := by
    intro l; ext i j; simp [Noise.mat]
  simp only [point, noise, Pi.zero_apply, zero_smul, Finset.sum_const_zero, smul_zero, add_zero] at h
  refine h.trans (Prod.ext (funext fun l => ?_) rfl)
  simp only [draw, zero l, smul_zero, add_zero]


/-- A single standard array realizes the entire family of Gaussian projections. -/
lemma draw_eq (hd : 0 < d) (ha : 0 < a) (hn : 0 < n) (z : Λ → ℂ) (A : Fin n × Fin n → Bool)
    (g : Index (ref Λ Z) n → ℝ) :
    matrices o Z (atTime o hV diag hb hs) d a s z n (fun i j => A (i,j)) g =
      point (Shared.basis o (Fin n) Z) (dir Λ (1/(√d*a)) (1/(√d*a)*(a/√n)))
        (baseQ d a z n + noise (initial o Z n V) (fun p => g (split Z Λ n (.inl p))))
        (tilt d s n) (s-b) A (fun p => g (split Z Λ n (.inr p))) := by
  have co (m u : Space Λ (Fin n)) (p : ℝ) (w t : ℝ) :
      coins (dir Λ w t) (m+u) p A = coins (dir Λ w t) m p A+u := by
    unfold coins; abel
  rw [point, co, coins_eq hd ha hn, fixed_noise, common_noise]
  refine Prod.ext (funext fun l => ?_) (by simp [matrices])
  simp only [matrices, draw, Prod.fst_add, Pi.add_apply, Prod.smul_fst, Pi.smul_apply]
  rw [add_assoc, add_comm (∑ _ : Λ, _)]
  congr 1
  have e := MicroLaw.Copies.scaled_mat (α := Fin n) (β := Fin n) (hV (o l)) (diag (o l)) hb hs
    (Z (o l)) l (fun k => g ⟨o l, k⟩)
  rw [Complex.coe_smul] at e
  exact e

end SparseEdge.Nearby.Shared.Copies
