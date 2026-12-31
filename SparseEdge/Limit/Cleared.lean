module

public import SparseEdge.Limit.Inverse
public import Mathlib.Analysis.Complex.AbsMax

@[expose] public section


open MeasureTheory Filter Topology Metric Set Matrix
open scoped Real Matrix.Norms.Frobenius
noncomputable section
namespace SparseEdge.Limit
open Eigen Nearby

lemma separated_circle (Z : Multiset ℂ) {k : ℕ} (hk : Z.card ≤ k) {r a : ℝ} (ha : 0 < a) :
    ∃ t ∈ Icc r (r+k*(6*a)), ∀ z ∈ Z, 3*a ≤ |‖z‖-t| := by
  classical
  let t (i : Fin (k+1)) := r+(i.val:ℝ)*(6*a)
  by_contra! bad
  have pick (i : Fin (k+1)) : ∃ z ∈ Z.toFinset, |‖z‖-t i| < 3*a := by
    have hi : (i.val:ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    obtain ⟨z,hz,h⟩ := bad (t i) ⟨by unfold t; exact le_add_of_nonneg_right (by positivity), by unfold t; gcongr⟩
    exact ⟨z, by simpa using hz, h⟩
  choose f hf h using pick
  let g : Fin (k+1) → ↥Z.toFinset := fun i => ⟨f i,hf i⟩
  obtain ⟨i,j,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by
    simp only [Fintype.card_coe, Fintype.card_fin]
    exact Nat.lt_succ_of_le (Z.toFinset_card_le.trans hk))
  have eq : f i = f j := congrArg Subtype.val e
  have step (x y : Fin (k+1)) (xy : x < y) : t x + 6*a ≤ t y := by
    have hxy : (x.val:ℝ)+1 ≤ y.val := by exact_mod_cast (show x.val+1 ≤ y.val from xy)
    unfold t
    linarith [mul_le_mul_of_nonneg_right hxy (show 0 ≤ 6*a by positivity)]
  have hi := abs_lt.mp (h i)
  rw [eq] at hi
  have hj := abs_lt.mp (h j)
  rcases ne.lt_or_gt with lt|gt
  · linarith [step i j lt]
  · linarith [step j i gt]

def clearFactor (Z : Multiset ℂ) (w : ℂ) := (Z.map fun z => w-z).prod

lemma clearFactor_bound {Z : Multiset ℂ} {w : ℂ} {R : ℝ} (hw : ‖w‖ ≤ R)
    (hZ : ∀ z ∈ Z, ‖z‖ ≤ R) : ‖clearFactor Z w‖ ≤ (1+2*R)^Z.card := by
  induction Z using Multiset.induction_on with
  | empty => simp [clearFactor]
  | @cons z Z ih =>
    obtain ⟨hz,hZ⟩ := Multiset.forall_mem_cons.mp hZ
    rw [Multiset.card_cons, pow_succ', clearFactor, Multiset.map_cons, Multiset.prod_cons, norm_mul]
    exact mul_le_mul (by linarith [norm_sub_le w z]) (ih hZ) (norm_nonneg _) (by linarith [norm_nonneg w])

def localRoots {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) (l : ℂ) (R : ℝ) :=
  (pencilZeros Q l).filter fun z => ‖z‖ ≤ R

def clearedBound (R a M : ℝ) (k : ℕ) :=
  (1+2*R)^k * Real.exp (Real.exp 4/a^2*M/kerMass)

theorem cleared_bound {n k : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ} {l : ℂ} {r R a M : ℝ}
    (hl : l ≠ 0) (hr : 0 < r) (ha : 0 < a) (gap : r+k*(6*a)+3*a ≤ R)
    (count : (localRoots Q l R).card ≤ k)
    (mass : ∫ x in closedBall 0 R, pencilPot 1 Q l x ≤ M)
    {U : ℂ → Matrix (Fin n) (Fin n) ℂ} (diff : DifferentiableOn ℂ U (ball 0 R))
    (away : ∀ w, ‖w‖ < R → (pencil Q l w).det ≠ 0 →
      U w = clearFactor (localRoots Q l R) w • (pencil Q l w)⁻¹)
    {x : ℂ} (hx : ‖x‖ ≤ r) : ‖U x‖ ≤ clearedBound R a M k := by
  obtain ⟨t,⟨lo,hi⟩,sep⟩ := separated_circle _ count ha (r := r)
  have ht := hr.trans_le lo
  have hR : 0 < R := by linarith
  have hd := diff.mono (closedBall_subset_ball (show t < R by linarith) :
    closedBall (0:ℂ) t ⊆ ball 0 R)
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hd.diffContOnCl_ball Subset.rfl) ?_ ?_
  · intro w hw
    rw [frontier_ball _ ht.ne', mem_sphere_zero_iff_norm] at hw
    have far (z) (hz : z ∈ pencilZeros Q l) : 3*a ≤ ‖z-w‖ := by
      by_cases le : ‖z‖ ≤ R
      · have h := sep z (Multiset.mem_filter.mpr ⟨hz,le⟩)
        rw [← hw] at h
        exact h.trans (abs_norm_sub_norm_le z w)
      · linarith [norm_sub_norm_le z w]
    have m : ∫ x in closedBall 0 (R-a+a), pencilPot 1 Q l x ≤ M := by rwa [sub_add_cancel]
    obtain ⟨det,b⟩ := inverse_disk hl ha (by linarith : ‖w‖+2*a ≤ R-a) far m w (mem_closedBall_self (by positivity))
    rw [away w (by linarith) det, norm_smul]
    have p := clearFactor_bound (Z := localRoots Q l R) (show ‖w‖ ≤ R by linarith)
      (fun z hz => (Multiset.mem_filter.mp hz).2)
    exact mul_le_mul (p.trans (pow_le_pow_right₀ (by linarith) count)) b (norm_nonneg _) (by positivity)
  · rw [closure_ball _ ht.ne']
    exact mem_closedBall_zero_iff.mpr (hx.trans lo)
end SparseEdge.Limit
