module

public import SparseEdge.Limit.ClearedCompact
public import SparseEdge.Resolvent.Frobenius
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.Deriv.Star

@[expose] public section


open Matrix Metric Filter Topology Set
open scoped Matrix.Norms.Frobenius ComplexConjugate
noncomputable section
namespace SparseEdge.Limit
open Eigen

variable {n : ℕ} {R a B : ℝ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

def gramKernel (U : ℂ → Mat) (x y : ℂ) := (U x * (U (conj y))ᴴ).trace

lemma gram_le (A B : Mat) : ‖(A * Bᴴ).trace‖ ≤ ‖A‖*‖B‖ := by
  simpa only [trace, diag_apply, Matrix.mul_apply, transpose_apply, frobenius_norm_transpose,
    frobenius_norm_conjTranspose] using Resolvent.pair_le A Bᴴᵀ

lemma gram_analytic {U : ℂ → Mat} (h : DifferentiableOn ℂ U (ball 0 R)) :
    AnalyticKernel R (gramKernel U) := by
  intro p q
  let S := {t : ℂ | ‖p+t*q‖ < R ∧ ‖conj p+t*conj q‖ < R}
  have o : IsOpen S := (isOpen_lt (show Continuous (fun t : ℂ => ‖p+t*q‖) by fun_prop) continuous_const).inter
    (isOpen_lt (show Continuous (fun t : ℂ => ‖conj p+t*conj q‖) by fun_prop) continuous_const)
  apply DifferentiableOn.analyticOnNhd _ o
  intro t ht
  apply DifferentiableAt.differentiableWithinAt
  have entry (i j : Fin n) (z : ℂ) (hz : ‖z‖ < R) : DifferentiableAt ℂ (fun w => U w i j) z := by
    let e : Mat →ₗ[ℂ] ℂ := { toFun := fun A => A i j, map_add' := by intros; rfl, map_smul' := by intros; rfl }
    exact e.toContinuousLinearMap.differentiableAt.comp z (h.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)))
  have left (i j : Fin n) : DifferentiableAt ℂ (fun w => U (p+w*q) i j) t := by
    have e := (entry i j _ ht.1).comp t (by fun_prop : DifferentiableAt ℂ (fun w => p+w*q) t)
    exact e
  have right (i j : Fin n) : DifferentiableAt ℂ
      (fun w => conj (U (conj (conj p+w*conj q)) i j)) t := by
    have d := (entry i j (conj (conj p+t*conj q)) (by rw [Complex.norm_conj]; exact ht.2)).conj_conj
    rw [starRingEnd_self_apply] at d
    have e := d.comp t (by fun_prop : DifferentiableAt ℂ (fun w => conj p+w*conj q) t)
    exact e
  simp only [gramKernel, trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, ← starRingEnd_apply]
  apply DifferentiableAt.fun_sum
  intro i _
  apply DifferentiableAt.fun_sum
  intro j _
  exact (left i j).mul (right i j)

lemma cleared_lip {U : ℂ → Mat} (ha : 0 < a) (h : DifferentiableOn ℂ U (closedBall 0 (R+a)))
    (bd : ∀ x, ‖x‖ ≤ R+a → ‖U x‖ ≤ B) {x y : ℂ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖U x-U y‖ ≤ B/a * dist x y := by
  rw [dist_eq_norm]
  refine (convex_closedBall (0:ℂ) R).norm_image_sub_le_of_norm_deriv_le (f := U)
    (fun z hz => h.differentiableAt (closedBall_mem_nhds_of_mem (closedBall_subset_ball (by linarith : R < R+a) hz))) ?_
    (mem_closedBall_zero_iff.mpr hy) (mem_closedBall_zero_iff.mpr hx)
  intro z hz
  have sub : closedBall z a ⊆ closedBall (0:ℂ) (R+a) := by
    intro w hw
    rw [mem_closedBall] at *
    linarith [dist_triangle w z 0]
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le ha
    ((h.mono sub).diffContOnCl_ball Subset.rfl) fun w hw => bd w (mem_closedBall_zero_iff.mp (sub (sphere_subset_closedBall hw)))

lemma gram_lip {U : ℂ → Mat} (ha : 0 < a) (hB : 0 ≤ B)
    (h : DifferentiableOn ℂ U (closedBall 0 (R+a))) (bd : ∀ x, ‖x‖ ≤ R+a → ‖U x‖ ≤ B)
    {x y : ℂ × ℂ} (hx : x ∈ kernelDisk R) (hy : y ∈ kernelDisk R) :
    dist (gramKernel U x.1 x.2) (gramKernel U y.1 y.2) ≤ (2*B*(B/a))*dist x y := by
  have unpack (z : ℂ × ℂ) (hz : z ∈ kernelDisk R) : ‖z.1‖ ≤ R ∧ ‖conj z.2‖ ≤ R := by
    rw [Complex.norm_conj]
    exact max_le_iff.mp (mem_closedBall_zero_iff.mp hz)
  obtain ⟨x1,x2⟩ := unpack x hx
  obtain ⟨y1,y2⟩ := unpack y hy
  have f := (cleared_lip ha h bd x1 y1).trans (mul_le_mul_of_nonneg_left
    (show dist x.1 y.1 ≤ dist x y from le_max_left _ _) (by positivity))
  have g := cleared_lip ha h bd x2 y2
  rw [Complex.dist_conj_conj] at g
  have g' := g.trans (mul_le_mul_of_nonneg_left (show dist x.2 y.2 ≤ dist x y from le_max_right _ _) (by positivity))
  refine (dist_triangle _ (gramKernel U y.1 x.2) _).trans ?_
  simp only [dist_eq_norm, gramKernel, ← trace_sub, ← Matrix.sub_mul, ← Matrix.mul_sub, ← conjTranspose_sub]
  rw [dist_eq_norm] at f g'
  exact (add_le_add ((gram_le _ _).trans (mul_le_mul f (bd _ (by linarith : ‖conj x.2‖ ≤ R+a))
    (norm_nonneg _) (by positivity))) ((gram_le _ _).trans (mul_le_mul (bd _ (by linarith : ‖y.1‖ ≤ R+a)) g'
    (norm_nonneg _) hB))).trans_eq (by ring)

theorem gram_compact {d : ℕ → ℕ}
    (U : ∀ i, ℂ → Matrix (Fin (d i)) (Fin (d i)) ℂ) (ha : 0 < a) (hB : 0 ≤ B)
    (h : ∀ i, DifferentiableOn ℂ (U i) (closedBall 0 (R+a)))
    (bd : ∀ i x, ‖x‖ ≤ R+a → ‖U i x‖ ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ F : ℂ → ℂ → ℂ, AnalyticKernel R F ∧
      TendstoUniformlyOn (fun i x => gramKernel (U (φ i)) x.1 x.2)
        (fun x => F x.1 x.2) atTop (kernelDisk R) := by
  refine kernel_compact (B := B*B) (L := 2*B*(B/a)) (fun i => gramKernel (U i))
    (fun i => gram_analytic ((h i).mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))))
    ?_ (fun i _ hx _ hy => gram_lip ha hB (h i) (bd i) hx hy)
  intro i x hx
  have p : ‖x.1‖ ≤ R ∧ ‖x.2‖ ≤ R := max_le_iff.mp (mem_closedBall_zero_iff.mp hx)
  exact (gram_le _ _).trans (mul_le_mul (bd i _ (by linarith : ‖x.1‖ ≤ R+a))
    (bd i _ (by rw [Complex.norm_conj]; linarith : ‖conj x.2‖ ≤ R+a)) (norm_nonneg _) hB)
end SparseEdge.Limit
