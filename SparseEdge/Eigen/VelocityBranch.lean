module

public import SparseEdge.Eigen.ProjectorBranch
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section


/-! # Local analytic eigenvalues of a perturbed pencil -/

open Matrix Filter Topology
open scoped ContDiff
noncomputable section
namespace SparseEdge.Eigen

/-- Local uniqueness in a product neighbourhood also gives uniqueness of the
germ among continuous branches through the specified eigenvalue. -/
theorem velocity_branch {N : Type*} [Fintype N] [DecidableEq N]
    {Q : Matrix N N ℂ} (W : Matrix N N ℂ) {w : ℂ} (h : (pencilZeros Q 1).count w = 1) :
    ∃ f : ℂ → ℂ, f 0 = w ∧ AnalyticAt ℂ f 0 ∧ HasDerivAt f (velocity Q W w) 0 ∧
      (∀ᶠ t in 𝓝 0, f t ∈ pencilZeros (Q + t • W) 1) ∧
      ∀ᶠ p : ℂ × ℂ in 𝓝 (0,w), p.2 ∈ pencilZeros (Q + p.1 • W) 1 ↔ f p.1 = p.2 := by
  let F (p : ℂ × ℂ) := (pencil (Q + p.1 • W) 1 p.2).det
  have hw := Multiset.count_pos.mp (show 0 < (pencilZeros Q 1).count w by omega)
  have z : F (0,w) = 0 := by simpa [F] using (mem_pencilZeros one_ne_zero Q w).mp hw
  have c : ContDiffAt ℂ ω F (0,w) := by
    simp only [F,det_apply,pencil,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,
      smul_eq_mul,Units.smul_def,zsmul_eq_mul]
    fun_prop
  have pn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let L := fderiv ℂ F (0,w) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ
  have nz : L 1 ≠ 0 := by
    have D : HasDerivAt (fun y : ℂ => ((0:ℂ),y)) (0,1) w :=
      (hasDerivAt_const w (0:ℂ)).prodMk (hasDerivAt_id' w)
    have hF : HasDerivAt (fun y => (pencil Q 1 y).det) (L 1) w := by
      simpa [Function.comp_def,F,L] using
        (c.hasStrictFDerivAt_fderiv pn).hasFDerivAt.comp_hasDerivAt w D
    rw [hF.unique (det_pencil_deriv Q 1 w)]
    exact mul_ne_zero (neg_ne_zero.mpr one_ne_zero) ((simple_iff_trace one_ne_zero hw).mp h)
  have inv : L.IsInvertible := by
    refine ⟨Units.mk0 (L 1) nz • ContinuousLinearEquiv.refl ℂ ℂ, ?_⟩
    apply ContinuousLinearMap.ext; intro x
    change L 1 * x = L x
    simpa [mul_comm] using (L.map_smul x 1).symm
  let f := c.implicitFunction pn inv
  have fw : f 0 = w := c.implicitFunction_apply_self pn inv
  have a : AnalyticAt ℂ f 0 := (c.contDiffAt_implicitFunction pn inv).analyticAt
  have r : ∀ᶠ t in 𝓝 0, (pencil (Q + t • W) 1 (f t)).det = 0 :=
    (c.eventually_apply_implicitFunction pn inv).mono fun _ ht => ht.trans z
  refine ⟨f,fw,a,?_,r.mono fun _ ht => (mem_pencilZeros one_ne_zero _ _).mpr ht,?_⟩
  · simpa only [fw] using velocity_hasDerivAt (Q := Q) (by rw [fw,h]) a.continuousAt r
  filter_upwards [c.eventually_apply_eq_iff_implicitFunction pn inv] with p hp
  rw [mem_pencilZeros one_ne_zero]
  rwa [z] at hp

end SparseEdge.Eigen
