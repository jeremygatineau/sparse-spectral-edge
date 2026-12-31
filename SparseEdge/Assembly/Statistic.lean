module

public import SparseEdge.Assembly.Points

@[expose] public section


/-! # Statistics of moved points

For a test function f the map x ↦ f(ax+b), a ≠ 0, is a test function (`Test.affine`). The statistic of the moved Ginibre
points θx + a is a measurable function of a and of the matrix, jointly (`measurable_moved`), and the law of the noise is
symmetric (`noise_symmetric`). If X has few points in a large disk, a small change of θ and a changes the statistic by
little (`moved_close`). -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology Metric
open scoped NNReal ComplexConjugate
noncomputable section
namespace SparseEdge.Assembly
open MicroLaw Eigen

/-- Test functions composed with affine maps are test functions. -/
lemma _root_.SparseEdge.Eigen.Test.affine {f : ℂ → ℝ} (tf : Test f) {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    Test fun x => f (a*x+b) :=
  ⟨tf.smooth.comp ((contDiff_const.mul contDiff_id).add contDiff_const),
    tf.compact.comp_homeomorph ((Homeomorph.mulLeft₀ a ha).trans (Homeomorph.addRight b))⟩

/-- A smooth function with values in [0,1] which is one on the disk of radius R. -/
lemma exists_plateau (R : ℝ) : ∃ χ : ℂ → ℝ, Test χ ∧ (∀ x, 0 ≤ χ x) ∧ ∀ x, ‖x‖ ≤ R → χ x = 1 := by
  let χ : ContDiffBump (0:ℂ) := ⟨|R|+1, |R|+2, by positivity, by linarith⟩
  exact ⟨χ, ⟨χ.contDiff, χ.hasCompactSupport⟩, fun x => χ.nonneg, fun x hx => χ.one_of_mem_closedBall
    (mem_closedBall_zero_iff.2 (hx.trans (by change R ≤ |R|+1; linarith [le_abs_self R])))⟩

/-- Two statistics are compared point by point. -/
lemma statistic_le {f g : ℂ → ℝ} (h : ∀ x, f x ≤ g x) (X : Multiset ℂ) : statistic f X ≤ statistic g X :=
  Multiset.sum_map_le_sum_map _ _ fun x _ => h x

lemma statistic_sub_le {f g h : ℂ → ℝ} {C : ℝ} (b : ∀ x, |f x-g x| ≤ C*h x) (X : Multiset ℂ) :
    |statistic f X-statistic g X| ≤ C*statistic h X := by
  induction X using Multiset.induction with
  | empty => simp [statistic]
  | cons x X ih =>
    simp only [statistic, Multiset.map_cons, Multiset.sum_cons] at ih ⊢
    have := abs_add_le (f x-g x) ((X.map f).sum-(X.map g).sum)
    rw [show f x+(X.map f).sum-(g x+(X.map g).sum) = f x-g x+((X.map f).sum-(X.map g).sum) by ring]
    linarith [b x]

/-- **Moving the points.** Let χ ≥ 0 be one on the disk of radius 2(ρ+K), let f be supported in the disk of radius ρ and
Lipschitz, |θ-1|, |θ'-1| ≤ 1/2 and |a|, |a'| ≤ K. -/
lemma moved_close {f χ : ℂ → ℝ} {Λ : ℝ≥0} (hf : LipschitzWith Λ f) {ρ K : ℝ} (ρ0 : 0 ≤ ρ) (hρ : tsupport f ⊆ closedBall 0 ρ)
    (χ0 : ∀ x, 0 ≤ χ x) (χ1 : ∀ x, ‖x‖ ≤ 2*(ρ+K) → χ x = 1)
    {θ θ' a a' δ : ℝ} (hθ : |θ-1| ≤ 1/2)
    (hθ' : |θ'-1| ≤ 1/2) (ha : |a| ≤ K) (ha' : |a'| ≤ K) (h1 : |θ-θ'| ≤ δ) (h2 : |a-a'| ≤ δ) (X : Multiset ℂ) :
    |statistic (fun x => f (θ*x+a)) X-statistic (fun x => f (θ'*x+a')) X| ≤ Λ*(δ*(2*(ρ+K)+1))*statistic χ X := by
  have δ0 := (abs_nonneg _).trans h1
  have far {θ a : ℝ} (hθ : |θ-1| ≤ 1/2) (ha : |a| ≤ K) {x : ℂ} (hx : 2*(ρ+K) < ‖x‖) : f (θ*x+a) = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun c => ?_
    have b := mem_closedBall_zero_iff.1 (hρ c)
    have t := norm_sub_norm_le ((θ:ℂ)*x) (-(a:ℂ))
    rw [norm_neg, sub_neg_eq_add, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at t
    have : 1/2 ≤ |θ| := (by linarith [(abs_le.1 hθ).1] : 1/2 ≤ θ).trans (le_abs_self θ)
    nlinarith [norm_nonneg x]
  refine statistic_sub_le (fun x => ?_) X
  rcases le_or_gt ‖x‖ (2*(ρ+K)) with hx | hx
  · rw [χ1 x hx, mul_one]
    have l := hf.dist_le_mul (θ*x+a) (θ'*x+a')
    rw [Real.dist_eq, dist_eq_norm] at l
    refine l.trans (mul_le_mul_of_nonneg_left ?_ Λ.2)
    have e : (θ:ℂ)*x+a-(θ'*x+a') = ((θ-θ' : ℝ):ℂ)*x+((a-a' : ℝ):ℂ) := by push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have := mul_le_mul h1 hx (norm_nonneg x) δ0
    linarith
  · rw [far hθ ha hx, far hθ' ha' hx, sub_zero, abs_zero]
    have K0 := (abs_nonneg a).trans ha
    have := χ0 x
    positivity

/-! ### The Ginibre points -/

variable (N : Noise) {m : ℕ}

/-- The moved Ginibre points are the eigenvalues of θG + (a - θ√m). -/
lemma moved_zeros (hm : 0 < m) {θ : ℝ} (hθ : θ ≠ 0) (a : ℝ) (f : ℂ → ℝ) (g : Fin m × Fin m × Fin N.c → ℝ) :
    statistic (fun x => f (θ*x+a)) (ginibrePoints N g) =
      ((pencilZeros ((θ:ℂ) • N.mat g+((a-θ*√m : ℝ):ℂ) • 1) 1).map f).sum := by
  have s : (√m : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hm)).ne'
  have sc : ((√m : ℝ):ℂ) ≠ 0 := by exact_mod_cast s
  have e : (1:ℂ)⁻¹ • ((θ:ℂ) • N.mat g+((a-θ*√m : ℝ):ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) =
      ((θ:ℂ)*(√m : ℝ)) • ((((√m)⁻¹ : ℝ) : ℂ) • N.mat g)+((a-θ*√m : ℝ):ℂ) • 1 := by
    rw [inv_one, one_smul, smul_smul, Complex.ofReal_inv, mul_assoc, mul_inv_cancel₀ sc, mul_one]
  change _ = statistic f (eigenvalues _)
  rw [e, eigenvalues_affine (mul_ne_zero (by exact_mod_cast hθ) sc), ginibrePoints, statistic_map, statistic_map]
  congr 1; funext x; congr 1; push_cast; ring

/-- The statistic of the moved points is measurable in the translation and the matrix. -/
lemma measurable_moved {f : ℂ → ℝ} (tf : Test f) {θ : ℝ} (hθ : θ ≠ 0) :
    Measurable fun x : ℝ × (Fin m × Fin m × Fin N.c → ℝ) => statistic (fun y => f (θ*y+x.1)) (ginibrePoints N x.2) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · have (g : Fin 0 × Fin 0 × Fin N.c → ℝ) : ginibrePoints N g = 0 := by simp [ginibrePoints, eigenvalues]
    simp only [this]; exact measurable_const
  simp only [moved_zeros N hm hθ]
  refine measurable_zeros (Q := fun x : ℝ × (Fin m × Fin m × Fin N.c → ℝ) => _) ?_ one_ne_zero tf
  exact (((measurable_mat N).comp measurable_snd).const_smul (θ:ℂ)).add
    ((Complex.measurable_ofReal.comp (measurable_fst.sub_const _)).smul_const _)

/-- The statistic of the Ginibre points is measurable. -/
lemma measurable_ginibre {f : ℂ → ℝ} (tf : Test f) :
    Measurable fun g : Fin m × Fin m × Fin N.c → ℝ => statistic f (ginibrePoints N g) := by
  have := (measurable_moved N (m := m) tf one_ne_zero).comp (measurable_prodMk_left (x := (0:ℝ)))
  simpa [Function.comp_def] using this

/-- The law of the noise is symmetric. -/
lemma noise_symmetric (I : Type*) [Fintype I] : MeasurePreserving (fun g : I → ℝ => -g) (std I) (std I) := by
  refine ⟨measurable_neg, ?_⟩
  have := Measure.pi_map_pi (μ := fun _ : I => gaussianReal 0 1) (f := fun _ x => -x) (fun _ => by fun_prop)
  simp only [gaussianReal_map_neg, neg_zero] at this
  exact this

end SparseEdge.Assembly
