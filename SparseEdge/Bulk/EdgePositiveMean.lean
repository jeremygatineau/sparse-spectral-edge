module

public import SparseEdge.Bulk.EdgePositiveModes

@[expose] public section


open MeasureTheory Real Finset
open scoped Real ComplexConjugate
noncomputable section
namespace SparseEdge.Bulk.EdgePositive

set_option maxHeartbeats 450000 in
lemma disc_moment (a : ℂ) (k : ℕ) :
    Integrable (fun z => disc a z * density k z) ∧
    (∫ z, disc a z * density k z) = (‖a‖^2 - (k+1))^2 + 3*(k+1) + 2*‖a‖^2 + 1 := by
  let A := ‖a‖^4 + 2*‖a‖^2 + 1
  let B := 2 - 2*‖a‖^2
  have e : (fun z => disc a z * density k z) = fun z =>
      A*density k z + B*(density k z*(‖z‖^2)^1) + density k z*(‖z‖^2)^2 := by
    funext z; unfold disc A B; ring
  have lin (f g h : ℂ → ℝ) (i : Integrable f) (j : Integrable g) (l : Integrable h) :
      Integrable (fun z => A*f z+B*g z+h z) ∧
      (∫ z, A*f z+B*g z+h z) = A*(∫ z, f z)+B*(∫ z, g z)+(∫ z, h z) := by
    refine ⟨((i.const_mul A).add (j.const_mul B)).add l,?_⟩
    rw [integral_add (f := fun z => A*f z+B*g z) ((i.const_mul A).add (j.const_mul B)) l,
      integral_add (i.const_mul A) (j.const_mul B),integral_const_mul,integral_const_mul]
  rw [e]
  have L := lin _ _ _ (density_int k) (weighted_int k 1) (weighted_int k 2)
  refine ⟨L.1,L.2.trans ?_⟩
  rw [mass k,weighted k 1,weighted k 2,Nat.factorial_succ (k+1),Nat.factorial_succ k]
  push_cast
  unfold A B
  have hn : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring
lemma tangent {D T : ℝ} (hd : 0 < D) (ht : 0 < T) :
    3*T^2-D ≤ 2*T^3*(√D)⁻¹ := by
  rw [← div_eq_mul_inv,le_div_iff₀ (sqrt_pos.mpr hd)]
  have h := mul_nonneg (sq_nonneg (√D - T)) (show 0 ≤ √D + 2*T by positivity)
  nlinarith [congrArg (· * √D) (Real.sq_sqrt hd.le)]

lemma mode_lower {m k : ℕ} (hk : k < m) (a : ℂ) (ha : ‖a‖^2 = m) :
    ((m:ℝ) - k + 3*√m)⁻¹ ≤ ∫ z, smooth a z * density k z := by
  let T := (m:ℝ) - k + 3*√m
  have km : (k:ℝ)+1 ≤ m := by exact_mod_cast hk
  have ht : 0 < T := by unfold T; linarith [Real.sqrt_nonneg m]
  have d := disc_moment a k
  have u : (∫ z, disc a z * density k z) ≤ T^2 := by
    rw [d.2,ha]
    unfold T
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg m),mul_nonneg
      (show 0 ≤ (m:ℝ)-k by linarith) (Real.sqrt_nonneg m)]
  rw [rotated a (density_int k) (density_pos k) (fun u hu x => by simp [density,weight,hu])]
  have ig : Integrable (fun z => (√(disc a z))⁻¹ * density k z) := by
    refine (density_int k).mono' ?_ (.of_forall fun z => ?_)
    · exact (Measurable.inv (by unfold disc; fun_prop : Measurable fun z => √(disc a z))).aestronglyMeasurable.mul
        (density_int k).aestronglyMeasurable
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (density_pos _ _))]
    exact mul_le_of_le_one_left (density_pos _ _) (inv_le_one_of_one_le₀
      (Real.one_le_sqrt.mpr (by unfold disc; nlinarith [sq_nonneg (‖a‖^2-‖z‖^2)])))
  have b := integral_mono (((density_int k).const_mul (3*T^2)).sub d.1) (ig.const_mul (2*T^3))
    (fun z => by
      simp only [Pi.sub_apply]
      rw [← sub_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (tangent (disc_pos a z) ht) (density_pos k z))
  rw [integral_sub' ((density_int k).const_mul _) d.1,integral_const_mul,mass,
    integral_const_mul] at b
  change T⁻¹ ≤ _
  apply le_of_mul_le_mul_left _ (show 0 < 2*T^3 by positivity)
  rw [show 2*T^3*T⁻¹ = 2*T^2 by field_simp]
  linarith

end SparseEdge.Bulk.EdgePositive
