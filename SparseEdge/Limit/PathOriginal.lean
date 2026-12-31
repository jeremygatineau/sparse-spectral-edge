module

public import SparseEdge.Limit.PathDefect
public import SparseEdge.Walks.PathCouplRate

@[expose] public section


/-! # Uniformity in the deterministic shifts and the original graph

The simultaneous bounds below are for deterministic choices at each
size. They do not assert a high-probability event common to all shifts.
The final comparison is on the common-uniform coupling, whose first
marginal is the original graph with loops. -/
open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace SparseEdge.Limit.PathPolynomial
open MicroLaw MicroLaw.Drift MicroLaw.Closing MicroLaw.Rate Walks Walks.PathPolynomial
open Green.Micro (sp_const)
open SingularValues (edgeProb bernoulliMatrix)

variable {Γ : Type} [Fintype Γ] [DecidableEq Γ] {d : ℝ≥0} {O θ ε : ℝ}

/-- Quantitative conclusions for a single deterministic array at one size. -/
def Estimates (d : ℝ≥0) (θ ε : ℝ) (n : ℕ) (z : Γ → ℂ) (o : Γ → ℝ) : Prop :=
  let T := power θ
  let Q (r : Γ) (_ : ℕ) := z r
  let Δ (r : Γ) (_ : ℕ) := o r
  let P := tiltedLaw d T n
  let e := (n:ℝ)^ε/T n
  (∀ x : ℝ, |x| ≤ 1 → Tested P (pathSample d T Q n x)
    (fun α => o α.1+d/(d-1)*wd α) prim (T n) (1/(d-1)) (x/(d-x)) e) ∧
  (∀ i : Idx Γ, (∫ w, cutoff d T scale Q n w*|(sampleAt d T scale Q n w).1 i| ∂P) ≤ (n:ℝ)^ε) ∧
  ∀ α : Γ × Fin 3,
    (∫ w, capped (coordU d θ Q Δ n α w-retainedZ d θ n w) ∂P) ≤ e ∧
    (∫ w, capped (scaledN d θ Q n α w+retainedZ d θ n w) ∂P) ≤ e ∧
    (∫ w, capped (scaledN d θ Q n α w+m d θ Q n α w*retainedZ d θ n w) ∂P) ≤ e

theorem uniform_estimates (hd : 1 < (d:ℝ)) (hO : 0 ≤ O)
    (θ8 : θ ≤ 1/8) (e0 : 0 < ε) (eθ : ε ≤ θ) :
    ∀ᶠ n : ℕ in atTop, ∀ (z : Γ → ℂ) (o : Γ → ℝ),
      (∀ r, |o r| ≤ O) → (∀ r, ‖z r‖^2 = 1+o r/√n) → Estimates d θ ε n z o := by
  classical
  let bad (n : ℕ) (z : Γ → ℂ) (o : Γ → ℝ) := (∀ r, |o r| ≤ O) ∧
    (∀ r, ‖z r‖^2 = 1+o r/√n) ∧ ¬Estimates d θ ε n z o
  have choose_at (n : ℕ) : ∃ (z : Γ → ℂ) (o : Γ → ℝ), (∀ r, |o r| ≤ O) ∧ (∀ r, ‖z r‖^2 = 1+o r/√n) ∧
      ((∃ z o, bad n z o) → ¬Estimates d θ ε n z o) := by
    by_cases h : ∃ z o, bad n z o
    · obtain ⟨z,o,a,b,q⟩ := h
      exact ⟨z,o,a,b,fun _ => q⟩
    exact ⟨fun _ => 1, fun _ => 0, by simp [hO], by simp, fun e => (h e).elim⟩
  choose z o a b c using choose_at
  let Q (r : Γ) (n : ℕ) := z n r
  let Δ (r : Γ) (n : ℕ) := o n r
  have ho (r) (n) : |Δ r n| ≤ O := a n r
  have rad : ∀ᶠ n in atTop, ∀ r, ‖Q r n‖^2 = 1+Δ r n/√n := .of_forall b
  have a0 : 0 < ε/2 := by positivity
  have aθ : ε/2 ≤ θ := by linarith
  obtain ⟨A,_,s⟩ := polynomial_stein hd ho rad θ8 a0 aθ
  obtain ⟨B,t⟩ := polynomial_first hd ho rad θ8 a0 aθ
  filter_upwards [s,t,polynomial_capped hd ho rad θ8 e0 eθ,polynomial_defect hd ho rad θ8 e0 eθ,
    loss_rate (sp_const A) e0 θ,loss_rate (sp_const B) e0 θ] with n ste first cap defect as bs z' o' a' b'
  by_contra h
  apply c n ⟨z',o',a',b',h⟩
  refine ⟨?_, ?_, fun α => ⟨cap α,defect α⟩⟩
  · exact fun x hx φ M tφ free α hα =>
      (ste x hx φ M tφ free α hα).trans (mul_le_mul_of_nonneg_left as tφ.nonneg)
  · intro i
    rw [← mul_div_assoc] at bs
    exact (first i).trans ((div_le_div_iff_of_pos_right (power_pos θ n)).mp bs)

lemma capped_triangle (u z y : ℝ) :
    capped (u-y) ≤ 2*capped (u-z) + 2*(y-z)^2 := by
  rcases le_total ((u-z)^2) 1 with h|h
  · rw [show capped (u-z) = _ from min_eq_right h]
    exact (min_le_right _ _).trans (by nlinarith [sq_nonneg (u-z+(y-z))])
  · rw [show capped (u-z) = _ from min_eq_left h]
    exact (min_le_left _ _).trans (by linarith [sq_nonneg (y-z)])

/-- On the original/retained coupling one can also use the unthinned
path sum, at the same D/T rate. -/
theorem original_capped (hd : 1 < (d:ℝ)) (hO : 0 ≤ O)
    (θ8 : θ ≤ 1/8) (e0 : 0 < ε) (eθ : ε ≤ θ) :
    ∀ᶠ n : ℕ in atTop, ∀ (z : Γ → ℂ) (o : Γ → ℝ), (∀ r, |o r| ≤ O) →
      (∀ r, ‖z r‖^2 = 1+o r/√n) → ∀ α : Γ × Fin 3,
      (∫ w, capped (coordU d θ (fun r _ => z r) (fun r _ => o r) n α w.2 -
        PathCoupling.Z d (edgeProb d n) w.1)
        ∂PathCoupling.joint n (edgeProb d n) (tilt d (power θ n) n)) ≤ (n:ℝ)^ε/power θ n := by
  let B := |PathCoupling.rate d|
  have b : 0 ≤ B := abs_nonneg _
  filter_upwards [uniform_estimates (Γ := Γ) hd hO θ8 (show 0 < ε/2 by positivity) (by linarith),
    loss_rate (sp_const (2+2*B)) e0 θ,power_four θ8, eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (d:ℝ)] with n h loss slow hn dn z o ho rad α
  let T := power θ n
  let U := coordU d θ (fun r _ => z r) (fun r _ => o r) n α
  let Z := retainedZ d θ n
  let Y := PathCoupling.Z d (n := n) (edgeProb d n)
  let P := PathCoupling.joint n (edgeProb d n) (tilt d T n)
  have t : 0 < T := power_pos _ _
  have n1 := Real.one_le_rpow (show (1:ℝ) ≤ n by exact_mod_cast hn) (show 0 ≤ ε/2 by positivity)
  have u : (∫ w, capped (U w.2-Z w.2) ∂P) ≤ (n:ℝ)^(ε/2)/T := by
    have eq := integral_map (μ := P) measurable_snd.aemeasurable (f := fun a => capped (U a-Z a))
      (measurable_of_finite _).aestronglyMeasurable
    unfold P at *
    rw [PathCoupling.snd_map] at eq
    exact eq.symm.trans_le ((h z o ho rad).2.2 α).1
  have y : (∫ w, (Y w.1-Z w.2)^2 ∂P) ≤ B*((n:ℝ)^(ε/2)/T) := by
    have a := PathCoupling.Z_rate hd dn t.le
    rw [Real.toNNReal_coe] at a
    refine a.trans (mul_le_mul (le_abs_self _) ?_ (by positivity) b)
    have t1 : 1 ≤ T := power_one _ _
    have r0 : 0 < √n := by positivity
    rw [div_le_div_iff₀ r0 t, ← sq]
    exact (pow_le_pow_right₀ t1 (by decide : 2 ≤ 4)).trans (slow.trans (le_mul_of_one_le_left r0.le n1))
  refine le_trans ?_ loss
  change (∫ w, capped (U w.2-Y w.1) ∂P) ≤ _
  integrate (fun w : Sample n × Sample n => capped_triangle (U w.2) (Z w.2) (Y w.1))
  change _ ≤ (2+2*B)*((n:ℝ)^(ε/2)/T)
  linarith only [u,y]

end SparseEdge.Limit.PathPolynomial
