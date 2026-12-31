module

public import SparseEdge.Matrix.Score
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The tilted law

The entries of the sparse matrix become Bernoulli variables with odds
multiplied by exp(-s/√n). The new probability `tilt d s n` is (d/n)(1-s/√n) up to terms of order
(1+s²)/n² (`tilt_expansion`). The matrix `tiltedQ` is A/√d-z with the entries centered at d/n and shifted
by the change of the mean, `tiltedLaw` is the law of A at time T_n, and `S` is the score. By
`tilt_char` the score is still asymptotically standard Gaussian for T = o(√n). -/
open MeasureTheory ProbabilityTheory Filter Topology
noncomputable section
namespace SparseEdge.MicroLaw.Drift
open SingularValues

/-- The small sizes where d/n is inadmissible are assigned the zero law. -/
def tilt (d s : ℝ) (n : ℕ) : unitInterval :=
  if h : 0 < d ∧ d ≤ n then
    ⟨d*Real.exp (-(s/√n))/(n-d+d*Real.exp (-(s/√n))), by
      have hd := h.1
      have hn := sub_nonneg.mpr h.2
      exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩⟩
  else 0

/-- The tilt lowers the entry probability. -/
lemma tilt_le {d s : ℝ} {n : ℕ} (hd : 0 < d) (hn : d ≤ n) (hs : 0 ≤ s) :
    (tilt d s n : ℝ) ≤ d/n := by
  have h := sub_nonneg.mpr hn
  have h' := hd.trans_le hn
  simp only [tilt, dite_eq_left (And.intro hd hn), Subtype.coe_mk]
  rw [div_le_div_iff₀ (by positivity) h']
  have e : Real.exp (-(s/√n)) ≤ 1 := Real.exp_le_one_iff.mpr (by simp; positivity)
  nlinarith only [mul_nonneg (mul_nonneg hd.le h) (sub_nonneg.mpr e)]

/-- Uniform first-order expansion of the tilted degree. -/
lemma tilt_expansion {d s : ℝ} {n : ℕ} (hd : 0 < d) (hn : d ≤ n) (hs : 0 ≤ s) :
    (n:ℝ)*(tilt d s n : ℝ)/d-(1-s/√n) ∈ Set.Icc (0:ℝ) ((s^2+d)/n) := by
  let u := s/√n
  have hu : 0 ≤ u := by unfold u; positivity
  have hn0 := hd.trans_le hn
  have h := sub_nonneg.mpr hn
  have id : (n:ℝ)*(tilt d s n : ℝ)/d =
      Real.exp (-u) + (tilt d s n : ℝ)*(1-Real.exp (-u)) := by
    simp only [tilt, dite_eq_left (And.intro hd hn), Subtype.coe_mk, u]
    field_simp
    ring
  have e : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have a := Real.add_one_le_exp (-u)
  have b : Real.exp (-u) ≤ 1-u+u^2 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos u)]
    have p : 0 ≤ 1-u+u^2 := by nlinarith [sq_nonneg (u-1)]
    nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp u) p, pow_nonneg hu 3]
  have t : (s^2+d)/n = u^2+d/n := by
    unfold u
    rw [div_pow, Real.sq_sqrt hn0.le, add_div]
  have c := (tilt d s n).2.1
  rw [id,t]
  change Real.exp (-u) + (tilt d s n : ℝ)*(1-Real.exp (-u))-(1-u) ∈ _
  constructor
  · linarith [mul_nonneg c (sub_nonneg.mpr e)]
  · nlinarith [tilt_le hd hn hs, mul_nonneg c (Real.exp_pos (-u)).le]

/-- The mean degree is still asymptotic to d for T = o(√n). -/
lemma tilt_degree {d : ℝ} (hd : 0 < d) {T : ℕ → ℝ}
    (h : Tendsto (fun n : ℕ => T n/√n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n:ℝ)*(tilt d (T n) n : ℝ)) atTop (𝓝 d) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have he := h.neg.rexp
  rw [neg_zero, Real.exp_zero] at he
  have q := (he.const_mul d).div
    (((tendsto_const_nhds (x := (1:ℝ))).sub ((tendsto_const_nhds (x := d)).div_atTop hn)).add
      ((he.const_mul d).div_atTop hn)) (by norm_num)
  simp only [sub_zero, add_zero, mul_one, div_one] at q
  refine q.congr' ?_
  filter_upwards [hn.eventually_gt_atTop d] with n hnd
  have hn0 := hd.trans hnd
  simp only [tilt, dite_eq_left (And.intro hd hnd.le), Subtype.coe_mk]
  simp only [Pi.div_apply]
  rw [one_sub_div hn0.ne', ← add_div, div_div_eq_mul_div]
  ring

/-- The tilted matrix A/√d-z, with the entries of A shifted back to the mean d/n. -/
def tiltedQ (d t : ℝ) (z : ℂ) {n : ℕ} (A : Sample n) : Matrix (Fin n) (Fin n) ℂ :=
  shifted d z A + Matrix.of fun _ _ => (((d/n-(tilt d t n : ℝ))/√d : ℝ) : ℂ)

/-- The law of the adjacency matrix at the time T_n. -/
def tiltedLaw (d : ℝ) (T : ℕ → ℝ) (n : ℕ) := bernoulliMatrix n (tilt d (T n) n)
instance (d : ℝ) (T : ℕ → ℝ) (n : ℕ) : IsProbabilityMeasure (tiltedLaw d T n) := by
  unfold tiltedLaw; infer_instance

/-- The score, centered at the tilted mean. -/
def S (d : ℝ) (T : ℕ → ℝ) (n : ℕ) := @score n d (tilt d (T n) n)

/-- The score is asymptotically standard Gaussian under the tilted law. -/
theorem tilt_char {d : ℝ} (hd : 0 < d) {T : ℕ → ℝ} (h : Tendsto (fun n : ℕ => T n/√n) atTop (𝓝 0))
    (t : ℝ) : Tendsto (fun n => ∫ w, Complex.exp ((t*S d T n w : ℝ)*Complex.I) ∂tiltedLaw d T n) atTop
      (𝓝 (Complex.exp (-(t^2/2) : ℝ))) :=
  matrix_score_limit hd (p := fun n => tilt d (T n) n) (tilt_degree hd h) t

end SparseEdge.MicroLaw.Drift
