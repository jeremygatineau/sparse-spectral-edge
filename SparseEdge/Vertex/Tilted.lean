module

public import SparseEdge.Matrix.Tilt
public import SparseEdge.Vertex.Split
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # One vertex under the tilted law

Under the tilted law the entries are still independent and identically distributed. Hence the lists
of a vertex k are independent of the minor without k (`tilted_split`). The covariance of the
diagonal terms of the quadratic forms in these lists has the coefficient (1-O(T/√n+d/n))/(nd)
(`tilted_cov_coeff`). -/
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace SparseEdge.MicroLaw.Drift
open SingularValues Green Green.Micro

variable {n : ℕ}

/-- A mean over the tilted matrix, first over the row of k, then over its column, then over the
minor. All shifts and widths may enter the same test. -/
theorem tilted_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [SecondCountableTopology E] (d : ℝ) (T : ℕ → ℝ) (k : Fin (n+1))
    (f : Sample n → (Fin n → Bool) → Bool × (Fin n → Bool) → E) :
    let p := tilt d (T (n+1)) (n+1)
    (∫ A, f (cutBits k A) (fun i => A (k.succAbove i) k)
      (A k k, fun j => A k (k.succAbove j)) ∂tiltedLaw d T (n+1)) =
      ∫ b, ∫ y, ∫ x, f b y x ∂Green.Micro.fresh n p ∂bitLaw (Fin n) p ∂bernoulliMatrix n p := by
  intro p
  -- the tilted matrix is a Bernoulli matrix of degree (n+1)p
  let D : ℝ≥0 := ⟨((n+1 : ℕ) : ℝ)*p.val, mul_nonneg (by positivity) p.2.1⟩
  have ep : edgeProb D (n+1) = p := Subtype.ext <| by
    change min (((n+1 : ℕ) : ℝ)*p.val/((n+1 : ℕ) : ℝ)) 1 = p.val
    rw [mul_div_cancel_left₀ _ (by positivity), min_eq_left p.2.2]
  obtain ⟨Ω, m, P, inst, ⟨M⟩⟩ := exists_bernoulliModel D
  have h := centered_split M k f
  dsimp only at h
  rw [(Fine.Site.minor_law M k).map_eq, ep] at h
  have law := M.law (n+1)
  rw [ep] at law
  change ∫ A, _ ∂bernoulliMatrix (n+1) p = _
  rwa [← law, integral_map (M.measurable _).aemeasurable (measurable_of_finite _).aestronglyMeasurable]

/-- The diagonal covariance coefficient relative to 1/(nd). -/
lemma tilted_cov_coeff {d : ℝ≥0} {s : ℝ} {n : ℕ} (hd : 0 < (d:ℝ)) (hn : (d:ℝ) ≤ n) (hs : 0 ≤ s) :
    let p := tilt d s n
    1-(s/Real.sqrt n+5*(d:ℝ)/n) ≤ n*(d:ℝ)*(bitVar d p*bitSlope d p^2) ∧
      n*(d:ℝ)*(bitVar d p*bitSlope d p^2) ≤ 1 := by
  intro p
  have h0 := p.2.1
  have h1 := p.2.2
  have n0 := hd.trans_le hn
  have hp : p.val ≤ (d:ℝ)/n := tilt_le hd hn hs
  set r := (n:ℝ)*p.val/d with hr
  set q := (1-p.val)*(1-2*p.val)^2 with hq
  have e : (n:ℝ)*d*(bitVar d p*bitSlope d p^2) = r*q := by rw [bitVar_slope, hr, hq]; field_simp
  have r0 : 0 ≤ r := by positivity
  have r1 : r ≤ 1 := by rwa [hr, div_le_one hd, mul_comm, ← le_div_iff₀ n0]
  have r2 : 1-s/Real.sqrt n ≤ r := sub_nonneg.1 (tilt_expansion hd hn hs).1
  have q0 : 0 ≤ q := mul_nonneg (by linarith) (sq_nonneg _)
  have q1 : q ≤ 1 := (mul_le_of_le_one_left (sq_nonneg _) (by linarith)).trans (by nlinarith)
  have q2 : 1-5*p.val ≤ q := by nlinarith [mul_nonneg (sq_nonneg p.val) (sub_nonneg.2 h1), sq_nonneg p.val]
  rw [e, mul_div_assoc]
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left q2 r0, mul_le_mul_of_nonneg_right r1 h0],
    (mul_le_of_le_one_left q0 r1).trans q1⟩

end SparseEdge.MicroLaw.Drift
