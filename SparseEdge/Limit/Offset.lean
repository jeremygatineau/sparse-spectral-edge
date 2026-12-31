module

public import SparseEdge.Perron.Own
public import SparseEdge.Own.Points

@[expose] public section


/-! # Exact and rounded Perron offsets in the graph pencil -/

open MeasureTheory Filter Topology
open scoped NNReal ComplexConjugate
noncomputable section
namespace SparseEdge.Limit
open MicroLaw MicroLaw.Process MicroLaw.Closing Assembly Eigen Perron Own Walks Resolvent

variable {Γ : Type*} {d : ℝ} {n : ℕ} {v : Γ → ℂ} {L δ : ℝ}

def radiusOffset (n : ℕ) (z : ℂ) (R : ℝ) : ℂ := (√n*(R-1) : ℝ)*z

lemma offset_bound {z : ℂ} (hz : ‖z‖ = 1) (hd : 1 < d) (A : Sample n) :
    ‖radiusOffset n z √(perronRoot A/d)‖ ≤ |perron d A| := by
  have p : 0 ≤ perronRoot A/d := div_nonneg ENNReal.toReal_nonneg (by linarith)
  rw [radiusOffset, norm_mul, hz, mul_one, Complex.norm_real, Real.norm_eq_abs, perron]
  have e : perronRoot A/d-1 = (√(perronRoot A/d)-1)*(√(perronRoot A/d)+1) := by
    nlinarith [Real.sq_sqrt p]
  rw [e, ← mul_assoc, abs_mul _ (_+1), abs_of_nonneg (by positivity : 0 ≤ √(perronRoot A/d)+1)]
  exact le_mul_of_one_le_right (abs_nonneg _) (by linarith [Real.sqrt_nonneg (perronRoot A/d)])

lemma offset_dist {z : ℂ} (hz : ‖z‖ = 1) (hd : 1 < d) {A : Sample n}
    (hA : |perron d A| ≤ L) (hn : 2*(L+1) ≤ √n) (hδ : 0 < δ) (small : δ ≤ 1) :
    ‖radiusOffset n z (perronRadius d δ A) - radiusOffset n z √(perronRoot A/d)‖ ≤ δ := by
  have l0 := (abs_nonneg _).trans hA
  have n0 : 0 < √(n:ℝ) := by linarith
  have h := rounded_close hδ (perron d A)
  have low := (abs_le.1 hA).1
  have q := (abs_le.1 h).2
  have pos : 0 ≤ 1+rounded δ (perron d A)/√n := by
    rw [← neg_le_iff_add_nonneg', le_div_iff₀ n0]
    linarith
  let R := √(perronRoot A/d)
  let S := perronRadius d δ A
  have r2 : R^2 = perronRoot A/d := Real.sq_sqrt (div_nonneg ENNReal.toReal_nonneg (by linarith))
  have s2 : S^2 = 1+rounded δ (perron d A)/√n := Real.sq_sqrt pos
  have r : 1/2 ≤ R := by
    have a : 1/2 ≤ perronRoot A/d := by
      apply le_of_mul_le_mul_left _ n0
      unfold perron at low
      linarith
    nlinarith [show 0 ≤ R from Real.sqrt_nonneg _]
  have e : (√n*(S-1)-√n*(R-1))*(S+R) = rounded δ (perron d A)-perron d A := by
    calc _ = √n*(S^2-R^2) := by ring
      _ = _ := by rw [s2, r2]; unfold perron; field_simp; ring
  rw [radiusOffset, radiusOffset, ← sub_mul, ← Complex.ofReal_sub, norm_mul, hz, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  have half : 1/2 ≤ S+R := by linarith [show 0 ≤ S from Real.sqrt_nonneg _]
  apply le_of_mul_le_mul_right _ (by linarith : 0 < S+R)
  rw [← abs_of_nonneg (by linarith : 0 ≤ S+R), ← abs_mul, e, abs_sub_comm,
    abs_of_nonneg (by linarith : 0 ≤ S+R)]
  exact h.trans (by nlinarith)

lemma radius_trace (hd : 1 < d) (hn : 0 < n) (v : Γ → ℂ) (i : Γ) (A : Sample n)
    (R : ℝ) {b : ℝ} (hb : 0 < b) :
    (cloud (MicroLaw.Closing.edgeMatrix d ((R:ℂ)*v i) A)).trace b =
      reg (b / (d/(d-1))^(-(1/4):ℝ))
        (pencil (graphPencil d v n i A) (graphSlope n i) (radiusOffset n (v i) R)) := by
  have l : 0 < (d/(d-1))^(-(1/4):ℝ) := Real.rpow_pos_of_pos (ratio_pos hd) _
  have s : (√n:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast hn : (0:ℝ) < n)).ne'
  have e : v i + radiusOffset n (v i) R/√n = (R:ℂ)*v i := by
    unfold radiusOffset
    push_cast
    field_simp
    ring
  rw [graph_pencil, e, edgeMatrix_eq d (fun j (_ : ℕ) => (R:ℂ)*v j) n i A,
    cloud_dilate l, Cloud.dilate_trace _ l, cloud_trace _ (div_pos hb l)]
  rfl

end SparseEdge.Limit
