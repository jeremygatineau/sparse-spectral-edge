module

public import SparseEdgeSolution.NoiseSensitivity.Completions
public import SparseEdge.Prediction.PredictCount
public import SparseEdge.Prediction.SplitsMain

@[expose] public section


/-! # Small singular values of several completions

A smoothed count is one of the statistics of the library. On the effective circle it is a statistic of the window, on
the unit circle it is a count at a fixed offset. So the limits of the statistics for completions which separate at one
time give the limits of the counts, for the graph and for the Ginibre matrices. -/
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped NNReal ENNReal BoundedContinuousFunction ComplexConjugate
noncomputable section
namespace SparseEdge.NoiseSensitivity
open SparseEdge SparseEdge.Assembly SparseEdge.Bulk.JointEdge SparseEdge.Bulk.EdgeMarks SparseEdge.Bulk.EdgeMixed
  SparseEdge.Bulk.EdgeIndependent SparseEdge.MicroLaw
open SparseEdge.Prediction (copiesLaw scaled correlation sharedLaw Shared copy commonSplits commonSplits_tree splitCoef mixed
  partsLaw branchNoise splitLimit splitRead)
open scoped SparseEdge.Bulk.EdgePositive
set_option synthInstance.maxSize 1024

variable {Γ : Type} [Fintype Γ] {d : ℝ≥0} {v : Γ → ℂ} {z : Γ → ℕ → ℂ} {r : ℕ → unitInterval} {h : ℝ≥0∞} {C : Circle}

/-! ### Counts -/

open SparseEdge.Resolvent in
/-- The smoothed count is that of the library, and phases do not matter. -/
lemma count_reg {n : ℕ} {κ : ℝ} (hκ : 0 < κ) {u : ℂ} (hu : ‖u‖ = 1) (Q : Matrix (Fin n) (Fin n) ℂ) :
    ((κ : ℂ) ^ 2 • ((u • Q) * (u • Q)ᴴ + (κ : ℂ) ^ 2 • 1)⁻¹).trace.re = reg κ Q := by
  have uu : u * conj u = 1 := by rw [Complex.mul_conj', hu]; norm_num
  have e : (u • Q) * (u • Q)ᴴ = Qᴴᴴ * Qᴴ := by
    rw [conjTranspose_smul, smul_mul_assoc, mul_smul_comm, smul_smul, conjTranspose_conjTranspose]
    change (u * conj u) • _ = _
    rw [uu, one_smul]
  have t := trace_K_star hκ Q
  rw [reg_trace hκ, ← t, e, Matrix.trace_smul, SparseEdge.Resolvent.K, SparseEdge.Resolvent.gram]
  have : (κ : ℂ) ^ 2 = ((κ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [this, smul_eq_mul, Complex.re_ofReal_mul]

lemma smoothedCount_reg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (b : ℂ) (s : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    smoothedCount M b s κ = Resolvent.reg κ ((s : ℂ) • (M - b • 1)) := by
  rw [← count_reg hκ (u := 1) (by simp), one_smul]; rfl

lemma shifted_eq (d : ℝ≥0) {n : ℕ} (A : Graph n) (s : ℂ) :
    (√d : ℂ)⁻¹ • (adjacency A).map ((↑) : ℝ → ℂ) - s • 1 = SingularValues.shifted d s A := by
  ext i j
  by_cases h : i = j <;> by_cases k : A i j <;> simp_all [adjacency, SingularValues.shifted]

/-- The point of the circle, for the graph. -/
def radius (d : ℝ≥0) (C : Circle) {n : ℕ} (A : Graph n) : ℝ := match C with | .effective => √(perronRoot A / d) | .unit => 1

/-- The count as a statistic of the library. -/
def countStatistic (d : ℝ≥0) (C : Circle) (w : ℂ) (κ : ℝ) (hκ : 0 < κ) (hd : 1 < (d : ℝ)) : Prediction.Statistic := match C with
  | .effective => .view (.trace κ hκ)
  | .unit => .count (√((d : ℝ) / (d - 1)) * w) (((d : ℝ) / (d - 1)) ^ (1 / 4 : ℝ) * κ)
      (mul_pos (Real.rpow_pos_of_pos (div_pos (by linarith) (by linarith)) _) hκ)

lemma scale_power {n : ℕ} (hn : 0 < n) : (Closing.scale n)⁻¹ = (n : ℝ) ^ (3 / 4 : ℝ) := by
  have n0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [Closing.scale, ite_eq_right hn.ne', ← Real.rpow_mul_natCast n0.le, ← Real.rpow_neg n0.le]; norm_num

omit [Fintype Γ] in
/-- The count of the graph. -/
lemma count_graph (hd : 1 < (d : ℝ)) {n : ℕ} (hn : 0 < n) (C : Circle) {w : ℂ} (hw : C = .effective → w = 0) {κ : ℝ} (hκ : 0 < κ)
    (s : Γ) (A : Graph n) :
    smoothedCount ((√d : ℂ)⁻¹ • (adjacency A).map ((↑) : ℝ → ℂ)) (radius d C A * z s n + √((d : ℝ) / (d - 1) / n) * w)
        (((d : ℝ) / (d - 1)) ^ (-(1 / 4) : ℝ) * n ^ (3 / 4 : ℝ)) κ =
      (countStatistic d C w κ hκ hd).graph d (fun n s => z s n) s n A := by
  have c0 : (0 : ℝ) < d / (d - 1) := div_pos (by linarith) (by linarith)
  cases C
  · rw [hw rfl, mul_zero, add_zero, smoothedCount_reg _ _ _ hκ, shifted_eq]
    change _ = (Limit.exactOwn d (fun s => z s n) n A s).trace κ
    rw [Limit.exactOwn, Process.cloud_trace _ hκ, Closing.edgeMatrix, radius, perron_eq]
  · have c4 := Real.rpow_pos_of_pos c0 (1 / 4)
    have e : ((Closing.scale n : ℂ)⁻¹) = ((((d : ℝ) / (d - 1)) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
        (((((d : ℝ) / (d - 1)) ^ (-(1 / 4) : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) : ℝ)) : ℂ) := by
      rw [← Complex.ofReal_inv, scale_power hn, ← Complex.ofReal_mul, ← mul_assoc, ← Real.rpow_add c0]; norm_num
    have o : z s n + (√((d : ℝ) / (d - 1)) * w) / √n = ((1 : ℝ) : ℂ) * z s n + (√((d : ℝ) / (d - 1) / n) : ℝ) * w := by
      rw [Real.sqrt_div c0.le]; push_cast; ring
    rw [smoothedCount_reg _ _ _ hκ]
    change _ = Resolvent.reg (((d : ℝ) / (d - 1)) ^ (1 / 4 : ℝ) * κ) ((Closing.scale n : ℂ)⁻¹ •
      SingularValues.shifted d (z s n + (√((d : ℝ) / (d - 1)) * w) / √n) A)
    rw [e, mul_smul, o, ← shifted_eq, (Resolvent.scale_res hκ _ c4).2]
    rfl

/-- The point of the circle, for the Ginibre matrix. -/
def modelRadius (d : ℝ≥0) (C : Circle) (p : ℝ) (m : ℕ) : ℂ := match C with
  | .effective => 1 | .unit => 1 - p / (2 * √((d : ℝ) / (d - 1)) * √m)

open SparseEdge.Limit in
lemma model_pencil {m : ℕ} (hm : 0 < m) {N : Noise} (g : space N m) (a : ℂ) :
    (((m : ℝ) ^ (3 / 4 : ℝ) : ℝ) : ℂ) • ((√m : ℂ)⁻¹ • N.mat (-g) - (1 + a / √m) • 1) =
      (-1 : ℂ) • Eigen.pencil (edgeMatrix N m g) (edgeSlope m) a := by
  have m0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have t0 : 0 < √(m : ℝ) := Real.sqrt_pos.2 m0
  have p1 : √(m : ℝ) = (m : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  have p2 : √√(m : ℝ) = (m : ℝ) ^ (1 / 4 : ℝ) := by rw [p1, Real.sqrt_eq_rpow, ← Real.rpow_mul m0.le]; norm_num
  have sc : Ginibre.scalar √(m : ℝ) 0 m = (m : ℝ) ^ (3 / 4 : ℝ) := by
    rw [Ginibre.scalar, add_zero, Real.div_sqrt, p2, p1, ← Real.rpow_add m0]; norm_num
  have q : (m : ℝ) ^ (3 / 4 : ℝ) = √m * (m : ℝ) ^ (1 / 4 : ℝ) := by rw [p1, ← Real.rpow_add m0]; norm_num
  have t0' : (√m : ℂ) ≠ 0 := by exact_mod_cast t0.ne'
  have neg : N.mat (-g) = -N.mat g := by
    ext i j; simp [Noise.mat, Finset.sum_neg_distrib]
  have sl : edgeSlope m = -(((m : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) := by
    rw [edgeSlope, Ginibre.slope, Ginibre.rate, sc, map_one, one_mul, q, mul_div_cancel_left₀ _ t0.ne']
  have ed : edgeMatrix N m g = (((m : ℝ) ^ (3 / 4 : ℝ) : ℝ) : ℂ) • 1 + (((m : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) • N.mat g := by
    rw [edgeMatrix, Ginibre.base, Ginibre.shifted, sc, p2]; rfl
  have q' : (((m : ℝ) ^ (3 / 4 : ℝ) : ℝ) : ℂ) = √m * (((m : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) := by
    rw [q, Complex.ofReal_mul]
  rw [Eigen.pencil, sl, ed, neg, q']
  generalize (((m : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) = t
  ext i j
  by_cases h : i = j <;> simp [h]
  · field_simp
    ring
  · field_simp

/-- The count of the Ginibre matrix. -/
lemma count_model (hd : 1 < (d : ℝ)) {m : ℕ} (hm : 0 < m) {N : Noise} (C : Circle) {w : ℂ} (hw : C = .effective → w = 0)
    {κ : ℝ} (hκ : 0 < κ) (u : ℂ) (p : ℝ) (g : space N m) :
    smoothedCount ((√m : ℂ)⁻¹ • N.mat (-g)) (modelRadius d C p m + conj u * w / √m) (m ^ (3 / 4 : ℝ)) κ =
      (countStatistic d C w κ hκ hd).ginibre d u p m g := by
  have c0 : (0 : ℝ) < d / (d - 1) := div_pos (by linarith) (by linarith)
  have m0 : (√m : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (Nat.cast_pos.2 hm)).ne'
  have go (a b : ℂ) (e : b = 1 + a / √m) : smoothedCount ((√m : ℂ)⁻¹ • N.mat (-g)) b (m ^ (3 / 4 : ℝ)) κ =
      Resolvent.reg κ (Eigen.pencil (Limit.edgeMatrix N m g) (Limit.edgeSlope m) a) := by
    rw [e, ← count_reg hκ (u := -1) (by simp), ← model_pencil hm]; rfl
  cases C
  · rw [go 0 _ (by simp [hw rfl, modelRadius])]
    rfl
  · have w4 : ((d : ℝ) / (d - 1)) ^ (1 / 4 : ℝ) * κ / √√((d : ℝ) / (d - 1)) = κ := by
      have : √√((d : ℝ) / (d - 1)) = ((d : ℝ) / (d - 1)) ^ (1 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul c0.le]; norm_num
      rw [this, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos c0 _).ne']
    have sc : (√((d : ℝ) / (d - 1)) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 c0).ne'
    change _ = Resolvent.reg (((d : ℝ) / (d - 1)) ^ (1 / 4 : ℝ) * κ / √√((d : ℝ) / (d - 1)))
      (Eigen.pencil (Limit.edgeMatrix N m g) (Limit.edgeSlope m)
        (Prediction.recenter ((d : ℝ) / (d - 1)) u p (√((d : ℝ) / (d - 1)) * w)))
    rw [w4]
    refine go _ _ ?_
    rw [Prediction.recenter, modelRadius]
    generalize (d : ℝ) / (d - 1) = c at *
    push_cast
    field_simp
    ring

end SparseEdge.NoiseSensitivity
