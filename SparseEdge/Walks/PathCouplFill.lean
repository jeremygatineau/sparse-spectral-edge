module

public import SparseEdge.Walks.PathCouplUniform
public import SparseEdge.Noise.Conditional

@[expose] public section


/-! # Conditional filling under the common uniform coupling -/
open MeasureTheory Finset
noncomputable section
namespace SparseEdge.Walks.PathCoupling
open MicroLaw.Replace
open Loss (wsum wsum_prod bitWeight)

variable {n : ℕ} {p q : unitInterval}

private def test (a b c d : Bool) : ℝ := if c = a ∧ d = b then 1 else 0

private lemma one_bit (h : q ≤ p) (hq : (q:ℝ) < 1) (a b : Bool) :
    ∫ u, test a b (bit q u) (bit p u) =
      bitWeight q a * ∑ c, bitWeight (((p:ℝ)-q)/(1-q)) c * (if (a || c) = b then 1 else 0) := by
  let S := {u | bit q u = a ∧ bit p u = b}
  have m : MeasurableSet S := (measurableSet_eq_fun (bit_meas q) measurable_const).inter
    (measurableSet_eq_fun (bit_meas p) measurable_const)
  have eq : (fun u => test a b (bit q u) (bit p u)) = S.indicator (1 : unitInterval → ℝ) := by
    ext u; simp [test, S, Set.indicator]
  rw [eq, integral_indicator_one m, measureReal_def]
  have d := sub_pos.mpr hq
  have hp := p.2.2
  have qp : (q:ℝ) ≤ p := h
  cases a <;> cases b
  · rw [show S = Set.Ici p by ext u; simp [S, bit]; exact h.trans,
      unitInterval.volume_Ici, ENNReal.toReal_ofReal (by linarith)]
    simp [bitWeight]; field_simp; ring
  · rw [show S = Set.Ico q p by ext u; simp [S, bit], unitInterval.volume_Ico,
      ENNReal.toReal_ofReal (by linarith)]
    simp [bitWeight]; field_simp
  · rw [show S = ∅ by ext u; simp [S, bit]; exact fun hu => hu.trans_le h]
    simp [bitWeight]
  · rw [show S = Set.Iio q by ext u; simp [S, bit]; exact fun hu => hu.trans_le h,
      unitInterval.volume_Iio, ENNReal.toReal_ofReal q.2.1]
    simp [bitWeight]

private abbrev Bits (n : ℕ) := Fin n × Fin n → Bool

private lemma atom (h : q ≤ p) (hq : (q:ℝ) < 1) (a b : Bits n) :
    ∫ A, ∏ e : Fin n × Fin n, test (a e) (b e) (A.2 e.1 e.2) (A.1 e.1 e.2) ∂joint n p q =
      (∏ i, bitWeight q (a i)) * avg (((p:ℝ)-q)/(1-q))
        (fun c => ∏ i, if (a i || c i) = b i then (1:ℝ) else 0) := by
  rw [joint, integral_map ((graph_meas p).prodMk (graph_meas q)).aemeasurable
    (measurable_of_finite _).aestronglyMeasurable, avg,
    wsum_prod (fun i c => if (a i || c) = b i then (1:ℝ) else 0), ← prod_mul_distrib]
  simp only [Fintype.prod_prod_type]
  let f := fun i j u => test (a (i,j)) (b (i,j)) (bit q u) (bit p u)
  change ∫ U : Uniforms n, ∏ i, ∏ j, f i j (U i j) ∂Measure.pi
    (fun _ => Measure.pi fun _ => volume) = _
  rw [integral_fintype_prod_eq_prod (fun i (u : Fin n → unitInterval) => ∏ j, f i j (u j))]
  refine prod_congr rfl fun i _ => ?_
  rw [integral_fintype_prod_eq_prod (f i)]
  exact prod_congr rfl fun j _ => one_bit h hq _ _

theorem joint_filling (h : q ≤ p) (hq : (q:ℝ) < 1) (W F : Sample n → ℝ) :
    (∫ A, W A.2 * F A.1 ∂joint n p q) =
      avg q fun A : Fin n × Fin n → Bool => W (fun i j => A (i,j)) *
        filling q p A (fun B => F fun i j => B (i,j)) := by
  let w := fun a : Bits n => W fun i j => a (i,j)
  let f := fun b : Bits n => F fun i j => b (i,j)
  have expand (g : Bits n → ℝ) (x : Bits n) :
      g x = ∑ b, g b * ∏ i, if x i = b i then 1 else 0 := by
    simp only [prod_boole, mem_univ, true_implies, ← funext_iff (f := x)]
    simp
  have pair (A : Sample n × Sample n) : W A.2 * F A.1 =
      ∑ a : Bits n, ∑ b : Bits n, (w a * f b) *
        ∏ e : Fin n × Fin n, test (a e) (b e) (A.2 e.1 e.2) (A.1 e.1 e.2) := by
    change w (fun e => A.2 e.1 e.2) * f (fun e => A.1 e.1 e.2) = _
    rw [expand w (fun e => A.2 e.1 e.2), expand f (fun e => A.1 e.1 e.2), sum_mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [mul_mul_mul_comm, ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun e _ => ?_
    by_cases hx : A.2 e.1 e.2 = a e <;> simp [test, hx]
  simp_rw [pair]
  mean_simp
  simp_rw [atom h hq]
  change _ = avg q (fun a : Bits n => w a * filling q p a f)
  rw [avg, wsum]
  refine sum_congr rfl fun a _ => ?_
  unfold filling
  conv_rhs =>
    enter [2, 2, 2, c]
    rw [expand f (fun k => a k || c k)]
  rw [avg_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [avg_mul]
  ring

end SparseEdge.Walks.PathCoupling
