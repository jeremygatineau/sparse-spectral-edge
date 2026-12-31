module

public import SparseEdge.Limit.PairPerturbModel

@[expose] public section


/-! # The singular cloud on the very same canonical matrix as the marks -/
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Bulk.JointEdge
open Eigen Assembly Limit Limit.WindowPencil MicroLaw MicroLaw.Closing MicroLaw.Drift
  MicroLaw.Process

open Resolvent

def width (d b : ℝ) := b/(d/(d-1))^(-(1/4):ℝ)
def central (N : Noise) (m : ℕ) (g : Fin m × Fin m × Fin N.c → ℝ) :=
  cloud (Limit.edgeMatrix N m g)

lemma center_eq (N : Noise) (m : ℕ) (g : Fin m × Fin m × Fin N.c → ℝ) {b : ℝ} (hb : 0 < b) :
    (central N m g).trace b = reg b (pencil (Limit.edgeMatrix N m g) (edgeSlope m) 0) := by
  simp only [central,cloud_trace _ hb,pencil,mul_zero,zero_smul,sub_zero]

lemma measurable_central (N : Noise) (m : ℕ) : Measurable (central N m) := by
  refine Cloud.measurable_of_traces fun k => ?_
  simp only [central,cloud_trace _ (Process.scale_pos k)]
  apply MicroLaw.measurable_reg
  intro i j
  exact ((measurable_pi_apply j).comp (measurable_pi_apply i)).comp
    (Ginibre.shifted_continuous N _ _).measurable

lemma center_law {N : Noise} (kind : N = complexNoise ∨ N = realNoise) :
    TendstoInDistribution (central N) atTop id (fun _ => std _) (ginibreEdge N 0 : Measure Cloud) := by
  refine ⟨fun m => (measurable_central N m).aemeasurable,measurable_id.aemeasurable,?_⟩
  have l := edge_tendsto kind 0
  simp only [zero_div,add_zero,mul_zero,neg_zero] at l
  have e₀ : (⟨(ginibreEdge N 0 : Measure Cloud).map id,by infer_instance⟩ :
      ProbabilityMeasure Cloud) = ginibreEdge N 0 := Subtype.ext Measure.map_id
  rw [e₀]
  refine l.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  apply Subtype.ext
  change (std _).map (fun g => cloud (Process.ginibre N _ m g)) = _
  have e := pencil_edge N hm 0
  simp only [pencil,Complex.ofReal_zero,mul_zero,zero_smul,sub_zero,zero_div,add_zero] at e
  simp only [← e]; rfl

def target (v : ℂ) (c T p : ℝ) := v * (√c:ℂ) * (drift T c p : ℂ)

lemma model_center (N : Noise) {T c p : ℝ} {m : ℕ} (hT : 0 < T) (hc : 0 < c)
    (hp : 0 < T+p) (hm : 0 < m) {v : ℂ} (hv : ‖v‖ = 1)
    (g : Fin m × Fin m × Fin N.c → ℝ) :
    pencil (Ginibre.base N T p g) (Ginibre.slope v T m) (target v c T p) =
      ((√T/√√m:ℝ):ℂ) • Limit.edgeMatrix N m g := by
  have m0 : (0:ℝ) < m := by positivity
  have t0 := Real.sqrt_pos.mpr hT
  have s0 := Real.sqrt_pos.mpr m0
  have a : (√T:ℂ) ≠ 0 := by exact_mod_cast t0.ne'
  have b : (√c:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hc).ne'
  have e : (√√m:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr s0).ne'
  have x : Ginibre.slope v T m = -(conj v*(√m/√T : ℝ)) := by
    simp only [Ginibre.slope,Ginibre.rate,Ginibre.scalar,add_zero,Real.sqrt_div m0.le]
    rw [mul_div_cancel_left₀ _ hT.ne']
  have s : Ginibre.scalar T p m = √T*√m*√(T/(T+p)) := by
    rw [Ginibre.scalar,Real.sqrt_div m0.le,Real.sqrt_div hT.le]
    field_simp
    nlinarith [Real.sq_sqrt hT.le]
  have zz : conj v*v = 1 := by rw [mul_comm,Complex.mul_conj',hv]; norm_num
  have tt : (√T:ℂ)^2 = T := by exact_mod_cast Real.sq_sqrt hT.le
  have d : Ginibre.scalar √m 0 m = √(m:ℝ)*√√m := by rw [Ginibre.scalar,add_zero,Real.div_sqrt]
  rw [Ginibre.base,Ginibre.shifted_pencil,Limit.edgeMatrix,Ginibre.base,Ginibre.shifted,Ginibre.shifted,
    smul_add,smul_smul,← Complex.coe_smul (√√m) (N.mat g),smul_smul,x,s,d,target,drift]
  push_cast
  rw [div_mul_cancel₀ _ e,neg_mul,sub_neg_eq_add,← mul_assoc (conj v * _),
    show conj v*((√m:ℂ)/(√T:ℂ))*(v*(√c:ℂ)) = (√m:ℂ)/(√T:ℂ)*(√c:ℂ) by
      linear_combination ((√m:ℂ)/(√T:ℂ)*(√c:ℂ))*zz]
  congr 2
  simp only [← tt]
  field_simp
  ring

open Matrix
local notation:max "σ²" Q:max => IsHermitian.eigenvalues (isHermitian_conjTranspose_mul_self Q)

lemma reg_diff {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |reg a Q - reg b Q| ≤ |a^2-b^2|/b^2 * reg b Q := by
  rw [reg_eigen ha,reg_eigen hb,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have p := eigenvalues_conjTranspose_mul_self_nonneg Q i
  have h : 0 < σ² Q i+a^2 := add_pos_of_nonneg_of_pos p (by positivity)
  have k : 0 < σ² Q i+b^2 := add_pos_of_nonneg_of_pos p (by positivity)
  rw [div_sub_div _ _ h.ne' k.ne',abs_div,abs_of_pos (mul_pos h k),
    show a^2*(σ² Q i+b^2)-(σ² Q i+a^2)*b^2 = (a^2-b^2)*σ² Q i by ring,
    abs_mul,abs_of_nonneg p,div_mul_div_comm]
  field_simp
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (abs_nonneg _)

lemma scale_limit {d : ℝ≥0} (hd : 1 < (d:ℝ)) {m : ℕ → ℕ} (size : Sized d m) (b : ℝ) :
    Tendsto (fun n => width d b / (√(time n)/√√(m n))) atTop (𝓝 b) := by
  let c := PairPerturb.ratio d
  have hc : 0 < c := div_pos (by linarith) (by linarith)
  have t : Tendsto (fun n => dilation (time n) c (m n)) atTop (𝓝 1) := by
    simpa only [Function.comp_def,Complex.ofReal_re,Complex.one_re] using
      (Complex.continuous_re.tendsto _).comp (PairPerturb.dil_lim hd size)
  have l := ((t.mul_const (√c)).sqrt)
  rw [one_mul] at l
  have p : c^(-(1/4):ℝ) = (√√c)⁻¹ := by
    rw [Real.rpow_neg hc.le,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hc.le]
    norm_num
  have w : width d b = b*√√c := by
    change b/c^(-(1/4):ℝ) = _
    rw [p,div_inv_eq_mul]
  have q := (tendsto_const_nhds (x := width d b)).div l (by positivity)
  rw [w,mul_div_cancel_right₀ _ (by positivity)] at q
  refine q.congr fun n => ?_
  rw [w]
  rw [Pi.div_apply,Assembly.dilation,div_mul_eq_mul_div, mul_comm (√c) (√(m n:ℝ)),
    mul_div_mul_right _ _ (by positivity : √c ≠ 0),Real.sqrt_div (time_pos n).le]

end SparseEdge.Bulk.JointEdge
