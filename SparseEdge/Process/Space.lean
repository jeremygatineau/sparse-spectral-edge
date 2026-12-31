module

public import Mathlib.Analysis.PSeries
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Tactic
public import SparseEdge.Tools.HalfLineKernels

@[expose] public section


/-! # The space of configurations

A configuration s with Σ (1+s_j²)⁻¹ < ∞ is stored through x_j = (1+s_j²)⁻¹ in decreasing order, followed by zeros, and a
mass m ≥ Σ x_j. It stands for the measure μ = Σ x_j δ_{x_j} + (m-Σ x_j) δ_0 on [0,1]. The excess m-Σ x_j is the mass at
s = ∞. These data form a closed subset `Cloud` of ℝ^ℕ × ℝ, hence a Polish space.

All functionals used later are integrals ∫ f dμ of continuous f (`Cloud.integral`). They are continuous in the
configuration (`continuous_integral`), monotone in f, and the countably many `Cloud.trace` at the widths `scale k`
determine the configuration (`ext_trace`). For the regularized counts Tr K(κ)ʲ one takes f = w yʲ⁻¹ with
w = κ²/(1-x+κ²x) and y = xw ∈ [0,1]. All inequalities between them follow from inequalities between these functions. -/

open Finset Filter Topology MeasureTheory
noncomputable section
namespace SparseEdge.MicroLaw.Process
open SingularValues

/-- The closed set of ordered points with a mass. -/
def cloudSet : Set ((ℕ → ℝ) × ℝ) :=
  {w | (∀ j, 0 ≤ w.1 j ∧ w.1 j ≤ 1) ∧ (∀ i j, i ≤ j → w.1 j ≤ w.1 i) ∧ ∀ N, ∑ j ∈ range N, w.1 j ≤ w.2}

lemma cloudSet_closed : IsClosed cloudSet := by
  simp only [cloudSet, Set.ofPred_and, Set.ofPred_forall]
  have c (j) : Continuous fun w : (ℕ → ℝ) × ℝ => w.1 j := (continuous_apply j).comp continuous_fst
  refine (isClosed_iInter fun j => ?_).inter ((isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_iInter fun _ => isClosed_le (c j) (c i)).inter (isClosed_iInter fun N => ?_))
  · exact (isClosed_le continuous_const (c j)).inter (isClosed_le (c j) continuous_const)
  · exact isClosed_le (continuous_finsetSum _ fun j _ => c j) continuous_snd

/-- Configurations with a possible mass at infinity. -/
def Cloud : Type := cloudSet

instance : TopologicalSpace Cloud := inferInstanceAs (TopologicalSpace cloudSet)
instance : MeasurableSpace Cloud := inferInstanceAs (MeasurableSpace cloudSet)
instance : BorelSpace Cloud := inferInstanceAs (BorelSpace cloudSet)
instance : PolishSpace Cloud := cloudSet_closed.polishSpace

/-! ### Functions on [0,1] -/

/-- The point x = 0, that is s = ∞. -/
def origin : Interval := ⟨0, by norm_num, by norm_num⟩

/-- The weight w = κ²/(1-x+κ²x) of a trace at width κ. -/
def weight (κ : ℝ) : C(Interval, ℝ) where
  toFun x := κ^2/(1-x.1+κ^2*x.1)
  continuous_toFun := by
    rcases eq_or_ne κ 0 with rfl | h
    · simpa using continuous_const
    · refine Continuous.div (f := fun _ => κ^2) (g := fun x : Interval => 1-x.1+κ^2*x.1) (by fun_prop) (by fun_prop)
        fun x => ne_of_gt ?_
      rcases x.2.2.eq_or_lt with e | l
      · rw [e]; positivity
      · exact add_pos_of_pos_of_nonneg (sub_pos.2 l) (mul_nonneg (sq_nonneg κ) x.2.1)

/-- The function y = xw. At x = (1+s²)⁻¹ its value is κ²/(s²+κ²). -/
def level (κ : ℝ) : C(Interval, ℝ) := coord*weight κ

lemma weight_nonneg (κ : ℝ) : 0 ≤ weight κ := fun x =>
  div_nonneg (sq_nonneg κ) (add_nonneg (sub_nonneg.2 x.2.2) (mul_nonneg (sq_nonneg κ) x.2.1))
lemma level_nonneg (κ : ℝ) : 0 ≤ level κ := fun x => mul_nonneg x.2.1 (weight_nonneg κ x)
lemma level_le (κ : ℝ) : level κ ≤ 1 := fun x => by
  change x.1*(κ^2/_) ≤ 1
  rw [← mul_div_assoc, mul_comm]
  exact div_le_one_of_le₀ (by linarith [x.2.2])
    (add_nonneg (sub_nonneg.2 x.2.2) (mul_nonneg (sq_nonneg κ) x.2.1))

lemma scale_pos (k : ℕ) : 0 < scale k := by unfold scale; positivity

lemma weight_scale (k : ℕ) : weight (scale k) = scale k^2 • test k := by
  ext x; change _/_ = scale k^2*(1+(scale k^2-1)*x.1)⁻¹; rw [div_eq_mul_inv]; congr 2; ring

namespace Cloud
variable (w : Cloud) (κ : ℝ)

/-! ### Points and mass -/

/-- The ordered points x_j. -/
def pt (j : ℕ) : ℝ := w.1.1 j
/-- The total mass. It is the regularized count of width one. -/
def mass : ℝ := w.1.2
/-- The mass at x = 0, that is at s = ∞. -/
def loss : ℝ := w.mass-∑' j, w.pt j

lemma pt_nonneg (j : ℕ) : 0 ≤ w.pt j := (w.2.1 j).1
lemma pt_le (j : ℕ) : w.pt j ≤ 1 := (w.2.1 j).2
lemma pt_anti {i j : ℕ} (h : i ≤ j) : w.pt j ≤ w.pt i := w.2.2.1 i j h
lemma sum_le (N : ℕ) : ∑ j ∈ range N, w.pt j ≤ w.mass := w.2.2.2 N
lemma mass_nonneg : 0 ≤ w.mass := by simpa using w.sum_le 0
lemma pt_summable : Summable w.pt := summable_of_sum_range_le w.pt_nonneg w.sum_le
lemma loss_nonneg : 0 ≤ w.loss := sub_nonneg.2 (w.pt_summable.tsum_le_of_sum_range_le w.sum_le)

lemma pt_decay (j : ℕ) : w.pt j ≤ w.mass/(j+1) := by
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (w.sum_le (j+1))
  have := card_nsmul_le_sum (range (j+1)) w.pt (w.pt j) fun i hi => w.pt_anti (by grind)
  simpa [mul_comm] using this

lemma continuous_pt (j : ℕ) : Continuous fun w : Cloud => w.pt j :=
  (continuous_apply j).comp (continuous_fst.comp continuous_subtype_val)
@[fun_prop] lemma continuous_mass : Continuous mass := continuous_snd.comp continuous_subtype_val

lemma measurable_loss : Measurable loss :=
  continuous_mass.measurable.sub (measurable_of_tendsto_metrizable (f := fun N (w : Cloud) => ∑ j ∈ range N, w.pt j)
    (fun _ => Finset.measurable_fun_sum _ fun j _ => (continuous_pt j).measurable)
    (tendsto_pi_nhds.2 fun w => w.pt_summable.hasSum.tendsto_sum_nat))

/-- The sets of bounded mass are compact. -/
lemma isCompact_mass (C : ℝ) : IsCompact {w : Cloud | w.mass ≤ C} := by
  refine Subtype.isCompact_iff.2 (((isCompact_univ_pi fun _ : ℕ => isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
    (isCompact_Icc (a := 0) (b := C))).of_isClosed_subset ?_ ?_)
  · exact cloudSet_closed.isClosedMap_subtype_val _ (isClosed_le continuous_mass continuous_const)
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨fun j _ => w.2.1 j, mass_nonneg w, hw⟩

/-! ### Integrals of continuous functions -/

/-- The point as an element of [0,1]. -/
def ipt (j : ℕ) : Interval := ⟨w.pt j, w.pt_nonneg j, w.pt_le j⟩

lemma term_bound (f : C(Interval, ℝ)) (j : ℕ) : ‖w.pt j*f (w.ipt j)‖ ≤ w.pt j*‖f‖ := by
  rw [norm_mul, Real.norm_of_nonneg (w.pt_nonneg j)]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (w.pt_nonneg j)

lemma term_summable (f : C(Interval, ℝ)) : Summable fun j => w.pt j*f (w.ipt j) :=
  .of_norm_bounded (w.pt_summable.mul_right ‖f‖) (w.term_bound f)

/-- Integration against Σ x_j δ_{x_j} + loss δ_0. -/
def integral : C(Interval, ℝ) →L[ℝ] ℝ :=
  w.loss • ContinuousMap.evalCLM ℝ origin+LinearMap.mkContinuous
    { toFun f := ∑' j, w.pt j*f (w.ipt j)
      map_add' f g := by simp only [ContinuousMap.add_apply, mul_add, (w.term_summable f).tsum_add (w.term_summable g)]
      map_smul' r f := by simp [mul_left_comm, tsum_mul_left] } (∑' j, w.pt j) fun f =>
    tsum_of_norm_bounded (w.pt_summable.hasSum.mul_right ‖f‖) (w.term_bound f)

lemma integral_apply (f : C(Interval, ℝ)) : w.integral f = w.loss*f origin+∑' j, w.pt j*f (w.ipt j) := rfl

lemma integral_one : w.integral 1 = w.mass := by simp [integral_apply, loss]

/-- Integrals are compared at the points and at the origin. -/
lemma integral_le {f g : C(Interval, ℝ)} (o : f origin ≤ g origin) (h : ∀ j, f (w.ipt j) ≤ g (w.ipt j)) :
    w.integral f ≤ w.integral g :=
  add_le_add (mul_le_mul_of_nonneg_left o w.loss_nonneg) ((w.term_summable f).tsum_le_tsum
    (fun j => mul_le_mul_of_nonneg_left (h j) (w.pt_nonneg j)) (w.term_summable g))

lemma integral_mono : Monotone w.integral := fun _ _ h => w.integral_le (h _) fun _ => h _

/-- A point contributes its value. -/
lemma pt_le_integral {f : C(Interval, ℝ)} (h : 0 ≤ f) (j : ℕ) : w.pt j*f (w.ipt j) ≤ w.integral f :=
  ((w.term_summable f).le_tsum j fun i _ => mul_nonneg (w.pt_nonneg i) (h _)).trans
    (le_add_of_nonneg_left (mul_nonneg w.loss_nonneg (h _)))

/-- The points decay like 1/j locally uniformly, so the series for f = xh converges uniformly. -/
lemma continuous_coord (h : C(Interval, ℝ)) : Continuous fun w : Cloud => w.integral (coord*h) := by
  have e (w : Cloud) : w.integral (coord*h) = ∑' j, w.pt j*(w.pt j*h (w.ipt j)) := by
    simp [integral_apply, coord, origin, ipt]
  simp only [e]
  refine continuous_iff_continuousAt.2 fun w₀ => (continuousOn_tsum (s := {w : Cloud | w.mass < w₀.mass+1})
    (u := fun j : ℕ => (w₀.mass+1)^2*‖h‖*(1/((j:ℝ)+1)^2)) (fun j => ?_) ?_ fun j w hw => ?_).continuousAt
    ((isOpen_lt continuous_mass continuous_const).mem_nhds (by simp))
  · have := (continuous_pt j).subtype_mk (p := (· ∈ Set.Icc (0:ℝ) 1)) fun w => (w.ipt j).2
    exact ((continuous_pt j).mul ((continuous_pt j).mul (h.continuous.comp this))).continuousOn
  · exact .mul_left _ (by simpa using (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two))
  · have a : w.pt j ≤ (w₀.mass+1)/(j+1) := (w.pt_decay j).trans (by have : w.mass < w₀.mass+1 := hw; gcongr)
    rw [norm_mul, Real.norm_of_nonneg (w.pt_nonneg j)]
    calc _ ≤ w.pt j*(w.pt j*‖h‖) := mul_le_mul_of_nonneg_left (w.term_bound h j) (w.pt_nonneg j)
      _ = w.pt j^2*‖h‖ := by ring
      _ ≤ ((w₀.mass+1)/(j+1))^2*‖h‖ := by gcongr; exact w.pt_nonneg j
      _ = _ := by rw [div_pow]; ring

/-- **Continuity of all integrals.** Convergence of configurations is weak convergence of the measures μ. -/
theorem continuous_integral (f : C(Interval, ℝ)) : Continuous fun w : Cloud => w.integral f := by
  refine continuous_iff_seqContinuous.2 fun v w h => transform_convergence (fun n => (v n).integral) w.integral
    (fun n => (v n).integral_mono) ?_ (fun k => ?_) f
  · simpa only [integral_one, Function.comp_def] using (continuous_mass.tendsto w).comp h
  · have e : test k = 1-(scale k^2-1) • (coord*test k) := by
      ext x
      change (1+(scale k^2-1)*x.1)⁻¹ = 1-(scale k^2-1)*(x.1*(1+(scale k^2-1)*x.1)⁻¹)
      have c : 0 ≤ scale k^2-1 := by
        have : 0 < 1/((k:ℝ)+1) := by positivity
        unfold scale; nlinarith
      have d : 1+(scale k^2-1)*x.1 ≠ 0 := by have := mul_nonneg c x.2.1; positivity
      linear_combination inv_mul_cancel₀ d
    have c : Continuous fun w : Cloud => w.integral (test k) := by
      rw [e]
      simp only [map_sub, map_smul, integral_one]
      exact continuous_mass.sub (continuous_const.mul (continuous_coord _))
    exact (c.tendsto w).comp h

/-! ### Traces -/

/-- The regularized count Σ κ²/(s_j²+κ²), including κ² times the mass at s = ∞. -/
def trace : ℝ := w.integral (weight κ)

/-- The power sums Σ (κ²/(s_j²+κ²))ʲ for j ≥ 1. -/
def power (j : ℕ) : ℝ := w.integral (weight κ*level κ^(j-1))

lemma power_one : w.power κ 1 = w.trace κ := by simp [power, trace]

lemma trace_one : w.trace 1 = w.mass := by
  have : weight 1 = 1 := by ext; simp [weight]
  rw [trace, this, integral_one]

lemma continuous_trace : Continuous fun w : Cloud => w.trace κ := continuous_integral _
@[fun_prop] lemma continuous_power (j : ℕ) : Continuous fun w : Cloud => w.power κ j := continuous_integral _

lemma integral_nonneg {f : C(Interval, ℝ)} (h : 0 ≤ f) : 0 ≤ w.integral f :=
  (map_zero w.integral).symm.trans_le (w.integral_mono h)

/-- The power sums lie between 0 and the first one, and the later ones are at most its square. -/
lemma power_facts (j : ℕ) : 0 ≤ w.power κ (j+1) ∧ w.power κ (j+1) ≤ w.power κ 1 ∧
    w.power κ (j+2) ≤ w.power κ 1*w.power κ 1 := by
  have W : 0 ≤ weight κ := weight_nonneg κ
  have Y : 0 ≤ level κ := level_nonneg κ
  have Y1 (i) (x) : level κ x^i ≤ 1 := pow_le_one₀ (Y x) (level_le κ x)
  have p1 : w.power κ 1 = w.integral (weight κ) := by rw [power_one, trace]
  refine ⟨w.integral_nonneg fun x => mul_nonneg (W x) (pow_nonneg (Y x) j), ?_, ?_⟩
  · rw [p1]; exact w.integral_mono fun x => mul_le_of_le_one_right (W x) (Y1 _ x)
  · have e : w.power κ 1*w.power κ 1 = w.integral (w.power κ 1 • weight κ) := by rw [map_smul, smul_eq_mul, ← p1]
    rw [e]
    refine w.integral_le ?_ fun i => ?_
    · refine le_of_eq_of_le ?_ (mul_nonneg (p1 ▸ w.integral_nonneg W) (W origin))
      simp [level, coord, origin]
    · have y : level κ (w.ipt i) ≤ w.power κ 1 := p1 ▸ w.pt_le_integral W i
      calc weight κ (w.ipt i)*level κ (w.ipt i)^(j+1)
          = level κ (w.ipt i)^j*(level κ (w.ipt i)*weight κ (w.ipt i)) := by ring
        _ ≤ 1*(w.power κ 1*weight κ (w.ipt i)) := by
          gcongr; exacts [mul_nonneg (Y _) (W _), Y1 _ _, W _]
        _ = _ := one_mul _

/-- At the first index where two configurations differ, (x-a)⁺ distinguishes the measures. -/
private lemma pt_le_of_integral {v w : Cloud} (I : v.integral = w.integral) {j : ℕ} (e : ∀ i < j, v.pt i = w.pt i) :
    v.pt j ≤ w.pt j := by
  by_contra! c
  let f : C(Interval, ℝ) := ⟨fun x => max (x.1-w.pt j) 0, by fun_prop⟩
  have split (u : Cloud) : u.integral f = ∑ i ∈ range j, u.pt i*max (u.pt i-w.pt j) 0
      +∑' i, u.pt (i+j)*max (u.pt (i+j)-w.pt j) 0 := by
    have o : f origin = 0 := max_eq_right (sub_nonpos.2 (w.pt_nonneg j))
    rw [integral_apply, o, mul_zero, zero_add]
    exact ((u.term_summable f).sum_add_tsum_nat_add j).symm
  have zero : ∑' i, w.pt (i+j)*max (w.pt (i+j)-w.pt j) 0 = 0 := by
    simp [fun i => max_eq_right (sub_nonpos.2 (w.pt_anti (Nat.le_add_left j i)))]
  have pos := ((summable_nat_add_iff j).2 (v.term_summable f)).le_tsum 0 fun i _ =>
    mul_nonneg (v.pt_nonneg _) (le_max_right _ _)
  have eq := congrArg (· f) I
  simp only [split, zero] at eq
  rw [sum_congr rfl fun i hi => by rw [e i (mem_range.1 hi)]] at eq
  have q : 0 < v.pt j*max (v.pt j-w.pt j) 0 :=
    mul_pos ((w.pt_nonneg j).trans_lt c) (lt_max_of_lt_left (sub_pos.2 c))
  change v.pt (0+j)*max (v.pt (0+j)-w.pt j) 0 ≤ ∑' i, v.pt (i+j)*max (v.pt (i+j)-w.pt j) 0 at pos
  rw [zero_add] at pos
  linarith

/-- **Injectivity.** Countably many traces determine the points, with multiplicity, and the mass at infinity. -/
theorem ext_trace {v w : Cloud} (h : ∀ k, v.trace (scale k) = w.trace (scale k)) : v = w := by
  have I : v.integral = w.integral := ContinuousLinearMap.ext_on test_dense <| by
    rintro _ ⟨k, rfl⟩
    have := scale_pos k
    simpa [trace, weight_scale, this.ne'] using h k
  have m : v.mass = w.mass := by simpa only [integral_one] using congrArg (· 1) I
  refine Subtype.ext (Prod.ext (funext fun j => ?_) m)
  induction j using Nat.strong_induction_on with
  | _ j ih => exact (pt_le_of_integral I ih).antisymm (pt_le_of_integral I.symm fun i hi => (ih i hi).symm)

/-- Measurability is tested on traces. -/
lemma measurable_of_traces {Ω : Type*} [MeasurableSpace Ω] {f : Ω → Cloud}
    (h : ∀ k, Measurable fun ω => (f ω).trace (scale k)) : Measurable f :=
  ((continuous_pi fun k => continuous_trace (scale k)).measurableEmbedding fun _ _ h =>
    ext_trace (congrFun h)).measurable_comp_iff.1 (measurable_pi_iff.2 h)

end Cloud

/-! ### Finite configurations -/
section finite
variable {N : ℕ}

/-- The decreasing rearrangement of v, followed by zeros. -/
def ordered (v : Fin N → ℝ) (j : ℕ) : ℝ := if h : j < N then v (Tuple.sort (fun i => -v i) ⟨j, h⟩) else 0

lemma ordered_zero (v : Fin N → ℝ) {j : ℕ} (h : N ≤ j) : ordered v j = 0 := by simp [ordered, not_lt.2 h]

lemma ordered_tsum (v : Fin N → ℝ) {f : ℝ → ℝ} (h : f 0 = 0) : ∑' j, f (ordered v j) = ∑ i, f (v i) := by
  rw [tsum_eq_sum (s := range N) fun j hj => by rw [ordered_zero v (by simpa using hj), h],
    ← Fin.sum_univ_eq_sum_range (fun j => f (ordered v j))]
  simpa [ordered] using Equiv.sum_comp (Tuple.sort fun i => -v i) fun i => f (v i)

/-- The cloud of a finite family in [0,1]. -/
def ofFin (v : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1) : Cloud :=
  ⟨(ordered v, ∑ i, v i), by
    have nn (j) : 0 ≤ ordered v j := by unfold ordered; split_ifs; exacts [(hv _).1, le_rfl]
    refine ⟨fun j => ⟨nn j, ?_⟩, fun i j h => ?_, fun M => ?_⟩
    · change ordered v j ≤ 1; unfold ordered; split_ifs
      exacts [(hv _).2, zero_le_one]
    · change ordered v j ≤ ordered v i
      by_cases hj : j < N
      · simpa [ordered, h.trans_lt hj, hj] using
          Tuple.monotone_sort (fun i => -v i) (show (⟨i, h.trans_lt hj⟩ : Fin N) ≤ ⟨j, hj⟩ from h)
      · rw [ordered_zero v (not_lt.1 hj)]; exact nn i
    · refine (Summable.sum_le_tsum _ (fun j _ => nn j) ?_).trans_eq (ordered_tsum v (f := id) rfl)
      exact summable_of_ne_finset_zero (s := range N) fun j hj => ordered_zero v (by simpa using hj)⟩

/-- The point x = (1+s²)⁻¹. -/
def comp (s : ℝ) : ℝ := (1+s^2)⁻¹

lemma comp_bounds (s : ℝ) : 0 < comp s ∧ comp s ≤ 1 :=
  ⟨by unfold comp; positivity, inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg s])⟩

/-- The cloud of a finite configuration s. -/
def config (s : Fin N → ℝ) : Cloud :=
  ofFin (fun i => comp (s i)) fun i => ⟨(comp_bounds (s i)).1.le, (comp_bounds (s i)).2⟩

lemma config_pt (s : Fin N → ℝ) (j : ℕ) : (config s).pt j = ordered (fun i => comp (s i)) j := rfl
lemma config_mass (s : Fin N → ℝ) : (config s).mass = ∑ i, comp (s i) := rfl

lemma config_integral (s : Fin N → ℝ) (f : C(Interval, ℝ)) :
    (config s).integral f = ∑ i, comp (s i)*f ⟨comp (s i), (comp_bounds _).1.le, (comp_bounds _).2⟩ := by
  have l : (config s).loss = 0 := sub_eq_zero.2 (ordered_tsum (fun i => comp (s i)) (f := id) rfl).symm
  let g : ℝ → ℝ := fun x => x*Set.IccExtend zero_le_one f x
  have g' (x : Interval) : g x = x*f x := by simp [g]
  rw [Cloud.integral_apply, l, zero_mul, zero_add]
  have p (j) : (config s).pt j*f ((config s).ipt j) = g (ordered (fun i => comp (s i)) j) :=
    (g' ((config s).ipt j)).symm
  rw [tsum_congr p, ordered_tsum _ (f := g) (zero_mul _)]
  exact sum_congr rfl fun i _ => g' ⟨comp (s i), _⟩

/-- The power sums of a finite configuration. -/
theorem config_power (s : Fin N → ℝ) (κ : ℝ) (j : ℕ) :
    (config s).power κ (j+1) = ∑ i, (κ^2/(s i^2+κ^2))^(j+1) := by
  refine (config_integral s _).trans (sum_congr rfl fun i _ => ?_)
  have e : comp (s i)*(κ^2/(1-comp (s i)+κ^2*comp (s i))) = κ^2/(s i^2+κ^2) := by
    have a : 0 < 1+s i^2 := by positivity
    have b : 1-comp (s i)+κ^2*comp (s i) = comp (s i)*(s i^2+κ^2) := by unfold comp; field_simp; ring
    rw [b, ← mul_div_assoc, mul_div_mul_left _ _ (comp_bounds _).1.ne']
  rw [pow_succ', ← e]
  exact (mul_assoc _ _ _).symm

lemma config_trace (s : Fin N → ℝ) (κ : ℝ) : (config s).trace κ = ∑ i, κ^2/(s i^2+κ^2) := by
  simpa [Cloud.power_one] using config_power s κ 0

end finite
end SparseEdge.MicroLaw.Process
