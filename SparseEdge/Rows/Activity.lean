module

public import SparseEdge.Gauss.Weight
public import SparseEdge.Rows.Model
public import SparseEdge.Tools.Size

@[expose] public section


/-! # How much a resolvent depends on one row

Let ω' be the sample ω with the new row y in the place of the row z = ωᵢ, and G, G' the resolvents.
Here ν = n^(-1/4) and D is a large number of size n^(o(1)). A sample is fine if every row of G has norm at most ν² l,
where l = D√(1+count)/κ bounds the norm of the whole matrix G (`Slot.Fine`, `Slot.len` in `Rows/Model`). An excess is
a nonnegative function which vanishes at typical samples and rows and is at least 1 elsewhere. A sample is calm if the
excess vanishes before and after the exchange (`Excess` and `Calm` in `Rows/Resample`).

* `Slot.excess` is the `Excess` of a slot. It vanishes if ω is fine and the form y G has its typical size, and its
  sum over the rows has the mean 3D (`excess_ok`).
* The activity of the row i collects the forms by which all changes are expressed,

      act = ν t ‖y G eᵢ‖ + ν³ t' (‖y G'‖ + ‖z G'‖) + t' ‖eᵢ G'‖,

  with a weight t ≤ (1+count)^{-1/2} and t' = t(ω'). It has the energy 8D²/κ (`act_energy`), uniformly in n.
  The part with G' is `Slot.after`. It is also used for the product of G with a fixed test matrix.
* On a calm sample the count changes by a fraction of order ν (`count_near`), and with it every power of the
  weight (`weight_near`). A weighted form y G J changes by at most ν⁻² times the activity
  (`Slot.weighted_change`). -/
open MeasureTheory ProbabilityTheory Matrix Finset Function
open scoped Matrix.Norms.Frobenius
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.MicroLaw.Replace.Decor
open Green Resolvent

variable {U : ℝ}
variable {n : Type} {Ω : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace Ω] {ρ : Measure Ω} {D ν : ℝ}

namespace Slot

/-! ### The excess -/

open scoped Classical in
/-- The excess of a slot: zero for a fine sample and a form of at most the typical size 4D/ν · len. -/
def excess (a : Slot n Ω) (D ν : ℝ) (ω : n → Ω) (y : Ω) : ℝ :=
  if a.Fine D ν ω ∧ ‖low (a.x y)*a.G ω‖ ≤ 4*D/ν*a.len D ω then 0
    else 1+(‖low (a.x y)*a.G ω‖/(4*D/ν*a.len D ω))^2

variable {a : Slot n Ω}

lemma excess_gap (ω : n → Ω) (y : Ω) : a.excess D ν ω y = 0 ∨ 1 ≤ a.excess D ν ω y := by
  unfold excess; split_ifs
  · exact .inl rfl
  · exact .inr (le_add_of_nonneg_right (sq_nonneg _))
/-- The excess is not negative. -/
lemma excess_nonneg (ω : n → Ω) (y : Ω) : 0 ≤ a.excess D ν ω y := by
  rcases a.excess_gap ω y with h | h <;> linarith

lemma excess_zero {ω : n → Ω} {y : Ω} (h : a.excess D ν ω y = 0) :
    a.Fine D ν ω ∧ ‖low (a.x y)*a.G ω‖ ≤ 4*D/ν*a.len D ω := by
  by_contra c
  rw [excess, ite_eq_right c] at h
  linarith [sq_nonneg (‖low (a.x y)*a.G ω‖/(4*D/ν*a.len D ω))]

namespace Ok
variable (A : a.Ok ρ D ν U)
include A

lemma cap_pos (ω : n → Ω) : 0 < 4*D/ν*a.len D ω := by
  have := A.hν; have := A.D2; have := A.hν.trans_le (A.len_ge ω); positivity

/-- The form of a row in terms of its excess. -/
lemma form_excess (ω : n → Ω) (y : Ω) : ‖low (a.x y)*a.G ω‖^2 ≤ (4*D/ν*a.len D ω)^2*(1+a.excess D ν ω y) := by
  have c := A.cap_pos ω
  rw [← div_le_iff₀' (by positivity), ← div_pow, excess]
  split_ifs with h
  · rw [add_zero]; exact pow_le_one₀ (by positivity) ((div_le_one c).2 h.2)
  · linarith

variable [IsProbabilityMeasure ρ]

lemma len_meas : Measurable (a.len D) :=
  (((measurable_reg A.P_meas).const_add 1).sqrt.const_mul D).div_const _

lemma fine_meas : MeasurableSet {ω | a.Fine D ν ω} := by
  simp only [Fine, Set.ofPred_forall]
  exact MeasurableSet.iInter fun c => measurableSet_le (norm_meas fun _ d => A.G_meas c d) (A.len_meas.const_mul _)

lemma excess_meas : Measurable fun p : (n → Ω) × Ω => a.excess D ν p.1 p.2 := by
  have form : Measurable fun p : (n → Ω) × Ω => ‖low (a.x p.2)*a.G p.1‖ :=
    norm_meas (low_meas A.law measurable_snd fun d e => (A.G_meas d e).comp measurable_fst)
  have cap : Measurable fun p : (n → Ω) × Ω => 4*D/ν*a.len D p.1 := (A.len_meas.const_mul _).comp measurable_fst
  exact Measurable.ite ((A.fine_meas.preimage measurable_fst).inter (measurableSet_le form cap)) measurable_const
    (((form.div cap).pow_const 2).const_add 1)

open scoped Classical in
/-- The own rows have an excess only on a sample which is not fine. There the sum of all squares bounds it. -/
lemma excess_own (ω : n → Ω) : ∑ i, a.excess D ν ω (ω i) ≤ 3/ν^4*if a.Fine D ν ω then 0 else 1 := by
  have hν := A.hν; have D2 := A.D2; have c := A.cap_pos ω; have l0 := hν.trans_le (A.len_ge ω)
  by_cases f : a.Fine D ν ω
  · exact (sum_eq_zero fun i _ => ite_eq_left ⟨f, A.own_le f i⟩).le.trans (by rw [ite_eq_left f, mul_zero])
  have s := A.own_sum ω (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ)
  simp only [Matrix.mul_one, up_norm, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at s
  have N1 : (Fintype.card n : ℝ) ≤ 1/ν^4 := by rw [le_div_iff₀ (by positivity)]; exact A.hN
  have four : 4 ≤ (4*D/ν*a.len D ω)^2 := by
    have : 4*D ≤ 4*D/ν*a.len D ω := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hν]; gcongr; exact A.len_ge ω
    nlinarith
  have all : ∑ i, ‖low (a.x (ω i))*a.G ω‖^2 ≤ 2/ν^4*(4*D/ν*a.len D ω)^2 := by
    calc _ ≤ (4*D/ν^3)^2*a.len D ω^2+4*(1/ν^4) := by
          refine s.trans ?_; gcongr; exact A.norm_le ω
      _ = 1/ν^4*(4*D/ν*a.len D ω)^2+4*(1/ν^4) := by field_simp
      _ ≤ 1/ν^4*(4*D/ν*a.len D ω)^2+(4*D/ν*a.len D ω)^2*(1/ν^4) := by gcongr
      _ = _ := by ring
  simp only [excess, f, false_and, ite_false, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one,
    div_pow, ← sum_div]
  calc _ ≤ 1/ν^4+2/ν^4 := add_le_add N1 ((div_le_iff₀ (by positivity)).2 all)
    _ = _ := by ring

open scoped Classical in
/-- A new row has an excess of order ν⁴ on a fine sample, by the truncated second moment, and of order 1 always. -/
lemma excess_new (ω : n → Ω) : Avg ρ (a.excess D ν ω) (ν^4+2*if a.Fine D ν ω then 0 else 1) := by
  have hν := A.hν; have D2 := A.D2; have c := A.cap_pos ω; have l0 := hν.trans_le (A.len_ge ω)
  by_cases f : a.Fine D ν ω
  · refine ((A.law.tail (a.G ω) _ l0.le f (A.norm_le ω)).const_mul
      (by positivity : 0 ≤ 2/(4*D/ν*a.len D ω)^2)).mono (fun y => ?_) ?_
    · have less : D/ν*a.len D ω ≤ 4*D/ν*a.len D ω := by gcongr; linarith
      simp only [excess, f, true_and]
      split_ifs with h h' h'
      · positivity
      · simp
      · rw [show ∀ f c : ℝ, 2/c^2*f^2 = 2*(f/c)^2 from fun f c => by ring]
        linarith [one_le_pow₀ ((one_le_div c).2 (not_le.1 h).le) (n := 2)]
      · exact absurd (not_lt.1 h') (not_le.2 (less.trans_lt (not_le.1 h)))
    · rw [ite_eq_left f, mul_zero, add_zero]
      calc _ = 2/(4*D)^2*ν^4 := by field_simp
        _ ≤ 1*ν^4 := by gcongr; rw [div_le_one (by positivity)]; nlinarith
        _ = _ := one_mul _
  · have c0 : 0 ≤ ((4*D/ν*a.len D ω)^2)⁻¹ := by positivity
    refine ((avg_const (1:ℝ)).add ((A.law.var _ (a.G ω)).const_mul c0)).mono (fun y => ?_) ?_
    · simp only [excess, f, false_and, ite_false, div_pow]; rw [div_eq_inv_mul]
    · rw [ite_eq_right f]
      calc _ ≤ 1+((4*D/ν*a.len D ω)^2)⁻¹*((D/ν)^2*a.len D ω^2) := by gcongr; exact A.norm_le ω
        _ = 1+1/16 := by field_simp; norm_num
        _ ≤ _ := by linarith [show 0 ≤ ν^4 by positivity]

/-- **The excess of a slot** has the mean 3D, both for the own rows and for new rows. -/
theorem excess_ok : Excess ρ (a.excess D ν) (3*D) where
  meas := A.excess_meas
  gap := excess_gap
  own := by
    classical
    have hν := A.hν
    exact (A.rare.const_mul (by positivity : 0 ≤ 3/ν^4)).mono A.excess_own (le_of_eq (by field_simp))
  new := by
    classical
    have hν := A.hν; have D2 := A.D2
    refine (Avg.sum fun i => row_avg A.excess_meas (fun p => excess_nonneg _ _) A.excess_new
      ((avg_const (ν^4)).add (A.rare.const_mul zero_le_two)) i).mono (fun _ => le_rfl) ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    calc _ = (1+2*D)*(Fintype.card n*ν^4) := by ring
      _ ≤ (1+2*D)*1 := by gcongr; exact A.hN
      _ ≤ _ := by linarith
end Ok

/-! ### Weights -/

/-- A weight which compensates the count of the slot. -/
structure Weight (a : Slot n Ω) (t : (n → Ω) → ℝ) : Prop where
  meas : Measurable t
  pos : ∀ ω, 0 < t ω
  le : ∀ ω, t ω^2*(1+a.count ω) ≤ 1

section weight
variable {t : (n → Ω) → ℝ}

/-- The inverse root of a level H ≥ 1 + count. -/
lemma weight_of {H : (n → Ω) → ℝ} (mH : Measurable H) (hk : 0 < a.κ) (h : ∀ ω, 1+a.count ω ≤ H ω) :
    a.Weight fun ω => (√(H ω))⁻¹ := by
  have H0 : ∀ ω, 0 < H ω := fun ω => (add_pos_of_pos_of_nonneg one_pos (Resolvent.reg_nonneg hk _)).trans_le (h ω)
  refine ⟨mH.sqrt.inv, fun ω => inv_pos.2 (Real.sqrt_pos.2 (H0 ω)), fun ω => ?_⟩
  rw [inv_pow, Real.sq_sqrt (H0 ω).le]
  exact inv_mul_le_one_of_le₀ (h ω) (H0 ω).le

variable (W : a.Weight t) (A : a.Ok ρ D ν U)
include W A

/-- A weight is at most 1. -/
lemma Weight.one (ω : n → Ω) : t ω ≤ 1 := by
  have := W.pos ω; have := A.count_nonneg ω; have := W.le ω
  by_contra! h
  nlinarith [mul_nonneg (sq_nonneg (t ω)) (A.count_nonneg ω)]

/-- The weighted bound of the resolvent. -/
lemma Weight.len (ω : n → Ω) : t ω*a.len D ω ≤ D/a.κ := by
  have p := W.pos ω; have c := A.count_nonneg ω; have := A.hk; have := A.D2
  have : t ω*√(1+a.count ω) ≤ 1 := by
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [mul_pow, Real.sq_sqrt (by linarith), one_pow]; exact W.le ω
  rw [Slot.len, mul_div_assoc', show t ω*(D*√(1+a.count ω)) = D*(t ω*√(1+a.count ω)) by ring]
  gcongr
  exact mul_le_of_le_one_right (by linarith) this

/-- The weighted resolvent. -/
lemma Weight.size (ω : n → Ω) : t ω*‖a.G ω‖ ≤ D/a.κ :=
  (mul_le_mul_of_nonneg_left (A.norm_le ω) (W.pos ω).le).trans (W.len A ω)

/-- The weighted form of a row in terms of its excess. -/
lemma Weight.form (ω : n → Ω) (y : Ω) : (t ω*‖low (a.x y)*a.G ω‖)^2 ≤ (4*D^2/(ν*a.κ))^2*(1+a.excess D ν ω y) := by
  have p := W.pos ω; have hν := A.hν; have := A.D2; have := A.hk
  have e := a.excess_nonneg (D := D) (ν := ν) ω y
  calc _ = t ω^2*‖low (a.x y)*a.G ω‖^2 := mul_pow _ _ _
    _ ≤ t ω^2*((4*D/ν*a.len D ω)^2*(1+a.excess D ν ω y)) := by gcongr; exact A.form_excess ω y
    _ = (4*D/ν*(t ω*a.len D ω))^2*(1+a.excess D ν ω y) := by ring
    _ ≤ (4*D/ν*(D/a.κ))^2*(1+a.excess D ν ω y) := by
      have := W.len A ω; have := hν.trans_le (A.len_ge ω); gcongr
    _ = _ := by field_simp

/-- Without excess the weighted form of the row is of order 1/ν. -/
lemma Weight.calm {ω : n → Ω} {y : Ω} (h : a.excess D ν ω y = 0) : t ω*‖low (a.x y)*a.G ω‖ ≤ 4*D^2/(ν*a.κ) := by
  have := A.hν; have := A.hk; have := A.D2
  refine le_of_sq_le_sq ((W.form A ω y).trans_eq ?_) (by positivity)
  rw [h, add_zero, mul_one]
end weight

/-! ### Changes on calm samples -/

section change
variable (A : a.Ok ρ D ν U) {i : n} {ω : (n → Ω) × (n → Ω)} (C : Calm (a.excess D ν) i ω)
include A C

/-- **The change of the count** is a fraction of order ν. -/
theorem count_near : |a.count (renew i ω)-a.count ω.1| ≤ 4*D^3*ν/a.κ*((1+a.count ω.1)+(1+a.count (renew i ω))) := by
  have hk := A.hk; have hν := A.hν; have D2 := A.D2
  obtain ⟨f, n⟩ := excess_zero C.new
  obtain ⟨f', n'⟩ := excess_zero C.new'
  have o := (excess_zero C.own).2; have o' := (excess_zero C.own').2
  have l0 := hν.trans_le (A.len_ge ω.1)
  have t := reg_change hk (a.P ω.1) i (a.x (ω.2 i)-a.x (ω.1 i))
  rw [← P_renew, low_sub, Matrix.sub_mul, Matrix.sub_mul] at t
  have q := (norm_sub_le _ _).trans (add_le_add n o)
  have q' := (norm_sub_le _ _).trans (add_le_add o' n')
  have c := A.count_nonneg ω.1; have c' := A.count_nonneg (renew i ω)
  refine t.trans ?_
  calc _ ≤ a.κ/2*((ν^2*a.len D ω.1)*(4*D/ν*a.len D (renew i ω)+4*D/ν*a.len D (renew i ω))
        +(4*D/ν*a.len D ω.1+4*D/ν*a.len D ω.1)*(ν^2*a.len D (renew i ω))) := by
          gcongr
          exacts [f (.inl i), q', q, f' (.inl i)]
    _ = 8*D^3*ν/a.κ*(√(1+a.count ω.1)*√(1+a.count (renew i ω))) := by unfold Slot.len; field_simp; ring
    _ ≤ 8*D^3*ν/a.κ*(((1+a.count ω.1)+(1+a.count (renew i ω)))/2) := by
      gcongr
      nlinarith [sq_nonneg (√(1+a.count ω.1)-√(1+a.count (renew i ω))), Real.sq_sqrt (add_nonneg zero_le_one c),
        Real.sq_sqrt (add_nonneg zero_le_one c')]
    _ = _ := by ring

/-- **The change of a weighted form** of the new row, for any test J. -/
theorem weighted_change {t : (n → Ω) → ℝ} (W : a.Weight t) {τ : Type} [Fintype τ] (J : Matrix (n ⊕ n) τ ℂ)
    (near : t ω.1 ≤ 2*t (renew i ω)) :
    t ω.1^2*‖low (a.x (ω.2 i))*(a.G (renew i ω)*J)-low (a.x (ω.2 i))*(a.G ω.1*J)‖ ≤
      2*(t ω.1*‖low (a.x (ω.2 i))*colAt (a.G ω.1) (.inl i)‖)*(t (renew i ω)*
        (‖low (a.x (ω.2 i))*(a.G (renew i ω)*J)‖+‖low (a.x (ω.1 i))*(a.G (renew i ω)*J)‖))
      +32*D^4/(ν^2*a.κ)*‖rowAt (a.G (renew i ω)*J) (.inl i)‖ := by
  have hk := A.hk; have hν := A.hν; have D2 := A.D2
  have p := W.pos ω.1; have p' := W.pos (renew i ω)
  have l := W.len A ω.1; have l0 := hν.trans_le (A.len_ge ω.1)
  have n := (excess_zero C.new).2; have o := (excess_zero C.own).2
  have ch := form_change hk (a.P ω.1) i (a.x (ω.2 i)) (a.x (ω.2 i)-a.x (ω.1 i)) J
  rw [← P_renew, low_sub, Matrix.sub_mul, Matrix.sub_mul] at ch
  have q := (norm_sub_le _ _).trans (add_le_add n o)
  refine (mul_le_mul_of_nonneg_left (ch.trans (add_le_add (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul n q (norm_nonneg _) (A.cap_pos _).le) hk.le)
      (norm_nonneg _)))) (sq_nonneg _)).trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · calc _ = (t ω.1*‖low (a.x (ω.2 i))*colAt (a.G ω.1) (.inl i)‖)*(t ω.1*(‖low (a.x (ω.2 i))*(a.G (renew i ω)*J)‖
          +‖low (a.x (ω.1 i))*(a.G (renew i ω)*J)‖)) := by unfold G; ring
      _ ≤ (t ω.1*‖low (a.x (ω.2 i))*colAt (a.G ω.1) (.inl i)‖)*(2*t (renew i ω)*
          (‖low (a.x (ω.2 i))*(a.G (renew i ω)*J)‖+‖low (a.x (ω.1 i))*(a.G (renew i ω)*J)‖)) := by gcongr
      _ = _ := by ring
  · calc _ = 32*D^2*a.κ/ν^2*(t ω.1*a.len D ω.1)^2*‖rowAt (a.G (renew i ω)*J) (.inl i)‖ := by unfold G; ring
      _ ≤ 32*D^2*a.κ/ν^2*(D/a.κ)^2*‖rowAt (a.G (renew i ω)*J) (.inl i)‖ := by gcongr
      _ = _ := by field_simp
end change

/-! ### The activity -/

/-- The forms of both rows and the upper row i in a matrix C of the changed sample, with the weight v. -/
def after (a : Slot n Ω) (ν : ℝ) (v : (n → Ω) → ℝ) {τ : Type} [Fintype τ] (C : (n → Ω) → Matrix (n ⊕ n) τ ℂ)
    (i : n) (ω : (n → Ω) × (n → Ω)) : ℝ := v (renew i ω)*
  (ν^3*(‖low (a.x (ω.2 i))*C (renew i ω)‖+‖low (a.x (ω.1 i))*C (renew i ω)‖)+‖rowAt (C (renew i ω)) (.inl i)‖)

/-- **The activity** of the row i: the form of the new row in the upper column i before the change, and the forms and
the upper row after the change. -/
def act (a : Slot n Ω) (ν : ℝ) (t : (n → Ω) → ℝ) (i : n) (ω : (n → Ω) × (n → Ω)) : ℝ :=
  ν*(t ω.1*‖low (a.x (ω.2 i))*colAt (a.G ω.1) (.inl i)‖)+a.after ν t a.G i ω

section parts
variable (hν : 0 ≤ ν) {i : n} {ω : (n → Ω) × (n → Ω)}
include hν

/-- The forms of both rows are a part of `after`. -/
lemma after_forms {v : (n → Ω) → ℝ} (v0 : 0 ≤ v (renew i ω)) {τ : Type} [Fintype τ] (C : (n → Ω) → Matrix (n ⊕ n) τ ℂ) :
    ν^3*(v (renew i ω)*(‖low (a.x (ω.2 i))*C (renew i ω)‖+‖low (a.x (ω.1 i))*C (renew i ω)‖)) ≤ a.after ν v C i ω := by
  rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) v0
/-- The changed row of C is a part of `after`. -/
lemma after_row {v : (n → Ω) → ℝ} (v0 : 0 ≤ v (renew i ω)) {τ : Type} [Fintype τ] (C : (n → Ω) → Matrix (n ⊕ n) τ ℂ) :
    v (renew i ω)*‖rowAt (C (renew i ω)) (.inl i)‖ ≤ a.after ν v C i ω := by
  rw [after, mul_add]; exact le_add_of_nonneg_left (by positivity)
/-- The part `after` is not negative. -/
lemma after_nonneg {v : (n → Ω) → ℝ} (v0 : 0 ≤ v (renew i ω)) {τ : Type} [Fintype τ]
    (C : (n → Ω) → Matrix (n ⊕ n) τ ℂ) : 0 ≤ a.after ν v C i ω := (by positivity : (0:ℝ) ≤ _).trans (after_row hν v0 C)

variable {t : (n → Ω) → ℝ} (t0 : ∀ ω, 0 < t ω)
include t0

/-- The form of the new row with the old column i is a part of the activity. -/
lemma act_new : ν*(t ω.1*‖low (a.x (ω.2 i))*colAt (a.G ω.1) (.inl i)‖) ≤ a.act ν t i ω :=
  le_add_of_nonneg_right (after_nonneg hν (t0 _).le _)
lemma act_after : a.after ν t a.G i ω ≤ a.act ν t i ω := le_add_of_nonneg_left (by have := t0 ω.1; positivity)
/-- The activity is not negative. -/
lemma act_nonneg : 0 ≤ a.act ν t i ω := (after_nonneg hν (t0 _).le _).trans (act_after hν t0)
/-- The form of the new row with the new resolvent is a part of the activity. -/
lemma act_form : ν^3*(t (renew i ω)*‖low (a.x (ω.2 i))*a.G (renew i ω)‖) ≤ a.act ν t i ω :=
  (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (t0 _).le)
    (pow_nonneg hν 3)).trans ((after_forms hν (t0 _).le a.G).trans (act_after hν t0))
end parts

section energy
variable [IsProbabilityMeasure ρ] (A : a.Ok ρ D ν U) {t : (n → Ω) → ℝ} (W : a.Weight t)
include A

/-- The energy of the part after the change, for a matrix C with the mean square r². -/
theorem after_energy {τ : Type} [Fintype τ] {C : (n → Ω) → Matrix (n ⊕ n) τ ℂ} (mC : ∀ c d, Measurable fun ω => C ω c d)
    {v : (n → Ω) → ℝ} (mv : Measurable v) (v0 : ∀ ω, 0 ≤ v ω) {r : ℝ} (r0 : 0 ≤ r)
    (h : Avg (rowsLaw n ρ) (fun ω => (v ω*‖C ω‖)^2) (r^2))
    (own : Avg (rowsLaw n ρ) (fun ω => v ω^2*∑ i, ‖low (a.x (ω i))*C ω‖^2) ((5*D/ν^3*r)^2)) :
    Energy (twoLaw n ρ) (a.after ν v C) (7*D*r) := by
  have hν := A.hν; have D2 := A.D2
  have mv' : Measurable fun ω : (n → Ω) × (n → Ω) => v ω.1 := mv.comp measurable_fst
  have form : ∀ {f : (n → Ω) × (n → Ω) → Ω}, Measurable f → Measurable fun ω => v ω.1*‖low (a.x (f ω))*C ω.1‖ :=
    fun hf => mv'.mul (norm_meas (low_meas A.law hf fun c d => (mC c d).comp measurable_fst))
  have o : Energy (twoLaw n ρ) (fun i ω => v ω.1*‖low (a.x (ω.1 i))*C ω.1‖) (5*D/ν^3*r) :=
    ⟨by positivity, by simpa only [mul_pow, ← mul_sum] using own.old⟩
  have z := row_energy A.law hν (by linarith) (C := fun _ => C) (fun _ => mC) mv (r := 1/ν^2*r) (by positivity)
    ((h.const_mul (Nat.cast_nonneg (Fintype.card n))).mono (fun ω => by simp [mul_pow]) (by
      rw [mul_pow, div_pow, one_pow, ← pow_mul]
      exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).2 A.hN) (sq_nonneg r)))
  have e : Energy (twoLaw n ρ) (fun i ω => v ω.1*‖rowAt (C ω.1) (.inl i)‖) r := upper_energy r0 h.old
  have O := o.fresh fun i => form ((measurable_pi_apply i).comp measurable_fst)
  have Z := z.fresh fun i => form ((measurable_pi_apply i).comp measurable_snd)
  have E := e.fresh fun i => mv'.mul (norm_meas fun _ d => (mC _ d).comp measurable_fst)
  simp only [exchange_old, exchange_new, renew_self] at O Z E
  refine (((O.add Z).const_mul (pow_nonneg hν.le 3)).add E).mono (fun i ω => ?_) (fun i ω => le_of_eq ?_) ?_
  · have := v0 (renew i ω); unfold after; positivity
  · unfold after; ring
  · calc _ = 6*D*r+r := by field_simp; ring
      _ ≤ _ := by nlinarith

include W

/-- The activity after the change with one more weight v of the mean square q². -/
theorem after_G {v : (n → Ω) → ℝ} (mv : Measurable v) (v0 : ∀ ω, 0 ≤ v ω) {q : ℝ} (q0 : 0 ≤ q)
    (h : Avg (rowsLaw n ρ) (fun ω => v ω^2) (q^2)) :
    Energy (twoLaw n ρ) (a.after ν (fun ω => v ω*t ω) a.G) (7*D*(D/a.κ*q)) := by
  have hν := A.hν; have D2 := A.D2; have hk := A.hk
  have size := fun ω => pow_le_pow_left₀ (mul_nonneg (W.pos ω).le (norm_nonneg _)) (W.size A ω) 2
  simp only [mul_pow] at size
  refine after_energy A A.G_meas (v := fun ω => v ω*t ω) (mv.mul W.meas)
    (fun ω => mul_nonneg (v0 ω) (W.pos ω).le) (by positivity)
    ((h.const_mul (sq_nonneg (D/a.κ))).mono (fun ω => ?_) (mul_pow _ _ _).ge)
    ((h.const_mul (sq_nonneg (5*D/ν^3*(D/a.κ)))).mono (fun ω => ?_) (le_of_eq (by ring)))
  · calc _ = (t ω^2*‖a.G ω‖^2)*v ω^2 := by rw [mul_pow, mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (size ω) (sq_nonneg _)
  · have o := A.own_sum ω (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ)
    simp only [Matrix.mul_one, up_norm, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at o
    have t1 := pow_le_one₀ (W.pos ω).le (W.one A ω) (n := 2)
    have N1 : 4*(Fintype.card n : ℝ) ≤ 9*(D/ν^3)^2*(D/a.κ)^2 := by
      have a1 : D*ν ≤ D/a.κ := by
        rw [le_div_iff₀ hk]; nlinarith [mul_le_mul_of_nonneg_left A.top (show 0 ≤ D by linarith)]
      calc 4*(Fintype.card n : ℝ) ≤ 4*(1/ν^4) := by
            gcongr; rw [le_div_iff₀ (by positivity)]; exact A.hN
        _ ≤ 9*D^4*(1/ν^4) := by gcongr; nlinarith [one_le_pow₀ (show 1 ≤ D by linarith) (n := 4)]
        _ = 9*(D/ν^3)^2*(D*ν)^2 := by field_simp
        _ ≤ _ := by gcongr
    calc _ = v ω^2*(t ω^2*∑ i, ‖low (a.x (ω i))*a.G ω‖^2) := by ring
      _ ≤ v ω^2*(t ω^2*((4*D/ν^3)^2*‖a.G ω‖^2+4*Fintype.card n)) := by gcongr
      _ = v ω^2*((4*D/ν^3)^2*(t ω^2*‖a.G ω‖^2)+t ω^2*(4*Fintype.card n)) := by ring
      _ ≤ v ω^2*((4*D/ν^3)^2*(D/a.κ)^2+1*(9*(D/ν^3)^2*(D/a.κ)^2)) := by gcongr; exact size ω
      _ = _ := by ring

/-- The energy of the forms of new rows in the upper columns. -/
theorem col_energy : Energy (twoLaw n ρ) (fun i ω => t ω.1*‖low (a.x (ω.2 i))*colAt (a.G ω.1) (.inl i)‖)
    (D/ν*(D/a.κ)) := by
  have D2 := A.D2; have hk := A.hk
  refine row_energy A.law A.hν (by linarith) (C := fun i ω => colAt (a.G ω) (.inl i)) (fun i c _ => A.G_meas c _)
    W.meas (by positivity) ((avg_const ((D/a.κ)^2)).mono (fun ω => ?_) le_rfl)
  rw [← mul_sum]
  refine le_trans ?_ (pow_le_pow_left₀ (mul_nonneg (W.pos ω).le (norm_nonneg _)) (W.size A ω) 2)
  rw [mul_pow, ← sum_colAt (a.G ω), Fintype.sum_sum_type]
  gcongr; exact le_add_of_nonneg_right (by positivity)

/-- **The energy of the activity.** -/
theorem act_energy : Energy (twoLaw n ρ) (a.act ν t) (8*D^2/a.κ) := by
  have hν := A.hν
  have g := after_G A W (v := 1) measurable_const (fun _ => zero_le_one) zero_le_one
    ((avg_const (1^2)).mono (fun _ => le_rfl) le_rfl)
  simp only [Pi.one_apply, one_mul] at g
  refine (((col_energy A W).const_mul hν.le).add g).mono (fun i ω => act_nonneg hν.le W.pos)
    (fun i ω => le_rfl) (le_of_eq (by field_simp; ring))
end energy
end Slot

/-- **Two close levels** H and H' give comparable weights H^{-1/2} with close powers. -/
lemma weight_near (k : ℕ) {H H' ε : ℝ} (h : 0 < H) (h' : 0 < H') (near : |H'-H| ≤ ε*(H+H')) (hε : ε ≤ 1/3) :
    (√H)⁻¹ ≤ 2*(√H')⁻¹ ∧ |(√H')⁻¹^(2*k)-(√H)⁻¹^(2*k)| ≤ k*2^k*(3*ε)*(√H')⁻¹^(2*k) := by
  have up : H' ≤ 2*H := by linarith [(abs_le.1 (near.trans (mul_le_mul_of_nonneg_right hε (add_pos h h').le))).2]
  have ε0 : 0 ≤ ε := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans near) (add_pos h h')
  constructor
  · rw [← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.2 h'), inv_mul_le_iff₀ (Real.sqrt_pos.2 h)]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt h.le]; linarith
  have v2 : H'/H ≤ 2 := (div_le_iff₀ h).2 up
  have s : ∀ {H : ℝ}, 0 < H → (√H)⁻¹^(2*k) = H⁻¹^k := fun h => by rw [pow_mul, inv_pow, Real.sq_sqrt h.le]
  have e : (√H)⁻¹^(2*k) = (√H')⁻¹^(2*k)*(H'/H)^k := by rw [s h, s h', ← mul_pow]; congr 1; field_simp
  have q : |H'/H-1| ≤ 3*ε := by
    rw [show H'/H-1 = (H'-H)/H by field_simp, abs_div, abs_of_pos h, div_le_iff₀ h]
    exact near.trans (by nlinarith)
  have p : |(H'/H)^k-1^k| ≤ 3*ε*k*2^k := (abs_pow_sub_pow_le _ _ k).trans (by
    gcongr
    refine (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) (max_le ?_ ?_) _).trans
      (pow_le_pow_right₀ one_le_two (Nat.sub_le k 1))
    · rwa [abs_of_pos (by positivity)]
    · norm_num)
  have r : 0 ≤ (√H')⁻¹^(2*k) := by positivity
  rw [abs_sub_comm, e, show ∀ x y : ℝ, x*y-x = x*(y-1^k) from fun x y => by rw [one_pow]; ring, abs_mul,
    abs_of_nonneg r]
  exact (mul_le_mul_of_nonneg_left p r).trans (le_of_eq (by ring))

end SparseEdge.MicroLaw.Replace.Decor
