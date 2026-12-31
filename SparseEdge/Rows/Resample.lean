module

public import SparseEdge.Rows.Average
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # One row of a sample of independent rows is exchanged by a fresh copy

Let ω be a sample of n independent rows and ω' an independent copy. `renew i` replaces the row i of ω by the
row i of ω'. The exchange of these two rows preserves the joint law (`exchange_preserving`). So a test t(ω,y)
at the own row y = ωᵢ has the same mean as at the changed sample and the new row. Against the old sample the new
row is independent, and there the mean is exact.

The change of the test between these two samples is estimated only on calm samples. An `Excess` is a function
e(ω,y) which vanishes or is at least 1 and has small means, for own rows and for new rows. If |t| ≤ A(1+e), then
the samples on which e does not vanish cost at most 12 A E. The main result `row_balance` compares the sum over
the own rows with n means over a new row. Both estimates of this part of the proof are instances: the constant
direction (`Rows/Direction`) and the resolvents at two shifts (`Rows/PairMass`). -/
open MeasureTheory ProbabilityTheory Finset Function
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.MicroLaw.Replace.Decor

variable {n Ω : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace Ω]

/-! ### The exchange -/

/-- The law of n independent rows. -/
abbrev rowsLaw (n : Type*) [Fintype n] (ρ : Measure Ω) : Measure (n → Ω) := Measure.pi fun _ => ρ
/-- Two independent samples. -/
abbrev twoLaw (n : Type*) [Fintype n] (ρ : Measure Ω) : Measure ((n → Ω) × (n → Ω)) :=
  (rowsLaw n ρ).prod (rowsLaw n ρ)

/-- The sample with a new row i. -/
def renew (i : n) (ω : (n → Ω) × (n → Ω)) : n → Ω := update ω.1 i (ω.2 i)
/-- The exchange of the two rows i. -/
def exchange (i : n) (ω : (n → Ω) × (n → Ω)) : (n → Ω) × (n → Ω) := (renew i ω, update ω.2 i (ω.1 i))

/-- After the exchange the row i of the copy is the old row. -/
@[simp] lemma exchange_new (i : n) (ω : (n → Ω) × (n → Ω)) : (exchange i ω).2 i = ω.1 i := by simp [exchange]
/-- After the exchange the sample is the changed sample. -/
@[simp] lemma exchange_old (i : n) (ω : (n → Ω) × (n → Ω)) : (exchange i ω).1 = renew i ω := rfl
/-- The changed sample has the new row at i. -/
@[simp] lemma renew_self (i : n) (ω : (n → Ω) × (n → Ω)) : renew i ω i = ω.2 i := by simp [renew]

variable (ρ : Measure Ω) [IsProbabilityMeasure ρ]

/-- **The exchange preserves the law of two samples.** -/
theorem exchange_preserving (i : n) : MeasurePreserving (exchange i) (twoLaw n ρ) (twoLaw n ρ) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow Ω Ω n
  have me : MeasurePreserving e (Measure.pi fun _ => ρ.prod ρ) (twoLaw n ρ) :=
    measurePreserving_arrowProdEquivProdArrow Ω Ω n _ _
  let s : n → Ω × Ω → Ω × Ω := fun j => if j = i then Prod.swap else id
  have ms : MeasurePreserving (fun (x : n → Ω × Ω) j => s j (x j)) (Measure.pi fun _ => ρ.prod ρ)
    (Measure.pi fun _ => ρ.prod ρ) :=
    measurePreserving_pi _ _ fun j => by
      by_cases h : j = i
      · simp only [s, h, ite_true]; exact Measure.measurePreserving_swap
      · simp only [s, h, ite_false]; exact MeasurePreserving.id _
  convert (me.comp ms).comp (me.symm e) using 1
  funext ω
  refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i
  all_goals simp [exchange, renew, e, s, h, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow,
    update]

/-- The old sample and the new row i are independent. -/
lemma pair_preserving (i : n) : MeasurePreserving (fun ω : (n → Ω) × (n → Ω) => (ω.1, ω.2 i)) (twoLaw n ρ)
    ((rowsLaw n ρ).prod ρ) :=
  (MeasurePreserving.id _).prod (measurePreserving_eval (fun _ => ρ) i)

variable {ρ}

/-- A bound for one sample as a bound for two. -/
lemma Avg.old {f : (n → Ω) → ℝ} {X : ℝ} (h : Avg (rowsLaw n ρ) f X) : Avg (twoLaw n ρ) (fun ω => f ω.1) X :=
  h.comp measurePreserving_fst

/-- Each term of a sum over the rows may be exchanged at its own row. -/
lemma Avg.fresh {f : n → (n → Ω) × (n → Ω) → ℝ} {X : ℝ} (h : Avg (twoLaw n ρ) (fun ω => ∑ i, f i ω) X)
    (mf : ∀ i, Measurable (f i)) (f0 : ∀ i ω, 0 ≤ f i ω) : Avg (twoLaw n ρ) (fun ω => ∑ i, f i (exchange i ω)) X := by
  obtain ⟨Y, hY, le⟩ := h.split mf f0
  exact (Avg.sum fun i => (hY i).comp (exchange_preserving ρ i)).mono (fun _ => le_rfl) le

/-- The energy of a function of the changed sample. -/
lemma Energy.fresh {f : n → (n → Ω) × (n → Ω) → ℝ} {a : ℝ} (h : Energy (twoLaw n ρ) f a)
    (mf : ∀ i, Measurable (f i)) : Energy (twoLaw n ρ) (fun i ω => f i (exchange i ω)) a :=
  ⟨h.nonneg, h.avg.fresh (fun i => (mf i).pow_const 2) fun _ _ => sq_nonneg _⟩

/-- **A mean over the new row**, conditional on the old sample. -/
theorem row_avg {f : (n → Ω) × Ω → ℝ} (mf : Measurable f) (f0 : ∀ p, 0 ≤ f p) {g : (n → Ω) → ℝ} {X : ℝ}
    (inner : ∀ ω, Avg ρ (fun y => f (ω,y)) (g ω)) (h : Avg (rowsLaw n ρ) g X) (i : n) :
    Avg (twoLaw n ρ) (fun ω => f (ω.1, ω.2 i)) X := by
  obtain ⟨F, iF, lF, bF⟩ := h
  have inn : ∀ ω, Integrable (fun y => f (ω,y)) ρ ∧ ∫ y, f (ω,y) ∂ρ ≤ F ω := fun ω => by
    obtain ⟨G, iG, lG, bG⟩ := inner ω
    have i : Integrable (fun y => f (ω,y)) ρ := iG.mono' (mf.comp measurable_prodMk_left).aestronglyMeasurable
      (.of_forall fun y => by rw [Real.norm_of_nonneg (f0 _)]; exact lG y)
    exact ⟨i, (integral_mono i iG lG).trans (bG.trans (lF ω))⟩
  have io : Integrable f ((rowsLaw n ρ).prod ρ) := by
    rw [integrable_prod_iff mf.aestronglyMeasurable]
    refine ⟨.of_forall fun ω => (inn ω).1, iF.mono' mf.aestronglyMeasurable.norm.integral_prod_right' ?_⟩
    refine .of_forall fun ω => ?_
    simp only [Real.norm_of_nonneg (f0 _)]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => f0 _)]
    exact (inn ω).2
  refine (avg_of io ?_).comp (pair_preserving ρ i)
  rw [integral_prod _ io]
  exact (integral_mono io.integral_prod_left iF fun ω => (inn ω).2).trans bF

/-! ### Excess and balance -/

/-- A function of the sample and a row which measures whether they are exceptional. It vanishes or is at least 1,
and its sum over the own rows and over the new rows has a mean of at most E. -/
structure Excess (ρ : Measure Ω) (e : (n → Ω) → Ω → ℝ) (E : ℝ) : Prop where
  meas : Measurable fun p : (n → Ω) × Ω => e p.1 p.2
  gap : ∀ ω y, e ω y = 0 ∨ 1 ≤ e ω y
  own : Avg (rowsLaw n ρ) (fun ω => ∑ i, e ω (ω i)) E
  new : Avg (twoLaw n ρ) (fun ω => ∑ i, e ω.1 (ω.2 i)) E

/-- An excess is not negative. -/
lemma Excess.nonneg {e : (n → Ω) → Ω → ℝ} {E : ℝ} (h : Excess ρ e E) (ω : n → Ω) (y : Ω) : 0 ≤ e ω y := by
  rcases h.gap ω y with h | h <;> linarith

/-- The sum of two excesses. It vanishes where both vanish. -/
lemma Excess.add {e e' : (n → Ω) → Ω → ℝ} {E E' : ℝ} (h : Excess ρ e E) (h' : Excess ρ e' E') :
    Excess ρ (fun ω y => e ω y+e' ω y) (E+E') where
  meas := h.meas.add h'.meas
  gap ω y := by
    rcases h.gap ω y with a | a <;> rcases h'.gap ω y with b | b
    · exact .inl (by linarith)
    all_goals exact .inr (by linarith)
  own := by simpa only [sum_add_distrib] using h.own.add h'.own
  new := by simpa only [sum_add_distrib] using h.new.add h'.new

/-- The excess vanishes before and after the exchange, for the own row and for the other row. -/
structure Calm (e : (n → Ω) → Ω → ℝ) (i : n) (ω : (n → Ω) × (n → Ω)) : Prop where
  new : e ω.1 (ω.2 i) = 0
  own : e ω.1 (ω.1 i) = 0
  own' : e (renew i ω) (ω.2 i) = 0
  new' : e (renew i ω) (ω.1 i) = 0

/-- A sample which is calm for a sum is calm for both terms. -/
lemma Calm.split {e e' : (n → Ω) → Ω → ℝ} (h : ∀ ω y, 0 ≤ e ω y) (h' : ∀ ω y, 0 ≤ e' ω y) {i : n}
    {ω : (n → Ω) × (n → Ω)} (C : Calm (fun ω y => e ω y+e' ω y) i ω) : Calm e i ω ∧ Calm e' i ω := by
  have z := fun ω y => (add_eq_zero_iff_of_nonneg (h ω y) (h' ω y)).1
  exact ⟨⟨(z _ _ C.new).1, (z _ _ C.own).1, (z _ _ C.own').1, (z _ _ C.new').1⟩,
    ⟨(z _ _ C.new).2, (z _ _ C.own).2, (z _ _ C.own').2, (z _ _ C.new').2⟩⟩

variable {t : (n → Ω) → Ω → ℂ} (mt : Measurable fun p : (n → Ω) × Ω => t p.1 p.2)
include mt

/-- **The exchange of a row in a test.** The sum over the own rows and the sum over new rows have nearly the same
mean: the difference is at most the change on calm samples, plus 12 A E for the others. -/
theorem exchange_test {e : (n → Ω) → Ω → ℝ} {A E X : ℝ} (h : Excess ρ e E) (A0 : 0 ≤ A)
    (size : ∀ ω y, ‖t ω y‖ ≤ A*(1+e ω y)) {R : n → (n → Ω) × (n → Ω) → ℝ} (R0 : ∀ i ω, 0 ≤ R i ω)
    (hR : Avg (twoLaw n ρ) (fun ω => ∑ i, R i ω) X)
    (change : ∀ i ω, Calm e i ω → ‖t (renew i ω) (ω.2 i)-t ω.1 (ω.2 i)‖ ≤ R i ω) :
    (∀ i, Integrable (fun ω => t ω (ω i)) (rowsLaw n ρ)) ∧ (∀ i, Integrable (fun ω => t ω.1 (ω.2 i)) (twoLaw n ρ)) ∧
      ‖∫ ω, ∑ i, t ω (ω i) ∂rowsLaw n ρ-∑ i, ∫ ω, t ω.1 (ω.2 i) ∂twoLaw n ρ‖ ≤ X+12*(A*E) := by
  have e0 := h.nonneg
  have mo : ∀ i, Measurable fun ω : n → Ω => (ω, ω i) := fun i => measurable_id.prodMk (measurable_pi_apply i)
  have mn : ∀ i, Measurable fun ω : (n → Ω) × (n → Ω) => (ω.1, ω.2 i) := fun i =>
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  have own : ∀ i, Integrable (fun ω => t ω (ω i)) (rowsLaw n ρ) := fun i =>
    ((((avg_const 1).add h.own).const_mul A0).mono (fun ω => (size _ _).trans (by
      gcongr; exact single_le_sum (f := fun i => e ω (ω i)) (fun _ _ => e0 _ _) (mem_univ i))) le_rfl).integrable
        (mt.comp (mo i))
  have new : ∀ i, Integrable (fun ω => t ω.1 (ω.2 i)) (twoLaw n ρ) := fun i =>
    ((((avg_const 1).add h.new).const_mul A0).mono (fun ω => (size _ _).trans (by
      gcongr; exact single_le_sum (f := fun i => e ω.1 (ω.2 i)) (fun _ _ => e0 _ _) (mem_univ i))) le_rfl).integrable
        (mt.comp (mn i))
  refine ⟨own, new, ?_⟩
  -- the own row becomes a new row
  have back : ∀ i, Integrable (fun ω => t (renew i ω) (ω.2 i)) (twoLaw n ρ) ∧
      ∫ ω, t (renew i ω) (ω.2 i) ∂twoLaw n ρ = ∫ ω, t ω (ω i) ∂rowsLaw n ρ := fun i => by
    have p := (measurePreserving_fst (μ := rowsLaw n ρ) (ν := rowsLaw n ρ)).comp (exchange_preserving ρ i)
    have e : (fun ω => t (renew i ω) (ω.2 i)) = (fun ω => t ω (ω i)) ∘ Prod.fst ∘ exchange i := by
      funext ω; simp
    rw [e]
    exact ⟨p.integrable_comp_of_integrable (own i), integral_pull p (own i).aestronglyMeasurable⟩
  have split : ∫ ω, ∑ i, t ω (ω i) ∂rowsLaw n ρ-∑ i, ∫ ω, t ω.1 (ω.2 i) ∂twoLaw n ρ =
      ∫ ω, ∑ i, (t (renew i ω) (ω.2 i)-t ω.1 (ω.2 i)) ∂twoLaw n ρ := by
    rw [integral_finsetSum _ fun i _ => own i, ← sum_sub_distrib]
    refine (sum_congr rfl fun i _ => ?_).trans (integral_finsetSum _ fun i _ => (back i).1.sub (new i)).symm
    rw [← (back i).2]; exact (integral_sub (back i).1 (new i)).symm
  rw [split]
  -- the four values of the excess
  have four := ((h.new.add h.own.old).add (h.own.old.fresh
    (fun i => h.meas.comp ((mo i).comp measurable_fst)) fun _ _ => e0 _ _)).add
      (h.new.fresh (fun i => h.meas.comp (mn i)) fun _ _ => e0 _ _)
  refine ((hR.add (four.const_mul (mul_nonneg zero_le_three A0))).mono (fun ω => (norm_sum_le _ _).trans ?_)
    (le_of_eq (by ring))).integral_le
  simp only [mul_add, mul_sum, ← sum_add_distrib, exchange_old, exchange_new, renew_self]
  refine sum_le_sum fun i _ => ?_
  have crude := (norm_sub_le (t (renew i ω) (ω.2 i)) (t ω.1 (ω.2 i))).trans (add_le_add (size _ _) (size _ _))
  have r := R0 i ω
  have p := fun {x : ℝ} (hx : 0 ≤ x) => mul_nonneg A0 hx
  have p₁ := p (e0 ω.1 (ω.2 i)); have p₂ := p (e0 ω.1 (ω.1 i))
  have p₃ := p (e0 (renew i ω) (ω.2 i)); have p₄ := p (e0 (renew i ω) (ω.1 i))
  have big := fun {x : ℝ} (hx : 1 ≤ x) => mul_le_mul_of_nonneg_left hx A0
  rcases h.gap ω.1 (ω.2 i) with a | a
  · rcases h.gap ω.1 (ω.1 i) with b | b
    · rcases h.gap (renew i ω) (ω.2 i) with c | c
      · rcases h.gap (renew i ω) (ω.1 i) with d | d
        · linarith [change i ω ⟨a, b, c, d⟩]
        · linarith [big d]
      · linarith [big c]
    · linarith [big b]
  · linarith [big a]

/-- **The balance of the rows.** Let the sum of the test over the own rows be c M up to a mean error Y, and let its
mean over a new row be β M. Then (c - nβ) times the mean of M is bounded by the change of the test. -/
theorem row_balance {e : (n → Ω) → Ω → ℝ} {A E X Y : ℝ} (h : Excess ρ e E) (A0 : 0 ≤ A)
    (size : ∀ ω y, ‖t ω y‖ ≤ A*(1+e ω y)) {R : n → (n → Ω) × (n → Ω) → ℝ} (R0 : ∀ i ω, 0 ≤ R i ω)
    (hR : Avg (twoLaw n ρ) (fun ω => ∑ i, R i ω) X)
    (change : ∀ i ω, Calm e i ω → ‖t (renew i ω) (ω.2 i)-t ω.1 (ω.2 i)‖ ≤ R i ω)
    {M : (n → Ω) → ℂ} (iM : Integrable M (rowsLaw n ρ)) {c β : ℂ}
    (own : Avg (rowsLaw n ρ) (fun ω => ‖∑ i, t ω (ω i)-c*M ω‖) Y) (new : ∀ ω, ∫ y, t ω y ∂ρ = β*M ω) :
    ‖c-Fintype.card n*β‖*‖∫ ω, M ω ∂rowsLaw n ρ‖ ≤ X+12*(A*E)+Y := by
  obtain ⟨io, i, r⟩ := exchange_test mt h A0 size R0 hR change
  have en : ∀ i, ∫ ω, t ω.1 (ω.2 i) ∂twoLaw n ρ = β*∫ ω, M ω ∂rowsLaw n ρ := fun j => by
    have p := pair_preserving (n := n) ρ j
    rw [integral_pull p (f := fun p : (n → Ω) × Ω => t p.1 p.2) mt.aestronglyMeasurable,
      integral_prod _ ((p.integrable_comp mt.aestronglyMeasurable).1 (i j)), ← integral_const_mul]
    exact integral_congr_ae (.of_forall new)
  have o := own.integral_le
  rw [integral_sub (integrable_finsetSum _ fun i _ => io i) (iM.const_mul c), integral_const_mul] at o
  simp only [en, sum_const, card_univ, nsmul_eq_mul] at r
  rw [← norm_mul]
  refine le_trans (le_of_eq ?_) ((norm_sub_le _ _).trans (add_le_add r o))
  congr 1; ring

end SparseEdge.MicroLaw.Replace.Decor
