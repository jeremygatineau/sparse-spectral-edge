module

public import SparseEdge.Gauss.Model
public import SparseEdge.Noise.GaussianRow

@[expose] public section


/-! # Row control of a matrix after Gaussian perturbation

For any fixed matrix M the matrix M+tG has controlled rows except on a set of probability n·c_k(nt²)^{k+1}
(`gaussian_control`). One row is treated at a time: given the other rows, the bound is that of a fresh Gaussian row
against a resolvent which depends on it (`fresh_row_tail`). -/
noncomputable section
open Matrix Finset MeasureTheory ProbabilityTheory
open scoped ComplexConjugate ENNReal
namespace SparseEdge.MicroLaw.Drift
open Green.Micro Resolvent
variable {n : ℕ} {η : ℝ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

/-- A bound of all sections of a set bounds its probability. -/
theorem prod_tail {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S : Set (X × Y)} (hs : MeasurableSet S) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ x, ν.real (Prod.mk x ⁻¹' S) ≤ b) : (μ.prod ν).real S ≤ b := by
  rw [Measure.real, Measure.prod_apply hs, ← ENNReal.toReal_ofReal hb]
  refine ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal b) fun x => ?_).trans (by simp)
  simpa [Measure.real] using ENNReal.ofReal_le_ofReal (h x)

/-- The event that row i is large is measurable. -/
lemma row_bad_meas {X : Type*} [MeasurableSpace X] {W Q : X → Mat}
    (hw : ∀ i j, Measurable fun x => W x i j) (hq : ∀ i j, Measurable fun x => Q x i j)
    (he : 0 < η) (i : Fin n) :
    MeasurableSet {x | rowScale (Q x) η n < ‖weightedRow η (W x) (Q x) i‖} := by
  have mw (j l) : Measurable fun x => gramWeight η (Q x) j l := by
    have e (x : X) : gramWeight η (Q x) j l = -(η*Complex.I)*res η (Q x) (.inr j) (.inr l) := by
      simp [res_blocks he, gramWeight]
      linear_combination (η:ℂ)^2*K η (Q x) j l*Complex.I_sq
    simp only [e]
    exact (measurable_res hq _ _).const_mul _
  have mr : Measurable fun x => ‖weightedRow η (W x) (Q x) i‖ := by
    have eq (x : X) : ‖weightedRow η (W x) (Q x) i‖
        = √(((W x i) ⬝ᵥ gramWeight η (Q x) *ᵥ star (W x i)).re) := by
      rw [← weightRow_form he, Real.sqrt_sq (norm_nonneg _)]
      rfl
    simp only [eq, dotProduct, mulVec, Pi.star_apply]
    exact (Complex.measurable_re.comp (measurable_sum _ fun j _ => (hw i j).mul
      (measurable_sum _ fun l _ => (mw j l).mul (measurable_conj (hw i l))))).sqrt
  exact measurableSet_lt (((measurable_const.add (measurable_reg hq)).div_const _).add_const _).sqrt mr

/-- The coordinates of an n × n noise matrix. -/
abbrev Gauss (n : ℕ) (N : Noise) := Fin n × Fin n × Fin N.c → ℝ

/-- The perturbation tG. -/
def perturb (N : Noise) (t : ℝ) (g : Gauss n N) : Mat := (t:ℂ) • N.mat g

/-- The entries of row i depend on the coordinates of this row only. -/
lemma perturb_apply (N : Noise) (t : ℝ) (g : Gauss n N) (i j : Fin n) :
    perturb N t g i j = rowDraw N t (fun p => g (i, p)) j := by
  simp only [perturb, Matrix.smul_apply, smul_eq_mul, Noise.mat, of_apply, rowDraw, Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- The entries of the perturbation are measurable. -/
lemma perturb_meas (N : Noise) (t : ℝ) (i j : Fin n) : Measurable fun g : Gauss n N => perturb N t g i j := by
  simp only [perturb_apply, rowDraw]
  fun_prop

/-- The coordinates outside row i and those of row i. -/
def rowEquiv (i : Fin n) (N : Noise) :
    ({j : Fin n // j ≠ i} × Fin n × Fin N.c) ⊕ (Fin n × Fin N.c) ≃ Fin n × Fin n × Fin N.c where
  toFun := Sum.elim (fun p => (p.1.val, p.2)) (fun p => (i, p))
  invFun p := if h : p.1 = i then .inr p.2 else .inl (⟨p.1, h⟩, p.2)
  left_inv := by rintro (⟨⟨j, h⟩, p⟩ | p) <;> simp_all
  right_inv := by rintro ⟨j, p⟩; by_cases h : j = i <;> simp [h]

/-- The tail of one row, by the bound for a fresh row given the others. -/
theorem gaussian_row_tail (N : Noise) (t : ℝ) (i : Fin n) (M : Mat) (he : 0 < η) (k : ℕ) :
    (std _).real {g : Gauss n N | rowScale (M + perturb N t g) η n <
        ‖weightedRow η (perturb N t g) (M + perturb N t g) i‖} ≤ momC (k+1)*(n*t^2)^(k+1) := by
  let S := {g : Gauss n N | rowScale (M + perturb N t g) η n <
    ‖weightedRow η (perturb N t g) (M + perturb N t g) i‖}
  let merge (p : ({j : Fin n // j ≠ i} × Fin n × Fin N.c → ℝ) × RowG n N) : Gauss n N :=
    fun a => Sum.elim p.1 p.2 ((rowEquiv i N).symm a)
  have mm : Measurable merge := measurable_pi_iff.2 fun a => by
    unfold merge
    cases (rowEquiv i N).symm a <;> simp <;> fun_prop
  have ms : MeasurableSet S := row_bad_meas (perturb_meas N t)
    (Q := fun g => M + perturb N t g) (fun a b => measurable_const.add (perturb_meas N t a b)) he i
  have inv : ∀ g : Gauss n N, merge (fun a => g (rowEquiv i N (.inl a)), fun b => g (rowEquiv i N (.inr b))) = g :=
    fun g => funext fun a => by
      obtain ⟨b, rfl⟩ := (rowEquiv i N).surjective a
      unfold merge
      rw [Equiv.symm_apply_apply]
      cases b <;> rfl
  have eq := (std_split (rowEquiv i N)).measureReal_preimage (mm ms).nullMeasurableSet
  simp only [Set.preimage_preimage, inv, Set.preimage_id'] at eq
  change (std _).real S ≤ _
  rw [eq]
  have := momC_nonneg (k+1)
  refine prod_tail _ _ (mm ms) (by positivity) fun x => ?_
  let Q (g : RowG n N) : Mat := M + perturb N t (merge (x, g))
  have clear : ∀ g, clearRows {i} (Q g) = clearRows {i} (Q 0) := fun g => by
    ext j l : 1
    by_cases hj : j = i
    · simp [clearRows, hj]
    · simp [clearRows, hj, Q, perturb_apply, merge, rowEquiv]
  refine (measureReal_mono fun g hg => ?_).trans (fresh_row_tail N t i Q _ clear he k)
  change rowScale (Q g) η n < ‖weightedRow η (perturb N t (merge (x, g))) (Q g) i‖ at hg
  simpa [weightedRow, perturb_apply, merge, rowEquiv] using hg

/-- **All rows of M+tG are controlled** except on a set of small probability. -/
theorem gaussian_control (N : Noise) (t : ℝ) (M : Mat) (he : 0 < η) (k : ℕ) :
    (std _).real {g : Gauss n N | ¬RowControl (perturb N t g) (M + perturb N t g) η n} ≤
      n*(momC (k+1)*(n*t^2)^(k+1)) := by
  simp only [RowControl, not_forall, not_le, Set.ofPred_exists]
  exact (measureReal_iUnion_fintype_le _).trans ((sum_le_sum fun i _ =>
    gaussian_row_tail N t i M he k).trans_eq (by simp))

end SparseEdge.MicroLaw.Drift
