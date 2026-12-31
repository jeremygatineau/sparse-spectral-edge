module

public import SparseEdge.Rows.Change
public import SparseEdge.Rows.Resample

@[expose] public section


/-! # A matrix with independent centred rows, a constant mean and a shift

A `Slot` has the matrix P with the rows x(ωᵢ) + m - ζ eᵢ and a width κ. The matrix is written in units of
ν³ = n^(-3/4) with ν = n^(-1/4), and D stands for a large number which absorbs all constants and logarithms
(`Rows/Sizes`). The law of one row enters only through
`RowLaw`: mean zero, a second moment of order (D/ν)² and a truncated second moment, for fixed coefficients.
Entries of coins and Gaussian entries satisfy it together, so the noise needs no argument of its own.

The matrix equation determines the form of the row i of the sample itself (`own_mul`). It bounds each form on a
fine sample (`own_le`) and the sum of all squares on every sample (`own_sum`). The forms of a new row have the
energy of their coefficients (`row_energy`) and mean zero (`row_mean`). -/
open MeasureTheory ProbabilityTheory Matrix Finset Function
open scoped Matrix.Norms.Frobenius ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.MicroLaw.Replace.Decor
open Green Resolvent

variable {U : ℝ}
variable {n : Type} {Ω : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace Ω] {ρ : Measure Ω}

/-! ### Rows of ones -/

/-- The constant row on the lower copy. -/
def flatRow (n : Type) : Matrix Unit (n ⊕ n) ℂ := low fun _ : n => 1

/-- The norm of the constant row. -/
lemma flatRow_norm : ‖flatRow n‖ = √(Fintype.card n) := by
  rw [← Real.sqrt_sq (norm_nonneg (flatRow n)), frobenius_sq]
  simp [flatRow, low]

lemma flat_mul_sq {τ : Type} [Fintype τ] (X : Matrix (n ⊕ n) τ ℂ) : ‖flatRow n*X‖^2 ≤ Fintype.card n*‖X‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (Matrix.frobenius_norm_mul _ _) 2).trans (le_of_eq ?_)
  rw [mul_pow, flatRow_norm, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- The unit row has the norm 1. -/
lemma up_norm (i : n) : ‖up i‖ = 1 := by
  rw [← Real.sqrt_sq (norm_nonneg (up i)), frobenius_sq]
  simp [up, Pi.single_apply, apply_ite]

/-! ### The model -/

/-- The law of one centred row. In the tail bound the rows of the coefficients are at most ν²l and their norm is
at most l. -/
structure RowLaw (ρ : Measure Ω) (x : Ω → n → ℂ) (D ν : ℝ) : Prop where
  meas : ∀ j, Measurable fun y => x y j
  sq : ∀ j, MemLp (fun y => x y j) 2 ρ
  mean : ∀ j, ∫ y, x y j ∂ρ = 0
  var : ∀ (τ : Type) [Fintype τ] (C : Matrix (n ⊕ n) τ ℂ), Avg ρ (fun y => ‖low (x y)*C‖^2) ((D/ν)^2*‖C‖^2)
  tail : ∀ (C : Matrix (n ⊕ n) (n ⊕ n) ℂ) (l : ℝ), 0 ≤ l → (∀ a, ‖rowAt C a‖ ≤ ν^2*l) → ‖C‖ ≤ l →
    Avg ρ (fun y => if D/ν*l < ‖low (x y)*C‖ then ‖low (x y)*C‖^2 else 0) (ν^2*l^2)

/-- The data of one matrix with its spectral parameter. -/
structure Slot (n : Type) (Ω : Type*) where
  /-- the centred row -/
  x : Ω → n → ℂ
  /-- the mean entry -/
  m : ℂ
  /-- the shift -/
  ζ : ℂ
  /-- the width -/
  κ : ℝ

namespace Slot

/-- The matrix of the sample: independent rows, the constant mean m and the shift ζ. -/
def P (a : Slot n Ω) (ω : n → Ω) : Matrix n n ℂ := of fun i j => a.x (ω i) j+a.m-if i = j then a.ζ else 0
/-- The resolvent of the sample. -/
def G (a : Slot n Ω) (ω : n → Ω) : Matrix (n ⊕ n) (n ⊕ n) ℂ := res a.κ (a.P ω)
/-- The regularized count of the sample. -/
def count (a : Slot n Ω) (ω : n → Ω) : ℝ := reg a.κ (a.P ω)
/-- The size of the resolvent, by the Ward identity. -/
def len (a : Slot n Ω) (D : ℝ) (ω : n → Ω) : ℝ := D*√(1+a.count ω)/a.κ
/-- On a fine sample each row of the resolvent has only a fraction ν² of the size. -/
def Fine (a : Slot n Ω) (D ν : ℝ) (ω : n → Ω) : Prop := ∀ c, ‖rowAt (a.G ω) c‖ ≤ ν^2*a.len D ω

open scoped Classical in
/-- The hypotheses on one slot: the law of a row, the sizes, a shift away from the constant direction, and a bound
for the probability of a sample which is not fine. The shift is of order ν⁻³ and the mean entry of order ν. -/
structure Ok (a : Slot n Ω) (ρ : Measure Ω) (D ν : ℝ) (U : ℝ := 1) : Prop where
  law : RowLaw ρ a.x D ν
  hν : 0 < ν
  D2 : 2 ≤ D
  small : D^9*ν ≤ 1
  hN : Fintype.card n*ν^4 ≤ 1
  hk : 0 < a.κ
  top : a.κ*ν ≤ 1
  one : 1 ≤ U
  narrow : D^9*ν*U ≤ 1
  inv : 1 ≤ D*U*a.κ
  hζ : ‖a.ζ‖*ν^3 ≤ D
  hm : ‖a.m‖ ≤ D*ν
  gap : 1 ≤ D*(ν^3*‖a.ζ-Fintype.card n*a.m‖)
  rare : Avg (rowsLaw n ρ) (fun ω => if a.Fine D ν ω then 0 else 1) (D*ν^4)

section algebra
variable (a : Slot n Ω)

/-- The matrix of the changed sample. -/
lemma P_renew (i : n) (ω : (n → Ω) × (n → Ω)) :
    a.P (renew i ω) = a.P ω.1+rowAdd i (a.x (ω.2 i)-a.x (ω.1 i)) := by
  ext c j
  by_cases h : c = i
  · subst h; simp [P, rowAdd, renew]; ring
  · simp [P, rowAdd, renew, h]

/-- **The equation of the own row**, for a test J. -/
theorem own_mul (hk : 0 < a.κ) (ω : n → Ω) (i : n) {τ : Type} [Fintype τ] (J : Matrix (n ⊕ n) τ ℂ) :
    low (a.x (ω i))*(a.G ω*J) = up i*J+((a.κ:ℂ)*Complex.I) • rowAt (a.G ω*J) (.inl i)
      -a.m • (flatRow n*(a.G ω*J))+a.ζ • rowAt (a.G ω*J) (.inr i) := by
  have e : low (a.x (ω i)) = low (a.P ω i)-a.m • flatRow n+a.ζ • low (Pi.single i 1) := by
    ext u (c | c)
    · simp [low, flatRow]
    · by_cases h : i = c
      · subst h; simp [low, flatRow, P]; ring
      · simp [low, flatRow, P, h, Ne.symm h]
  have s (X : Matrix (n ⊕ n) (n ⊕ n) ℂ) : low (Pi.single i 1)*X = rowAt X (.inr i) := by
    ext u b; simp [low, rowAt, Matrix.mul_apply, Pi.single_apply]
  rw [← Matrix.mul_assoc, e, Matrix.add_mul, Matrix.sub_mul, G, own_row hk, Matrix.smul_mul, Matrix.smul_mul, s]
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, rowAt_mul]

/-- The four terms of the own row. -/
lemma own_norm (hk : 0 < a.κ) (ω : n → Ω) (i : n) {τ : Type} [Fintype τ] (J : Matrix (n ⊕ n) τ ℂ) :
    ‖low (a.x (ω i))*(a.G ω*J)‖ ≤ ‖up i*J‖+a.κ*‖rowAt (a.G ω*J) (.inl i)‖+‖a.m‖*‖flatRow n*(a.G ω*J)‖
      +‖a.ζ‖*‖rowAt (a.G ω*J) (.inr i)‖ := by
  rw [own_mul a hk]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add le_rfl (le_of_eq ?_))) (norm_smul _ _).le)) (norm_smul _ _).le)
  rw [norm_smul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hk.le]
end algebra

namespace Ok
variable {a : Slot n Ω} {D ν : ℝ} (A : a.Ok ρ D ν U) (ω : n → Ω)
include A

/-- The scale is at most 1. -/
lemma ν1 : ν ≤ 1 := by
  have := A.D2
  exact (le_mul_of_one_le_left A.hν.le (one_le_pow₀ (by linarith))).trans A.small

/-- The rate at which the count changes with one row. -/
lemma rate : 4*D^3*ν/a.κ ≤ 4*D^4*ν*U := by
  have := A.D2; have := A.hν
  rw [div_le_iff₀ A.hk]
  calc 4*D^3*ν ≤ 4*D^3*ν*(D*U*a.κ) := le_mul_of_one_le_right (by positivity) A.inv
    _ = _ := by ring
/-- The change of the count on a calm sample is a small fraction. -/
lemma rate_small : 24*D^4*ν*U ≤ 1 := by
  have := A.hν
  have := A.one
  calc 24*D^4*ν*U ≤ D^5*D^4*ν*U := by gcongr; linarith [pow_le_pow_left₀ zero_le_two A.D2 5]
    _ = D^9*ν*U := by ring
    _ ≤ _ := A.narrow

lemma u_pos : 0 < U := zero_lt_one.trans_le A.one

lemma lower : 1/a.κ ≤ D*U := (div_le_iff₀ A.hk).2 A.inv

lemma scaled (h : a.κ*U ≤ D) : a.κ ≤ D :=
  (le_mul_of_one_le_right A.hk.le A.one).trans h

/-- The count is not negative. -/
lemma count_nonneg : 0 ≤ a.count ω := Resolvent.reg_nonneg A.hk _

/-- The bound `len` of the resolvent is at least ν. -/
lemma len_ge : ν ≤ a.len D ω := by
  have := A.hk; have := A.D2; have := A.count_nonneg ω
  rw [len, le_div_iff₀ A.hk, mul_comm ν]
  exact A.top.trans (one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_sqrt.2 (by linarith)))

/-- The norm of the resolvent, by the Ward identity. -/
lemma norm_le : ‖a.G ω‖ ≤ a.len D ω := by
  have := A.hk; have := A.D2; have h := A.count_nonneg ω
  refine le_of_sq_le_sq ?_ (by unfold len; positivity)
  rw [G, frobenius_sq, sum_comm, res_sq A.hk, len, div_pow, mul_pow, Real.sq_sqrt (by linarith)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  change 2*a.count ω ≤ _
  nlinarith [mul_le_mul_of_nonneg_right (show 2 ≤ D^2 by nlinarith) h]

/-- A sum of n constants. -/
lemma root_card : √(Fintype.card n) ≤ 1/ν^2 := by
  have := A.hν
  rw [Real.sqrt_le_left (by positivity), div_pow, one_pow, ← pow_mul, le_div_iff₀ (by positivity)]
  exact A.hN

/-- **The own row on a fine sample.** -/
theorem own_le {ω : n → Ω} (f : a.Fine D ν ω) (i : n) : ‖low (a.x (ω i))*a.G ω‖ ≤ 4*D/ν*a.len D ω := by
  have hk := A.hk; have hν := A.hν; have D2 := A.D2; have ν1 := A.ν1
  have l1 := A.len_ge ω; have hG := A.norm_le ω
  have h := own_norm a hk ω i (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ)
  have fl : ‖flatRow n*a.G ω‖ ≤ 1/ν^2*a.len D ω := (Matrix.frobenius_norm_mul _ _).trans (by
    rw [flatRow_norm]; gcongr; exact A.root_card)
  simp only [Matrix.mul_one, up_norm] at h
  have hζ := A.hζ; have hm := A.hm; have top := A.top
  unfold Fine at f
  generalize a.len D ω = l at *
  have l0 : 0 < l := hν.trans_le l1
  rw [← le_div_iff₀ (by positivity)] at hζ top
  calc _ ≤ l/ν+1/ν*(ν^2*l)+D*ν*(1/ν^2*l)+D/ν^3*(ν^2*l) := by
        refine h.trans ?_
        gcongr
        exacts [(one_le_div hν).2 l1, f _, f _]
    _ = (1+ν^2+2*D)*(l/ν) := by field_simp; ring
    _ ≤ 4*D*(l/ν) := by gcongr; nlinarith
    _ = _ := by ring

/-- **The own rows of the sample together**, for a test J. -/
theorem own_sum {τ : Type} [Fintype τ] (J : Matrix (n ⊕ n) τ ℂ) : ∑ i, ‖low (a.x (ω i))*(a.G ω*J)‖^2 ≤
    (4*D/ν^3)^2*‖a.G ω*J‖^2+4*∑ i, ‖up i*J‖^2 := by
  have hν := A.hν; have D2 := A.D2; have hk := A.hk; have ν1 := A.ν1
  set g := a.G ω*J with hg
  have each : ∀ i, ‖low (a.x (ω i))*g‖^2 ≤ 4*(‖up i*J‖^2+a.κ^2*‖rowAt g (.inl i)‖^2
      +‖a.m‖^2*(Fintype.card n*‖g‖^2)+‖a.ζ‖^2*‖rowAt g (.inr i)‖^2) := fun i => by
    refine (pow_le_pow_left₀ (norm_nonneg _) (own_norm a hk ω i J) 2).trans ?_
    have := mul_le_mul_of_nonneg_left (flat_mul_sq g) (sq_nonneg ‖a.m‖)
    have four : ∀ a b c d : ℝ, (a+b+c+d)^2 ≤ 4*(a^2+b^2+c^2+d^2) := fun a b c d => by
      nlinarith [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (a-d), sq_nonneg (b-c), sq_nonneg (b-d), sq_nonneg (c-d)]
    refine (four _ _ _ _).trans ?_
    simp only [mul_pow]; linarith
  refine (sum_le_sum fun i _ => each i).trans ?_
  have s := sum_rowAt g
  rw [Fintype.sum_sum_type] at s
  have s1 : ∑ i, ‖rowAt g (.inl i)‖^2 ≤ ‖g‖^2 := by rw [← s]; exact le_add_of_nonneg_right (by positivity)
  have s2 : ∑ i, ‖rowAt g (.inr i)‖^2 ≤ ‖g‖^2 := by rw [← s]; exact le_add_of_nonneg_left (by positivity)
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  have k1 : a.κ ≤ D/ν^3 := by
    rw [le_div_iff₀ (by positivity)]
    calc a.κ*ν^3 = (a.κ*ν)*ν^2 := by ring
      _ ≤ 1*1 := by gcongr; exacts [A.top, pow_le_one₀ hν.le ν1]
      _ ≤ D := by linarith
  have k2 : ‖a.m‖*Fintype.card n ≤ D/ν^3 := by
    rw [le_div_iff₀ (by positivity)]
    calc _ ≤ (D*ν)*Fintype.card n*ν^3 := by gcongr; exact A.hm
      _ = D*(Fintype.card n*ν^4) := by ring
      _ ≤ D := mul_le_of_le_one_right (by linarith) A.hN
  have k3 : ‖a.ζ‖ ≤ D/ν^3 := by rw [le_div_iff₀ (by positivity)]; exact A.hζ
  calc _ ≤ 4*(∑ i, ‖up i*J‖^2+a.κ^2*‖g‖^2+‖a.m‖^2*(Fintype.card n*(Fintype.card n*‖g‖^2))+‖a.ζ‖^2*‖g‖^2) := by gcongr
    _ = 4*(a.κ^2+(‖a.m‖*Fintype.card n)^2+‖a.ζ‖^2)*‖g‖^2+4*∑ i, ‖up i*J‖^2 := by ring
    _ ≤ 4*((D/ν^3)^2+(D/ν^3)^2+(D/ν^3)^2)*‖g‖^2+4*∑ i, ‖up i*J‖^2 := by gcongr
    _ ≤ _ := by
        have := mul_nonneg (sq_nonneg (D/ν^3)) (sq_nonneg ‖g‖)
        linarith [show (4*D/ν^3)^2*‖g‖^2 = 16*((D/ν^3)^2*‖g‖^2) by ring]

/-! ### Measurability -/

/-- The entries of the matrix are measurable. -/
lemma P_meas (i j : n) : Measurable fun ω => a.P ω i j :=
  (((A.law.meas j).comp (measurable_pi_apply i)).add_const _).sub_const _
/-- The entries of the resolvent are measurable. -/
lemma G_meas (c d : n ⊕ n) : Measurable fun ω => a.G ω c d := measurable_res A.P_meas c d
end Ok
end Slot

/-- A matrix with measurable entries has a measurable norm. -/
lemma norm_meas {S ι τ : Type*} [MeasurableSpace S] [Fintype ι] [Fintype τ] {C : S → Matrix ι τ ℂ}
    (hC : ∀ a b, Measurable fun s => C s a b) : Measurable fun s => ‖C s‖ := by
  have : ∀ s, ‖C s‖ = √(∑ a, ∑ b, ‖C s a b‖^2) := fun s => by rw [← frobenius_sq, Real.sqrt_sq (norm_nonneg _)]
  simp only [this]
  exact (Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ => (hC a b).norm.pow_const _).sqrt

/-- The upper rows of a matrix have together at most its energy. -/
lemma upper_energy {S τ : Type*} [MeasurableSpace S] [Fintype τ] {μ : Measure S} {C : S → Matrix (n ⊕ n) τ ℂ}
    {v : S → ℝ} {r : ℝ} (r0 : 0 ≤ r) (h : Avg μ (fun s => (v s*‖C s‖)^2) (r^2)) :
    Energy μ (fun i s => v s*‖rowAt (C s) (.inl i)‖) r := by
  refine ⟨r0, h.mono (fun s => ?_) le_rfl⟩
  simp only [mul_pow, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [← sum_rowAt, Fintype.sum_sum_type]; exact le_add_of_nonneg_right (by positivity)

/-- One constant for each row. -/
lemma Slot.Ok.const_energy {a : Slot n Ω} {D ν : ℝ} (A : a.Ok ρ D ν U) {S : Type*} [MeasurableSpace S] (μ : Measure S)
    [IsProbabilityMeasure μ] {c : ℝ} (c0 : 0 ≤ c) : Energy μ (fun (_ : n) _ => c) (c/ν^2) := by
  have := A.hν
  refine energy_const (by positivity) ?_
  calc _ = Fintype.card n*ν^4*(c/ν^2)^2 := by field_simp
    _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) A.hN

/-! ### Forms of a new row -/

section forms
variable [IsProbabilityMeasure ρ] {x : Ω → n → ℂ} {D ν : ℝ} (R : RowLaw ρ x D ν) {τ : Type} [Fintype τ]
include R

/-- The forms of a random row with a random matrix are measurable. -/
lemma low_meas {S : Type*} [MeasurableSpace S] {t : S → Ω} (ht : Measurable t) {C : S → Matrix (n ⊕ n) τ ℂ}
    (hC : ∀ a b, Measurable fun s => C s a b) (u : Unit) (b : τ) : Measurable fun s => (low (x (t s))*C s) u b := by
  refine measurable_product (fun u a => ?_) hC u b
  rcases a with a | a
  · exact measurable_const
  · exact (R.meas a).comp ht

/-- **The mean of a form of a new row vanishes.** -/
theorem row_mean (C : Matrix (n ⊕ n) τ ℂ) (u : Unit) (b : τ) : ∫ y, (low (x y)*C) u b ∂ρ = 0 := by
  simp only [Matrix.mul_apply, low, Fintype.sum_sum_type, of_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
    sum_const_zero, zero_add]
  rw [integral_finsetSum _ fun j _ => ((R.sq j).integrable one_le_two).mul_const _]
  exact sum_eq_zero fun j _ => by rw [integral_mul_const, R.mean, zero_mul]

/-- **The energy of the forms of new rows**, with coefficients and a weight of the old sample. -/
theorem row_energy (hν : 0 < ν) (D0 : 0 ≤ D) {C : n → (n → Ω) → Matrix (n ⊕ n) τ ℂ}
    (hC : ∀ i a b, Measurable fun ω => C i ω a b) {v : (n → Ω) → ℝ} (mv : Measurable v) {r : ℝ} (r0 : 0 ≤ r)
    (h : Avg (rowsLaw n ρ) (fun ω => ∑ i, v ω^2*‖C i ω‖^2) (r^2)) :
    Energy (twoLaw n ρ) (fun i ω => v ω.1*‖low (x (ω.2 i))*C i ω.1‖) (D/ν*r) := by
  obtain ⟨Y, hY, le⟩ := h.split (fun i => (mv.pow_const 2).mul ((norm_meas (hC i)).pow_const 2)) fun _ _ =>
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  refine ⟨mul_nonneg (div_nonneg D0 hν.le) r0, (Avg.sum fun i => row_avg (f := fun p => (v p.1*‖low (x p.2)*C i p.1‖)^2)
    (((mv.comp measurable_fst).mul (norm_meas (low_meas R measurable_snd fun a b => (hC i a b).comp
      measurable_fst))).pow_const 2) (fun _ => sq_nonneg _) (g := fun ω => (D/ν)^2*(v ω^2*‖C i ω‖^2)) (fun ω => ?_)
        ((hY i).const_mul (sq_nonneg _)) i).mono (fun _ => le_rfl) ?_⟩
  · exact ((R.var τ (C i ω)).const_mul (sq_nonneg (v ω))).mono (fun y => (mul_pow _ _ _).le) (le_of_eq (by ring))
  · rw [← mul_sum, mul_pow]; exact mul_le_mul_of_nonneg_left le (sq_nonneg _)
end forms
end SparseEdge.MicroLaw.Replace.Decor
