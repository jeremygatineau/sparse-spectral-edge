module

public import SparseEdge.Nearby.FirstPlace
public import SparseEdge.Nearby.FirstSetup
public import SparseEdge.Rows.DirectionRate

@[expose] public section


/-! # The sum of the entries of M₂₁ at two widths

Let κ ≤ L. The resolvents at the two widths differ by M_κ-M_L = i(κ-L)M_κM_L. So X = 1ᵀM₂₁1 is bounded by the constant rows
of M_κ and M_L (`sum_two`). Their mean squares are of the order n^(-1/2)/L² by the estimate for constant rows of the main
report, which holds for the thinned matrix (`constant_rate`). -/
open MeasureTheory ProbabilityTheory Matrix Finset Function Filter
open scoped Matrix.Norms.Frobenius
noncomputable section
namespace SparseEdge.Nearby.First
open Resolvent SingularValues Green Green.Micro MicroLaw MicroLaw.Drift MicroLaw.Replace MicroLaw.Replace.Decor
  MicroLaw.Replace.Direction

variable {n : ℕ} {κ L : ℝ}

/-! ### Two widths -/

section two
variable (k : 0 < κ) (kL : κ ≤ L) (P : Matrix (Fin n) (Fin n) ℂ)
include k kL

lemma cell_split (i j : Fin n) : cell κ P i j =
    cell L P i j+((κ-L : ℝ) : ℂ)*Complex.I*∑ b, res κ P (.inr j) b*res L P b (.inl i) := by
  have h := congrFun (congrFun (G_sub (herm_isHermitian P) k (k.trans_le kL)) (.inr j)) (.inl i)
  have e : cell κ P i j-cell L P i j = (((κ-L : ℝ) : ℂ)*Complex.I)*∑ b, res κ P (.inr j) b*res L P b (.inl i) := by
    rw [← Matrix.mul_apply]; exact h
  linear_combination e

lemma width_norm : ‖((κ-L : ℝ) : ℂ)*Complex.I‖ ≤ L := by
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The norm of the sum of the upper or of the lower rows of the resolvent. -/
def edge (κ : ℝ) (e : Fin n → Fin n ⊕ Fin n) (P : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  √(∑ b, ‖∑ i, res κ P (e i) b‖^2)

omit k kL in
/-- The crude bound for the sum of the entries. -/
lemma sum_one : ‖crossSum κ P‖ ≤ √n*edge κ Sum.inr P := by
  have e : crossSum κ P = ∑ i, ∑ j, res κ P (.inr j) (.inl i) := rfl
  rw [e]
  refine (norm_sum_le _ _).trans (abs_le_of_sq_le_sq' ?_ (by unfold edge; positivity) |>.2)
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), edge, Real.sq_sqrt (by positivity)]
  refine (_root_.sq_sum_le_card_mul_sum_sq (s := univ)).trans ?_
  rw [card_univ, Fintype.card_fin, Fintype.sum_sum_type]
  gcongr
  exact le_add_of_nonneg_right (by positivity)

/-- **The sum X at two widths.** -/
theorem sum_two : ‖crossSum κ P‖ ≤ √n*edge L Sum.inr P+L*(edge κ Sum.inr P*edge L Sum.inl P) := by
  have l := k.trans_le kL
  have e : crossSum κ P = crossSum L P+((κ-L : ℝ) : ℂ)*Complex.I*
      ∑ b, (∑ j, res κ P (.inr j) b)*∑ i, res L P b (.inl i) := by
    simp only [crossSum]
    rw [sum_congr rfl fun i _ => sum_congr rfl fun j _ => cell_split k kL P i j]
    simp only [sum_add_distrib, ← mul_sum]
    congr 2
    simp only [sum_mul_sum]
    rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
    exact sum_congr rfl fun b _ => sum_comm
  have c (b) : ‖∑ i, res L P b (.inl i)‖ = ‖∑ i, res L P (.inl i) b‖ := by
    have h (i : Fin n) : res L P b (.inl i) = (if b.isLeft then -1 else 1)*star (res L P (.inl i) b) := by
      rw [Resolvent.res_conj l P (.inl i) b, ← mul_assoc]
      cases b <;> simp
    simp only [h, ← mul_sum, norm_mul, ← star_sum, norm_star]
    cases b <;> simp
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add (sum_one P) ?_)
  rw [norm_mul]
  refine mul_le_mul (width_norm k kL) ?_ (norm_nonneg _) l.le
  refine (norm_sum_le _ _).trans (abs_le_of_sq_le_sq' ?_ (by unfold edge; positivity) |>.2)
  rw [mul_pow, edge, edge, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  simp only [norm_mul, c]
  exact sum_mul_sq_le_sq_mul_sq _ _ _
end two

/-! ### The rates -/

/-- The tests of `tilted_rate` in terms of the constant rows. -/
lemma rowTest_edge (k : 0 < κ) {a : ℝ} (ha : 0 < a) (e : Fin n → Fin n ⊕ Fin n) (P : Matrix (Fin n) (Fin n) ℂ) :
    rowTest (κ*a) κ a (√n)⁻¹ e ((a:ℂ) • P) = (mass κ P)⁻¹^2*(edge κ e P^2/n) := by
  obtain ⟨r, m⟩ := scale_res k P ha
  rw [rowTest, mul_comm κ, r, m, mass, edge, Real.sq_sqrt (by positivity), sum_div]
  congr 1
  refine sum_congr rfl fun b _ => ?_
  have a0 : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have : (a:ℂ)*∑ i, (((√n)⁻¹ : ℝ) : ℂ)*((a:ℂ)⁻¹ • res κ P) (e i) b = (((√n)⁻¹ : ℝ) : ℂ)*∑ i, res κ P (e i) b := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul]; field_simp
  rw [this, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

lemma scale_units {d s : ℝ} (z : ℂ) (A : Sample n) : ((Closing.scale n : ℝ) : ℂ) • units d s z A = tiltedQ d s z A := by
  rw [units, smul_smul, mul_inv_cancel₀ (by exact_mod_cast (Closing.scale_pos n).ne'), one_smul]

/-- **The constant rows** have mean square C ν²/κ², for all widths between 1 and n^(1/4). -/
theorem constant_rate {d : ℝ} (hd : 1 < d) : ∃ C : ℕ → ℝ, Subpower C ∧ ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, 0 ≤ s →
    ∀ z v : ℂ, ‖v‖ = 1 → ‖z-v‖ ≤ 1/(n:ℝ)^(1/4:ℝ) → ∀ κ : ℝ, 1 ≤ κ → κ*(n:ℝ)^(-(1/4):ℝ) ≤ 1 → ∀ b : Bool,
      ∫ A, (mass κ (units d s z A))⁻¹^2*(edge κ (if b then Sum.inr else Sum.inl) (units d s z A)^2/n)
        ∂bernoulliMatrix n (tilt d s n) ≤ C n*((n:ℝ)^(-(1/4):ℝ))^2/κ^2 := by
  obtain ⟨C, hC, h⟩ := tilted_rate hd (by norm_num : (0:ℝ) < 1/4) one_pos
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, Closing.scaling] with n h sc s s0 z v hv hz κ k1 top b
  have B := h n (Nat.le_succ n) (Embedding.refl _) (fun _ => s) s0 z v hv hz κ k1 top
  have k := zero_lt_one.trans_le k1
  have e (f : Fin n → Fin n ⊕ Fin n) (A : Sample n) : rowTest (κ*((n:ℝ)^(-(1/4):ℝ))^3) κ (((n:ℝ)^(-(1/4):ℝ))^3) (√n)⁻¹ f
      ((tiltedQ d s z A).submatrix (Embedding.refl _) (Embedding.refl _)) =
      (mass κ (units d s z A))⁻¹^2*(edge κ f (units d s z A)^2/n) := by
    rw [← sc, ← rowTest_edge k (Closing.scale_pos n), scale_units]; rfl
  cases b
  · have := B.upper; simp only [e] at this; simpa [tiltedLaw] using this
  · have := B.lower; simp only [e] at this; simpa [tiltedLaw] using this

end SparseEdge.Nearby.First
