module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import SparseEdge.Gauss.Block
public import SparseEdge.Gauss.Moment
public import SparseEdge.Resolvent.Frobenius

@[expose] public section


/-! # Moments of the quadratic forms

The matrices `form₁` and `form₂` of added rows x and columns y are V R Vᴴ and V R² Vᴴ up to small terms, where
R is the resolvent of the minor and V = `rows x y`. All their moments are bounded in terms of the count of the
minor, uniformly in its size and in u ≥ 1 (`mom_forms`).

One estimate suffices: E‖xB‖^(2k) ≤ c_k ‖B‖^(2k) for a Gaussian matrix x and the Frobenius norm (`mom_mul`).
The second form is the product of VR and RVᴴ. For the first one the Ward identity gives
V R Vᴴ = iη (VR)(VR)ᴴ + herm (x C y) with C a block of Rᴴ, see `rows_form`. The last term is treated by integrating
over x first. -/
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.MicroLaw
open Resolvent

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {η : ℝ}

/-! ### Ward's identity -/

/-- The grading ±1 of the two sides. -/
def side (n : Type*) : n ⊕ n → ℂ := Sum.elim 1 (-1)

/-- Changing the sign of one side maps R to -R*. -/
lemma res_side (he : 0 < η) (Q : Matrix n n ℂ) (i j : n ⊕ n) :
    side n i*res η Q i j*side n j = -(res η Q)ᴴ i j := by
  rw [conjTranspose_apply, res_conj he]
  rcases i with i | i <;> rcases j with j | j <;> simp [side]

/-- The resolvent is iηRRᴴ on the diagonal blocks and Hermitian outside. -/
lemma res_decompose (he : 0 < η) (Q : Matrix n n ℂ) :
    res η Q = (η*Complex.I : ℂ) • (res η Q*(res η Q)ᴴ)+herm (res η Q).toBlocks₁₂ := by
  ext i j
  have w : 2*(η:ℂ)*Complex.I*(res η Q*(res η Q)ᴴ) i j = res η Q i j-star (res η Q j i) :=
    (congrFun (congrFun (res_ward he Q) i) j).symm
  have a := res_conj he Q j i
  rw [a] at w
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rcases i with i | i <;> rcases j with j | j <;> simp only [Sum.isLeft_inl, Sum.isLeft_inr, ite_true, reduceCtorEq,
    ite_false, herm, toBlocks₁₂, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
    of_apply, conjTranspose_apply, Matrix.zero_apply] at a w ⊢
  exacts [by linear_combination -w/2, by linear_combination -w/2, by linear_combination -w/2-a,
    by linear_combination -w/2]

lemma rows_form (he : 0 < η) (x : Matrix m n ℂ) (y : Matrix n m ℂ) (Q : Matrix n n ℂ) :
    rows x y*res η Q*(rows x y)ᴴ = (η*Complex.I : ℂ) • ((rows x y*res η Q)*(rows x y*res η Q)ᴴ)
      +herm (x*((res η Q).toBlocks₁₂ᴴ*y)) := by
  have h : ∀ B : Matrix n n ℂ, rows x y*herm B*(rows x y)ᴴ = herm (x*(Bᴴ*y)) := fun B => by
    simp [rows, herm, fromBlocks_multiply, fromBlocks_conjTranspose, Matrix.mul_assoc]
  conv_lhs => rw [res_decompose he Q]
  simp only [Matrix.mul_add, Matrix.add_mul, h, conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc]

/-! ### Measurability -/

section measurable
variable {α : Type*} [MeasurableSpace α] {ι κ J : Type*}

/-- Measurability of the complex conjugate. -/
lemma measurable_conj {f : α → ℂ} (h : Measurable f) : Measurable fun a => star (f a) :=
  Complex.continuous_conj.measurable.comp h

/-- The noise matrix is a measurable function of its coordinates. -/
lemma measurable_mat (N : Noise) : Measurable fun g : ι × κ × Fin N.c → ℝ => N.mat g :=
  measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => by simp only [Noise.mat, of_apply]; fun_prop

/-- Measurability of an entry of the noise. -/
lemma measurable_noise (N : Noise) {g : α → ι × κ × Fin N.c → ℝ} (h : Measurable g) (i : ι) (j : κ) :
    Measurable fun a => N.mat (g a) i j := ((measurable_mat N).comp h).eval_matrix

/-- Measurability of the entries of a product. -/
lemma measurable_product [Fintype κ] {A : α → Matrix ι κ ℂ} {B : α → Matrix κ J ℂ}
    (hA : ∀ i j, Measurable fun a => A a i j) (hB : ∀ i j, Measurable fun a => B a i j)
    (i : ι) (j : J) : Measurable fun a => (A a*B a) i j := by
  simp only [Matrix.mul_apply]
  exact measurable_sum _ fun k _ => (hA i k).mul (hB k j)

/-- Measurability of the entries of an inverse. -/
lemma measurable_inv_entry [Fintype ι] [DecidableEq ι] {A : α → Matrix ι ι ℂ}
    (h : ∀ i j, Measurable fun a => A a i j) (i j : ι) : Measurable fun a => (A a)⁻¹ i j := by
  have hA : Measurable A := .of_eval_matrix A h
  simp only [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  exact ((Continuous.matrix_det continuous_id).measurable.comp hA).inv.mul
    (((Continuous.matrix_adjugate continuous_id).matrix_elem i j).measurable.comp hA)

/-- Measurability of the entries of the resolvent. -/
lemma measurable_res {Q : α → Matrix n n ℂ} (h : ∀ i j, Measurable fun a => Q a i j)
    (i j : n ⊕ n) : Measurable fun a => res η (Q a) i j := by
  refine measurable_inv_entry (fun k l => Measurable.sub ?_ measurable_const) i j
  rcases k with k | k <;> rcases l with l | l
  exacts [measurable_const, h k l, measurable_conj (h l k), measurable_const]

variable (η) in
/-- The forms are measurable in the noise and the minor. -/
lemma measurable_forms₀ (u : ℝ) {z : α → Matrix m m ℂ} {x : α → Matrix m n ℂ} {y : α → Matrix n m ℂ}
    {Q : α → Matrix n n ℂ} (hz : Measurable z) (hx : Measurable x) (hy : Measurable y) (hQ : Measurable Q) :
    Measurable (fun a => form₁ η u (z a) (x a) (y a) (Q a)) ∧
    Measurable fun a => form₂ η u (x a) (y a) (Q a) := by
  have hR : Measurable fun a => res η (Q a) := .of_eval_matrix _ (measurable_res fun _ _ => hQ.eval_matrix)
  have hv : Measurable fun a => rows (x a) (y a) := .of_eval_matrix _ fun i j => by
    rcases i with i | i <;> rcases j with j | j
    exacts [measurable_const, hx.eval_matrix, measurable_conj hy.eval_matrix, measurable_const]
  have hc : ∀ i j, Measurable fun a => (rows (x a) (y a))ᴴ i j := fun i j => measurable_conj hv.eval_matrix
  have hh : ∀ i j, Measurable fun a => herm (z a) i j := fun i j => by
    rcases i with i | i <;> rcases j with j | j
    exacts [measurable_const, hz.eval_matrix, measurable_conj hz.eval_matrix, measurable_const]
  constructor <;> refine .of_eval_matrix _ fun i j => ?_
  · exact (((hh i j).const_mul _).sub measurable_const).sub (measurable_product
      (measurable_product (fun _ _ => hv.eval_matrix) fun _ _ => hR.eval_matrix) hc i j)
  · exact measurable_const.add (measurable_product (measurable_product (fun _ _ => hv.eval_matrix)
      (measurable_product (fun _ _ => hR.eval_matrix) fun _ _ => hR.eval_matrix)) hc i j)

end measurable

/-! ### Moments of Gaussian matrices -/

open scoped Matrix.Norms.Frobenius

section moments
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}

/-- A nonnegative function whose moment of order 2(k+1) is at most B k. -/
def Mom (μ : Measure Ω) (f : Ω → ℝ) (B : ℕ → ℝ) : Prop :=
  Measurable f ∧ (∀ ω, 0 ≤ f ω) ∧ ∀ k, Bd μ (fun ω => f ω^(2*(k+1))) (B k)

variable {f g : Ω → ℝ} {A B : ℕ → ℝ}

/-- A smaller function has smaller moments. -/
lemma Mom.mono (h : Mom μ g B) (m : Measurable f) (f0 : ∀ ω, 0 ≤ f ω) (le : ∀ ω, f ω ≤ g ω) : Mom μ f B :=
  ⟨m, f0, fun k => (h.2.2 k).mono (m.pow_const _) fun ω => by
    rw [abs_of_nonneg (pow_nonneg (f0 ω) _), abs_of_nonneg (pow_nonneg (h.2.1 ω) _)]
    exact pow_le_pow_left₀ (f0 ω) (le ω) _⟩

/-- The moments of a sum. -/
lemma Mom.add (h : Mom μ f A) (h' : Mom μ g B) :
    Mom μ (fun ω => f ω+g ω) fun k => 2^(2*(k+1))*(A k+B k) := by
  refine ⟨h.1.add h'.1, fun ω => add_nonneg (h.2.1 ω) (h'.2.1 ω), fun k => ?_⟩
  have b := ((h.2.2 k).add (h'.2.2 k)).const_mul (2^(2*(k+1)))
  rw [abs_of_nonneg (by positivity)] at b
  refine b.mono ((h.1.add h'.1).pow_const _) fun ω => ?_
  have p := h.2.1 ω; have q := h'.2.1 ω
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  rcases le_total (f ω) (g ω) with l | l
  · calc _ ≤ (2*g ω)^(2*(k+1)) := by gcongr; linarith
      _ ≤ _ := by rw [mul_pow]; gcongr; exact le_add_of_nonneg_left (by positivity)
  · calc _ ≤ (2*f ω)^(2*(k+1)) := by gcongr; linarith
      _ ≤ _ := by rw [mul_pow]; gcongr; exact le_add_of_nonneg_right (by positivity)

/-- The moments of a multiple. -/
lemma Mom.const_mul (h : Mom μ f A) {c : ℝ} (hc : 0 ≤ c) :
    Mom μ (fun ω => c*f ω) fun k => c^(2*(k+1))*A k :=
  ⟨h.1.const_mul c, fun ω => mul_nonneg hc (h.2.1 ω), fun k => by
    simpa only [mul_pow, abs_of_nonneg (pow_nonneg hc _)] using (h.2.2 k).const_mul (c^(2*(k+1)))⟩

/-- The moments of a product. -/
lemma Mom.mul (h : Mom μ f A) (h' : Mom μ g B) :
    Mom μ (fun ω => f ω*g ω) fun k => A (2*k+1)+B (2*k+1) := by
  refine ⟨h.1.mul h'.1, fun ω => mul_nonneg (h.2.1 ω) (h'.2.1 ω), fun k => ?_⟩
  refine ((h.2.2 (2*k+1)).add (h'.2.2 (2*k+1))).mono ((h.1.mul h'.1).pow_const _) fun ω => ?_
  have p := pow_nonneg (h.2.1 ω) (2*(k+1)); have q := pow_nonneg (h'.2.1 ω) (2*(k+1))
  rw [show 2*(2*k+1+1) = 2*(k+1)+2*(k+1) by ring, mul_pow, pow_add, pow_add, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  nlinarith [sq_nonneg (f ω^(2*(k+1))-g ω^(2*(k+1)))]

lemma mom_const [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 ≤ c) : Mom μ (fun _ => c) fun k => c^(2*(k+1)) :=
  ⟨measurable_const, fun _ => hc, fun k => by simpa [abs_of_nonneg hc] using bd_const (μ := μ) (c^(2*(k+1)))⟩

/-- Moments do not change under a measure preserving map. -/
lemma Mom.comp (h : Mom μ f A) {φ : Ω' → Ω} (hφ : MeasurePreserving φ ν μ) : Mom ν (fun ω => f (φ ω)) A :=
  ⟨h.1.comp hφ.measurable, fun _ => h.2.1 _, fun k => (h.2.2 k).comp hφ⟩

end moments

section matrices
variable {ι κ J : Type*} [Fintype ι] [Fintype κ] [Fintype J] (N : Noise)

/-- The bound for the moments of xB when ‖B‖ ≤ r and x has rows or columns indexed by m. -/
def momB (m : Type*) [Fintype m] (r : ℝ) (k : ℕ) : ℝ := momC (k+1)*(Fintype.card m*r^2)^(k+1)

lemma measurable_norm {α : Type*} [MeasurableSpace α] {A : α → Matrix ι κ ℂ} (h : Measurable A) :
    Measurable fun a => ‖A a‖ := by
  have c : Continuous fun A : Matrix ι κ ℂ => ‖A‖ := continuous_norm
  exact c.measurable.comp h

lemma mom_entries {I : Type*} [Fintype I] (v : ι × κ → I → ℂ) {M : (I → ℝ) → Matrix ι κ ℂ} {s : ℝ}
    (h : ∀ g i j, M g i j = ∑ p, (g p : ℂ)*v (i, j) p) (hs : ∑ q, ∑ p, ‖v q p‖^2 ≤ s) :
    Mom (std I) (fun g => ‖M g‖) fun k => momC (k+1)*s^(k+1) := by
  have mM : Measurable M := .of_eval_matrix _ fun i j => by simp only [h]; fun_prop
  refine ⟨measurable_norm mM, fun _ => norm_nonneg _, fun k => Bd.weaken ?_
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs (k+1)) (momC_nonneg _))⟩
  simpa only [pow_mul, frobenius_sq, h, Fintype.sum_prod_type] using bd_square v k

variable [DecidableEq ι] [DecidableEq κ]

/-- **The moment bound** for the product of a Gaussian and a fixed matrix. -/
lemma mom_mul {r : ℝ} {B : Matrix κ J ℂ} (hB : ‖B‖ ≤ r) :
    Mom (std (ι × κ × Fin N.c)) (fun g => ‖N.mat g*B‖) (momB ι r) := by
  refine mom_entries (fun q p => if p.1 = q.1 then N.e p.2.2*B p.2.1 q.2 else 0) (fun g i j => ?_) ?_
  · simp [Matrix.mul_apply, Noise.mat, Fintype.sum_prod_type, sum_mul, mul_assoc]
  · have e : ∀ i j, ∑ p : ι × κ × Fin N.c, ‖if p.1 = i then N.e p.2.2*B p.2.1 j else 0‖^2
        = ∑ k, ‖B k j‖^2 := fun i j => by
      simp [Fintype.sum_prod_type, apply_ite, mul_pow, ← sum_mul, N.unit]
    simp only [e, Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul]
    rw [sum_comm, ← frobenius_sq]; gcongr

lemma mom_mul' {r : ℝ} {B : Matrix J ι ℂ} (hB : ‖B‖ ≤ r) :
    Mom (std (ι × κ × Fin N.c)) (fun g => ‖B*N.mat g‖) (momB κ r) := by
  refine mom_entries (fun q p => if p.2.1 = q.2 then N.e p.2.2*B q.1 p.1 else 0) (fun g i j => ?_) ?_
  · simp [Matrix.mul_apply, Noise.mat, Fintype.sum_prod_type, mul_sum, mul_left_comm, mul_comm]
  · have e : ∀ i j, ∑ p : ι × κ × Fin N.c, ‖if p.2.1 = j then N.e p.2.2*B i p.1 else 0‖^2
        = ∑ k, ‖B i k‖^2 := fun i j => by
      simp [Fintype.sum_prod_type, apply_ite, mul_pow, ← sum_mul, N.unit]
    simp only [e, Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
    rw [← frobenius_sq]; gcongr

end matrices

/-! ### Norms of block matrices -/

section norms
variable {J : Type*} [Fintype J]

lemma rows_norm (x : Matrix m n ℂ) (y : Matrix n m ℂ) (M : Matrix (n ⊕ n) J ℂ) :
    ‖rows x y*M‖ ≤ ‖x*toRows₂ M‖+‖(toRows₁ M)ᴴ*y‖ := by
  have e : ‖rows x y*M‖^2 = ‖x*toRows₂ M‖^2+‖(toRows₁ M)ᴴ*y‖^2 := by
    rw [← frobenius_norm_conjTranspose ((toRows₁ M)ᴴ*y), frobenius_sq, frobenius_sq, frobenius_sq,
      Fintype.sum_sum_type]
    simp [rows, Matrix.mul_apply, mul_comm]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [e]; nlinarith [mul_nonneg (norm_nonneg (x*toRows₂ M)) (norm_nonneg ((toRows₁ M)ᴴ*y))]

lemma toRows_norm (M : Matrix (n ⊕ n) J ℂ) : ‖toRows₁ M‖ ≤ ‖M‖ ∧ ‖toRows₂ M‖ ≤ ‖M‖ := by
  have e : ‖M‖^2 = ‖toRows₁ M‖^2+‖toRows₂ M‖^2 := by simp [frobenius_sq, Fintype.sum_sum_type]
  constructor <;> refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_ <;>
    nlinarith [sq_nonneg ‖toRows₁ M‖, sq_nonneg ‖toRows₂ M‖]

lemma block_norm (M : Matrix (n ⊕ n) (n ⊕ n) ℂ) : ‖M.toBlocks₁₂‖ ≤ ‖M‖ := by
  refine le_trans ?_ (toRows_norm M).1
  rw [← frobenius_norm_conjTranspose, ← frobenius_norm_conjTranspose (toRows₁ M)]
  exact (toRows_norm (toRows₁ M)ᴴ).2

end norms

/-! ### The added noise -/

variable (n m) in
/-- The Gaussian variables of the added corner, rows and columns. -/
abbrev Fresh (N : Noise) := (m × m × Fin N.c → ℝ) × (m × n × Fin N.c → ℝ) × (n × m × Fin N.c → ℝ)
variable (n m) in
/-- Their law. -/
abbrev fresh (N : Noise) : Measure (Fresh n m N) := (std _).prod ((std _).prod (std _))

section forms
variable (N : Noise) {r : ℝ}

lemma mom_rows {M : Matrix (n ⊕ n) (n ⊕ n) ℂ} (hM : ‖M‖ ≤ r) : Mom (fresh n m N)
    (fun w => ‖rows (N.mat w.2.1) (N.mat w.2.2)*M‖) fun k => 2^(2*(k+1))*(momB m r k+momB m r k) := by
  have mx := (mom_mul N (ι := m) ((toRows_norm M).2.trans hM)).comp
    (measurePreserving_fst.comp measurePreserving_snd : MeasurePreserving _ (fresh n m N) _)
  have my := (mom_mul' N (κ := m) (((frobenius_norm_conjTranspose _).trans_le (toRows_norm M).1).trans hM)).comp
    (measurePreserving_snd.comp measurePreserving_snd : MeasurePreserving _ (fresh n m N) _)
  refine (mx.add my).mono (measurable_norm (.of_eval_matrix _ (measurable_product (fun i j => ?_)
    fun _ _ => measurable_const))) (fun _ => norm_nonneg _) fun w => rows_norm _ _ M
  rcases i with i | i <;> rcases j with j | j
  exacts [measurable_const, measurable_noise N (measurable_fst.comp measurable_snd) i j,
    measurable_conj (measurable_noise N (measurable_snd.comp measurable_snd) j i), measurable_const]

/-- The form between rows and columns. The rows are integrated first. -/
lemma mom_cross {C : Matrix n n ℂ} (hC : ‖C‖ ≤ r) : Mom (fresh n m N)
    (fun w => ‖N.mat w.2.1*(C*N.mat w.2.2)‖) fun k => momC (k+1)*(Fintype.card m)^(k+1)*momB m r k := by
  have mf : Measurable fun w : (m × n × Fin N.c → ℝ) × (n × m × Fin N.c → ℝ) => ‖N.mat w.1*(C*N.mat w.2)‖ :=
    measurable_norm (.of_eval_matrix _ (measurable_product (fun i j => measurable_noise N measurable_fst i j)
      (measurable_product (fun _ _ => measurable_const) fun i j => measurable_noise N measurable_snd i j)))
  have b : ∀ k, Bd ((std (m × n × Fin N.c)).prod (std (n × m × Fin N.c)))
      (fun w => ‖N.mat w.1*(C*N.mat w.2)‖^(2*(k+1))) (momC (k+1)*(Fintype.card m)^(k+1)*momB m r k) := fun k => by
    refine Bd.prod (h := fun y => ‖C*N.mat y‖^(2*(k+1))) (mf.pow_const _)
      (mul_nonneg (momC_nonneg _) (by positivity)) (fun y => ?_) ((mom_mul' N hC).2.2 k)
    refine ((mom_mul N (ι := m) (B := C*N.mat y) le_rfl).2.2 k).weaken (le_of_eq ?_)
    rw [abs_of_nonneg (by positivity), momB, mul_pow, pow_mul]; ring
  exact ⟨mf.comp measurable_snd, fun _ => norm_nonneg _, fun k => (b k).comp measurePreserving_snd⟩

lemma form₁_norm (he : 0 < η) {u : ℝ} (hu : 1 ≤ u) (z : Matrix m m ℂ) (x : Matrix m n ℂ) (y : Matrix n m ℂ)
    (Q : Matrix n n ℂ) : ‖form₁ η u z x y Q‖ ≤ 2*‖z*1‖+η*‖(1 : Matrix (m ⊕ m) (m ⊕ m) ℂ)‖
      +η*(‖rows x y*res η Q‖*‖rows x y*res η Q‖)+2*‖x*((res η Q).toBlocks₁₂ᴴ*y)‖ := by
  have u0 : 0 < u := by linarith
  have h1 : ‖((√u)⁻¹ : ℂ) • herm z‖ ≤ 2*‖z*1‖ := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Matrix.mul_one]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hu))).trans
      (herm_norm z)
  have h2 : ‖(η*Complex.I/u : ℂ) • (1 : Matrix (m ⊕ m) (m ⊕ m) ℂ)‖ ≤ η*‖(1 : Matrix (m ⊕ m) (m ⊕ m) ℂ)‖ := by
    rw [norm_smul, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg he.le, Real.norm_of_nonneg u0.le]
    gcongr; exact div_le_self he.le hu
  have h3 : ‖rows x y*res η Q*(rows x y)ᴴ‖
      ≤ η*(‖rows x y*res η Q‖*‖rows x y*res η Q‖)+2*‖x*((res η Q).toBlocks₁₂ᴴ*y)‖ := by
    rw [rows_form he]
    refine (norm_add_le _ _).trans (add_le_add ?_ (herm_norm _))
    rw [norm_smul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg he.le]
    gcongr
    exact (frobenius_norm_mul _ _).trans_eq (by rw [frobenius_norm_conjTranspose])
  unfold form₁
  linarith [norm_sub_le (((√u)⁻¹ : ℂ) • herm z-(η*Complex.I/u : ℂ) • 1) (rows x y*res η Q*(rows x y)ᴴ),
    norm_sub_le (((√u)⁻¹ : ℂ) • herm z) ((η*Complex.I/u : ℂ) • 1)]

lemma form₂_norm {u : ℝ} (hu : 1 ≤ u) (x : Matrix m n ℂ) (y : Matrix n m ℂ) (Q : Matrix n n ℂ) :
    ‖form₂ η u x y Q‖ ≤ ‖(1 : Matrix (m ⊕ m) (m ⊕ m) ℂ)‖+‖rows x y*res η Q‖*‖rows x y*(res η Q)ᴴ‖ := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hu)
  · rw [← frobenius_norm_conjTranspose (rows x y*(res η Q)ᴴ), conjTranspose_mul, conjTranspose_conjTranspose,
      ← Matrix.mul_assoc, Matrix.mul_assoc]
    exact frobenius_norm_mul _ _

universe u₁
variable (m) in
/-- **Moments of the forms**, uniformly in the minor and in u ≥ 1, when the resolvent has norm at most r. -/
theorem mom_forms (he : 0 < η) (r : ℝ) : ∃ B : ℕ → ℝ, ∀ (n : Type u₁) [Fintype n] [DecidableEq n]
    (Q : Matrix n n ℂ) (u : ℝ), 1 ≤ u → ‖res η Q‖ ≤ r → Mom (fresh n m N) (fun w =>
      ‖form₁ η u (N.mat w.1) (N.mat w.2.1) (N.mat w.2.2) Q‖+‖form₂ η u (N.mat w.2.1) (N.mat w.2.2) Q‖) B := by
  apply Exists.intro; intro n _ _ Q u hu h
  have z := (mom_mul N (ι := m) (B := (1 : Matrix m m ℂ)) le_rfl).comp
    (measurePreserving_fst : MeasurePreserving _ (fresh n m N) _)
  have v := mom_rows (m := m) N h
  have v' := mom_rows (m := m) N ((frobenius_norm_conjTranspose _).trans_le h)
  have c := mom_cross (m := m) N (((frobenius_norm_conjTranspose _).trans_le (block_norm _)).trans h)
  have o : 0 ≤ ‖(1 : Matrix (m ⊕ m) (m ⊕ m) ℂ)‖ := norm_nonneg _
  have mw := measurable_forms₀ η u (Q := fun _ : Fresh n m N => Q) ((measurable_mat N).comp measurable_fst)
    ((measurable_mat N).comp (measurable_fst.comp measurable_snd))
    ((measurable_mat N).comp (measurable_snd.comp measurable_snd)) measurable_const
  exact (((((z.const_mul zero_le_two).add (mom_const (mul_nonneg he.le o))).add
    ((v.mul v).const_mul he.le)).add (c.const_mul zero_le_two)).add ((mom_const o).add (v.mul v'))).mono
    ((measurable_norm mw.1).add (measurable_norm mw.2)) (fun _ => by positivity)
    fun w => add_le_add (form₁_norm he hu _ _ _ Q) (form₂_norm hu _ _ Q)

end forms

end SparseEdge.MicroLaw
