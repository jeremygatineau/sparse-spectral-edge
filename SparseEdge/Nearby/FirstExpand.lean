module

public import SparseEdge.Nearby.FirstMecke
public import SparseEdge.Nearby.FirstPlace

@[expose] public section


/-! # The second order expansion of the first moment

Let φ be a complex function of the matrix with |φ| ≤ W for a weight W. By Mecke's formula the mean of φ ∑ b_ij M₂₁(j,i),
where b_ij are the bits, is p times the sum over all places of the means of φ'm' for the matrix with one more bit.
`expansion` replaces φ'm' by φ(m+δ₀(xy-m²)). The errors at the places are summed in `sample_error`. The change of φ beyond
that of W is not estimated: it enters through a bound v at the regular places. The samples without the diagonal bound are
removed before Mecke's formula is applied. So the matrix with one more bit satisfies the bound as well, up to an event of
small probability. -/
open MeasureTheory ProbabilityTheory Matrix Finset Function
open scoped Matrix.Norms.Frobenius
noncomputable section
namespace SparseEdge.Nearby.First
open Resolvent SingularValues MicroLaw MicroLaw.Drift

variable {n : ℕ} {d s κ L δ₀ θ Λ r q S N₀ y₁ : ℝ} {z : ℂ}

/-- The step of an entry of the matrix in units of n^(-3/4). -/
def stepOf (d : ℝ) (n : ℕ) : ℝ := 1/(√d*Closing.scale n)

lemma units_set (d s : ℝ) (z : ℂ) (A : Sample n) (i j : Fin n) :
    units d s z (setBit A i j) = bump (units d s z A) i j (gap A i j*stepOf d n) := by
  rw [units, units, tilted_set, bump, bump, smul_add, Matrix.smul_single, stepOf, smul_eq_mul, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul]
  congr 3
  ring

lemma gap_true {A : Sample n} {i j : Fin n} (h : A i j = true) : gap A i j = 0 := by simp [gap, h]
lemma gap_false {A : Sample n} {i j : Fin n} (h : ¬A i j = true) : gap A i j = 1 := by simp [gap, h]
lemma set_true {A : Sample n} {i j : Fin n} (h : A i j = true) : setBit A i j = A := by
  rw [setBit, ← h, update_eq_self, update_eq_self]

/-- The change v of a function at the places, weighted as in the expansion. -/
def extra (κ δ₀ : ℝ) (P : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, v i j*(‖cell κ P i j‖+δ₀*(lo κ P j*hi κ P i))

/-- **The sum of the errors over all places** for one sample. -/
theorem sample_error (Z : Sizes κ L δ₀ θ Λ r q S N₀ y₁) (eδ : stepOf d n = δ₀) {W : Sample n → ℝ} {φ : Sample n → ℂ}
    (φ1 : ∀ A, ‖φ A‖ ≤ 1) {A : Sample n} (step : ∀ i j, |W (setBit A i j)-W A| ≤ θ^2)
    (total : ∑ i, ∑ j, (W (setBit A i j)-W A)^2 ≤ (θ*δ₀)^2) (g : Good κ L r q S N₀ (units d s z A))
    {v : Fin n → Fin n → ℝ} (v0 : ∀ i j, 0 ≤ v i j) (change : ∀ i j, ¬A i j = true → δ₀*‖cell κ (units d s z A) i j‖ ≤ θ →
      ‖φ (setBit A i j)-φ A‖ ≤ |W (setBit A i j)-W A|+v i j)
    {R : Fin n → Fin n → ℝ} (hR : ∀ i j, R i j = 0 ∨ Good κ L r q S N₀ (units d s z (setBit A i j)) ∧
      R i j = ‖φ (setBit A i j)*cell κ (units d s z (setBit A i j)) i j-φ A*expand κ δ₀ (units d s z A) i j‖) :
    ∑ i, ∑ j, R i j ≤ δ₀*(42*(θ*mass κ (units d s z A)^2)+2*(θ^2/δ₀^2)*ones A+24*(Λ/θ^2)*S
      +12*(Λ/θ^2)*(if y₁ < mass κ (units d s z A) then mass κ (units d s z A) else 0))+4*extra κ δ₀ (units d s z A) v := by
  have k := zero_lt_one.trans_le Z.k1
  have dp := Z.d0; have t := Z.t0; have l := Z.l1
  set P := units d s z A
  have x := fun j => lo_pos k P j; have y := fun i => hi_pos k P i
  have m1 := mass_one k P
  -- the four parts of the error
  let e1 := fun i j => |W (setBit A i j)-W A| *‖cell κ P i j‖
  let e2 := fun i j => lo κ P j*hi κ P i
  let e3 := fun i j => ‖cell κ P i j‖^2
  let e4 := fun i j => if θ < δ₀*‖cell κ P i j‖ then ‖cell κ P i j‖^2 else 0
  let e5 := fun i j => if A i j then (1:ℝ) else 0
  let e6 := fun i j => v i j*(‖cell κ P i j‖+δ₀*(lo κ P j*hi κ P i))
  have p4 i j : 0 ≤ e4 i j := by simp only [e4]; split_ifs <;> positivity
  have p5 i j : 0 ≤ e5 i j := by simp only [e5]; split_ifs <;> norm_num
  have p2 i j : 0 ≤ e2 i j := (mul_pos (x j) (y i)).le
  have p6 i j : 0 ≤ e6 i j := mul_nonneg (v0 i j) (add_nonneg (norm_nonneg _) (mul_nonneg dp.le (p2 i j)))
  have t2 : θ^2 ≤ θ/4 := by nlinarith [Z.t1]
  have qq : Λ/θ ≤ Λ/θ^2 := by gcongr; nlinarith [Z.t1]
  have pt i j : R i j ≤ 3*e1 i j+13*(θ*δ₀)*e2 i j+8*(θ*δ₀)*e3 i j+5*(Λ/θ^2*δ₀)*e4 i j+2*(θ^2/δ₀)*e5 i j+4*e6 i j := by
    have q1 : 0 ≤ 3*e1 i j := by positivity
    have q2 : 0 ≤ (θ*δ₀)*e2 i j := mul_nonneg (by positivity) (p2 i j)
    have q3 : 0 ≤ 8*(θ*δ₀)*e3 i j := by positivity
    have q4 : 0 ≤ (Λ/θ^2*δ₀)*e4 i j := mul_nonneg (by positivity) (p4 i j)
    have q5 : 0 ≤ 2*(θ^2/δ₀)*e5 i j := mul_nonneg (by positivity) (p5 i j)
    have q6 := p6 i j
    rcases hR i j with h | ⟨g', h⟩
    · rw [h]; linarith
    rw [h]
    by_cases b : A i j = true
    · rw [set_true b, ← mul_sub, norm_mul]
      have se := same_error Z g i j
      have v5 : e5 i j = 1 := by simp [e5, b]
      have a := mul_le_of_le_one_left (norm_nonneg (cell κ P i j-expand κ δ₀ P i j)) (φ1 A)
      have c : ‖cell κ P i j-expand κ δ₀ P i j‖ ≤ 2*(θ^2/δ₀)+2*(Λ/θ*δ₀)*e4 i j := by
        refine le_of_mul_le_mul_left (se.trans_eq ?_) dp
        simp only [e4]; split_ifs
        · field_simp
        · field_simp; ring
      have : (Λ/θ*δ₀)*e4 i j ≤ (Λ/θ^2*δ₀)*e4 i j :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right qq dp.le) (p4 i j)
      rw [v5] at q5 ⊢
      linarith
    · have eq : units d s z (setBit A i j) = bump P i j δ₀ := by rw [units_set, gap_false b, one_mul, eδ]
      rw [eq] at g' ⊢
      refine (place_error Z g i j (φ1 A) (φ1 _) g').trans ?_
      have h4 : (if θ < δ₀*‖cell κ P i j‖ then 5*(Λ/θ^2)*(δ₀*‖cell κ P i j‖^2) else 0) = 5*(Λ/θ^2*δ₀)*e4 i j := by
        simp only [e4]; split_ifs <;> ring
      have h1 : (if θ < δ₀*‖cell κ P i j‖ then 0 else
          ‖φ (setBit A i j)-φ A‖*(3*‖cell κ P i j‖+4*(δ₀*(lo κ P j*hi κ P i)))) ≤ 3*e1 i j+(θ*δ₀)*e2 i j+4*e6 i j := by
        split_ifs with irr
        · linarith
        have m0 := norm_nonneg (cell κ P i j)
        have a0 := mul_nonneg dp.le (p2 i j)
        have st := (step i j).trans t2
        calc _ ≤ (|W (setBit A i j)-W A|+v i j)*(3*‖cell κ P i j‖+4*(δ₀*e2 i j)) :=
              mul_le_mul_of_nonneg_right (change i j b (not_lt.1 irr)) (by linarith)
          _ = 3*e1 i j+4*(|W (setBit A i j)-W A| *(δ₀*e2 i j))+v i j*(3*‖cell κ P i j‖+4*(δ₀*e2 i j)) := by
              simp only [e1]; ring
          _ ≤ 3*e1 i j+4*(θ/4*(δ₀*e2 i j))+v i j*(4*‖cell κ P i j‖+4*(δ₀*e2 i j)) := by
              have := v0 i j
              gcongr; linarith
          _ = _ := by simp only [e6, e2]; ring
      rw [h4]
      simp only [e2, e3] at *
      linarith
  have s1 : ∑ i, ∑ j, e1 i j ≤ θ*δ₀*(2*mass κ P) := by
    have c := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n × Fin n)) (fun p => |W (setBit A p.1 p.2)-W A|)
      fun p => ‖cell κ P p.1 p.2‖
    simp only [Fintype.sum_prod_type, sq_abs] at c
    have c' := c.trans (mul_le_mul total (sum_cell_mass k P Z.k1) (by positivity) (by positivity))
    have : (θ*δ₀)^2*(2*mass κ P) ≤ (θ*δ₀*(2*mass κ P))^2 := by
      rw [mul_pow (θ*δ₀)]; gcongr; nlinarith
    exact abs_le_of_sq_le_sq' (c'.trans this) (by positivity) |>.2
  have s4 := irregular_mass Z g
  have s2 := sum_diag k P
  have s3 := sum_cell_mass k P Z.k1
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => pt i j).trans ?_
  simp only [sum_add_distrib, ← mul_sum]
  have w : (if y₁ < mass κ P then 2*mass κ P else 0) = 2*(if y₁ < mass κ P then mass κ P else 0) := by split_ifs <;> ring
  rw [w] at s4
  generalize (if y₁ < mass κ P then mass κ P else 0) = big at *
  have m2 : mass κ P ≤ mass κ P^2 := by nlinarith
  have Sp := Z.s0
  have b0 : 0 ≤ 4*S+2*big := le_trans (sum_nonneg fun _ _ => sum_nonneg fun _ _ => p4 _ _) s4
  calc _ ≤ 3*(θ*δ₀*(2*mass κ P^2))+13*(θ*δ₀)*mass κ P^2+8*(θ*δ₀)*(2*mass κ P^2)+5*(Λ/θ^2*δ₀)*(4*S+2*big)
        +2*(θ^2/δ₀)*ones A+4*extra κ δ₀ P v := by
        refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) le_rfl) le_rfl
        · exact mul_le_mul_of_nonneg_left (s1.trans (by gcongr)) (by norm_num)
        · exact mul_le_mul_of_nonneg_left s2 (by positivity)
        · exact mul_le_mul_of_nonneg_left (s3.trans (by gcongr)) (by positivity)
        · exact mul_le_mul_of_nonneg_left s4 (by positivity)
    _ ≤ _ := by
        have : 0 ≤ θ*δ₀*mass κ P^2 := by positivity
        have e : 2*(θ^2/δ₀)*ones A = δ₀*(2*(θ^2/δ₀^2)*ones A) := by field_simp
        have f : 0 ≤ Λ/θ^2*δ₀*(4*S+2*big) := by positivity
        rw [e]; linarith

/-- The sum of the entries of M₂₁ at the ones of the matrix. -/
def onesSum (κ : ℝ) (P : Matrix (Fin n) (Fin n) ℂ) (A : Sample n) : ℂ :=
  ∑ i, ∑ j, if A i j then cell κ P i j else 0

/-- The error of the expansion for one sample, as in `sample_error`. -/
def errorOf (κ δ₀ θ Λ S y₁ : ℝ) (P : Matrix (Fin n) (Fin n) ℂ) (o : ℝ) : ℝ :=
  δ₀*(42*(θ*mass κ P^2)+2*(θ^2/δ₀^2)*o+24*(Λ/θ^2)*S+12*(Λ/θ^2)*(if y₁ < mass κ P then mass κ P else 0))

lemma errorOf_nonneg (Z : Sizes κ L δ₀ θ Λ r q S N₀ y₁) (P : Matrix (Fin n) (Fin n) ℂ) {o : ℝ} (o0 : 0 ≤ o) :
    0 ≤ errorOf κ δ₀ θ Λ S y₁ P o := by
  have := Z.d0; have := Z.t0; have := Z.l1; have := Z.s0
  have m := mass_one (zero_lt_one.trans_le Z.k1) P
  have : 0 ≤ if y₁ < mass κ P then mass κ P else 0 := by split_ifs <;> linarith
  unfold errorOf; positivity

lemma extra_nonneg (k : 0 < κ) (δp : 0 ≤ δ₀) (P : Matrix (Fin n) (Fin n) ℂ) {v : Fin n → Fin n → ℝ} (v0 : ∀ i j, 0 ≤ v i j) :
    0 ≤ extra κ δ₀ P v := sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (v0 i j)
  (add_nonneg (norm_nonneg _) (mul_nonneg δp (mul_pos (lo_pos k P j) (hi_pos k P i)).le))

/-- **The expansion of the first moment** for a function φ with |φ| ≤ W. E is the event of the diagonal bounds, and F
contains the samples for which the weight does not vanish before or after one more bit is set. At the regular places φ
changes by at most v more than W. -/
theorem expansion {p : unitInterval} (Z : Sizes κ L δ₀ θ Λ r q S N₀ y₁) (eδ : stepOf d n = δ₀) {W : Sample n → ℝ}
    (W1 : ∀ A, W A ≤ 1) (step : ∀ A i j, |W (setBit A i j)-W A| ≤ θ^2)
    (total : ∀ A, ∑ i, ∑ j, (W (setBit A i j)-W A)^2 ≤ (θ*δ₀)^2) {E F : Set (Sample n)}
    (near : ∀ A i j, W A ≠ 0 ∨ W (setBit A i j) ≠ 0 → A ∈ F ∧ (A ∈ E → Good κ L r q S N₀ (units d s z A)) ∧
      (setBit A i j ∈ E → Good κ L r q S N₀ (units d s z (setBit A i j))))
    {φ : Sample n → ℂ} (hφ : ∀ A, ‖φ A‖ ≤ W A) {v : Sample n → Fin n → Fin n → ℝ} (v0 : ∀ A i j, 0 ≤ v A i j)
    (change : ∀ A i j, ¬A i j = true → δ₀*‖cell κ (units d s z A) i j‖ ≤ θ →
      ‖φ (setBit A i j)-φ A‖ ≤ |W (setBit A i j)-W A|+v A i j)
    {B : ℝ} (hB : 0 < B) (pB : p*(n:ℝ)^2 ≤ B) :
    ‖(∫ A, φ A*onesSum κ (units d s z A) A ∂bernoulliMatrix n p)
      -(p:ℝ)*∫ A, φ A*∑ i, ∑ j, expand κ δ₀ (units d s z A) i j ∂bernoulliMatrix n p‖ ≤
    ∫ A, Eᶜ.indicator (fun A => W A*‖onesSum κ (units d s z A) A‖
      +p*(W A*‖∑ i, ∑ j, expand κ δ₀ (units d s z A) i j‖)) A ∂bernoulliMatrix n p
    +B*(Λ/δ₀)*(bernoulliMatrix n p).real Eᶜ+3*Λ^2/δ₀*(2*B*(bernoulliMatrix n p).real Eᶜ+2)
    +p*∫ A, F.indicator (fun A => errorOf κ δ₀ θ Λ S y₁ (units d s z A) (ones A)) A ∂bernoulliMatrix n p
    +4*(p*∫ A, extra κ δ₀ (units d s z A) (v A) ∂bernoulliMatrix n p) := by
  classical
  have p0 : (0:ℝ) ≤ p := p.2.1
  have dp := Z.d0; have l := Z.l1
  have W0 A : 0 ≤ W A := (norm_nonneg _).trans (hφ A)
  have φ1 A : ‖φ A‖ ≤ 1 := (hφ A).trans (W1 A)
  have φz {A} (h : W A = 0) : φ A = 0 := norm_le_zero_iff.1 ((hφ A).trans_eq h)
  have k := zero_lt_one.trans_le Z.k1
  set μ := bernoulliMatrix n p
  let U := fun A : Sample n => E.indicator (fun A => φ A) A
  let c := fun (i j : Fin n) (A : Sample n) => cell κ (units d s z A) i j
  let h := fun (i j : Fin n) (A : Sample n) => expand κ δ₀ (units d s z A) i j
  let R := fun (i j : Fin n) (A : Sample n) => U (setBit A i j)*c i j (setBit A i j)-U A*h i j A
  have mk := mecke_complex (p := p) fun i j A => U A*c i j A
  have cut (A : Sample n) : φ A = U A+Eᶜ.indicator (fun A => φ A) A := by
    by_cases a : A ∈ E <;> simp [U, a]
  -- the difference as three means
  have e : (∫ A, φ A*∑ i, ∑ j, (if A i j then c i j A else 0) ∂μ)-(p:ℝ)*∫ A, φ A*∑ i, ∑ j, h i j A ∂μ =
      (∫ A, Eᶜ.indicator (fun A => φ A*∑ i, ∑ j, (if A i j then c i j A else 0)
        -(p:ℝ)*(φ A*∑ i, ∑ j, h i j A)) A ∂μ)+(p:ℝ)*∫ A, ∑ i, ∑ j, R i j A ∂μ := by
    have a1 : ∫ A, φ A*∑ i, ∑ j, (if A i j then c i j A else 0) ∂μ =
        (∫ A, ∑ i, ∑ j, (if A i j then U A*c i j A else 0) ∂μ)
          +∫ A, Eᶜ.indicator (fun A => φ A) A*∑ i, ∑ j, (if A i j then c i j A else 0) ∂μ := by
      rw [← FiniteMean.add]; congr 1; funext A
      conv_lhs => rw [cut A, add_mul]
      simp only [mul_sum, mul_ite, mul_zero]
    have a2 : ∫ A, φ A*∑ i, ∑ j, h i j A ∂μ = (∫ A, ∑ i, ∑ j, U A*h i j A ∂μ)
          +∫ A, Eᶜ.indicator (fun A => φ A) A*∑ i, ∑ j, h i j A ∂μ := by
      rw [← FiniteMean.add]; congr 1; funext A
      conv_lhs => rw [cut A, add_mul]
      simp only [mul_sum]
    have a3 : ∫ A, ∑ i, ∑ j, R i j A ∂μ = (∫ A, ∑ i, ∑ j, U (setBit A i j)*c i j (setBit A i j) ∂μ)
        -∫ A, ∑ i, ∑ j, U A*h i j A ∂μ := by
      rw [← FiniteMean.sub]; simp only [R, sum_sub_distrib]
    have a4 : (∫ A, Eᶜ.indicator (fun A => φ A*∑ i, ∑ j, (if A i j then c i j A else 0)
        -(p:ℝ)*(φ A*∑ i, ∑ j, h i j A)) A ∂μ) =
        (∫ A, Eᶜ.indicator (fun A => φ A) A*∑ i, ∑ j, (if A i j then c i j A else 0) ∂μ)
          -(p:ℝ)*∫ A, Eᶜ.indicator (fun A => φ A) A*∑ i, ∑ j, h i j A ∂μ := by
      rw [← integral_const_mul, ← FiniteMean.sub]; congr 1; funext A
      by_cases a : A ∈ Eᶜ <;> simp [a]
    rw [a1, a2, a3, a4, mk]; ring
  change ‖(∫ A, φ A*∑ i, ∑ j, (if A i j then c i j A else 0) ∂μ)-(p:ℝ)*∫ A, φ A*∑ i, ∑ j, h i j A ∂μ‖ ≤ _
  rw [e]
  -- the first mean
  have b1 : ‖∫ A, Eᶜ.indicator (fun A => φ A*∑ i, ∑ j, (if A i j then c i j A else 0)
        -(p:ℝ)*(φ A*∑ i, ∑ j, h i j A)) A ∂μ‖ ≤ ∫ A, Eᶜ.indicator (fun A => W A*‖onesSum κ (units d s z A) A‖
          +p*(W A*‖∑ i, ∑ j, expand κ δ₀ (units d s z A) i j‖)) A ∂μ := by
    refine FiniteMean.norm_le fun A => ?_
    by_cases a : A ∈ Eᶜ
    · simp only [Set.indicator_of_mem a]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hφ A) (norm_nonneg _)
      · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg p0]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hφ A) (norm_nonneg _)) p0
    · simp [Set.indicator_of_notMem a]
  -- the places
  have b2 (A : Sample n) : ‖∑ i, ∑ j, R i j A‖ ≤ (∑ _i : Fin n, ∑ _j : Fin n, Eᶜ.indicator (fun _ => Λ/δ₀) A)
      +(∑ i, ∑ j, Eᶜ.indicator (fun _ => 3*Λ^2/δ₀) (setBit A i j))
      +F.indicator (fun A => errorOf κ δ₀ θ Λ S y₁ (units d s z A) (ones A)) A+4*extra κ δ₀ (units d s z A) (v A) := by
    have x0 := extra_nonneg k dp.le (units d s z A) (v0 A)
    have o0 := errorOf_nonneg Z (units d s z A) (ones_nonneg A)
    have i1 : 0 ≤ Eᶜ.indicator (fun _ => Λ/δ₀) A := Set.indicator_nonneg (fun _ _ => by positivity) _
    have i2 (i j) : 0 ≤ Eᶜ.indicator (fun _ => 3*Λ^2/δ₀) (setBit A i j) :=
      Set.indicator_nonneg (fun _ _ => by positivity) _
    let G := fun i j => if (W A ≠ 0 ∨ W (setBit A i j) ≠ 0) ∧ A ∈ E ∧ setBit A i j ∈ E then ‖R i j A‖ else 0
    have G0 i j : 0 ≤ G i j := by simp only [G]; split_ifs <;> positivity
    have one i j : ‖R i j A‖ ≤ Eᶜ.indicator (fun _ => Λ/δ₀) A+Eᶜ.indicator (fun _ => 3*Λ^2/δ₀) (setBit A i j)+G i j := by
      by_cases w : W A ≠ 0 ∨ W (setBit A i j) ≠ 0
      swap
      · push Not at w
        have : R i j A = 0 := by
          simp only [R, U, Set.indicator_apply, φz w.1, φz w.2, ite_self, zero_mul, sub_zero]
        rw [this, norm_zero]; have := i2 i j; have := G0 i j; positivity
      obtain ⟨-, g, g'⟩ := near A i j w
      by_cases a : A ∈ E <;> by_cases a' : setBit A i j ∈ E
      · have : G i j = ‖R i j A‖ := ite_eq_left ⟨w, a, a'⟩
        rw [this]; linarith [i2 i j]
      · have : ‖R i j A‖ ≤ 3*Λ^2/δ₀ := by
          simp only [R, U, Set.indicator_of_mem a, Set.indicator_of_notMem a', zero_mul, zero_sub, norm_neg, norm_mul]
          refine (mul_le_of_le_one_left (norm_nonneg _) (φ1 A)).trans ?_
          rw [le_div_iff₀ dp, mul_comm]; exact expand_bound Z (g a) i j
        rw [Set.indicator_of_mem (show setBit A i j ∈ Eᶜ from a')]; linarith [G0 i j]
      · have : ‖R i j A‖ ≤ Λ/δ₀ := by
          simp only [R, U, Set.indicator_of_mem a', Set.indicator_of_notMem a, zero_mul, sub_zero, norm_mul]
          refine (mul_le_of_le_one_left (norm_nonneg _) (φ1 _)).trans ?_
          rw [le_div_iff₀ dp, mul_comm]; exact cell_bound Z (g' a') i j
        rw [Set.indicator_of_mem (show A ∈ Eᶜ from a)]; linarith [G0 i j, i2 i j]
      · have : R i j A = 0 := by
          simp only [R, U, Set.indicator_of_notMem a, Set.indicator_of_notMem a', zero_mul, sub_zero]
        rw [this, norm_zero]; have := i2 i j; have := G0 i j; positivity
    have sG : ∑ i, ∑ j, G i j ≤ F.indicator (fun A => errorOf κ δ₀ θ Λ S y₁ (units d s z A) (ones A)) A
        +4*extra κ δ₀ (units d s z A) (v A) := by
      by_cases any : ∃ i j, (W A ≠ 0 ∨ W (setBit A i j) ≠ 0) ∧ A ∈ E
      · obtain ⟨i, j, w, a⟩ := any
        obtain ⟨f, g, -⟩ := near A i j w
        rw [Set.indicator_of_mem f]
        refine sample_error Z eδ φ1 (step A) (total A) (g a) (v0 A) (change A) fun i j => ?_
        by_cases c : (W A ≠ 0 ∨ W (setBit A i j) ≠ 0) ∧ A ∈ E ∧ setBit A i j ∈ E
        · right
          refine ⟨(near A i j c.1).2.2 c.2.2, ?_⟩
          simp only [G, ite_eq_left c, R, U, Set.indicator_of_mem c.2.1, Set.indicator_of_mem c.2.2]
          rfl
        · left; exact ite_eq_right c
      · have : ∀ i j, G i j = 0 := fun i j => ite_eq_right fun c => any ⟨i, j, c.1, c.2.1⟩
        simp only [this, sum_const_zero]
        have := Set.indicator_nonneg (s := F) (fun A _ => errorOf_nonneg Z (units d s z A) (ones_nonneg A)) A
        linarith
    refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => norm_sum_le _ _).trans
      ((sum_le_sum fun i _ => sum_le_sum fun j _ => one i j).trans ?_))
    simp only [sum_add_distrib]
    linarith
  have b3 := FiniteMean.norm_le (P := μ) b2
  rw [FiniteMean.add, FiniteMean.add, FiniteMean.add, integral_const_mul 4] at b3
  have b4 : (p:ℝ)*∫ A, (∑ _i : Fin n, ∑ _j : Fin n, Eᶜ.indicator (fun _ => Λ/δ₀) A) ∂μ ≤ B*(Λ/δ₀)*μ.real Eᶜ := by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [integral_const_mul, integral_const_mul, integral_indicator_const _ Eᶜ.toFinite.measurableSet, smul_eq_mul]
    calc _ = (p*(n:ℝ)^2)*(Λ/δ₀*μ.real Eᶜ) := by ring
      _ ≤ B*(Λ/δ₀*μ.real Eᶜ) := by gcongr
      _ = _ := by ring
  have b5 : (p:ℝ)*∫ A, (∑ i, ∑ j, Eᶜ.indicator (fun _ => 3*Λ^2/δ₀) (setBit A i j)) ∂μ ≤
      3*Λ^2/δ₀*(2*B*μ.real Eᶜ+2) := by
    rw [← mecke_sum fun (_ _ : Fin n) A => Eᶜ.indicator (fun _ => 3*Λ^2/δ₀) A]
    have : ∀ A : Sample n, ∑ i, ∑ j, (if A i j then Eᶜ.indicator (fun _ => 3*Λ^2/δ₀) A else 0) =
        3*Λ^2/δ₀*Eᶜ.indicator ones A := fun A => by
      by_cases a : A ∈ Eᶜ
      · simp only [Set.indicator_of_mem a, ones, mul_sum, mul_ite, mul_one, mul_zero]
      · simp [Set.indicator_of_notMem a]
    simp only [this]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (ones_event hB pB _) (by positivity)
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg p0]
  have b6 := mul_le_mul_of_nonneg_left b3 p0
  simp only [mul_add] at b6
  linarith

end SparseEdge.Nearby.First
