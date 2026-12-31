module

public import SparseEdge.Limit.Time
public import SparseEdge.Pencil.Data

@[expose] public section


/-! # The data of a pencil at a later time

For the family (u/T)Δ_q ⊕ (u/b)·1 at the time u, with M b² = g, the numbers u² Tr J_q J_{q'}* are those of Δ_q at the
time T plus g, the traces of degree four are those of Δ_q plus g²/M, and u‖J_q‖ ≤ b + T‖Δ_q⁻¹‖. So for g = u - T the
differences between the Gram traces and the time do not change. The proposition on Gaussian pencils with matching data
therefore compares two pencils at different times T ≤ T' ≤ T² (`two_times`). -/

open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.Limit
open Resolvent MicroLaw MicroLaw.Process Pencil

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : Type} [Fintype n] [DecidableEq n]

lemma tr_blocks {m : Type} [Fintype m] (A : Matrix m m ℂ) (B : Matrix m n ℂ) (C : Matrix n m ℂ) (D : Matrix n n ℂ) :
    (fromBlocks A B C D).trace = A.trace+D.trace := by simp [trace]

open scoped Matrix.Norms.L2Operator in
/-- The operator norm of a direct sum. -/
lemma opNorm_sum {m : Type} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    opNorm (fromBlocks A 0 0 B) ≤ opNorm A+opNorm B := by
  have iso {r k : Type} [Fintype r] [DecidableEq r] [Fintype k] [DecidableEq k] (U : Matrix r k ℂ) (h : Uᴴ*U = 1)
      (X : Matrix k k ℂ) : ‖U*X*Uᴴ‖ ≤ ‖X‖ := by
    have one : ‖(1 : Matrix k k ℂ)‖ ≤ 1 := by
      rw [← diagonal_one, l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simp
    have u : ‖U‖ ≤ 1 := by
      have := l2_opNorm_conjTranspose_mul_self U
      rw [h] at this
      nlinarith [norm_nonneg U]
    calc _ ≤ ‖U*X‖*‖Uᴴ‖ := l2_opNorm_mul _ _
      _ ≤ (‖U‖*‖X‖)*‖Uᴴ‖ := by gcongr; exact l2_opNorm_mul _ _
      _ ≤ (1*‖X‖)*1 := by rw [l2_opNorm_conjTranspose]; gcongr
      _ = _ := by ring
  have e : fromBlocks A 0 0 B = fromRows (1 : Matrix m m ℂ) (0 : Matrix n m ℂ)*A*(fromRows (1 : Matrix m m ℂ) 0)ᴴ
      +fromRows (0 : Matrix m n ℂ) (1 : Matrix n n ℂ)*B*(fromRows (0 : Matrix m n ℂ) (1 : Matrix n n ℂ))ᴴ := by
    simp only [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromRows_mul]
    ext (i | i) (j | j) <;> simp
  rw [opNorm, e]
  refine (norm_add_le _ _).trans (add_le_add (iso _ ?_ A) (iso _ ?_ B)) <;>
    simp [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]

section data
variable {Δ : ι → Matrix n n ℂ} {T u g : ℝ} {M : ℕ} (hΔ : ∀ q, IsUnit (Δ q).det) (T0 : 0 < T) (u0 : 0 < u) (g0 : 0 < g)
  (hM : 0 < M)
include hΔ T0 u0 g0 hM

lemma later_inverse (q : ι) : later Δ T M g u q*fromBlocks (((√(g/M)/u : ℝ):ℂ) • 1) 0 0 (((T/u : ℝ):ℂ) • (Δ q)⁻¹) = 1 := by
  have M0 : (0:ℝ) < M := by exact_mod_cast hM
  have b0 : 0 < √(g/M) := Real.sqrt_pos.2 (by positivity)
  have e₁ : u/√(g/M)*(√(g/M)/u) = 1 := by field_simp
  have e₂ : u/T*(T/u) = 1 := by field_simp
  rw [later, fromBlocks_multiply, third, smul_mul_smul_comm, smul_mul_smul_comm, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, e₁, e₂, mul_nonsing_inv _ (hΔ q)]
  simp

lemma later_unit (q : ι) : IsUnit (later Δ T M g u q).det := isUnit_det_of_right_inverse (later_inverse hΔ T0 u0 g0 hM q)

lemma later_inv (q : ι) : (later Δ T M g u q)⁻¹ = fromBlocks (((√(g/M)/u : ℝ):ℂ) • 1) 0 0 (((T/u : ℝ):ℂ) • (Δ q)⁻¹) :=
  inv_eq_right_inv (later_inverse hΔ T0 u0 g0 hM q)

lemma later_gram (q q' : ι) : gramT u (later Δ T M g u) q q' = g+gramT T Δ q q' := by
  have M0 : (0:ℝ) < M := by exact_mod_cast hM
  have e : ((√(g/M) : ℝ):ℂ)^2*M = g := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    congr 1; field_simp
  have uc : (u:ℂ) ≠ 0 := by exact_mod_cast u0.ne'
  simp only [gramT, later_inv hΔ T0 u0 g0 hM, fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_smul,
    conjTranspose_one, smul_mul_smul_comm, conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    tr_blocks,
    trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, Complex.star_def, Complex.conj_ofReal, mul_one, ← e]
  push_cast
  field_simp

lemma later_quart (q₁ q₂ q₃ q₄ : ι) :
    quartT u (later Δ T M g u) q₁ q₂ q₃ q₄ = (g^2/M : ℝ)+quartT T Δ q₁ q₂ q₃ q₄ := by
  have M0 : (0:ℝ) < M := by exact_mod_cast hM
  have e : ((√(g/M) : ℝ):ℂ)^4*M = (g^2/M : ℝ) := by
    rw [show ((√(g/M) : ℝ):ℂ)^4 = (((√(g/M))^2 : ℝ):ℂ)^2 by push_cast; ring, Real.sq_sqrt (by positivity),
      ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    congr 1; field_simp
  have uc : (u:ℂ) ≠ 0 := by exact_mod_cast u0.ne'
  simp only [quartT, later_inv hΔ T0 u0 g0 hM, fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_smul,
    conjTranspose_one, smul_mul_smul_comm, conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    tr_blocks,
    trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, Complex.star_def, Complex.conj_ofReal, mul_one, ← e]
  push_cast
  field_simp

lemma later_op (q : ι) : u*opNorm (later Δ T M g u q)⁻¹ ≤ √(g/M)+T*opNorm (Δ q)⁻¹ := by
  have a := opNorm_sum (((√(g/M)/u : ℝ):ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) (((T/u : ℝ):ℂ) • (Δ q)⁻¹)
  have b0 : 0 < √(g/M) := Real.sqrt_pos.2 (by have : (0:ℝ) < M := by exact_mod_cast hM
                                              positivity)
  have b := third_op (ι := ι) (M := M) u0 b0 q
  rw [third_inv u0 b0] at b
  have c : opNorm (((T/u : ℝ):ℂ) • (Δ q)⁻¹) = T/u*opNorm (Δ q)⁻¹ := by
    open scoped Matrix.Norms.L2Operator in
    exact (norm_smul _ _).trans (by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; rfl)
  rw [later_inv hΔ T0 u0 g0 hM]
  rw [c] at a
  calc _ ≤ u*(opNorm (((√(g/M)/u : ℝ):ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))+T/u*opNorm (Δ q)⁻¹) := by gcongr
    _ = u*opNorm (((√(g/M)/u : ℝ):ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))+T*opNorm (Δ q)⁻¹ := by field_simp
    _ ≤ _ := by gcongr

end data

variable {N : Noise} {t₀ : ℝ} {σ : ι → ι} {κ : ι → ℝ}

/-- **Two pencils at different times.** The differences of the Gram traces and the times are close, and T ≤ T' ≤ T². -/
private theorem two_times_large (h : Symmetry N t₀ σ κ) (hκ : ∀ q, 0 < κ q) {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F)
    (hs : HasCompactSupport F) : ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ (m k : Type) [Fintype m] [DecidableEq m] [Fintype k]
      [DecidableEq k] (Δ : ι → Matrix m m ℂ) (Δ' : ι → Matrix k k ℂ) (T T' a : ℝ),
      Closed t₀ σ Δ → Closed t₀ σ Δ' → 256 ≤ T → T ≤ T' → T' ≤ T^2 → 0 ≤ a →
      Admissible T (3/4) Δ → Admissible T' (1/4) Δ' →
      (∀ q q', ‖(gramT T Δ q q'-T)-(gramT T' Δ' q q'-T')‖ ≤ a) →
      (∀ q₁ q₂ q₃ q₄, ‖quartT T Δ q₁ q₂ q₃ q₄-1‖ ≤ a) → (∀ q₁ q₂ q₃ q₄, ‖quartT T' Δ' q₁ q₂ q₃ q₄-1‖ ≤ a) →
      |pencilMean N κ F T Δ-pencilMean N κ F T' Δ'| ≤ C*(a+T^(-δ)) := by
  obtain ⟨C, C0, hC⟩ := time_change_exact h hκ hF hs
  obtain ⟨E, δ, E0, δ0, hE⟩ := pencil_data_sym h hκ hF hs (ε := 1/4) (by norm_num) 1
  refine ⟨2*E+C+1, min δ 1, by positivity, by positivity, min_le_right _ _,
    fun m k _ _ _ _ Δ Δ' T T' a c c' T4 hT hT' a0 A A' gd qu qu' => ?_⟩
  have T0 : 0 < T := by linarith
  have T1 : 1 ≤ T := by linarith
  have T0' : 0 < T' := by linarith
  have T1' : 1 ≤ T' := by linarith
  rcases hT.eq_or_lt with eq | lt
  · subst T'
    have adm : Admissible T (1/4) Δ := ⟨A.unit, fun q => (A.small q).trans
      (Real.rpow_le_rpow_of_exponent_le T1 (by norm_num)), A.gram⟩
    have main := hE m k Δ Δ' T 1 a c c' T1 zero_le_one le_rfl a0 adm A'
      (fun q q' => by simpa only [sub_sub_sub_cancel_right] using gd q q')
      (by simpa using qu) (by simpa using qu')
    exact main.trans (mul_le_mul (by linarith) (add_le_add le_rfl
      (Real.rpow_le_rpow_of_exponent_le T1 (neg_le_neg (min_le_left _ _)))) (by positivity) (by positivity))
  obtain ⟨M, ⟨M0, close⟩, M1⟩ := ((hC m Δ c T T' (1/T) T1 lt (by positivity)).and
    (eventually_ge_atTop ⌈T'^4⌉₊)).exists
  let g := T'-T
  have g0 : 0 < g := sub_pos.2 lt
  have hg : |g-(T'-T)| = 0 := by simp [g]
  have M2 : T'^4 ≤ M := (Nat.le_ceil _).trans (by exact_mod_cast M1)
  have M3 : (0:ℝ) < M := by exact_mod_cast M0
  have iT : 1/T ≤ 1 := by rw [div_le_one T0]; exact T1
  have iT' : 1/T' ≤ 1/T := one_div_le_one_div_of_le T0 hT
  have g1 : g ≤ T' := by unfold g; linarith
  have g2 : g^2/M ≤ 1/T := by
    calc g^2/M ≤ T'^2/T'^4 := by gcongr
      _ = 1/T'*(1/T') := by field_simp
      _ ≤ 1/T*1 := by gcongr; linarith
      _ = _ := mul_one _
  have b1 : √(g/M) ≤ 1/T := by
    refine (Real.sqrt_le_sqrt (show g/M ≤ (1/T')^2 from ?_)).trans ?_
    · calc g/M ≤ T'/T'^4 := by gcongr
        _ = (1/T')^2*(1/T') := by field_simp
        _ ≤ (1/T')^2*1 := by gcongr; linarith
        _ = _ := mul_one _
    · rw [Real.sqrt_sq (by positivity)]; exact iT'
  have pw (x y : ℝ) : T^x*T^y = T^(x+y) := (Real.rpow_add T0 x y).symm
  have adm : Admissible T' (1/4) (later Δ T M g T') := by
    refine ⟨later_unit A.unit T0 T0' g0 M0, fun q => ?_, fun q q' => ?_⟩
    · have o := later_op A.unit T0 T0' g0 M0 q
      have r : T*opNorm (Δ q)⁻¹ ≤ T^(-(3/8):ℝ) := by
        refine le_of_sq_le_sq ((A.small q).trans_eq ?_) (by positivity)
        rw [sq, pw]; norm_num
      have r' : 1/T ≤ T^(-(3/8):ℝ) := by
        rw [one_div, ← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le T1 (by norm_num)
      have four : 4 ≤ T^(1/4:ℝ) := by
        have : (256:ℝ)^(1/4:ℝ) = 4 := by
          rw [show (256:ℝ) = 4^(4:ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
        exact this.symm.le.trans (Real.rpow_le_rpow (by norm_num) T4 (by norm_num))
      calc (T'*opNorm (later Δ T M g T' q)⁻¹)^2 ≤ (2*T^(-(3/8):ℝ))^2 := by
            have := mul_nonneg T0'.le (opNorm_nonneg (later Δ T M g T' q)⁻¹)
            exact pow_le_pow_left₀ this (by linarith) 2
        _ = 4*T^(-(3/4):ℝ) := by rw [mul_pow, sq (T^_), pw]; norm_num
        _ ≤ T^(1/4:ℝ)*T^(-(3/4):ℝ) := by gcongr
        _ = (T^2)^(-(1/4):ℝ) := by rw [pw, ← Real.rpow_natCast, ← Real.rpow_mul T0.le]; norm_num
        _ ≤ T'^(-(1/4):ℝ) := Real.rpow_le_rpow_of_nonpos T0' hT' (by norm_num)
    · rw [later_gram A.unit T0 T0' g0 M0]
      have e : (g:ℂ)+gramT T Δ q q'-T' = ((g-(T'-T) : ℝ):ℂ)+(gramT T Δ q q'-T) := by push_cast; ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      have := Real.sqrt_le_sqrt hT
      linarith [A.gram q q']
  have main := hE (Fin M ⊕ m) k (later Δ T M g T') Δ' T' 1 (a+1/T) (later_closed c T M g T') c' T1' zero_le_one le_rfl
    (by positivity) adm A' (fun q q' => ?_) (fun q₁ q₂ q₃ q₄ => ?_) fun q₁ q₂ q₃ q₄ => ?_
  · have p₁ : T'^(-δ) ≤ T^(-min δ 1) := by
      refine (Real.rpow_le_rpow_of_nonpos T0 hT (by linarith)).trans ?_
      exact Real.rpow_le_rpow_of_exponent_le T1 (neg_le_neg (min_le_left _ _))
    have p₂ : 1/T ≤ T^(-min δ 1) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le T1 (neg_le_neg (min_le_right _ _))
    set x := T^(-min δ 1)
    have x0 : 0 ≤ x := by positivity
    calc _ ≤ |pencilMean N κ F T' (later Δ T M g T')-pencilMean N κ F T Δ|
          +|pencilMean N κ F T' (later Δ T M g T')-pencilMean N κ F T' Δ'| := by
          rw [abs_sub_comm (pencilMean N κ F T' (later Δ T M g T')) (pencilMean N κ F T Δ)]
          exact abs_sub_le _ _ _
      _ ≤ (C*(1/T)+1/T)+E*(a+1/T+T'^(-δ)) := by
          refine add_le_add ?_ main
          rwa [mul_one_div]
      _ ≤ (C*x+x)+E*(a+x+x) := by gcongr
      _ ≤ (2*E+C+1)*(a+x) := by nlinarith [mul_nonneg E0 a0, mul_nonneg C0 a0]
  · rw [later_gram A.unit T0 T0' g0 M0]
    have e : (g:ℂ)+gramT T Δ q q'-gramT T' Δ' q q'
        = ((g-(T'-T) : ℝ):ℂ)+((gramT T Δ q q'-T)-(gramT T' Δ' q q'-T')) := by push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith [gd q q', show 0 < 1/T by positivity]
  · rw [later_quart A.unit T0 T0' g0 M0, Complex.ofReal_one, add_sub_assoc]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith [qu q₁ q₂ q₃ q₄]
  · rw [Complex.ofReal_one]
    exact (qu' q₁ q₂ q₃ q₄).trans (by linarith [show 0 < 1/T by positivity])

/-- The limiting data at two times, including equal times and the boundary of the Gram window. -/
theorem two_times_exact (h : Symmetry N t₀ σ κ) (hκ : ∀ q, 0 < κ q) {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F)
    (hs : HasCompactSupport F) : ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ (m k : Type) [Fintype m] [DecidableEq m] [Fintype k]
      [DecidableEq k] (Δ : ι → Matrix m m ℂ) (Δ' : ι → Matrix k k ℂ) (T T' a : ℝ),
      Closed t₀ σ Δ → Closed t₀ σ Δ' → 1 ≤ T → T ≤ T' → T' ≤ T^2 → 0 ≤ a →
      Admissible T (3/4) Δ → Admissible T' (1/4) Δ' →
      (∀ q q', ‖(gramT T Δ q q'-T)-(gramT T' Δ' q q'-T')‖ ≤ a) →
      (∀ q₁ q₂ q₃ q₄, ‖quartT T Δ q₁ q₂ q₃ q₄-1‖ ≤ a) → (∀ q₁ q₂ q₃ q₄, ‖quartT T' Δ' q₁ q₂ q₃ q₄-1‖ ≤ a) →
      |pencilMean N κ F T Δ-pencilMean N κ F T' Δ'| ≤ C*(a+T^(-δ)) := by
  obtain ⟨C, δ, C0, d0, d1, main⟩ := two_times_large h hκ hF hs
  obtain ⟨B, hB⟩ := hF.continuous.bounded_above_of_compact_support hs
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨C+512*B, δ, by positivity, d0, d1, fun m k _ _ _ _ Δ Δ' T T' a c c' T1 le le' a0 A A' gd qu qu' => ?_⟩
  have T0 : 0 < T := by linarith
  by_cases big : 256 ≤ T
  · exact (main m k Δ Δ' T T' a c c' big le le' a0 A A' gd qu qu').trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have tr {n : Type} [Fintype n] [DecidableEq n] (D : ι → Matrix n n ℂ) (u : ℝ) :
      |pencilMean N κ F u D| ≤ B := by
    have := norm_integral_le_of_norm_le_const (μ := std (n × n × Fin N.c))
      (.of_forall fun g => hB fun q => reg (κ q) (D q+√u • N.mat g))
    simpa [pencilMean] using this
  have small : 1/256 ≤ T^(-δ) := by
    refine (one_div_le_one_div_of_le T0 (le_of_not_ge big)).trans ?_
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le T1 (by linarith)
  calc _ ≤ B+B := (abs_sub _ _).trans (add_le_add (tr Δ T) (tr Δ' T'))
    _ = 512*B*(1/256) := by ring
    _ ≤ _ := mul_le_mul (by linarith) (by linarith) (by norm_num) (by positivity)

/-- The previous version with a one-unit margin. -/
theorem two_times (h : Symmetry N t₀ σ κ) (hκ : ∀ q, 0 < κ q) {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F)
    (hs : HasCompactSupport F) : ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ (m k : Type) [Fintype m] [DecidableEq m] [Fintype k]
      [DecidableEq k] (Δ : ι → Matrix m m ℂ) (Δ' : ι → Matrix k k ℂ) (T T' a : ℝ),
      Closed t₀ σ Δ → Closed t₀ σ Δ' → 256 ≤ T → T ≤ T' → T' ≤ T^2 → 0 ≤ a →
      Admissible T (3/4) Δ → Admissible T' (1/4) Δ' → (∀ q q', ‖gramT T Δ q q'-T‖ ≤ √T-1) →
      (∀ q q', ‖(gramT T Δ q q'-T)-(gramT T' Δ' q q'-T')‖ ≤ a) →
      (∀ q₁ q₂ q₃ q₄, ‖quartT T Δ q₁ q₂ q₃ q₄-1‖ ≤ a) → (∀ q₁ q₂ q₃ q₄, ‖quartT T' Δ' q₁ q₂ q₃ q₄-1‖ ≤ a) →
      |pencilMean N κ F T Δ-pencilMean N κ F T' Δ'| ≤ C*(a+T^(-δ)) := by
  obtain ⟨C, δ, C0, d0, d1, main⟩ := two_times_exact h hκ hF hs
  exact ⟨C, δ, C0, d0, d1, fun m k _ _ _ _ Δ Δ' T T' a c c' hT le le' a0 A A' _ =>
    main m k Δ Δ' T T' a c c' (by linarith) le le' a0 A A'⟩

end SparseEdge.Limit
