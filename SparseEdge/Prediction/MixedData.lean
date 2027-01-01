module

public import SparseEdge.Prediction.MixedNoise

@[expose] public section


/-! # The data of the family for copies with given correlations

As R → ∞ the numbers T² Tr J_q J_{q'}* and T⁴ Tr J J* J J* of the family U_i (R ⊕ Δ_q) tend to those of Δ_q with the
factors C_ij and C_ij C_kl, and ‖J‖ ≤ 1/R + ‖Δ_q⁻¹‖. So for large R the family is admissible, if T(1-C_ij) ≤ √T/4 and the
family Δ_q satisfies the assumptions with some room (`RowRoom`). -/
open Filter Topology Matrix
open scoped ComplexConjugate
noncomputable section
namespace SparseEdge.Prediction
open Pencil

variable {ι K I n : Type} [DecidableEq K] [Fintype K] [DecidableEq n] [Fintype n]
  {a : ι → K → ℝ} (ha : ∀ i, rowCorr a i i = 1) {Δ : I → Matrix n n ℂ} (hΔ : ∀ q, IsUnit (Δ q).det)

lemma rowTurned_closed {t : ℝ} {σ : I → I} (h : Closed t σ Δ) (a : ι → K → ℝ) (R : ℝ) :
    Closed t (fun q : ι × I => (q.1, σ q.2)) (rowTurned a R Δ) := fun ht q => by
  rw [rowTurned, rowTurned, Matrix.map_mul, rowTurn_conj, fromBlocks_map, h ht q.2]
  congr 2; ext i j
  · by_cases e : i = j <;> simp [e]
  all_goals simp

/-- The inverse matrices as a function of s = 1/R. -/
private def rowBack (a : ι → K → ℝ) (Δ : I → Matrix n n ℂ) (s : ℝ) (q : ι × I) :
    Matrix ((K × n) ⊕ n) ((K × n) ⊕ n) ℂ := fromBlocks ((s:ℂ) • 1) 0 0 (Δ q.2)⁻¹*(rowTurn n (a q.1))ᴴ

include ha hΔ in
private lemma rowTurned_right {R : ℝ} (hR : 0 < R) (q : ι × I) : rowTurned a R Δ q*rowBack a Δ R⁻¹ q = 1 := by
  have u := mul_eq_one_comm.1 (rowTurn_unitary (n := n) (ha q.1))
  have c : (R:ℂ)*((R⁻¹ : ℝ):ℂ) = 1 := by rw [← Complex.ofReal_mul, mul_inv_cancel₀ hR.ne', Complex.ofReal_one]
  have d : fromBlocks ((R:ℂ) • (1 : Matrix (K × n) (K × n) ℂ)) 0 0 (Δ q.2)*
      fromBlocks (((R⁻¹ : ℝ):ℂ) • 1) 0 0 (Δ q.2)⁻¹ = 1 := by
    rw [fromBlocks_multiply, smul_mul_smul_comm, c, mul_nonsing_inv _ (hΔ q.2)]; simp
  rw [rowTurned, rowBack, Matrix.mul_assoc, ← Matrix.mul_assoc (fromBlocks _ _ _ _), d, Matrix.one_mul, u]

private lemma rowBack_continuous (q : ι × I) : Continuous fun s => rowBack a Δ s q :=
  ((((Complex.continuous_ofReal.smul continuous_const).matrix_fromBlocks continuous_const continuous_const
    continuous_const)).matrix_mul continuous_const)

private lemma rowBack_pair (q q' : ι × I) : rowBack a Δ 0 q*(rowBack a Δ 0 q')ᴴ =
    fromBlocks 0 0 0 ((rowCorr a q.1 q'.1:ℂ) • ((Δ q.2)⁻¹*((Δ q'.2)⁻¹)ᴴ)) := by
  have c (A B : Matrix n n ℂ) (M : Matrix ((K × n) ⊕ n) ((K × n) ⊕ n) ℂ) :
      fromBlocks (0 : Matrix (K × n) (K × n) ℂ) 0 0 A*M*fromBlocks 0 0 0 B = fromBlocks 0 0 0 (A*M.toBlocks₂₂*B) := by
    rw [← fromBlocks_toBlocks M]; simp [fromBlocks_multiply]
  have := c (Δ q.2)⁻¹ ((Δ q'.2)⁻¹)ᴴ ((rowTurn n (a q.1))ᴴ*rowTurn n (a q'.1))
  rw [rowTurn_block] at this
  rw [rowBack, rowBack, conjTranspose_mul, conjTranspose_conjTranspose, fromBlocks_conjTranspose]
  simpa [Matrix.mul_assoc, rowCorr] using this

include ha hΔ in
private lemma rowTurned_inv {R : ℝ} (hR : 0 < R) (q : ι × I) : (rowTurned a R Δ q)⁻¹ = rowBack a Δ R⁻¹ q :=
  inv_eq_right_inv (rowTurned_right ha hΔ hR q)

include ha hΔ in
theorem rowTurned_gram (T : ℝ) (q q' : ι × I) : Tendsto (fun R => gramT T (rowTurned a R Δ) q q') atTop
    (𝓝 (rowCorr a q.1 q'.1*gramT T Δ q.2 q'.2)) := by
  have c : Continuous fun s => (T:ℂ)^2*(rowBack a Δ s q*(rowBack a Δ s q')ᴴ).trace :=
    continuous_const.mul ((rowBack_continuous q).matrix_mul (rowBack_continuous q').matrix_conjTranspose).matrix_trace
  have l := (c.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
  rw [rowBack_pair, Limit.tr_blocks, trace_smul] at l
  refine (l.congr' ((eventually_gt_atTop 0).mono fun R hR => ?_)).trans_eq (congrArg 𝓝 ?_)
  · simp only [gramT, rowTurned_inv ha hΔ hR, Function.comp_apply]
  · rw [gramT, trace_zero, smul_eq_mul]; ring

include ha hΔ in
theorem rowTurned_quart (T : ℝ) (b c d e : ι × I) : Tendsto (fun R => quartT T (rowTurned a R Δ) b c d e) atTop
    (𝓝 (rowCorr a b.1 c.1*rowCorr a d.1 e.1*quartT T Δ b.2 c.2 d.2 e.2)) := by
  have k : Continuous fun s => (T:ℂ)^4*
      (rowBack a Δ s b*(rowBack a Δ s c)ᴴ*(rowBack a Δ s d*(rowBack a Δ s e)ᴴ)).trace :=
    continuous_const.mul (((rowBack_continuous b).matrix_mul (rowBack_continuous c).matrix_conjTranspose).matrix_mul
      ((rowBack_continuous d).matrix_mul (rowBack_continuous e).matrix_conjTranspose)).matrix_trace
  have l := (k.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
  rw [rowBack_pair, rowBack_pair, fromBlocks_multiply, Limit.tr_blocks] at l
  refine (l.congr' ((eventually_gt_atTop 0).mono fun R hR => ?_)).trans_eq (congrArg 𝓝 ?_)
  · simp only [quartT, rowTurned_inv ha hΔ hR, Function.comp_apply, Matrix.mul_assoc]
  · simp only [quartT, Matrix.zero_mul, add_zero, zero_add, trace_zero, smul_mul_smul_comm, trace_smul, smul_eq_mul,
      Matrix.mul_assoc]
    ring

open scoped Matrix.Norms.L2Operator in
include ha hΔ in
lemma rowTurned_op {R : ℝ} (hR : 0 < R) (q : ι × I) : opNorm (rowTurned a R Δ q)⁻¹ ≤ R⁻¹+opNorm (Δ q.2)⁻¹ := by
  have u : ‖(rowTurn n (a q.1))ᴴ‖ ≤ 1 := by
    have one : ‖(1 : Matrix ((K × n) ⊕ n) ((K × n) ⊕ n) ℂ)‖ ≤ 1 := by
      rw [← diagonal_one, l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simp
    have := l2_opNorm_conjTranspose_mul_self (rowTurn n (a q.1))
    rw [rowTurn_unitary (ha q.1)] at this
    rw [l2_opNorm_conjTranspose]
    nlinarith [norm_nonneg (rowTurn n (a q.1))]
  have s : opNorm (((R⁻¹ : ℝ):ℂ) • (1 : Matrix (K × n) (K × n) ℂ)) ≤ R⁻¹ := by
    rw [opNorm, smul_one_eq_diagonal, l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [rowTurned_inv ha hΔ hR, rowBack]
  calc _ ≤ opNorm (fromBlocks (((R⁻¹ : ℝ):ℂ) • (1 : Matrix (K × n) (K × n) ℂ)) 0 0 (Δ q.2)⁻¹)*1 :=
        (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left u (norm_nonneg _))
    _ ≤ _ := by rw [mul_one]; exact (Limit.opNorm_sum _ _).trans (by gcongr)

/-- The assumptions of `Pencil.Admissible` with some room, and unit rows with correlations near one:
T(1-C_ij) ≤ √T/4. -/
structure RowRoom (T ε : ℝ) (a : ι → K → ℝ) (Δ : I → Matrix n n ℂ) : Prop where
  room : Room T ε Δ
  row : ∀ i, rowCorr a i i = 1
  close : ∀ i j, T*(1-rowCorr a i j) ≤ √T/4

omit [DecidableEq K] in
/-- The correlations lie between 3/4 and one. -/
lemma RowRoom.mem {T ε : ℝ} (hT : 1 ≤ T) (h : RowRoom T ε a Δ) (i j : ι) :
    0 ≤ rowCorr a i j ∧ rowCorr a i j ≤ 1 ∧ 1-rowCorr a i j ≤ 1/√T/4 := by
  have s1 : 1 ≤ √T := Real.one_le_sqrt.2 hT
  have sq : √T*√T = T := Real.mul_self_sqrt (by linarith)
  have : √T*(√T*(1-rowCorr a i j)) ≤ √T*(1/4) := by rw [← mul_assoc, sq]; linarith [h.close i j]
  have g : 1-rowCorr a i j ≤ 1/√T/4 := by
    rw [div_div, le_div_iff₀ (by positivity)]
    linarith [le_of_mul_le_mul_left this (by linarith)]
  have : 1/√T ≤ 1 := (div_le_one (by linarith)).2 s1
  exact ⟨by linarith, (abs_le.1 (rowCorr_abs h.row i j)).2, g⟩

/-- For large R the family is admissible. -/
theorem RowRoom.admissible [Finite ι] [Finite I] {T ε : ℝ} (hT : 1 ≤ T) (h : RowRoom T ε a Δ) :
    ∀ᶠ R in atTop, Admissible T ε (rowTurned a R Δ) := by
  have T0 : 0 < T := by linarith
  have s0 : 0 < √T := Real.sqrt_pos.2 T0
  have g : ∀ᶠ R in atTop, ∀ q q' : ι × I, ‖gramT T (rowTurned a R Δ) q q'-T‖ ≤ √T := by
    refine eventually_all.2 fun q => eventually_all.2 fun q' => ?_
    refine ((rowTurned_gram h.row h.room.unit T q q').sub_const _).norm.eventually_le_const ?_
    obtain ⟨c0, c1, -⟩ := h.mem hT q.1 q'.1
    have b := h.close q.1 q'.1
    set c := rowCorr a q.1 q'.1
    rw [show (c:ℂ)*gramT T Δ q.2 q'.2-T = c*(gramT T Δ q.2 q'.2-T)-((T*(1-c) : ℝ):ℂ) by push_cast; ring]
    refine (norm_sub_le _ _).trans_lt ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg c0, Real.norm_of_nonneg
      (mul_nonneg T0.le (by linarith))]
    have := mul_le_mul c1 (h.room.gram q.2 q'.2) (norm_nonneg _) zero_le_one
    linarith
  have o : ∀ᶠ R in atTop, ∀ q : ι × I, (T*(R⁻¹+opNorm (Δ q.2)⁻¹))^2 ≤ T^(-ε) := by
    refine eventually_all.2 fun q => ?_
    have l : Tendsto (fun R : ℝ => (T*(R⁻¹+opNorm (Δ q.2)⁻¹))^2) atTop (𝓝 ((T*(0+opNorm (Δ q.2)⁻¹))^2)) :=
      ((tendsto_inv_atTop_zero.add_const _).const_mul T).pow 2
    refine l.eventually_le_const ?_
    rw [zero_add]
    have : 0 < T^(-ε) := by positivity
    linarith [h.room.small q.2]
  filter_upwards [g, o, eventually_gt_atTop 0] with R g o hR
  refine ⟨fun q => isUnit_det_of_right_inverse (rowTurned_right h.row h.room.unit hR q), fun q => ?_, g⟩
  refine le_trans ?_ (o q)
  have := opNorm_nonneg (rowTurned a R Δ q)⁻¹
  gcongr
  exact rowTurned_op h.row h.room.unit hR q

end SparseEdge.Prediction
