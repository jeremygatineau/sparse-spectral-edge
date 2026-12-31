module

public import SparseEdge.Balance.Close
public import SparseEdge.Nearby.DataPencil
public import SparseEdge.Nearby.EntranceRates
public import SparseEdge.Process.Traces

@[expose] public section


/-! # One shift near the unit circle

For a unit number v and w in a disk let K_w = a⁻¹(A - v - w/√n) be the scaled thinned matrix (`nearby`), a
pencil in w, and F_v(w) = T K_w⁻¹. For one w the entrance law gives, with probability at least 1 - T^(-1/8),

  ‖F_v(w)‖² = ‖F_u(0)‖² - 2 Re v̄w + o(1),   ‖F_v(w)F_v(w)*‖² = d/(d-1) + o(1),   T²‖K_w⁻¹‖² ≤ T^(-1/4)

in the operator norm, where u is any other unit number (`GoodQuarter`, `good_uniform_quarter`). This is the entrance law for
shifts with equal limits, uniformly in w: the balance of the traces holds for every sequence of shifts with
bounded radial offsets, and the offset of v + w/√n is 2 Re v̄w + O(1/√n). Nonreal directions are not needed.
-/

open MeasureTheory ProbabilityTheory Topology Set Filter Matrix Metric
open scoped NNReal Matrix.Norms.Frobenius ComplexConjugate
noncomputable section
namespace SparseEdge.Nearby
open MicroLaw MicroLaw.Drift MicroLaw.Closing SingularValues Resolvent

/-! ### The list of the scaled matrix -/

section list
variable {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ} {a T : ℝ}

/-- The norms of the inverse of a⁻¹Q in terms of the list of Q. -/
lemma list_norms (ha : 0 < a) (hT : 0 < T) (h : ∀ j, 0 < inverseList Q a T j) :
    ((a:ℂ)⁻¹ • Q).det ≠ 0 ∧ ‖(T:ℂ) • ((a:ℂ)⁻¹ • Q)⁻¹‖^2 = T+excess (inverseList Q a T) T ∧
      ‖(T:ℂ) • ((a:ℂ)⁻¹ • Q)⁻¹*((T:ℂ) • ((a:ℂ)⁻¹ • Q)⁻¹)ᴴ‖^2 = square (inverseList Q a T) ∧
      ∀ θ, 0 ≤ θ → (∀ j, inverseList Q a T j ≤ θ) → (T*Pencil.opNorm ((a:ℂ)⁻¹ • Q)⁻¹)^2 ≤ θ := by
  have s (j) : singularValues Q j^2 = (isHermitian_conjTranspose_mul_self Q).eigenvalues j := singularValues_sq Q j
  have p (j) : 0 < (isHermitian_conjTranspose_mul_self Q).eigenvalues j := by
    refine (eigenvalues_conjTranspose_mul_self_nonneg Q j).lt_of_ne' fun e => (h j).ne' ?_
    rw [inverseList, s, e, div_zero]
  have b (j) : inverseList Q a T j = (T*a)^2*((isHermitian_conjTranspose_mul_self Q).eigenvalues j)⁻¹ := by
    rw [inverseList, s, div_eq_mul_inv]
  have d : Q.det ≠ 0 := fun z => by
    have e := (isHermitian_conjTranspose_mul_self Q).det_eq_prod_eigenvalues
    rw [Matrix.det_mul, z, mul_zero] at e
    obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.1 e.symm
    exact (p j).ne' (Complex.ofReal_eq_zero.1 hj)
  have a0 : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have i : ((a:ℂ)⁻¹ • Q)⁻¹ = (a:ℂ) • Q⁻¹ := by
    refine inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ a0, one_smul,
      nonsing_inv_mul _ (isUnit_iff_ne_zero.2 d)]
  have nT : ‖(T:ℂ)*(a:ℂ)‖ = T*a := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hT.le, Real.norm_of_nonneg ha.le]
  refine ⟨?_, ?_, ?_, fun θ θ0 hθ => ?_⟩
  · rw [det_smul]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero a0)) d
  · rw [i, smul_smul, norm_smul, nT, mul_pow, inv_norm d, excess, Finset.mul_sum]; simp only [b]; ring
  · rw [i, smul_smul, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      norm_smul, norm_mul, norm_star, nT,
      mul_pow, inv_gram d, square, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [b]; ring
  · have := inv_op d (x := θ/(T*a)^2) (by positivity) fun j => by
      rw [le_div_iff₀' (by positivity), ← b]; exact hθ j
    rw [i, opNorm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le, ← mul_assoc, mul_pow]
    rwa [le_div_iff₀' (by positivity)] at this

end list

/-! ### The matrices -/

variable {d : ℝ}

/-- The scaled thinned matrix a⁻¹(A - v - w/√n) at the closing scales. -/
def nearby (d : ℝ) (v w : ℂ) (n : ℕ) (A : Sample n) : Matrix (Fin n) (Fin n) ℂ :=
  (Closing.scale n:ℂ)⁻¹ • tiltedQ d (time n) (v+w/√n) A

/-- The coefficient a⁻¹n^(-1/2) = n^(1/4) of the pencil. -/
def slopeOf (n : ℕ) : ℂ := (Closing.scale n:ℂ)⁻¹*(√n:ℂ)⁻¹

lemma slope_ne {n : ℕ} (hn : 0 < n) : slopeOf n ≠ 0 := by
  have := (scale_pos n).ne'
  have : (√n:ℝ) ≠ 0 := by positivity
  exact mul_ne_zero (inv_ne_zero (by exact_mod_cast ‹Closing.scale n ≠ 0›)) (inv_ne_zero (by exact_mod_cast this))

/-- The matrices form a pencil. -/
lemma nearby_pencil (d : ℝ) (v w : ℂ) (n : ℕ) (A : Sample n) :
    Eigen.pencil (nearby d v 0 n A) (slopeOf n) w = nearby d v w n A := by
  ext i j
  by_cases h : i = j <;> simp [Eigen.pencil, nearby, tiltedQ, shifted, slopeOf, h] <;> ring

/-- The scaled inverse F_v(w). -/
def inverse (d : ℝ) (v w : ℂ) (n : ℕ) (A : Sample n) : Matrix (Fin n) (Fin n) ℂ :=
  field (time n) (nearby d v 0 n A) (slopeOf n) w

lemma inverse_eq (d : ℝ) (v w : ℂ) (n : ℕ) (A : Sample n) : inverse d v w n A = (time n:ℂ) • (nearby d v w n A)⁻¹ := by
  rw [inverse, field, nearby_pencil]

/-- The event of the one-shift estimate. -/
structure Good (d δ : ℝ) (u v w : ℂ) (n : ℕ) (A : Sample n) : Prop where
  det : (nearby d v w n A).det ≠ 0
  two : |‖inverse d v w n A‖^2-‖inverse d u 0 n A‖^2+2*(conj v*w).re| ≤ δ
  four : |‖inverse d v w n A*(inverse d v w n A)ᴴ‖^2-d/(d-1)| ≤ δ
  small : (time n*Pencil.opNorm (nearby d v w n A)⁻¹)^2 ≤ time n^(-(1/48):ℝ)

/-- The rate of the closing scales with a larger power. -/
lemma rate' : Tendsto (fun n => time n^(7/32:ℝ)*(fine n+crude n/time n)) atTop (𝓝 0) := by
  have h := cap_large.inv_tendsto_atTop
  have u := (h.pow 2).add (h.pow 42)
  norm_num at u
  refine u.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have p := zero_lt_one.trans_le (cap_one hn)
  have q : (cap n^64)^(7/32:ℝ) = cap n^14 := by scale
  rw [time_pow hn, q, fine, crude]
  field_simp

/-- The sharper operator norm bound, together with the trace bounds. -/
def GoodQuarter (d δ : ℝ) (u v w : ℂ) (n : ℕ) (A : Sample n) : Prop :=
  Good d δ u v w n A ∧ (time n*Pencil.opNorm (nearby d v w n A)⁻¹)^2 ≤ time n^(-(1/4):ℝ)

/-- **The one-shift estimate along a sequence.** -/
theorem good_sequence_quarter {d : ℝ≥0} (hd : 1 < (d:ℝ)) {u v : ℕ → ℂ} (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1) {ρ δ : ℝ} (hδ : 0 < δ)
    {ω : ℕ → ℂ} (hω : ∀ n, ‖ω n‖ ≤ ρ) :
    ∀ᶠ n in atTop, (tiltedLaw d time n).real {A | ¬ GoodQuarter d δ (u n) (v n) (ω n) n A} ≤ time n^(-(1/8):ℝ) := by
  have d0 : (0:ℝ) < d := one_pos.trans hd
  have ρ0 : 0 ≤ ρ := (norm_nonneg _).trans (hω 0)
  let z : Bool → ℕ → ℂ := fun b n => if b then v n+ω n/√n else u n
  let o : Bool → ℕ → ℝ := fun b n => if b then 2*(conj (v n)*ω n).re+‖ω n‖^2/√n else 0
  have vω (n) : |(conj (v n)*ω n).re| ≤ ρ := (Complex.abs_re_le_norm _).trans (by
    rw [norm_mul, Complex.norm_conj, hv, one_mul]; exact hω n)
  have q (n : ℕ) : 0 ≤ ‖ω n‖^2/√n ∧ ‖ω n‖^2/√n ≤ ρ^2/√n :=
    ⟨by positivity, by gcongr; exact hω n⟩
  have ho : ∀ r n, |o r n| ≤ 2*ρ+ρ^2 := fun r n => by
    cases r
    · simp only [o]; simp; positivity
    · simp only [o, ite_true]
      have a := abs_le.1 (vω n)
      have b : ρ^2/√n ≤ ρ^2 := by
        rcases n.eq_zero_or_pos with rfl | h
        · simp; positivity
        · exact div_le_self (sq_nonneg _) (Real.one_le_sqrt.2 (by exact_mod_cast h))
      exact abs_le.2 ⟨by linarith [(q n).1, sq_nonneg ρ], by linarith [(q n).2]⟩
  have rad : ∀ᶠ n : ℕ in atTop, ∀ r, ‖z r n‖^2 = 1+o r n/√n := by
    filter_upwards [eventually_gt_atTop 0] with n hn r
    have s0 : (√n:ℝ) ≠ 0 := by positivity
    cases r
    · simp [z, o, hu]
    · have e : ‖v n+ω n/√n‖^2 = ‖v n‖^2+2*(conj (v n)*(ω n/√n)).re+‖ω n/√n‖^2 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add]
        have : (conj (v n)*(ω n/√n)).re = (v n*conj (ω n/√n)).re := by
          rw [← Complex.conj_re, map_mul, Complex.conj_conj]
        rw [this]; ring
      have r1 : (conj (v n)*(ω n/√n)).re = (conj (v n)*ω n).re/√n := by
        rw [← mul_div_assoc, Complex.div_ofReal_re]
      have r2 : ‖ω n/(√n:ℂ)‖ = ‖ω n‖/√n := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      simp only [z, o, ite_true]
      rw [e, r1, r2, hv]; field_simp; ring
  have inp := thinned_balance hd ho rad (by norm_num : (0:ℝ) < 1/32) (by norm_num)
  have fast := thinned_rate (by norm_num : (0:ℝ) < 1/32)
  let E (n : ℕ) := (n:ℝ)^((1/32:ℝ)/32)
  have T0 := time_pos
  have θ0 : 0 < δ/8 := by positivity
  obtain ⟨C₁, c1⟩ := coordinate_close hd time_large ho inp (true,0) (false,0) θ0
  obtain ⟨C₂, c2⟩ := coordinate_close hd time_large ho inp (true,1) (true,0) θ0
  obtain ⟨C₃, c3⟩ := coordinate_close hd time_large ho inp (false,1) (false,0) θ0
  have b := fun r => bend_tail (κ := 3/4) hd time_large ho inp scale_pos time_pos (by norm_num) fast r
    (c := 1/12) (by norm_num) (by norm_num)
  have pw (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n => time n^(-ε)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hε).comp time_large
  have l1 := ((pw (1/32) (by norm_num)).const_mul (|C₁|+|C₂|+|C₃|+2)).eventually_le_const
    (u := 1) (by simp)
  have l2 := ((pw (3/4) (by norm_num)).const_mul 4).eventually_le_const (u := δ/8) (by simpa using θ0)
  have l3 : ∀ᶠ n : ℕ in atTop, ρ^2/√n ≤ δ/8 := ((tendsto_const_nhds.div_atTop
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))).eventually_le_const θ0
  filter_upwards [c1, c2, c3, b true, b false, l1, l2, l3, fast.eventually_le_const one_pos, inp] with
    n c1 c2 c3 b1 b2 l1 l2 l3 lr inp
  set P := tiltedLaw d time n
  let U := primary (d:ℝ) time Closing.scale z o n
  let B (r : Bool) (A : Sample n) := matrixBend (tiltedQ d (time n) (z r n) A) (Closing.scale n) (time n)
  let E₁ := {A : Sample n | δ/8 ≤ |(U A).1 (true,0)-(U A).1 (false,0)|}
  let E₂ := {A : Sample n | δ/8 ≤ |(U A).1 (true,1)-(U A).1 (true,0)|}
  let E₃ := {A : Sample n | δ/8 ≤ |(U A).1 (false,1)-(U A).1 (false,0)|}
  let E₄ := {A : Sample n | 1/12*time n^(-(3/4):ℝ) ≤ B true A}
  let E₅ := {A : Sample n | 1/12*time n^(-(3/4):ℝ) ≤ B false A}
  have sub : {A | ¬ GoodQuarter d δ (u n) (v n) (ω n) n A} ⊆ E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅ := by
    intro A hA
    by_contra h
    simp only [mem_union, not_or, E₁, E₂, E₃, E₄, E₅, mem_ofPred_eq, not_le] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    have T0n := T0 n
    have t1 : time n^(-(1/4):ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (le_max_left _ _) (by norm_num)
    have t3 : (time n^(-(1/4):ℝ))^3 = time n^(-(3/4):ℝ) := by
      rw [← Real.rpow_mul_natCast T0n.le]; norm_num
    have key (r : Bool) (hr : B r A < 1/12*time n^(-(3/4):ℝ)) (hU : |(U A).1 (r,1)-(U A).1 (r,0)| < δ/8) :=
      list_of_bend (tiltedQ d (time n) (z r n) A) (scale_pos n) T0n (d/(d-1)) t1
          (by rw [t3]; change 12*B r A < _; linarith)
        (Real.rpow_nonneg T0n.le _)
    have def2 (r : Bool) : (U A).1 (r,1)-(U A).1 (r,0) = matrixTest (tiltedQ d (time n) (z r n) A) (Closing.scale n)
        (time n) 2-matrixTest (tiltedQ d (time n) (z r n) A) (Closing.scale n) (time n) 1+d/(d-1) := by
      simp [U, primary, traceVector]; ring_nf
    have def1 (r : Bool) : (U A).1 (r,0) = matrixTest (tiltedQ d (time n) (z r n) A) (Closing.scale n) (time n) 1+
        d/(d-1)+o r n := by
      simp [U, primary, traceVector]; ring
    obtain ⟨p1, e1, s1⟩ := key true h4 h2
    obtain ⟨p2, e2, -⟩ := key false h5 h3
    obtain ⟨det, n2, n4, op⟩ := list_norms (scale_pos n) T0n fun j => (p1 j).1
    obtain ⟨-, m2, -, -⟩ := list_norms (scale_pos n) T0n fun j => (p2 j).1
    have f1 : inverse d (v n) (ω n) n A = (time n:ℂ) • ((Closing.scale n:ℂ)⁻¹ • tiltedQ d (time n) (z true n) A)⁻¹ := by
      rw [inverse_eq, nearby]; simp [z]
    have f2 : inverse d (u n) 0 n A = (time n:ℂ) • ((Closing.scale n:ℂ)⁻¹ • tiltedQ d (time n) (z false n) A)⁻¹ := by
      rw [inverse_eq, nearby]; simp [z]
    rw [← def2] at e1 s1 e2
    change |_| ≤ _+48*B true A at e1 s1
    change |_| ≤ _+48*B false A at e2
    have e1 := abs_le.1 e1
    have e2 := abs_le.1 e2
    have h1 := abs_lt.1 h1
    have d1 := def1 true
    have d2 := def1 false
    have o1 : o true n = 2*(conj (v n)*ω n).re+‖ω n‖^2/√n := by simp [o]
    have o2 : o false n = 0 := by simp [o]
    obtain ⟨q1, q2⟩ := q n
    have small : (time n*Pencil.opNorm (nearby d (v n) (ω n) n A)⁻¹)^2 ≤ time n^(-(1/4):ℝ) := by
      have := op _ (Real.rpow_nonneg T0n.le (-(1/4))) fun j => (p1 j).2.le
      simpa [nearby, z] using this
    have weak := small.trans (Real.rpow_le_rpow_of_exponent_le (power_one (1/16) n)
      (by norm_num : -(1/4:ℝ) ≤ -(1/48)))
    refine hA ⟨⟨by simpa [nearby, z] using det, ?_, ?_, weak⟩, small⟩
    · rw [f1, f2, n2, m2]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · rw [f1, n4]; exact s1.trans (by linarith)
  have δ0 : 0 ≤ E n/time n+E n/time n := add_nonneg inp.small.1 inp.small.1
  have rr : E n/time n+E n/time n ≤ time n^(-(1-1/32):ℝ) := by
    rw [Real.rpow_neg (T0 n).le, ← one_div, le_div_iff₀' (Real.rpow_pos_of_pos (T0 n) _)]; exact lr
  have T1 : 1 ≤ time n := le_max_left _ _
  have up (x : ℝ) (h : x ≤ -(5/32)) : time n^x ≤ time n^(-(5/32):ℝ) := Real.rpow_le_rpow_of_exponent_le T1 h
  have cr (C : ℝ) : C*(E n/time n+E n/time n) ≤ |C| * time n^(-(5/32):ℝ) :=
    mul_le_mul (le_abs_self C) (rr.trans (up _ (by norm_num))) δ0 (abs_nonneg _)
  calc P.real {A | ¬ GoodQuarter d δ (u n) (v n) (ω n) n A} ≤ P.real E₁+P.real E₂+P.real E₃+P.real E₄+P.real E₅ := by
        refine (measureReal_mono sub).trans ?_
        have a1 := measureReal_union_le (μ := P) (E₁ ∪ E₂ ∪ E₃ ∪ E₄) E₅
        have a2 := measureReal_union_le (μ := P) (E₁ ∪ E₂ ∪ E₃) E₄
        have a3 := measureReal_union_le (μ := P) (E₁ ∪ E₂) E₃
        have a4 := measureReal_union_le (μ := P) E₁ E₂
        linarith
    _ ≤ (|C₁|+|C₂|+|C₃|+2)*time n^(-(5/32):ℝ) := by
        have b1 := b1.trans (up _ (by norm_num))
        have b2 := b2.trans (up _ (by norm_num))
        have := c1.trans (cr _)
        have := c2.trans (cr _)
        have := c3.trans (cr _)
        linarith
    _ = (|C₁|+|C₂|+|C₃|+2)*time n^(-(1/32):ℝ)*time n^(-(1/8):ℝ) := by
        rw [mul_assoc, ← Real.rpow_add (T0 n)]; norm_num
    _ ≤ _ := mul_le_of_le_one_left (by positivity) l1

/-- **The one-shift estimate along a sequence.** -/
theorem good_sequence {d : ℝ≥0} (hd : 1 < (d:ℝ)) {u v : ℕ → ℂ} (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1) {ρ δ : ℝ} (hδ : 0 < δ)
    {ω : ℕ → ℂ} (hω : ∀ n, ‖ω n‖ ≤ ρ) :
    ∀ᶠ n in atTop, (tiltedLaw d time n).real {A | ¬ Good d δ (u n) (v n) (ω n) n A} ≤ time n^(-(1/8):ℝ) := by
  filter_upwards [good_sequence_quarter hd hu hv hδ hω] with n hn
  refine le_trans ?_ hn
  exact measureReal_mono fun _ h q => h q.1

/-- **The entrance law for nearly equal shifts, uniformly in a disk.** -/
theorem good_uniform_quarter {d : ℝ≥0} (hd : 1 < (d:ℝ)) {u v : ℕ → ℂ} (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1) {ρ δ : ℝ} (hρ : 0 ≤ ρ)
    (hδ : 0 < δ) : ∀ᶠ n in atTop, ∀ w ∈ closedBall (0:ℂ) ρ,
      (tiltedLaw d time n).real {A | ¬ GoodQuarter d δ (u n) (v n) w n A} ≤ time n^(-(1/8):ℝ) := by
  classical
  let bad n w := w ∈ closedBall (0:ℂ) ρ ∧ ¬ (tiltedLaw d time n).real {A | ¬ GoodQuarter d δ (u n) (v n) w n A} ≤ time n^(-(1/8):ℝ)
  let ω n := if h : ∃ w, bad n w then h.choose else 0
  have hω n : ‖ω n‖ ≤ ρ := by
    by_cases h : ∃ w, bad n w
    · simp only [ω, h, dite_true]; exact mem_closedBall_zero_iff.1 h.choose_spec.1
    · simpa [ω, h] using hρ
  filter_upwards [good_sequence_quarter hd hu hv hδ hω] with n hn w hw
  by_contra c
  have h : ∃ w, bad n w := ⟨w, hw, c⟩
  exact h.choose_spec.2 (by simpa only [ω, h, dite_true] using hn)

/-- **The entrance law for nearly equal shifts, uniformly in a disk.** -/
theorem good_uniform {d : ℝ≥0} (hd : 1 < (d:ℝ)) {u v : ℕ → ℂ} (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1) {ρ δ : ℝ} (hρ : 0 ≤ ρ)
    (hδ : 0 < δ) : ∀ᶠ n in atTop, ∀ w ∈ closedBall (0:ℂ) ρ,
      (tiltedLaw d time n).real {A | ¬ Good d δ (u n) (v n) w n A} ≤ time n^(-(1/8):ℝ) := by
  filter_upwards [good_uniform_quarter hd hu hv hρ hδ] with n hn w hw
  refine le_trans ?_ (hn w hw)
  exact measureReal_mono fun _ h q => h q.1

end SparseEdge.Nearby
