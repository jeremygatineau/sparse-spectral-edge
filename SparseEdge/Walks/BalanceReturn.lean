module

public import SparseEdge.Walks.BalanceSite

@[expose] public section


/-! # Returns to the deleted vertex are rare

A closed walk at the vertex 0 contains a first return. This is the loop at 0 or a walk from the outgoing list through
the minor to the incoming list. Given the minor and the incoming list it is a linear form in the outgoing list, with a
second moment of order ν⁴ (`loop_second`). So the mean of |(Wʲ⁺¹)₀₀| below the cutoff is at most Qν² (`closed_mean`),
and every bounded multiple of a closed walk is negligible in the balance (`closed_small`). -/
noncomputable section
open MeasureTheory Matrix Finset Real
open scoped NNReal
namespace SparseEdge.MicroLaw.Balance.Site
open Drift Signed Signed.NoisyClose SingularValues Green Green.Micro Resolvent Walks Walks.Passage
open Balance.Site.Data (listDeg listDeg_nonneg)
variable {Γ : Type*} [Fintype Γ] {n : ℕ} (S : Site Γ n)

/-- The second moment of a linear form in the loop and the outgoing list. -/
lemma lin_loop (c : ℝ) (a : Fin n → ℝ) :
    ∫ x : Bool × (Fin n → Bool), (centerBit S.d S.p x.1/√S.d*c+∑ l, S.list x.2 l*a l)^2 ∂Green.Micro.fresh n S.p ≤
      S.ν^4*(c^2+∑ l, a l^2) := by
  have r : 1 ≤ √S.d := one_le_sqrt.2 S.deg.le
  have r0 : 0 < √S.d := by linarith
  have e (x : Bool × (Fin n → Bool)) : (centerBit S.d S.p x.1/√S.d*c+∑ l, S.list x.2 l*a l)^2 =
      ‖withLoop S.d S.p c (fun l => (a l:ℂ)) x‖^2/S.d := by
    have : withLoop S.d S.p c (fun l => (a l:ℂ)) x =
        ((centerBit S.d S.p x.1*c+∑ l, coord S.d S.p l x.2*a l : ℝ) : ℂ) := by
      simp [withLoop]
    have root (N : ℝ) : N^2/S.d = (N/√S.d)^2 := by rw [div_pow, sq_sqrt S.dp.le]
    rw [this, Complex.norm_real, Real.norm_eq_abs, sq_abs, root]
    congr 1
    simp only [list, Green.Micro.coord]
    rw [add_div, sum_div]
    congr 1
    · ring
    · exact sum_congr rfl fun l _ => by ring
  simp only [e]
  mean_simp [withLoop_second]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  obtain ⟨v0, v, -⟩ := S.var_le
  refine (div_le_self (by positivity) S.deg.le).trans ?_
  gcongr

/-- The first return, given the minor and the incoming list. -/
lemma loop_mean {b : Sample n} (h : S.Good b) {y : Fin n → Bool} (hy : S.Short y) (i : ℕ) :
    ∫ x : Bool × (Fin n → Bool), |hit (centerBit S.d S.p x.1/√S.d) (S.list x.2) (S.W b) (S.list y) i|
      ∂Green.Micro.fresh n S.p ≤ S.ν^2*S.deg1^(i+1) := by
  have q1 := S.deg1_one
  have p := S.νp
  have q0 : 0 < S.deg1 := by linarith
  have B := S.sums_good h
  -- it suffices to bound the second moment
  suffices s : ∫ x : Bool × (Fin n → Bool), hit (centerBit S.d S.p x.1/√S.d) (S.list x.2) (S.W b) (S.list y) i^2
      ∂Green.Micro.fresh n S.p ≤ (S.ν^2*S.deg1^(i+1))^2 by
    have t0 : 0 < S.ν^2*S.deg1^(i+1) := by positivity
    generalize S.ν^2*S.deg1^(i+1) = t at *
    have pt (x : Bool × (Fin n → Bool)) : |hit (centerBit S.d S.p x.1/√S.d) (S.list x.2) (S.W b) (S.list y) i| ≤
        hit (centerBit S.d S.p x.1/√S.d) (S.list x.2) (S.W b) (S.list y) i^2/(2*t)+t/2 := by
      generalize hit _ _ _ _ i = f
      rw [← sub_nonneg, show f^2/(2*t)+t/2-|f| = (|f|-t)^2/(2*t) by rw [← sq_abs f]; field_simp; ring]
      positivity
    integrate pt
    calc _ ≤ t^2/(2*t)+t/2 := by gcongr
      _ = t := by field_simp; ring
  cases i with
  | zero =>
    have := S.lin_loop 1 fun _ => 0
    simp only [mul_one, mul_zero, sum_const_zero, add_zero, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at this
    simp only [hit]
    refine this.trans ?_
    calc S.ν^4 ≤ S.ν^4*S.deg1^2 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ q1)
      _ = _ := by ring
  | succ i =>
    let a (l : Fin n) := (S.list y ᵥ* (S.W b)ᵀ^i) l
    have e (x : Bool × (Fin n → Bool)) : hit (centerBit S.d S.p x.1/√S.d) (S.list x.2) (S.W b) (S.list y) (i+1) =
        centerBit S.d S.p x.1/√S.d*0+∑ l, S.list x.2 l*a l := by
      simp only [hit, a, vecMul, dotProduct, ← transpose_pow, transpose_apply, sum_mul, mul_sum, mul_zero, zero_add]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    simp only [e]
    refine (S.lin_loop 0 a).trans ?_
    have T := B.transpose.pow q0.le i
    have l1 : ∑ l, |S.list y l| ≤ S.deg1 := (S.list_sum n.le_succ y).1.trans (by
      have : listDeg y ≤ S.l := hy
      unfold deg1; linarith)
    have a1 (l) : |a l| ≤ S.deg1^i := (T.vecMul_le zero_le_one (fun l => (S.W_le _).2) l).trans_eq (one_mul _)
    have a2 : ∑ l, |a l| ≤ S.deg1*S.deg1^i := T.vecMul_sum (by positivity) l1
    calc _ = S.ν^4*∑ l, |a l| *|a l| := by simp [← sq]
      _ ≤ S.ν^4*∑ l, S.deg1^i*|a l| := by gcongr with l; exact a1 l
      _ ≤ S.ν^4*(S.deg1^i*(S.deg1*S.deg1^i)) := by rw [← mul_sum]; gcongr
      _ = S.ν^4*(S.deg1^(2*i+1)*1) := by ring
      _ ≤ S.ν^4*(S.deg1^(2*i+1)*S.deg1^3) := by gcongr; exact one_le_pow₀ q1
      _ = _ := by ring

variable {S} {k : ℕ} {Q : ℝ}

/-- **Closed walks below the cutoff.** -/
lemma Walk.closed_mean (H : S.Walk k Q) {j : ℕ} (hj : j ≤ k) :
    ∫ w, S.vertex.g w*|(S.W w^(j+1)) 0 0| ∂S.law ≤ Q*S.ν^2 := by
  classical
  have q1 := S.deg1_one
  have q0 : 0 < S.deg1 := by linarith
  have p := S.νp
  have g01 (w) : S.vertex.g w = 0 ∨ S.vertex.g w = 1 := (ite_eq_or_eq _ _ _).symm
  have pt (w : Sample (n+1)) : S.vertex.g w*|(S.W w^(j+1)) 0 0| ≤
      S.deg1^j*∑ i ∈ range (j+1), S.vertex.g w*|loop (S.W w) i| := by
    rcases g01 w with g|g
    · simp [g]
    · simp only [g, one_mul]; exact closed_le q1 (S.sums_of_gate g) j
  have one (i : ℕ) : ∫ w, S.vertex.g w*|loop (S.W w) i| ∂S.law ≤ S.ν^2*S.deg1^(i+1) := by
    refine (S.split fun b y x => S.gate b y x*|hit (centerBit S.d S.p x.1/√S.d) (S.list x.2) (S.W b) (S.list y) i|)
      |>.trans_le ?_
    refine (FiniteMean.mono (g := fun _ => S.ν^2*S.deg1^(i+1)) fun b =>
      (FiniteMean.mono (g := fun _ => S.ν^2*S.deg1^(i+1)) fun y => ?_).trans_eq (FiniteMean.const _)).trans_eq
        (FiniteMean.const _)
    by_cases h : S.Good b ∧ S.Short y
    · refine (FiniteMean.mono fun x => mul_le_of_le_one_left (abs_nonneg _) (S.gate_le b y x).2.1).trans ?_
      exact S.loop_mean h.1 h.2 i
    · have g0 (x) : S.gate b y x = 0 := ite_eq_right fun q => h ⟨q.1, q.2.1⟩
      simp only [g0, zero_mul, integral_zero]; positivity
  integrate pt
  calc _ ≤ S.deg1^j*∑ i ∈ range (j+1), S.ν^2*S.deg1^(j+1) := by
        gcongr with i hi
        refine (one i).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ q1 ?_) (by positivity))
        exact Nat.succ_le_succ (Nat.lt_succ_iff.1 (mem_range.1 hi))
    _ = ((j:ℝ)+1)*S.deg1^(2*j+1)*S.ν^2 := by simp; ring
    _ ≤ ((j:ℝ)+1)*S.deg1^(2*k+2)*S.ν^2 := by
        have := pow_le_pow_right₀ q1 (show 2*j+1 ≤ 2*k+2 by omega)
        gcongr
    _ ≤ _ := by gcongr; exact H.bounds.2.2.2 j hj

/-- **Returns do not enter the balance.** -/
lemma Walk.closed_small (H : S.Walk k Q) (I : S.Inputs) {j : ℕ} (hj : j ≤ k) {f : Sample (n+1) → ℝ} {A : ℝ} (A0 : 0 ≤ A)
    (hf : ∀ w, S.vertex.g w = 1 → |f w| ≤ A) :
    Small S.law S.vertex S.T (fun w => f w*(S.W w^(j+1)) 0 0) (A*(Q*S.ν^2)) := fun F L hF => by
  have L0 := hF.nonneg
  have g0 (w) : 0 ≤ S.vertex.g w := by rcases I.bounds.g01 w with g|g <;> rw [g]; exact zero_le_one
  refine (I.bounds.ex_le hF.val (u := fun w => A*(S.vertex.g w*|(S.W w^(j+1)) 0 0|))
    (fun w => mul_nonneg A0 (mul_nonneg (g0 w) (abs_nonneg _))) fun w g => ?_).trans ?_
  · rw [g, one_mul]; exact Size.mul (hf w g) le_rfl
  · rw [integral_const_mul]
    gcongr
    exact H.closed_mean hj

end SparseEdge.MicroLaw.Balance.Site
