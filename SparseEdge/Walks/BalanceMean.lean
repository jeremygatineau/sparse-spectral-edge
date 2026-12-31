module

public import SparseEdge.Walks.BalanceReturn

@[expose] public section


/-! # The conditional means with the arriving walks

Fix a good minor. The walks which arrive at the vertex after i+1 steps are a linear form in the incoming list, with
the numbers E(l) of walks of length i that end at l as coefficients. The form C is quadratic in the same list. By the
skewness of the bits

    E[C·arrive(i+1) | minor] = (1/d)·avg_i + O(M Q ν/T),   avg_i = ν⁴ ∑ₗ E(l) Xₗ,

where X is the diagonal of the resolvent of the minor (`arr_mean`, `arr_small`). The mean of the bits enters through
the Ward identity for the constant list. The products with an odd number of centered lists have mean zero
(`arr_trace_small`, `lea_small`). -/
noncomputable section
open MeasureTheory Matrix Finset Real
open scoped NNReal
namespace SparseEdge.MicroLaw.Balance.Site
open Drift Signed Signed.NoisyClose SingularValues Green Green.Micro Resolvent Walks Walks.Passage
open Balance.Site.Data (listDeg listDeg_nonneg)
variable {Γ : Type*} [Fintype Γ] {n : ℕ} (S : Site Γ n)

/-- The average over the vertices of the number of walks which end there and the diagonal of the resolvent. -/
def avg (α : Idx Γ) (i : ℕ) {m : ℕ} (b : Sample m) : ℝ := (∑ l, ending (S.W b) i l*S.diag α b l)/size n

/-- A linear form of a list, in both normalizations. -/
lemma list_lin (y : Fin n → Bool) (a : Fin n → ℝ) :
    ∑ l, a l*S.list y l = Green.Micro.lin S.d S.p (fun l => a l/√S.d) y := by
  simp only [list, Green.Micro.lin, Green.Micro.coord]
  exact sum_congr rfl fun l _ => by ring

/-- The weakest of the last errors. -/
lemma rest : S.ν^16 ≤ S.M*(S.ν/S.T) := by
  obtain ⟨p, m, d1, dm, r, s⟩ := S.facts
  scale

variable {S} {k : ℕ} {Q : ℝ} {b : Sample n}

/-- The bound for the average at a good minor. -/
lemma avg_le (h : S.Good b) (α : Idx Γ) (i : ℕ) : |S.avg α i b| ≤ S.deg1^i*(10*S.ν) := by
  have q0 : 0 ≤ S.deg1 := by linarith [S.deg1_one]
  have s := size_pos n
  have dn (l) : 0 ≤ S.diag α b l := S.diag_nonneg α b (.inl l)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (S.big_tr h.1 α).2 (by positivity))
  rw [avg, abs_div, abs_of_pos s, S.tr_sum, ← mul_div_assoc, mul_sum]
  gcongr
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
  rw [abs_mul, abs_of_nonneg (dn l)]
  exact mul_le_mul_of_nonneg_right (ending_le q0 (S.sums_good h) i l) (dn l)

/-- **The conditional mean of C with the arriving walks.** -/
theorem arr_mean (h : S.Good b) (α : Idx Γ) (i : ℕ) :
    |(∫ y, S.c α b y*S.arr b y (i+1) ∂bitLaw (Fin n) S.p)-S.avg α i b/S.d| ≤ S.deg1^i*(S.M*(S.ν/S.T)) := by
  obtain ⟨p, m, d1, dm, r, s⟩ := S.facts
  have t := S.Tp; have dp := S.dp; have dM := S.M_large.2.1
  have q0 : 0 < S.deg1 := by linarith [S.deg1_one]
  have rd : 1 ≤ √S.d := one_le_sqrt.2 d1
  have r0 : 0 < √S.d := by linarith
  have r2 : √S.d*√S.d = S.d := mul_self_sqrt dp.le
  obtain ⟨S0, S1⟩ := S.line_le α b Sum.inl_injective
  obtain ⟨a0, a1, -⟩ := S.α_err
  obtain ⟨M0, M1⟩ := S.μ_le
  let E (l : Fin n) := ending (S.W b) i l
  have hE (l) : |E l| ≤ S.deg1^i := ending_le q0.le (S.sums_good h) i l
  let f (l : Fin n) := ∑ j, (S.K α b Sum.inl l j+S.K α b Sum.inl j l)
  have e : ∫ y, S.c α b y*S.arr b y (i+1) ∂bitLaw (Fin n) S.p =
      bitVar S.d S.p*∑ l, E l/√S.d*slopes S.d S.p S.μ (S.K α b Sum.inl) l := by
    refine (congrArg (integral _) (funext fun y => ?_)).trans
      (shiftForm_lin S.d S.p S.μ (S.η α) (S.K α b Sum.inl) fun l => E l/√S.d)
    rw [mul_comm]; congr 1
    exact S.list_lin y E
  have q : (∫ y, S.c α b y*S.arr b y (i+1) ∂bitLaw (Fin n) S.p)-S.avg α i b/S.d =
      (S.α*bitSlope S.d S.p-1/√S.d)/√S.d*S.avg α i b+S.α*S.ν^4*(S.μ*((∑ l, E l*f l)/√S.d)) := by
    have a : ∑ l, E l/√S.d*slopes S.d S.p S.μ (S.K α b Sum.inl) l =
        bitSlope S.d S.p/√S.d*(S.avg α i b/S.ν^4)+S.μ*((∑ l, E l*f l)/√S.d) := by
      have : S.avg α i b/S.ν^4 = ∑ l, E l*S.K α b Sum.inl l l := by
        rw [avg, S.size_inv]; field_simp; rfl
      rw [this, sum_div, mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun l _ => by simp only [slopes, f]; ring
    rw [e, a, S.var, sub_div, div_div, r2]
    field_simp; ring
  -- the term with the mean of the bits
  have R : |∑ l, E l*f l| ≤ S.deg1^i*(4/(S.T*S.ν^7)) := by
    have A : ∑ l, E l^2 ≤ (S.deg1^i)^2/S.ν^4 := by
      calc _ ≤ ∑ _ : Fin n, (S.deg1^i)^2 := sum_le_sum fun l _ => sq_le_sq' (abs_le.1 (hE l)).1 (abs_le.1 (hE l)).2
        _ = n*(S.deg1^i)^2 := by simp
        _ ≤ size n*(S.deg1^i)^2 := by gcongr; exact le_size n
        _ = _ := by rw [S.size_inv]; ring
    have B : ∑ l, f l^2 ≤ 16/(S.T^2*S.ν^10) := by
      have c : S.η α*(∑ l, f l^2) ≤ 4*S.line α b Sum.inl :=
        imagBlock_constant (herm_isHermitian (S.Q α b)) (S.ηp α) Sum.inl_injective
      have l := (S.η_bounds α).2.1
      have : S.T*S.ν^3/2*∑ l, f l^2 ≤ 4*(2/(S.T*S.ν^7)) :=
        (mul_le_mul_of_nonneg_right l (by positivity)).trans (c.trans (by gcongr))
      rw [← le_div_iff₀' (by positivity)] at this
      exact this.trans_eq (by field_simp; norm_num)
    refine (abs_sum_mul A B).trans_eq ?_
    rw [show (S.deg1^i)^2/S.ν^4*(16/(S.T^2*S.ν^10)) = (S.deg1^i*(4/(S.T*S.ν^7)))^2 by field_simp; norm_num]
    exact sqrt_sq (by positivity)
  rw [q]
  size [S.slope.2.1, avg_le h α i, (abs_of_nonneg a0).trans_le a1, (abs_of_nonneg M0).trans_le M1, R]
  have w₁ : 8*(S.T*S.ν^2)*(10*S.ν) ≤ S.M*(S.ν/S.T)/2 := by scale
  have w₂ : 1*S.ν^4*(S.d*S.ν^4*(4/(S.T*S.ν^7))) ≤ S.M*(S.ν/S.T)/2 := by scale
  have D : 0 < S.deg1^i := by positivity
  calc _ ≤ 8*(S.T*S.ν^2)*(S.deg1^i*(10*S.ν))+1*S.ν^4*(S.d*S.ν^4*(S.deg1^i*(4/(S.T*S.ν^7)))) := by
        gcongr
        · exact div_le_self (by positivity) rd
        · exact div_le_self (by positivity) rd
    _ = S.deg1^i*(8*(S.T*S.ν^2)*(10*S.ν)+1*S.ν^4*(S.d*S.ν^4*(4/(S.T*S.ν^7)))) := by ring
    _ ≤ _ := by gcongr; linarith

/-! ### Crude bounds for all lists -/

namespace Walk
variable (H : S.Walk k Q)
include H

/-- Q is at most the size. -/
lemma Q_le : Q ≤ size n := by
  obtain ⟨p, m, d1, dm, r, s⟩ := S.facts
  have : S.M ≤ size n := by rw [S.size_inv]; scale
  exact H.bounds.2.1.trans this

/-- For all lists the first visits are at most a power of the size. -/
private lemma hit_crude {B : Matrix (Fin n) (Fin n) ℝ} (hB : Sums S.deg1 B) (y : Fin n → Bool) {i : ℕ} (hi : i ≤ k+1) :
    |hit 1 (fun _ => 1) B (S.list y) i| ≤ size n^2 := by
  have N := S.size_large
  have q0 : 0 ≤ S.deg1 := by linarith [S.deg1_one]
  cases i with
  | zero => simp only [hit, abs_one]; exact one_le_pow₀ (by linarith)
  | succ i =>
    calc _ ≤ ∑ l, |((fun _ => (1:ℝ)) ᵥ* B^i) l| *|S.list y l| :=
          (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun _ _ => abs_mul _ _)
      _ ≤ ∑ l, size n*|S.list y l| := by
          gcongr with l
          refine (((hB.pow q0 i).vecMul_le zero_le_one (fun _ => by simp) l).trans_eq (one_mul _)).trans ?_
          exact (H.bounds.2.2.1 i (by omega)).trans H.Q_le
      _ ≤ size n*size n := by
          rw [← mul_sum]; gcongr; exact (S.list_sum n.le_succ y).2.trans (le_size n)
      _ = _ := by ring

lemma arr_crude (h : S.Good b) (y : Fin n → Bool) {i : ℕ} (hi : i ≤ k+1) : |S.arr b y i| ≤ size n^2 :=
  H.hit_crude (S.sums_good h) y hi
lemma lea_crude (h : S.Good b) (y : Fin n → Bool) {i : ℕ} (hi : i ≤ k+1) : |S.lea b y i| ≤ size n^2 :=
  H.hit_crude (S.sums_good h).transpose y hi

omit H in
/-- A linear form of a list is centered. -/
lemma list_mean (a : Fin n → ℝ) : ∫ y, ∑ l, a l*S.list y l ∂bitLaw (Fin n) S.p = 0 := by
  simp only [S.list_lin]; exact Green.Micro.lin_mean _ _ _

variable (I : S.Inputs)
include I

/-- **C with the arriving walks**, as a statement about the gated means. -/
theorem arr_small (α : Idx Γ) {i : ℕ} (hi : i ≤ k) : Small S.law S.vertex S.T
    (fun w => S.vertex.C α w*S.arr (cutBits 0 w) (low 0 w) (i+1)-S.avg α i (cutBits 0 w)/S.d)
    ((Q+1)*(S.M*(S.ν/S.T))) := by
  obtain ⟨p, m, d1, dm, r, s⟩ := S.facts
  have t := S.Tp
  have N := S.size_large
  have M0 : 0 < S.M := by linarith
  obtain ⟨Q1, QM, q, -⟩ := H.bounds
  have E0 : 0 ≤ S.M*(S.ν/S.T) := by positivity
  refine S.small_of I (φ := fun b y _ => S.c α b y*S.arr b y (i+1)-S.avg α i b/S.d) (fun b h y x => ?_) α
    (A := Q*(S.M*(S.ν/S.T))) (B := 0) (by positivity) le_rfl (fun b h => ?_) ?_
  · have a : |S.avg α i b/S.d| ≤ size n := by
      rw [abs_div, abs_of_pos S.dp]
      refine (div_le_self (abs_nonneg _) d1).trans ((avg_le h α i).trans ?_)
      calc _ ≤ size n*1 := mul_le_mul ((q i (by omega)).trans H.Q_le) (by scale) (by positivity) (size_pos n).le
        _ = _ := mul_one _
    size [(S.crude h α y x).2.1, H.arr_crude h y (Nat.succ_le_succ hi), a]
    ladder N
  · have := arr_mean h α i
    mean_simp
    rw [zero_mul, add_zero]
    exact this.trans (mul_le_mul_of_nonneg_right (q i (by omega)) E0)
  · linarith [S.rest]

/-- The trace of the minor is not correlated with the arriving walks. -/
theorem arr_trace_small (α : Idx Γ) {i : ℕ} (hi : i ≤ k) : Small S.law S.vertex S.T
    (fun w => S.vertex.B α w*S.arr (cutBits 0 w) (low 0 w) (i+1)) (S.M*(S.ν/S.T)) := by
  have N := S.size_large
  refine S.small_of I (φ := fun b y _ => S.tr α b*S.arr b y (i+1)) (fun b h y x => ?_) α (A := 0) (B := 0) le_rfl le_rfl
    (fun b h => ?_) (by linarith [S.rest])
  · size [(S.crude h α y x).2.2.1, H.arr_crude h y (Nat.succ_le_succ hi)]
    ladder N
  · have z : ∫ y, S.arr b y (i+1) ∂bitLaw (Fin n) S.p = 0 := list_mean _
    mean_simp [z]
    simp

/-- The leaving walks are not correlated with anything which depends on the minor and on the incoming list. -/
theorem lea_small (α : Idx Γ) {i j : ℕ} (hi : i ≤ k) (hj : j ≤ k) : Small S.law S.vertex S.T
    (fun w => S.arr (cutBits 0 w) (low 0 w) i*S.lea (cutBits 0 w) (out 0 w).2 (j+1)*(S.vertex.C α w-S.vertex.B α w))
    (S.M*(S.ν/S.T)) := by
  have N := S.size_large
  refine S.small_of I (φ := fun b y x => S.arr b y i*S.lea b x.2 (j+1)*(S.c α b y-S.tr α b)) (fun b h y x => ?_) α
    (A := 0) (B := 0) le_rfl le_rfl (fun b h => ?_) (by linarith [S.rest])
  · size [(S.crude h α y x).2.2.1, (S.crude h α y x).2.1, H.arr_crude h y (hi.trans k.le_succ),
      H.lea_crude h x.2 (Nat.succ_le_succ hj)]
    ladder N
  · have z : ∫ y, S.lea b y (j+1) ∂bitLaw (Fin n) S.p = 0 := list_mean _
    mean_simp [S.fresh_snd fun y => S.lea b y (j+1), z]
    simp

end Walk
end SparseEdge.MicroLaw.Balance.Site
