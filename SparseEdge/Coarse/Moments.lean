module

public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import SparseEdge.Coarse.Inputs
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # moments of the two inputs of one vertex

Let `X = Im Gₖₖ` be the resolvent entry of a vertex `k`, and `b = η + E X` (`sizeMean`, `rootMean`). Given
the edges between the other vertices, the inputs `U` and `V` of `k` have the mean `B = η + (∑ X'ⱼ)/(n+1)`,
where `X'ⱼ` are the resolvent entries of the others. For `η ≥ (n+1)^{-1/24}` this mean is close to `b`:

* the averages of `X'ⱼʳ` and of `Xⱼʳ` over the vertices differ by `O(1/((n+1) ηʳ))`, since deleting a vertex
  changes the resolvent entries by at most `2/η` in total (`minor_near`);
* the average of `Xⱼ` has variance at most `1/((n+1)η²)`, since the rows of the matrix are independent.

Hence `E(B-b)² ≤ 20 η²²` (`mean_square`), and with the exact conditional moments of `Coarse/Inputs`

  `E V ≈ b`,  `E UV ≈ b²`,  `E V² ≈ b² + E X²/d`,  `E UV² ≈ b E V²`

(`lower_mean`, `product_mean`, `square_mean`, `mixed_mean`). All means are taken over the finite space of
matrices with `n+1` vertices. -/
noncomputable section
namespace SparseEdge.Green
open SingularValues MeasureTheory ProbabilityTheory Real Finset Resolvent
open scoped NNReal
variable {n : ℕ} {η : ℝ} {d : ℝ≥0}

/-! ### The size `b` and the range of the widths -/

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The width plus the mean of the normalized trace. -/
def sizeMean (M : BernoulliModel P d) (z : ℂ) (N : ℕ) (η : ℝ) :=
  η + ∫ ω, resolventMean (M.singular z) η N ω ∂P

lemma mean_pos (M : BernoulliModel P d) (z : ℂ) (N : ℕ) (he : 0 < η) : 0 < sizeMean M z N η :=
  add_pos_of_pos_of_nonneg he (integral_nonneg fun ω => resolventMean_nonneg _ he.le N ω)

/-- The width plus the mean of the resolvent entry at `k`. It does not depend on `k`. -/
def rootMean (k : Fin (n+1)) (d : ℝ≥0) (z : ℂ) (η : ℝ) : ℝ := η+∫ A, imagDiag η (shifted d z A) k ∂matrixLaw d (n+1)

lemma sizeMean_eq [IsProbabilityMeasure P] (M : BernoulliModel P d) (z : ℂ) (he : 0 < η) (k : Fin (n+1)) :
    sizeMean M z (n+1) η = rootMean k d z η := by
  rw [sizeMean, M.integral_resolventMean z he k, model_mean M fun A => imagDiag η (shifted d z A) k, rootMean]

end

/-- The range of the coarse law: `(n+1)^{-1/24} ≤ η ≤ 1` and `1 < d ≤ n+1`. -/
structure Coarse (d : ℝ≥0) (n : ℕ) (η : ℝ) : Prop where
  degree : 1 < (d:ℝ)
  size : (d:ℝ) ≤ (n:ℝ)+1
  pos : 0 < η
  unit : η ≤ 1
  power : 1/((n:ℝ)+1) ≤ η^24

/-- The average of the powers of the resolvent entries without the vertex `k`. -/
def minorMean (k : Fin (n+1)) (d : ℝ≥0) (z : ℂ) (η : ℝ) (r : ℕ) (A : Sample (n+1)) : ℝ :=
  (∑ j, imagDiag η (shifted d z (cutBits k A)) j^r)/((n:ℝ)+1)

namespace Coarse
variable (q : Coarse d n η) (z : ℂ) (k : Fin (n+1))
include q

/-- Negative powers of `η` are paid by the size of the matrix. -/
lemma rate (j : ℕ) (hj : j ≤ 24) : 1/η^j/((n:ℝ)+1) ≤ η^(24-j) := by
  have ep := q.pos
  rw [div_right_comm, pow_sub₀ _ ep.ne' hj, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right q.power (by positivity)

/-- The edge probability is `d/(n+1)`. -/
lemma edge : (edgeProb d (n+1) : ℝ) = d/((n:ℝ)+1) := by
  simp only [edgeProb, Nat.cast_add, Nat.cast_one]
  exact min_eq_left ((div_le_one (by positivity)).mpr q.size)

/-! ### Averages over the vertices -/

/-- The moments of the weights are averages over the other vertices. -/
lemma weight_sum (r : ℕ) (A) : (edgeProb d (n+1) : ℝ)*∑ j, inWeight d z η (cutBits k A) j^(r+1) =
    minorMean k d z η (r+1) A/(d:ℝ)^r := by
  have dp := zero_lt_one.trans q.degree
  simp only [inWeight, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, div_pow, ← sum_div, minorMean, q.edge]
  simp
  field_simp
  ring

lemma common_eq (A) : common k d z η A = η+minorMean k d z η 1 A := by
  have := q.weight_sum z k 0 A
  simp only [zero_add, pow_one, pow_zero, div_one] at this
  rw [common, this]

omit q in
/-- Deleting a vertex changes the averages by at most `3r/((n+1)ηʳ)`. -/
lemma minor_near_raw (ep : 0 < η) {r : ℕ} (hr : 1 ≤ r) (A) :
    |minorMean k d z η r A-(∑ i, imagDiag η (shifted d z A) i^r)/((n:ℝ)+1)| ≤ 3*r*(1/η^r/((n:ℝ)+1)) := by
  have r1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  set X := imagDiag η (shifted d z A)
  set Y := imagDiag η (shifted d z (cutBits k A))
  have h (i) : |X i| ≤ 1/η := (abs_of_nonneg (imagDiag_nonneg ep _ i)).trans_le (imagDiag_le ep _ i)
  have h' (j) : |Y j| ≤ 1/η := (abs_of_nonneg (imagDiag_nonneg ep _ j)).trans_le (imagDiag_le ep _ j)
  have change : ∑ j, |X (k.succAbove j)-Y j| ≤ 2/η := by
    refine (sum_le_sum fun j _ => ?_).trans
      (vertex_change k (shifted d z A) ep univ (u := Sum.inl) (v := Sum.inl) Sum.inl_injective Sum.inl_injective)
    rw [deleted_shifted]
    exact (congrArg abs (Complex.sub_im _ _).symm).trans_le (Complex.abs_im_le_norm _)
  have power (j) : |Y j^r-X (k.succAbove j)^r| ≤ r*(1/η)^(r-1)*|X (k.succAbove j)-Y j| := by
    have m := pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) (max_le (h' j) (h (k.succAbove j))) (r-1)
    refine (abs_pow_sub_pow_le _ _ _).trans ?_
    rw [abs_sub_comm (X _)]
    linear_combination (r*|Y j-X (k.succAbove j)|)*m
  rw [minorMean, ← sub_div, abs_div, abs_of_pos (by positivity : 0 < (n:ℝ)+1), Fin.sum_univ_succAbove _ k,
    show ∀ a b c : ℝ, a-(b+c) = (a-c)-b by intros; ring, ← sum_sub_distrib]
  refine le_trans (div_le_div_of_nonneg_right (?_ : _ ≤ 3*r*(1/η^r)) (by positivity)) ?_
  · size [power _, h k]
    rw [← mul_sum]
    grw [change]
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [Nat.add_sub_cancel_left, show ((1+s : ℕ):ℝ)*(1/η)^s*(2/η) = 2*(1+s : ℕ)*(1/η)^(1+s) by ring, one_div_pow]
    linear_combination (1/η^(1+s))*r1
  · rw [mul_div_assoc]

/-- Deleting a vertex changes the averages by at most `3r/((n+1)ηʳ)`. -/
lemma minor_near {r : ℕ} (hr : 1 ≤ r) (hr' : r ≤ 24) (A) :
    |minorMean k d z η r A-(∑ i, imagDiag η (shifted d z A) i^r)/((n:ℝ)+1)| ≤ 3*r*η^(24-r) := by
  exact (minor_near_raw z k q.pos hr A).trans (mul_le_mul_of_nonneg_left (q.rate r hr') (by positivity))

lemma minorMean_mem (r : ℕ) (A) : 0 ≤ minorMean k d z η r A ∧ minorMean k d z η r A ≤ 1/η^r := by
  have ep := q.pos
  have h (j) := imagDiag_nonneg ep (shifted d z (cutBits k A)) j
  refine ⟨div_nonneg (sum_nonneg fun j _ => pow_nonneg (h j) r) (by positivity), (div_le_iff₀ (by positivity)).2 ?_⟩
  refine (sum_le_card_nsmul univ _ _ fun j _ => pow_le_pow_left₀ (h j) (imagDiag_le ep _ j) r).trans ?_
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul, one_div_pow, mul_comm]
  gcongr
  linarith

omit q in
/-- The mean of the average is the moment of the entry at `k`. -/
lemma minor_mean_raw (ep : 0 < η) {r : ℕ} (hr : 1 ≤ r) :
    |∫ A, minorMean k d z η r A ∂matrixLaw d (n+1)-∫ A, imagDiag η (shifted d z A) k^r ∂matrixLaw d (n+1)| ≤
      3*r*(1/η^r/((n:ℝ)+1)) := by
  have h := vertex_average (relabel_law (edgeProb d (n+1))) (fun A i => imagDiag η (shifted d z A) i^r)
    (fun σ A i => by rw [shifted_relabel, imagDiag_submatrix _ _ _]) k
  push_cast at h
  rw [← h, ← FiniteMean.sub]
  integrate minor_near_raw z k ep hr
  exact le_rfl

/-- The mean of the average is the moment of the entry at `k`. -/
lemma minor_mean {r : ℕ} (hr : 1 ≤ r) (hr' : r ≤ 24) :
    |∫ A, minorMean k d z η r A ∂matrixLaw d (n+1)-∫ A, imagDiag η (shifted d z A) k^r ∂matrixLaw d (n+1)| ≤
      3*r*η^(24-r) := by
  exact (minor_mean_raw z k q.pos hr).trans (mul_le_mul_of_nonneg_left (q.rate r hr') (by positivity))

/-! ### The conditional mean is concentrated -/

/-- Trivial bounds for `b` and `B`. -/
lemma size_mem (A) : η ≤ rootMean k d z η ∧ rootMean k d z η ≤ 2/η ∧ 0 ≤ common k d z η A ∧ common k d z η A ≤ 2/η := by
  have ep := q.pos
  have one : 1 ≤ 1/η := (one_le_div ep).2 q.unit
  have m := q.minorMean_mem z k 1 A
  have x0 : 0 ≤ ∫ A, imagDiag η (shifted d z A) k ∂matrixLaw d (n+1) := integral_nonneg fun A => imagDiag_nonneg ep _ k
  have x1 : ∫ A, imagDiag η (shifted d z A) k ∂matrixLaw d (n+1) ≤ 1/η := by
    integrate fun A => imagDiag_le ep (shifted d z A) k
    exact le_rfl
  rw [pow_one] at m
  rw [q.common_eq, rootMean, show 2/η = 1/η+1/η by ring]
  exact ⟨by linarith, by linarith [q.unit], by linarith, by linarith [q.unit]⟩

/-- The mean of `B` is close to `b`. -/
lemma bias : |∫ A, common k d z η A ∂matrixLaw d (n+1)-rootMean k d z η| ≤ 3*η^23 := by
  have h := q.minor_mean z k le_rfl (by decide)
  simp only [pow_one, Nat.cast_one, mul_one] at h
  simp only [q.common_eq]
  mean_simp
  rwa [rootMean, add_sub_add_left_eq_sub]

/-- The trace has a small variance, since the rows are independent. -/
lemma mean_square : ∫ A, (common k d z η A-rootMean k d z η)^2 ∂matrixLaw d (n+1) ≤ 20*η^22 := by
  have ep := q.pos
  let T := fun A : Sample (n+1) => (∑ i, imagDiag η (shifted d z A) i)/((n:ℝ)+1)
  set b := rootMean k d z η with hb
  have mean : ∫ A, T A ∂matrixLaw d (n+1) = b-η := by
    have h := vertex_average (relabel_law (edgeProb d (n+1))) (fun A => imagDiag η (shifted d z A))
      (fun σ A i => by rw [shifted_relabel, imagDiag_submatrix _ _ _]) k
    push_cast at h
    rw [h, hb, rootMean, add_sub_cancel_left]
  have var : ∫ A, (T A-(b-η))^2 ∂matrixLaw d (n+1) ≤ η^22 := by
    have h := variance_rows (P := matrixLaw d (n+1)) d z ep measurable_id _ Measure.map_id
    simp only [normTrace_diag ep, id] at h
    push_cast at h
    change variance T _ ≤ _ at h
    rw [variance_eq_integral (measurable_of_finite T).aemeasurable, mean] at h
    refine h.trans ((le_of_eq ?_).trans (q.rate 2 (by decide)))
    field_simp
  have small : (3*η^23)^2 ≤ 9*η^22 := by
    rw [mul_pow, ← pow_mul]
    have := pow_le_pow_of_le_one ep.le q.unit (show 22 ≤ 23*2 by decide)
    linarith
  integrate fun A => (show (common k d z η A-b)^2 ≤ 2*(T A-(b-η))^2+18*η^22 by
    have h := q.minor_near z k le_rfl (by decide) A
    simp only [pow_one, Nat.cast_one, mul_one] at h
    have h := (sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2).trans small
    rw [q.common_eq]
    change (minorMean k d z η 1 A-T A)^2 ≤ _ at h
    linarith only [h, sq_nonneg ((T A-(b-η))-(minorMean k d z η 1 A-T A))])
  linarith

/-- The fourth moment of `B`. -/
lemma mean_fourth : ∫ A, common k d z η A^4 ∂matrixLaw d (n+1) ≤ 1000*rootMean k d z η^4 := by
  have ep := q.pos
  set b := rootMean k d z η
  integrate fun A => (show common k d z η A^4 ≤ 8*b^4+32/η^2*(common k d z η A-b)^2 by
    obtain ⟨eb, cap, pos, top⟩ := q.size_mem z k A
    set B := common k d z η A
    have h := mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) (by linarith) : (B-b)^2 ≤ (2/η)^2) (sq_nonneg (B-b))
    have four : B^4 ≤ 8*(b^4+(B-b)^4) := by
      nlinarith only [sq_nonneg (b^2-(B-b)^2), sq_nonneg (b-(B-b)), sq_nonneg (b^2-b*(B-b)),
        sq_nonneg ((B-b)^2-b*(B-b)), sq_nonneg (b*(B-b))]
    linarith only [four, h, show 8*((B-b)^2*(2/η)^2) = 32/η^2*(B-b)^2 by ring])
  grw [q.mean_square z k]
  have : η^20 ≤ b^4 := (pow_le_pow_of_le_one ep.le q.unit (by decide)).trans
    (pow_le_pow_left₀ ep.le (q.size_mem z k fun _ _ => false).1 4)
  rw [show 32/η^2*(20*η^22) = 640*η^20 by field_simp; ring]
  linarith only [this, show 0 ≤ b^4 by positivity]

/-! ### Mixed moments -/

/-- `E V ≈ b`. -/
theorem lower_mean : |∫ A, lowerInput k d z η A ∂matrixLaw d (n+1)-rootMean k d z η| ≤ 3*η^23 :=
  lower_first.symm ▸ q.bias z k

/-- `E UV = E B² ≈ b²`. -/
theorem product_mean :
    |∫ A, upperInput k d z η A*lowerInput k d z η A ∂matrixLaw d (n+1)-rootMean k d z η^2| ≤ 32*η^22 := by
  have ep := q.pos
  set b := rootMean k d z η
  obtain ⟨eb, cap, -⟩ := q.size_mem z k fun _ _ => false
  have v0 : 0 ≤ ∫ A, (common k d z η A-b)^2 ∂matrixLaw d (n+1) := integral_nonneg fun _ => sq_nonneg _
  have e : ∫ A, common k d z η A^2 ∂matrixLaw d (n+1)-b^2 =
      ∫ A, (common k d z η A-b)^2 ∂matrixLaw d (n+1)+2*b*(∫ A, common k d z η A ∂matrixLaw d (n+1)-b) := by
    mean_simp [show ∀ B, (B-b)^2 = B^2-2*b*B+b^2 by intro B; ring]
    ring
  rw [upper_lower ep, e]
  size [q.bias z k, (abs_of_nonneg v0).trans_le (q.mean_square z k), (abs_of_pos (ep.trans_le eb)).trans_le cap]
  exact le_of_eq (by field_simp; norm_num)

/-- `E UV² ≈ b E V²`. -/
theorem mixed_mean :
    let V := lowerInput k d z η
    |∫ A, upperInput k d z η A*V A^2 ∂matrixLaw d (n+1)-rootMean k d z η*∫ A, V A^2 ∂matrixLaw d (n+1)| ≤
      20*η^22+∫ A, V A^4 ∂matrixLaw d (n+1) := by
  intro V
  set b := rootMean k d z η
  have h := upper_mul (k := k) (d := d) (z := z) q.pos fun x => x^2
  rw [h, ← integral_const_mul, ← FiniteMean.sub]
  integrate fun A => (show |common k d z η A*V A^2-b*V A^2| ≤ (common k d z η A-b)^2+V A^4 by
    rw [← sub_mul, abs_le]
    constructor <;> nlinarith only [sq_nonneg (common k d z η A-b+V A^2), sq_nonneg (common k d z η A-b-V A^2)])
  linarith only [q.mean_square z k]

/-- `E V² ≈ b² + E X²/d`: the variance of the list adds the mean square of a resolvent entry, divided by `d`. -/
theorem square_mean : |∫ A, lowerInput k d z η A^2 ∂matrixLaw d (n+1)-rootMean k d z η^2
    -1/(d:ℝ)*∫ A, imagDiag η (shifted d z A) k^2 ∂matrixLaw d (n+1)| ≤ 39*η^22 := by
  have ep := q.pos
  have dp := zero_lt_one.trans q.degree
  have small := q.rate 2 (by decide)
  set p := (edgeProb d (n+1)).val
  have p0 : |p| ≤ p := (abs_of_nonneg (edgeProb d (n+1)).2.1).le
  have cap : |∫ A, minorMean k d z η 2 A ∂matrixLaw d (n+1)| ≤ 1/η^2 := by
    integrate fun A => (abs_of_nonneg (q.minorMean_mem z k 2 A).1).trans_le (q.minorMean_mem z k 2 A).2
    exact le_rfl
  have a1 : |1/(d:ℝ)| ≤ 1 := by rw [abs_of_pos (by positivity)]; exact (div_le_one dp).2 q.degree.le
  have second : ∫ A, lowerInput k d z η A^2 ∂matrixLaw d (n+1) =
      ∫ A, upperInput k d z η A*lowerInput k d z η A ∂matrixLaw d (n+1)+
        (1-p)/d*∫ A, minorMean k d z η 2 A ∂matrixLaw d (n+1) := by
    rw [lower_second, upper_lower ep, mul_right_comm, ← integral_const_mul p]
    simp only [p, q.weight_sum z k 1, pow_one]
    mean_simp
    ring
  rw [second, show ∀ B b s x : ℝ, B+(1-p)/d*s-b-1/(d:ℝ)*x = (B-b)+1/(d:ℝ)*(s-x)-p/d*s by intros; ring]
  size [q.product_mean z k, a1, q.minor_mean z k one_le_two (by decide), cap]
  rw [show p/d*(1/η^2) = 1/η^2/((n:ℝ)+1) by simp only [p, q.edge]; field_simp]
  push_cast
  linarith only [small]

end Coarse
end SparseEdge.Green
