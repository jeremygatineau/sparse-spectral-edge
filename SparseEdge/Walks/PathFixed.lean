module

public import SparseEdge.Walks.PathWalkVisit

@[expose] public section


/-! # Individual coefficients against one common minor test

For a path of length j+1 subtract two successive prefixes. Only the
path factor changes. For a walk use the step of the first-visit sum.
-/
open MeasureTheory Finset Real
noncomputable section
namespace SparseEdge.Walks.PathPolynomial

/-- The coefficient of degree j+1 with the normalization of size N. -/
def pathTerm (d : ℝ) (p : unitInterval) (N j : ℕ) {m : ℕ} (w : Sample m) :=
  PathCoupling.scale d N j * simpleTotal p (j+1) w

/-- The walk counterpart, allowing returns, with the same normalization. -/
def walkTerm (d : ℝ) (p : unitInterval) (N j : ℕ) {m : ℕ} (w : Sample m) :=
  √N*(total (centered p w^(j+1))/(N*d^(j+1)))

lemma walkTerm_eq (d : ℝ) (p : unitInterval) (N j : ℕ) {m : ℕ} (w : Sample m) :
    walkTerm d p N j w =
      MicroLaw.Balance.Site.walkSum d p (j+1) N w - MicroLaw.Balance.Site.walkSum d p j N w := by
  rw [walkTerm,MicroLaw.Balance.Site.walkSum,MicroLaw.Balance.Site.walkSum,sum_range_succ]
  ring

lemma series_diff (p r : ℝ) (j : ℕ) {m : ℕ} (w : Sample m) :
    series p r (j+1) allPaths w - series p r j allPaths w =
      r^(j+1)*simpleTotal p (j+1) w := by
  simp [series,sum_range_succ,paths,allPaths,simpleTotal]

lemma pathTerm_eq (d : ℝ) (p : unitInterval) (N j : ℕ) {m : ℕ} (w : Sample m) :
    pathTerm d p N j w =
      (√N / (N:ℝ)) * (series p (1/d) (j+1) allPaths w - series p (1/d) j allPaths w) := by
  rw [pathTerm,PathCoupling.scale,series_diff,div_pow]; ring

lemma walkVar_succ (d : ℝ) (j : ℕ) : walkVar d (j+1) = 1/d*(1+walkVar d j) := by
  rw [walkVar,walkVar,sum_range_succ',mul_add,mul_sum]
  simp only [zero_add,pow_one,mul_one,pow_succ' _ (_+1)]
  ring

end SparseEdge.Walks.PathPolynomial

namespace SparseEdge.MicroLaw.Balance.Site
open Drift Signed Signed.NoisyClose Green Green.Micro Walks Walks.PathPolynomial
variable {Γ : Type*} [Fintype Γ] {n k j : ℕ} {S : Site Γ n} {Q : ℝ}

lemma avg_prefix (H : S.Ready) (h : S.PathArg 1) (α : Idx Γ) (j : ℕ) :
    Small S.law S.vertex S.T
      (fun w => S.pathAvg α 1 j (cutBits 0 w) - (1+walkVar S.d j)*S.vertex.B α w)
      (j*(16*S.M^6*(S.ν/S.T))) := by
  obtain ⟨p,m,d1,dm,r,s⟩ := S.facts
  have t := S.Tp
  induction j with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    refine H.small_of_le le_rfl fun w _ => ?_
    change |S.pathAvg α 1 0 (cutBits 0 w) - (1+walkVar S.d 0)*S.tr α (cutBits 0 w)| ≤ _
    simp [pathAvg, J, endpoint, series, walkVar, S.tr_sum, S.size_inv, mul_comm]
  | succ j ih =>
    have u : |1/(S.d:ℝ)| ≤ 1 := by
      rw [abs_of_pos (by positivity)]; exact div_le_one_of_le₀ d1 S.dp.le
    refine ((avg_return H h α j).add (ih.smul u)).congr ?_ (by push_cast; exact le_of_eq (by ring))
    intro w _
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,walkVar_succ]
    ring

lemma hit_prefix (H : S.Ready) (h : S.PathArg 1) (α : Idx Γ) (j : ℕ) :
    Small S.law S.vertex S.T
      (fun w => (S.vertex.C α w-S.vertex.B α w)*S.hitSum 1 j w - walkVar S.d j*S.vertex.B α w)
      (j*(20*S.M^6*(S.ν/S.T))) := by
  obtain ⟨p,m,d1,dm,r,s⟩ := S.facts
  have t := S.Tp
  cases j with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact H.small_of_le le_rfl fun w _ => by simp [hitSum,series,walkVar]
  | succ j =>
    have u : |1/(S.d:ℝ)| ≤ 1 := by
      rw [abs_of_pos (by positivity)]; exact div_le_one_of_le₀ d1 S.dp.le
    refine ((hit_projection h α j).add ((avg_prefix H h α j).smul u)).congr ?_ ?_
    · intro w _
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,walkVar_succ]
      ring
    · push_cast
      have b : 3*S.M^2*(S.ν/S.T) ≤ 20*S.M^6*(S.ν/S.T) := by scale
      linarith [show 0 ≤ (j:ℝ)*S.M^6*(S.ν/S.T) by positivity]

lemma pathTerm_increment (S : Site Γ n) (j : ℕ) (w : Sample (n+1)) :
    pathTerm S.d S.p (n+1) j w - pathTerm S.d S.p (n+1) j (cutBits 0 w) =
      S.ν^2*(S.hitSum 1 (j+1) w-S.hitSum 1 j w) := by
  have p := S.νp
  rw [pathTerm_eq, pathTerm_eq, show ((n+1:ℕ):ℝ) = size n from rfl, S.root_size, S.size_inv]
  unfold hitSum
  field_simp; ring

lemma pathTerm_match (H : S.Ready) (h : S.PathArg 1) (hj : (j:ℝ)+1 ≤ S.M) :
    S.Matches (fun w => pathTerm S.d S.p (n+1) j w-pathTerm S.d S.p (n+1) j (cutBits 0 w))
      ((1/S.d)^(j+1)) := by
  intro α
  obtain ⟨p,m,d1,dm,r,s⟩ := S.facts
  have t := S.Tp
  refine (((hit_prefix H h α (j+1)).sub (hit_prefix H h α j)).smul
    (c := S.ν^2) (abs_of_pos (by positivity)).le).congr ?_ ?_
  · intro w _
    dsimp only
    rw [S.pathTerm_increment]
    simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,walkVar,sum_range_succ]
    ring
  · push_cast
    have b : S.ν^2*(2*S.M*(20*S.M^6*(S.ν/S.T))) ≤ S.M^9*(S.ν^3/S.T) := by scale
    rw [← add_mul]
    exact le_trans (by gcongr; linarith) b

lemma walkTerm_value (S : Site Γ n) (j : ℕ) {m : ℕ} (w : Sample m) :
    walkTerm S.d S.p (n+1) j w = S.ν^2*Walks.total (S.W w^(j+1)) := by
  rw [walkTerm_eq,S.walkSum_eq,S.walkSum_eq,sum_range_succ]; ring

lemma walkTerm_increment (S : Site Γ n) (j : ℕ) (w : Sample (n+1)) :
    walkTerm S.d S.p (n+1) j w-walkTerm S.d S.p (n+1) j (cutBits 0 w) =
      S.ν^2*∑ a ∈ antidiagonal (j+1), S.arr (cutBits 0 w) (low 0 w) a.1*∑ v, (S.W w^a.2) 0 v := by
  rw [S.walkTerm_value,S.walkTerm_value,← mul_sub,Passage.total_pow,S.minor_eq,S.arrive_split,add_sub_cancel_left]

lemma walkTerm_match (H : S.Ready) (I : S.bare.Inputs) (W : S.WalkRoom k Q) (hj : j < k) :
    S.Matches (fun w => walkTerm S.d S.p (n+1) j w-walkTerm S.d S.p (n+1) j (cutBits 0 w))
      ((1/S.d)^(j+1)) := by
  intro α
  obtain ⟨p,m,d1,dm,r,s⟩ := S.facts
  have t := S.Tp
  obtain ⟨q1,qm,_⟩ := W.bounds
  refine ((W.step_paired H I α hj).smul (c := S.ν^2) (abs_of_pos (by positivity)).le).congr ?_ ?_
  · intro w _
    dsimp only
    rw [S.walkTerm_increment]
    simp only [Pi.smul_apply,smul_eq_mul]; ring
  · grw [qm]; scale

end SparseEdge.MicroLaw.Balance.Site
