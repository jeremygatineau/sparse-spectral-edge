module

public import SparseEdge.Walks.PathFixed

@[expose] public section


/-! # The three types of terms in the graph statistic

For both fixed-length constructors, the natural index j denotes length
j+1. Each polynomial receives its own argument in the real unit interval.
The degree cap is needed only on the walk branch. -/
open MeasureTheory Finset Real
noncomputable section
namespace SparseEdge.Walks.PathPolynomial
open SingularValues

inductive Term where
  | polynomial
  | path (j : ℕ)
  | walk (j : ℕ)

/-- A bound needed only for terms of fixed length. -/
def Term.length : Term → ℕ
  | .polynomial => 0
  | .path j | .walk j => j+1

/-- Use the same ambient normalization on the full sample and the minor. -/
def Term.value (t : Term) (d x : ℝ) (p : unitInterval) (N : ℕ) {m : ℕ} (b : Sample m) : ℝ :=
  match t with
  | .polynomial => stat d x p N b
  | .path j => pathTerm d p N j b
  | .walk j => walkTerm d p N j b

def Term.sigma (t : Term) (d x : ℝ) : ℝ :=
  match t with
  | .polynomial => x/(d-x)
  | .path j | .walk j => (1/d)^(j+1)

lemma Term.value_relabel (t : Term) (d x : ℝ) (p : unitInterval) (N : ℕ) {m : ℕ}
    (σ : Equiv.Perm (Fin m)) (b : Sample m) :
    t.value d x p N (relabel σ b) = t.value d x p N b := by
  cases t with
  | polynomial => exact stat_symm _ _ _ _ _ _
  | path j =>
    rw [value,value,pathTerm_eq,pathTerm_eq,
      relabel_series p (1/d) (j+1) σ b allPaths allPaths (fun _ _ => Iff.rfl)]
    rw [relabel_series p (1/d) j σ b allPaths allPaths (fun _ _ => Iff.rfl)]
  | walk j => simp only [value,walkTerm_eq,MicroLaw.Balance.Site.walkSum_relabel]

lemma Term.sigma_le (t : Term) {d x : ℝ} (hd : 1 < d) (hx : |x| ≤ 1) :
    |t.sigma d x| ≤ d/(d-1) := by
  have p : 0 < d := by linarith
  have u : |1/d| ≤ 1 := by rw [abs_of_pos (by positivity),div_le_one p]; exact hd.le
  have a : 1 ≤ d/(d-1) := by rw [le_div_iff₀ (by linarith)]; linarith
  cases t with
  | polynomial =>
    have x1 := (le_abs_self x).trans hx
    rw [sigma,abs_div,abs_of_pos (by linarith : 0 < d-x)]
    gcongr; exact hx.trans hd.le
  | path j | walk j =>
    rw [sigma,abs_pow]; exact (pow_le_one₀ (abs_nonneg _) u).trans a

@[simp] lemma polynomial_value (d x : ℝ) (p : unitInterval) {n : ℕ} (b : Sample n) :
    Term.polynomial.value d x p n b = poly d x p b := rfl

@[simp] lemma path_value (d x : ℝ) (p : unitInterval) (j : ℕ) {n : ℕ} (b : Sample n) :
    (Term.path j).value d x p n b = PathCoupling.coeff d p j b := rfl

@[simp] lemma walk_value (d x : ℝ) (p : unitInterval) (j : ℕ) {n : ℕ} (b : Sample n) :
    (Term.walk j).value d x p n b = √n * walkMean d p (j+1) b := rfl

end SparseEdge.Walks.PathPolynomial

namespace SparseEdge.MicroLaw.Balance.Site
open Drift Signed Signed.NoisyClose Green Green.Micro Walks Walks.PathPolynomial Walks.Passage
variable {Γ : Type*} [Fintype Γ] {n k j : ℕ} {S : Site Γ n} {Q x : ℝ}

def increment (S : Site Γ n) (t : Term) (x : ℝ) (w : Sample (n+1)) :=
  t.value S.d x S.p (n+1) w - t.value S.d x S.p (n+1) (cutBits 0 w)

lemma term_match (H : S.Ready) (I : S.bare.Inputs) (W : S.WalkRoom k Q) (h : S.PathArg x)
    (t : Term) (ht : t.length ≤ k) : S.Matches (S.increment t x) (t.sigma S.d x) := by
  cases t with
  | polynomial =>
    have e : S.increment .polynomial x = fun w => S.ν^2*S.hitSum x (n+1) w :=
      funext (S.stat_increment x)
    rw [e]; exact polynomial_match H h
  | path j =>
    have u : (j:ℝ)+1 ≤ k := by exact_mod_cast (show j+1 ≤ k from ht)
    exact pathTerm_match H ⟨abs_one.le,h.budget⟩ (by linarith [W.count,W.bounds.2.1] : (j:ℝ)+1 ≤ S.M)
  | walk j => exact walkTerm_match H I W (show j < k from ht)

/-- At a fixed length, the walk increment has the pointwise degree bound. -/
lemma walk_increment_le (W : S.WalkRoom k Q) (hj : j < k) (x : ℝ) {w : Sample (n+1)}
    (g : S.vertex.g w = 1) : |S.increment (.walk j) x w| ≤ S.ν^2*(Q*Q) := by
  obtain ⟨Q1,_,q,_⟩ := W.bounds
  have s := S.sums_of_gate g
  have d1 := S.deg1_one
  simp only [increment,Term.value,S.walkTerm_increment,abs_mul,abs_of_nonneg (sq_nonneg S.ν)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  calc _ ≤ ∑ _a ∈ antidiagonal (j+1), Q := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a ha => ?_)
        refine (Size.mul (arrive_le d1 s a.1)
          ((abs_sum_le_sum_abs _ _).trans ((s.pow (by linarith) a.2).1 0))).trans ?_
        rw [← pow_add, mem_antidiagonal.1 ha]
        exact q _ (by omega)
    _ = ((j:ℝ)+2)*Q := by rw [sum_const, Nat.card_antidiagonal, nsmul_eq_mul]; push_cast; ring
    _ ≤ Q*Q := by
      have : (j:ℝ)+1 ≤ k := by exact_mod_cast hj
      gcongr; linarith [W.count]

lemma term_second (W : S.WalkRoom k Q) (h : S.PathArg x) (t : Term) (ht : t.length ≤ k) :
    ∫ w, (S.vertex.g w*S.increment t x w)^2 ∂S.law ≤ S.M*S.ν^4 := by
  classical
  have m := S.M_large.1
  have p := S.νp
  have g01 (w) : S.vertex.g w = 0 ∨ S.vertex.g w = 1 := (ite_eq_or_eq _ _ _).symm
  have rem (w) : (S.vertex.g w*S.increment t x w)^2 ≤ S.increment t x w^2 := by
    rcases g01 w with g|g <;> rw [g] <;> simp [sq_nonneg]
  cases t with
  | polynomial =>
    refine (FiniteMean.mono rem).trans ?_
    simp only [increment,Term.value,stat_increment,mul_pow,integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hit_second h _) (by positivity)).trans (by
      rw [show (S.ν^2)^2 = S.ν^4 by ring,mul_comm]; gcongr; linarith)
  | path j =>
    refine (FiniteMean.mono rem).trans ?_
    have a : S.PathArg 1 := ⟨abs_one.le,h.budget⟩
    have pt (w) : S.increment (.path j) x w^2 ≤
        S.ν^4*(2*S.hitSum 1 (j+1) w^2 + 2*S.hitSum 1 j w^2) := by
      rw [increment,Term.value,Term.value,S.pathTerm_increment,mul_pow,show (S.ν^2)^2 = S.ν^4 by ring]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (S.hitSum 1 (j+1) w+S.hitSum 1 j w)]) (by positivity)
    integrate pt
    grw [hit_second a (j+1),hit_second a j]
    rw [mul_comm]; gcongr; linarith
  | walk j =>
    refine (FiniteMean.mono (g := fun _ => S.M*S.ν^4) fun w => ?_).trans_eq (FiniteMean.const _)
    rcases g01 w with g|g
    · rw [g,zero_mul,zero_pow (by decide : 2 ≠ 0)]; positivity
    rw [g,one_mul, ← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (walk_increment_le W (show j < k from ht) x g) 2).trans ?_
    rw [show (S.ν^2*(Q*Q))^2 = Q^4*S.ν^4 by ring]
    exact mul_le_mul_of_nonneg_right W.slack (by positivity)

end SparseEdge.MicroLaw.Balance.Site
