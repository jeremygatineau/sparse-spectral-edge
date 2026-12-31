module

public import SparseEdge.Balance.Moments

@[expose] public section


/-! # The score as the statistic of the balance

The score is the centered number of edges, divided by √(nd). If it is the statistic of a `Site`, its increment at the
deleted vertex is ν² times the centered sum of the two lists (`score_sub`). So the increment is bounded below the
cutoff (`score_step`). The incoming list is correlated with the form C through the skewness of one bit (`mean_total`),
and the outgoing list is independent of C. This gives `Paired` with ρ = 1/√d (`score_paired`). -/
noncomputable section
open MeasureTheory Matrix Finset Real
open scoped NNReal
namespace SparseEdge.MicroLaw.Balance.Site
open Drift Signed Signed.NoisyClose SingularValues Green Green.Micro Resolvent
open Balance.Site.Data (listDeg listDeg_nonneg)

/-- The score of a sample of any size, with the normalization of size N. -/
def scoreStat (d : ℝ) (p : ℝ) (N : ℕ) {m : ℕ} (b : Sample m) : ℝ :=
  (∑ i, ∑ j, (if b i j then (1:ℝ) else 0)-(m:ℝ)^2*p)/√(N*d)

/-- The score does not depend on the labels. -/
lemma scoreStat_relabel (d p : ℝ) (N : ℕ) {m : ℕ} (σ : Equiv.Perm (Fin m)) (b : Sample m) :
    scoreStat d p N (relabel σ b) = scoreStat d p N b := by
  unfold scoreStat
  congr 2
  exact Fintype.sum_equiv σ _ _ fun i => Fintype.sum_equiv σ _ _ fun j => rfl

variable {Γ : Type*} [Fintype Γ] {n : ℕ} (S : Site Γ n)

/-- The good samples pass both parts of the cutoff. -/
lemma good_of_gate {w : Sample (n+1)} (g : S.vertex.g w = 1) :
    S.Good (cutBits 0 w) ∧ S.Short (low 0 w) ∧ S.Short (out 0 w).2 := by
  classical
  by_contra h
  exact zero_ne_one ((ite_eq_right h).symm.trans g)

/-- The weight of a short list. -/
lemma short_le {y : Fin n → Bool} (h : S.Short y) : (listDeg y+2*S.d)^2 ≤ S.M ∧ listDeg y+2*S.d ≤ S.M := by
  have := listDeg_nonneg y
  have d1 := S.deg
  have a : (listDeg y+2*S.d)^2 ≤ S.M :=
    (pow_le_pow_left₀ (by positivity) (add_le_add_left h _) 2).trans S.M_large.2.2.2.2
  exact ⟨a, (le_self_pow₀ (by linarith) two_ne_zero).trans a⟩

variable (hS : ∀ {m : ℕ} (b : Sample m), S.stat b = scoreStat S.d S.p (n+1) b)
include hS

/-- The increment of the score is the centered sum of the lists. -/
lemma score_sub (w : Sample (n+1)) : (S.vertex.x w).2-(S.vertex.y w).2 =
    S.ν^2*(centerBit S.d S.p (out 0 w).1+S.total (out 0 w).2+S.total (low 0 w)) := by
  have p := S.νp
  have r := sqrt_pos.2 S.dp
  change S.stat w-S.stat (cutBits 0 w) = _
  rw [hS, hS]
  change (∑ i, ∑ j, (if w i j then (1:ℝ) else 0)-((n+1 : ℕ):ℝ)^2*S.p.val)/√(size n*S.d)-
    (∑ i, ∑ j, (if w ((0 : Fin (n+1)).succAbove i) ((0 : Fin (n+1)).succAbove j) then (1:ℝ) else 0)-(n:ℝ)^2*S.p.val)/
      √(size n*S.d) = _
  rw [sqrt_mul (size_pos n).le, S.root_size, Fin.sum_univ_succAbove _ 0]
  simp_rw [Fin.sum_univ_succAbove (fun j => if w _ j then (1:ℝ) else 0) 0]
  simp only [total, Green.Micro.coord, centerBit, out, low, ← sum_div, sum_add_distrib, sum_sub_distrib, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
  ring!

/-- The increment of the score below the cutoff. -/
lemma score_step (w : Sample (n+1)) (g : S.vertex.g w = 1) : |S.stat w-S.stat (cutBits 0 w)| ≤ S.M^4*S.ν^2 := by
  obtain ⟨p, m, d1, dm, r, s⟩ := S.facts
  have w1 : 1 ≤ S.M^4/3 := by scale
  have w2 : S.M ≤ S.M^4/3 := by scale
  have c : |centerBit S.d S.p (out 0 w).1| ≤ 1 := (bit_le (p := S.p) S.deg _).2
  obtain ⟨-, l, o⟩ := S.good_of_gate g
  have c1 := (S.val_sum (out 0 w).2).2.trans (S.short_le o).2
  have c2 := (S.val_sum (low 0 w)).2.trans (S.short_le l).2
  have e := S.score_sub hS w
  change S.stat w-S.stat (cutBits 0 w) = _ at e
  rw [e, abs_mul, abs_of_pos (by positivity : 0 < S.ν^2), mul_comm (S.M^4)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  size [c, c1, c2]
  linarith

/-- **The pairing of the score.** -/
theorem score_paired (H : S.Inputs) : Paired S.law S.vertex S.T S.ν (S.M^4) (1/√S.d) := by
  obtain ⟨p, m, d1, dm, r, s⟩ := S.facts
  have t := S.Tp; have dp := S.dp; have M0 : 0 < S.M := by linarith
  have N := S.size_large
  have rd : 1 ≤ √S.d := one_le_sqrt.2 d1
  have rest3 : S.ν^16 ≤ S.M^4*(S.ν^3/S.T)/4 := by scale
  have P3 : 0 ≤ S.M^4*(S.ν^3/S.T) := by positivity
  intro α
  refine Small.congr (S.small_of H (φ := fun b y x => S.ν^2*(centerBit S.d S.p x.1+S.total x.2+S.total y)*
    (S.c α b y-S.tr α b)-S.ν^2*S.tr α b/√S.d) (fun b h y x => ?_) α (A := S.M*(S.ν^3/S.T)) (B := 0) (by positivity)
    le_rfl (fun b h => ?_) (ε := S.M^4*(S.ν^3/S.T)) ?_) (fun w _ => ?_) le_rfl
  · obtain ⟨-, cc, ct, -⟩ := S.crude h α y x
    have c : |centerBit S.d S.p x.1| ≤ 1 := (bit_le (p := S.p) S.deg x.1).2
    have w : S.ν^2 ≤ 1 := by scale
    have q : |S.ν^2*S.tr α b/√S.d| ≤ 1 := by
      rw [abs_div, abs_of_pos (by linarith : 0 < √S.d), div_le_one (by linarith)]
      exact (Size.mul ((abs_of_pos (by positivity)).trans_le w) ct).trans (by linarith)
    size [(abs_of_pos (by positivity : 0 < S.ν^2)).trans_le w, c, (S.total_le x.2).1, (S.total_le y).1, cc, ct, q]
    ladder N
  · have z : ∫ y, S.total y ∂bitLaw (Fin n) S.p = 0 := by
      unfold total; mean_simp; exact sum_eq_zero fun j _ => coord_mean _ _ j
    have z' : ∫ x : Bool × (Fin n → Bool), centerBit S.d S.p x.1 ∂Green.Micro.fresh n S.p = 0 := by
      rw [Green.Micro.fresh, integral_prod _ Integrable.of_finite]; simp [centerBit_mean]
    have e : ∫ y, ∫ x : Bool × (Fin n → Bool), S.ν^2*(centerBit S.d S.p x.1+S.total x.2+S.total y)*
        (S.c α b y-S.tr α b)-S.ν^2*S.tr α b/√S.d ∂Green.Micro.fresh n S.p ∂bitLaw (Fin n) S.p =
        S.ν^2*(∫ y, S.total y*S.c α b y ∂bitLaw (Fin n) S.p)-S.ν^2*S.tr α b/√S.d := by
      mean_simp [S.fresh_snd, z, z', mul_sub, add_mul, mul_add, mul_assoc]
      ring
    rw [e, zero_mul, add_zero]
    exact S.mean_total h α
  · have w : S.M*(S.ν^3/S.T) ≤ S.M^4*(S.ν^3/S.T)/4 := by scale
    linarith
  · rw [S.score_sub hS]
    change _*(S.c α (cutBits 0 w) (low 0 w)-S.tr α (cutBits 0 w))-S.ν^2*(_*S.tr α (cutBits 0 w)) = _
    ring

end SparseEdge.MicroLaw.Balance.Site
