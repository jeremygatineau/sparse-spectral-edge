module

public import SparseEdge.Walks.BalancePaired
public import SparseEdge.Walks.Interface

@[expose] public section


/-! # The refined identity for the walk statistic

`Closing.statistic_balance` gives the refined identity for every symmetric statistic
with a bounded increment and a pairing with the traces. For the normalized sum over centered walks (`walkStat`) the
increment is bounded by `Walk.step` and the pairing is `Walk.walk_paired`. The powers of the degrees, which are at most
a power of log n, enter through the subpolynomial slack. So the errors are the same functions `fine` and `crude` as for
the score, and their rate is `Closing.rate` (`walk_balance`). -/
noncomputable section
open MeasureTheory Matrix Finset Real Filter Topology
open scoped NNReal

namespace SparseEdge.MicroLaw.Balance.Site
open Drift Signed SingularValues Green Green.Micro Walks
variable {Γ : Type*} [Fintype Γ] {n : ℕ} (S : Site Γ n)

/-- The walk statistic of a sample of any size, with the normalization of size N. -/
def walkSum (d p : ℝ) (k N : ℕ) {m : ℕ} (b : Sample m) : ℝ :=
  √N*∑ j ∈ range k, Walks.total (centered p b^(j+1))/(N*d^(j+1))

/-- The walk statistic does not depend on the labels. -/
lemma walkSum_relabel (d p : ℝ) (k N : ℕ) {m : ℕ} (σ : Equiv.Perm (Fin m)) (b : Sample m) :
    walkSum d p k N (relabel σ b) = walkSum d p k N b := by
  unfold walkSum
  simp only [show centered p (relabel σ b) = (centered p b).submatrix σ σ from rfl, Passage.total_relabel]

/-- The statistic in the units of a site. -/
lemma walkSum_eq (k : ℕ) {m : ℕ} (b : Sample m) :
    walkSum S.d S.p k (n+1) b = S.ν^2*∑ j ∈ range k, Walks.total (S.W b^(j+1)) := by
  have p := S.νp; have dp := S.dp
  have r := sqrt_pos.2 dp
  have W : S.W b = (1/(S.d:ℝ)) • centered S.p b := by
    ext i j
    simp only [W, centered, centerBit, of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [div_div, mul_self_sqrt dp.le]; ring
  have e (j : ℕ) : Walks.total (S.W b^(j+1)) = Walks.total (centered S.p b^(j+1))/S.d^(j+1) := by
    rw [W, smul_pow]
    simp only [Walks.total, Matrix.smul_apply, smul_eq_mul, ← mul_sum]
    rw [one_div, inv_pow]; ring
  have s : ((n+1 : ℕ):ℝ) = size n := rfl
  rw [walkSum, s, S.root_size, S.size_inv, mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [e]; field_simp

end SparseEdge.MicroLaw.Balance.Site

namespace SparseEdge.Walks
open MicroLaw MicroLaw.Drift MicroLaw.Closing MicroLaw.Balance Green Green.Micro
  MicroLaw.Replace.Direction
variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

/-- **The balance with the walk statistic at the closing scales.** Given the entrance event, the tilted matrices satisfy
the refined identity for the traces and `walkStat` with k steps. The covariance factor is `walkVar d k`, and the errors
are those of `sparse_balance`. -/
theorem walk_balance {d : ℝ≥0} (hd : 1 < (d:ℝ)) {z : Γ → ℕ → ℂ} {o : Γ → ℕ → ℝ} {O : ℝ} (ho : ∀ r n, |o r n| ≤ O)
    (rad : ∀ᶠ n : ℕ in atTop, ∀ r, ‖z r n‖^2 = 1+o r n/√n)
    (inner : ∀ᶠ n in atTop, (tiltedLaw d time n).real {w | ¬Inner d time scale z n w} ≤ fine n) (k : ℕ) :
    ∀ᶠ n in atTop, WalkBalance d time scale z o fine crude k n := by
  have sp : Subpower fun n => (((k:ℝ)+1)*((steps n:ℝ)^2+(1+d))^(2*k+2))^4 :=
    ((sp_const _).mul (((sp_steps.pow 2).add (sp_const _)).pow _)).pow 4
  have b := statistic_balance hd ho rad (fun n {m} b => Site.walkSum d (tilt d (time n) n) k n b)
    (fun n {m} σ b => Site.walkSum_relabel _ _ _ _ σ b) (ρ := walkVar d k) sp fun n S hS ht hl hq stat => by
      have q1 := S.deg1_one
      have e : (steps (n+1):ℝ)^2+(1+d) = S.deg1 := by rw [Site.deg1, hl, hS]; ring
      change (((k:ℝ)+1)*((steps (n+1):ℝ)^2+(1+d))^(2*k+2))^4 ≤ S.M at hq
      rw [e] at hq
      have W : S.Walk k (((k:ℝ)+1)*S.deg1^(2*k+2)) :=
        { stat := fun {m} b => by rw [← S.walkSum_eq, stat, Site.p, hS, ht]
          count := le_mul_of_one_le_right (by positivity) (one_le_pow₀ q1)
          power := le_rfl
          slack := hq }
      exact ⟨W.step, fun i => hS ▸ W.walk_paired i⟩
  filter_upwards [b, inner, eventually_gt_atTop 0] with n b inner hn
  have x1 := cap_one hn
  exact ⟨⟨by unfold fine; positivity, inv_le_one_of_one_le₀ (one_le_pow₀ x1)⟩, one_le_pow₀ x1, inner, b⟩

end SparseEdge.Walks
