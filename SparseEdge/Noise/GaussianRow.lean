module

public import SparseEdge.Exploration.Bound
public import SparseEdge.Gauss.Moment

@[expose] public section


/-! a fresh Gaussian row against a resolvent which depends on that row.

The combination ∑ xⱼ Dⱼ of the rows of the resolvent weight at Q (`weightRow`) grows when the row i of Q is
cleared (`weightRow_clear`). Without its row i the matrix does not depend on the Gaussian row, so the high moments of
a Gaussian sum bound the combination (`row_moment`), and Markov's inequality gives `fresh_row_tail`. -/
noncomputable section
open Matrix Finset MeasureTheory ProbabilityTheory
namespace SparseEdge.MicroLaw.Drift
open Green.Micro Resolvent
variable {n : ℕ} {η : ℝ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

/-- The Gaussian coordinates of one row. -/
abbrev RowG (n : ℕ) (N : Noise) := Fin n × Fin N.c → ℝ

/-- The Gaussian row with the noise coefficients of N and the size t. -/
def rowDraw (N : Noise) (t : ℝ) (g : RowG n N) (j : Fin n) :=
  ∑ a, (g (j,a):ℂ)*((t:ℂ)*N.e a)

/-- The high moments of the form of a Gaussian row. -/
lemma row_moment (N : Noise) (t : ℝ) (Q : Mat) (he : 0 < η) (k : ℕ) :
    Bd (std _) (fun g : RowG n N =>
      (‖∑ j, rowDraw N t g j • weightRow η Q j‖^2)^(k+1))
      (momC (k+1)*(t^2*reg η Q)^(k+1)) := by
  let v := fun (l : Fin n) (p : Fin n × Fin N.c) =>
    ((t:ℂ)*N.e p.2)*(weightRow η Q p.1 l)
  have a := bd_square v k
  have e (g : RowG n N) : ‖∑ j, rowDraw N t g j • weightRow η Q j‖^2 =
      ∑ l, ‖∑ p, (g p:ℂ)*v l p‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,WithLp.ofLp_sum]
    simp [Finset.sum_apply, Fintype.sum_prod_type, v, rowDraw,Finset.sum_mul,mul_assoc]
  have b : ∑ l, ∑ p, ‖v l p‖^2 = t^2*reg η Q := by
    rw [← sum_weightRow_sq he,Finset.mul_sum]
    simp only [Fintype.sum_prod_type]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [EuclideanSpace.norm_sq_eq,Finset.mul_sum]
    refine sum_congr rfl fun l _ => ?_
    simp only [v,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      ← Finset.sum_mul,← Finset.mul_sum,N.unit,mul_one]
  simp_rw [e]
  rw [b] at a
  exact a

/-- The cleared matrix can be any fixed matrix. The omitted row is allowed to be
an arbitrary function of the Gaussian coordinates being tested. -/
theorem fresh_row_tail (N : Noise) (t : ℝ) (i : Fin n) (Q : RowG n N → Mat) (M : Mat)
    (h : ∀ g, clearRows {i} (Q g) = M) (he : 0 < η) (k : ℕ) :
    (std _).real {g : RowG n N | rowScale (Q g) η n <
        ‖∑ j, rowDraw N t g j • weightRow η (Q g) j‖} ≤
      momC (k+1)*(n*t^2)^(k+1) := by
  have np : (0:ℝ) < n := by exact_mod_cast i.pos
  let V := fun g : RowG n N => ‖∑ j, rowDraw N t g j • weightRow η M j‖^2
  have m := row_moment N t M he k
  have m0 := momC_nonneg (k+1)
  have mk := mul_meas_ge_le_integral_of_nonneg (μ := std _) (Filter.Eventually.of_forall
    (fun g => show 0 ≤ V g^(k+1) by unfold V; positivity)) m.integrable ((reg η M/n+η^2)^(k+1))
  have bound := mk.trans ((integral_mono m.integrable m.integrable.abs (fun _ => le_abs_self _)).trans m.le)
  refine (measureReal_mono ?_).trans (((le_div_iff₀' (by positivity)).mpr bound).trans ?_)
  · intro g hg
    have a := pow_le_pow_left₀ (norm_nonneg _) (weightRow_clear he (Q g) {i} (rowDraw N t g)) 2
    rw [h] at a
    have b := (reg_clear he {i} (Q g)).2
    simp only [h,card_singleton,Nat.cast_one] at b
    change rowScale _ _ _ < _ at hg
    unfold rowScale at hg
    refine pow_le_pow_left₀ (by positivity) (le_trans ?_ a) _
    refine le_trans ?_ (Real.sqrt_le_iff.mp hg.le).2
    gcongr; exact b.trans_eq (add_comm _ _)
  · rw [div_le_iff₀ (by positivity), mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) m0
    calc t^2*reg η M = n*t^2*(reg η M/n) := by field_simp
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (sq_nonneg η)

end SparseEdge.MicroLaw.Drift
