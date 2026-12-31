module

public import SparseEdge.Eigen.Polarization
public import SparseEdge.Eigen.Projector
public import SparseEdge.Nearby.DataInputs

@[expose] public section


/-! # Diagonal identification and residues for matched points

The matrices need not live in a common space. We pass to the limit only
in the scalar kernels and count data. At each offset the small-width
estimate has no factor depending on the size of the matrix.
-/

open Filter Topology Metric Set Matrix
open scoped ComplexConjugate Matrix.Norms.Frobenius
noncomputable section
namespace SparseEdge.Limit
open Eigen Nearby Resolvent

lemma inverse_gap {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (h : A.det ≠ 0) {b : ℝ} (hb : 0 < b) :
    |‖A⁻¹‖^2 - reg b A / b^2| ≤ b^2*(‖A⁻¹‖^2)^2 := by
  obtain ⟨-, up, low⟩ := level_bounds h hb
  have b2 : 0 < b^2 := by positivity
  let J := (b:ℂ) • A⁻¹
  have e : ‖J‖^2 = b^2 * ‖A⁻¹‖^2 := by
    rw [show J = (b:ℂ) • A⁻¹ from rfl, norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hb.le]
  change reg b A ≤ ‖J‖^2 at up
  change ‖J‖^2-‖J*Jᴴ‖^2 ≤ reg b A at low
  have hJ : ‖J*Jᴴ‖ ≤ ‖J‖^2 := (norm_mul_le _ _).trans_eq (by rw [frobenius_norm_conjTranspose, sq])
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hJ 2
  rw [e] at up low h2
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀' b2).mpr up)), sub_le_comm, le_div_iff₀ b2]
  nlinarith

/-- Take the size limit first. Any positive widths decreasing to zero suffice. -/
theorem recover_inverse {m : ℕ → ℕ} {A : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℂ}
    {b R : ℕ → ℝ} {S : ℝ} (hb : ∀ k, 0 < b k) (b0 : Tendsto b atTop (𝓝 0))
    (unit : ∀ᶠ n in atTop, (A n).det ≠ 0)
    (counts : ∀ k, Tendsto (fun n => reg (b k) (A n)) atTop (𝓝 (R k)))
    (norm : Tendsto (fun n => ‖(A n)⁻¹‖^2) atTop (𝓝 S)) :
    Tendsto (fun k => R k / b k^2) atTop (𝓝 S) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun k => ?_)
    (show Tendsto (fun k => b k^2*S^2) atTop (𝓝 0) by simpa using (b0.pow 2).mul_const (S^2)))
  rw [dist_comm, Real.dist_eq]
  exact le_of_tendsto_of_tendsto ((norm.sub ((counts k).div_const _)).abs)
    ((norm.pow 2).const_mul _) (unit.mono fun n hn => inverse_gap hn (hb k))

/-- A limit of the diagonal of a cleared kernel at a regular offset gives
the limit of the squared Frobenius norm of the inverse. -/
theorem cleared_norm_limit {m : ℕ → ℕ} {A : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℂ}
    {p : ℕ → ℂ} {q H : ℂ} (hp : Tendsto p atTop (𝓝 q)) (hq : q ≠ 0)
    (h : Tendsto (fun n => ((p n • (A n)⁻¹)*(p n • (A n)⁻¹)ᴴ).trace) atTop (𝓝 H)) :
    Tendsto (fun n => ‖(A n)⁻¹‖^2) atTop (𝓝 (H.re / ‖q‖^2)) := by
  have s := ((Complex.continuous_re.tendsto _).comp h).div (hp.norm.pow 2) (pow_ne_zero _ (norm_ne_zero_iff.2 hq))
  refine s.congr' ((hp.eventually_ne hq).mono fun n hn => ?_)
  simp only [trace_self, norm_smul, mul_pow]
  exact mul_div_cancel_left₀ (‖(A n)⁻¹‖^2) (pow_ne_zero 2 (norm_ne_zero_iff.2 hn))

/-- Diagonal recovery on a dense set identifies the entire mixed kernel. -/
theorem recover_kernel {R : ℝ} {D : Set ℂ} {K L : ℂ → ℂ → ℂ}
    (hk : AnalyticKernel R K) (hl : AnalyticKernel R L)
    (ck : ContinuousOn (fun x => K x (conj x)) (ball 0 R))
    (cl : ContinuousOn (fun x => L x (conj x)) (ball 0 R))
    (dense : ball (0:ℂ) R ⊆ closure D) (sub : D ⊆ ball 0 R)
    (diag : ∀ x ∈ D, K x (conj x) = L x (conj x))
    {x y : ℂ} (hx : ‖x‖ < R) (hy : ‖y‖ < R) : K x (conj y) = L x (conj y) := by
  refine hk.ext hl (fun u hu => ?_) hx hy
  have m := mem_ball_zero_iff.2 hu
  exact Set.EqOn.of_subset_closure (fun {_} hx => diag _ hx) ck cl sub dense m

/-- Convergence of all mixed entries on a matched finite list. The limit
uses the same denominator and kernel for every restriction of the list. -/
theorem matched_overlaps {I : Type*} {m : ℕ → ℕ}
    (Q : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℂ) (l : ℕ → ℂ)
    (w d : ℕ → I → ℂ) (U : ∀ n, I → Matrix (Fin (m n)) (Fin (m n)) ℂ)
    {D : I → ℂ} {H : I → I → ℂ}
    (nonzero : ∀ i, D i ≠ 0) (hd : ∀ i, Tendsto (fun n => d n i) atTop (𝓝 (D i)))
    (hl : ∀ᶠ n in atTop, l n ≠ 0)
    (value : ∀ i, ∀ᶠ n in atTop, U n i = (-d n i/l n) • projector (Q n) (l n) (w n i))
    (kernel : ∀ i j, Tendsto (fun n => (U n i*(U n j)ᴴ).trace) atTop (𝓝 (H i j))) :
    Tendsto (fun n i j => overlap (Q n) (l n) (w n i) (w n j)/(l n*conj (l n))) atTop
      (𝓝 (fun i j => H i j/(D i*conj (D j)))) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  have hc : conj (D j) ≠ 0 := (map_ne_zero _).2 (nonzero j)
  refine ((kernel i j).div ((hd i).mul ((Complex.continuous_conj.tendsto _).comp (hd j)))
    (mul_ne_zero (nonzero i) hc)).congr' ?_
  filter_upwards [hl, (hd i).eventually_ne (nonzero i), (hd j).eventually_ne (nonzero j),
    value i, value j] with n h hi hj vi vj
  exact (gram_recovery h hi hj vi vj).symm

end SparseEdge.Limit
