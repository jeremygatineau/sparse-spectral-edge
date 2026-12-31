module

public import SparseEdge.Noise.Flow

@[expose] public section


/-! # The interpolation with a weight

The test of `Noise/Flow` is multiplied by a weight `W s A` which depends on the time and on the coins, but not on the
noise. The derivative of the mean has two new terms (`flow_deriv_weight`): the drift `W' - γ ∑ₖ acrossₖ W` of the
weight, and the products of its jumps `acrossₖ W` with the jumps of `f`. No derivative of `W` in the coins is needed. -/
open MeasureTheory ProbabilityTheory Finset Function Filter Topology
open scoped ContDiff
noncomputable section
namespace SparseEdge.MicroLaw.Replace

variable {ι I : Type*} [Fintype ι] [Fintype I]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : I → E) (u : ι → E) (m : E) {f : E → ℝ} {q : E → E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {C s : ℝ}

/-! ### Weights which depend on the coins -/

lemma avg_const [DecidableEq ι] (p c : ℝ) : avg p (fun _ : ι → Bool => c) = c := by
  simpa [avg_one] using avg_mul (p := p) c fun _ : ι → Bool => (1:ℝ)

lemma avg_nonneg [DecidableEq ι] {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {f : (ι → Bool) → ℝ} (h : ∀ A, 0 ≤ f A) :
    0 ≤ avg p f := (avg_const p 0).symm.le.trans (avg_mono h0 h1 h)

/-- The difference of a function of the coins across the coin `k`. -/
def across [DecidableEq ι] (W : (ι → Bool) → ℝ) (k : ι) (A : ι → Bool) : ℝ := W (update A k true)-W (update A k false)

/-- The mean of a function of the sample with a weight which depends on the coins only. -/
def wev [DecidableEq ι] (p s : ℝ) (W : (ι → Bool) → ℝ) (φ : E → ℝ) : ℝ :=
  avg p fun A => W A*∫ g, φ (point e u m p s A g) ∂std I

/-- The integrand of the derivative for a weight `W` with time derivative `W'`. The last term is the product of
the two jumps at a coin. Its sign depends on the coin, since both jumps are taken at the actual sample. -/
def wdefect [DecidableEq ι] (f : E → ℝ) (q : E → E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (γ : ℝ) (W W' : (ι → Bool) → ℝ) (A : ι → Bool)
    (Q : E) : ℝ :=
  W A*defect e u f q γ A Q+f Q*(W' A-γ*∑ k, across W k A)
    -γ*∑ k, (if A k then -1 else 1)*across W k A*jump f (u k) (A k) Q

/-- **The derivative of the interpolation with a weight**, as one mean over the actual sample. -/
theorem flow_deriv_weight [DecidableEq ι] (hf : Expansion f q C) {P : ℝ → ℝ} {γ : ℝ} (hs : 0 < s)
    (hP : HasDerivAt P (-γ) s) {W : ℝ → (ι → Bool) → ℝ} {W' : (ι → Bool) → ℝ}
    (hW : ∀ A, HasDerivAt (fun r => W r A) (W' A) s) :
    HasDerivAt (fun s => wev e u m (P s) s (W s) f)
      (avg (P s) fun A => ∫ g, wdefect e u f q γ (W s) W' A (point e u m (P s) s A g) ∂std I) s := by
  have fine : Fine e u m (P s) s f := .of_cont hf.smooth.continuous hf.bound
  have one := point_deriv e u m hf hs hP
  refine (avg_deriv_moving hP (h := fun s A => W s A*heat e f (coins u m (P s) A, √s))
    fun A => (hW A).mul (one A).2).congr_deriv ?_
  congr 1; funext A
  have jumps (k : ι) (g : I → ℝ) : jump f (u k) (A k) (point e u m (P s) s A g) =
      f (point e u m (P s) s (update A k true) g)-f (point e u m (P s) s (update A k false) g) := by
    have h := point_true e u m (p := P s) (s := s) A k g
    cases b : A k
    · rw [show update A k false = A by rw [← b, update_eq_self]] at h ⊢
      simp [jump, h]
    · rw [show update A k true = A by rw [← b, update_eq_self]] at h ⊢
      simp [jump, h]
  have int (k : ι) : Integrable (fun g => jump f (u k) (A k) (point e u m (P s) s A g)) (std I) := by
    simp only [jumps]; exact (fine _).sub (fine _)
  set H := heat e f (coins u m (P s) A, √s)
  have hH : H = ∫ g, f (point e u m (P s) s A g) ∂std I := rfl
  let j k := ∫ g, jump f (u k) (A k) (point e u m (P s) s A g) ∂std I
  -- the difference of the product across one coin
  have product (k : ι) : W s (update A k true)*heat e f (coins u m (P s) (update A k true), √s)
      -W s (update A k false)*heat e f (coins u m (P s) (update A k false), √s) =
      W s A*j k+H*across (W s) k A+(if A k then -1 else 1)*across (W s) k A*j k := by
    have h : j k = heat e f (coins u m (P s) (update A k true), √s)
        -heat e f (coins u m (P s) (update A k false), √s) := by
      simp only [j, jumps]; exact integral_sub (fine _) (fine _)
    rw [h]
    cases b : A k
    · have e0 : update A k false = A := by rw [← b, update_eq_self]
      simp only [across, e0, H, Bool.false_eq_true, ite_false]; ring
    · have e1 : update A k true = A := by rw [← b, update_eq_self]
      simp only [across, e1, H, ite_true]; ring
  have i1 : Integrable (fun g => defect e u f q γ A (point e u m (P s) s A g)) (std I) := by
    refine ((one A).1.sub ((integrable_finsetSum univ fun k _ => int k).const_mul γ)).congr
      (Eventually.of_forall fun g => ?_)
    simp only [defect, Pi.sub_apply]; ring
  have d1 : ∫ g, defect e u f q γ A (point e u m (P s) s A g) ∂std I =
      ∫ g, (∑ i, q (point e u m (P s) s A g) (e i) (e i)
        +γ*fderiv ℝ f (point e u m (P s) s A g) (∑ k, u k)) ∂std I-γ*∑ k, j k := by
    rw [← integral_finsetSum _ fun k _ => int k, ← integral_const_mul,
      ← integral_sub (one A).1 ((integrable_finsetSum _ fun k _ => int k).const_mul _)]
    exact integral_congr_ae (.of_forall fun g => by simp only [defect]; ring)
  have i3 (k : ι) := (int k).const_mul ((if A k then -1 else 1)*across (W s) k A)
  have i4 : Integrable (fun g => γ*∑ k, (if A k then -1 else 1)*across (W s) k A*
      jump f (u k) (A k) (point e u m (P s) s A g)) (std I) := (integrable_finsetSum _ fun k _ => i3 k).const_mul γ
  have i5 := i1.const_mul (W s A)
  have i6 : Integrable (fun g => f (point e u m (P s) s A g)*(W' A-γ*∑ k, across (W s) k A)) (std I) :=
    (fine A).mul_const _
  have i7 : Integrable (fun g => W s A*defect e u f q γ A (point e u m (P s) s A g)
      +f (point e u m (P s) s A g)*(W' A-γ*∑ k, across (W s) k A)) (std I) := i5.add i6
  simp only [wdefect]
  rw [integral_sub i7 i4, integral_add i5 i6, integral_const_mul, integral_const_mul, integral_mul_const,
    integral_finsetSum _ fun k _ => i3 k, d1, ← hH]
  simp only [integral_const_mul]
  rw [sum_congr rfl fun k _ => product k, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
  ring

/-! ### The case without a weight -/

lemma wev_one [DecidableEq ι] (p s : ℝ) (φ : E → ℝ) : wev e u m p s (fun _ => 1) φ = ev e u m p s φ := by
  simp only [wev, ev, one_mul]

end SparseEdge.MicroLaw.Replace
