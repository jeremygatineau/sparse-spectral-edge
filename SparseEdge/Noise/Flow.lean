module

public import SparseEdge.Gauss.Heat
public import SparseEdge.Matrix.Bits
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section


/-! # Interpolation between coins and Gaussian noise

Let `E` be a finite-dimensional space, `u k` and `e i` two families of vectors. The sample at time `s` is

    Q = m + ∑ₖ (Aₖ - p(s)) u k + √s ∑ᵢ gᵢ e i,

with independent coins `Aₖ` of success probability `p(s)` and standard Gaussian `gᵢ`. If `p' = -γ`, then the
mean of a smooth function `f` has the derivative

    d/ds E f(Q) = E[∑ᵢ q(e i, e i) - γ (∑ₖ jumpₖ - f'(Q) ∑ₖ u k)],

where `q` is half of the second derivative and `jumpₖ` is the difference of `f` across the coin `k`. The jump is taken at the actual sample: `f(Q + u k) - f(Q)` if the coin is 0, and
`f(Q) - f(Q - u k)` if it is 1. So by Taylor's formula it equals `f'(Q) (u k) + q(u k, u k)` up to `cost`,
the remainder and, for occupied coins, twice the second-order term. The first-order terms cancel exactly.

`Noise/FlowWeight` proves this for functions with a weight which depends on the coins, and `Noise/FlowTotal`
integrates it. -/
open MeasureTheory ProbabilityTheory Finset Function Filter Topology
open scoped ContDiff
noncomputable section
namespace SparseEdge.MicroLaw.Replace

variable {ι I : Type*} [Fintype ι] [Fintype I]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The sample -/

section sample
variable (e : I → E) (u : ι → E) (m : E) {p s : ℝ} {φ ψ : E → ℝ}

/-- The compensated sum of the occupied directions. -/
def coins (p : ℝ) (A : ι → Bool) : E := m+∑ k, ((if A k then (1:ℝ) else 0)-p) • u k

/-- The sample with Gaussian noise of size √s. -/
def point (p s : ℝ) (A : ι → Bool) (g : I → ℝ) : E := coins u m p A+√s • noise e g

/-- Integrability of a function of the sample for all values of the coins. -/
def Fine (p s : ℝ) (φ : E → ℝ) : Prop := ∀ A, Integrable (fun g => φ (point e u m p s A g)) (std I)

lemma point_true [DecidableEq ι] (A : ι → Bool) (k : ι) (g : I → ℝ) :
    point e u m p s (update A k true) g = point e u m p s (update A k false) g+u k := by
  have (b : Bool) : coins u m p (update A k b) =
      m+(((if b then (1:ℝ) else 0)-p) • u k+∑ j ∈ univ.erase k, ((if A j then (1:ℝ) else 0)-p) • u j) := by
    rw [coins, ← add_sum_erase _ _ (mem_univ k), update_self]
    congr 2; exact sum_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]
  rw [point, point, this, this]
  simp only [ite_true, Bool.false_eq_true, ite_false, sub_smul, one_smul, zero_smul]
  abel

lemma point_continuous (p s : ℝ) (A : ι → Bool) : Continuous (point e u m p s A) := by
  have := noise_continuous e
  unfold point; fun_prop

variable {e u m}

lemma Fine.of_cont (h : Continuous φ) {B : ℝ} (b : ∀ Q, |φ Q| ≤ B) : Fine e u m p s φ := fun A =>
  .of_bound (h.comp (point_continuous e u m p s A)).aestronglyMeasurable B (.of_forall fun _ => b _)
lemma Fine.const (c : ℝ) : Fine e u m p s fun _ => c := fun _ => integrable_const _
lemma Fine.add (h : Fine e u m p s φ) (h' : Fine e u m p s ψ) : Fine e u m p s fun Q => φ Q+ψ Q :=
  fun A => (h A).add (h' A)
lemma Fine.mul (h : Fine e u m p s φ) (c : ℝ) : Fine e u m p s fun Q => c*φ Q := fun A => (h A).const_mul c
lemma Fine.sum {κ : Type*} (S : Finset κ) {φ : κ → E → ℝ} (h : ∀ k, Fine e u m p s (φ k)) :
    Fine e u m p s fun Q => ∑ k ∈ S, φ k Q := fun A => integrable_finsetSum _ fun k _ => h k A
lemma Fine.open {U : Set E} (h : IsOpen U) : Fine e u m p s (U.indicator fun _ => 1) := fun A =>
  (integrable_const (1:ℝ)).indicator (h.preimage (point_continuous e u m p s A)).measurableSet

variable (e u m) in
/-- The mean of a function of the sample. -/
def ev [DecidableEq ι] (p s : ℝ) (φ : E → ℝ) : ℝ := avg p fun A => ∫ g, φ (point e u m p s A g) ∂std I

variable [DecidableEq ι]

lemma ev_le (h0 : 0 ≤ p) (h1 : p ≤ 1) (hφ : Fine e u m p s φ) (hψ : Fine e u m p s ψ)
    (h : ∀ Q, φ Q ≤ ψ Q) : ev e u m p s φ ≤ ev e u m p s ψ :=
  avg_mono h0 h1 fun A => integral_mono (hφ A) (hψ A) fun _ => h _

lemma ev_const (c : ℝ) : ev e u m p s (fun _ => c) = c := by
  simpa [ev, avg_one] using avg_mul (p := p) c (fun _ : ι → Bool => (1:ℝ))

lemma ev_add (hφ : Fine e u m p s φ) (hψ : Fine e u m p s ψ) :
    ev e u m p s (fun Q => φ Q+ψ Q) = ev e u m p s φ+ev e u m p s ψ := by
  unfold ev
  rw [← avg_add]; congr 1; funext A; exact integral_add (hφ A) (hψ A)

lemma ev_fsum {κ : Type*} (S : Finset κ) {φ : κ → E → ℝ} (h : ∀ k, Fine e u m p s (φ k)) :
    ev e u m p s (fun Q => ∑ k ∈ S, φ k Q) = ∑ k ∈ S, ev e u m p s (φ k) := by
  unfold ev
  rw [← avg_sum]; congr 1; funext A; exact integral_finsetSum _ fun k _ => h k A

variable (e u m) in
lemma ev_mul (c : ℝ) (φ : E → ℝ) : ev e u m p s (fun Q => c*φ Q) = c*ev e u m p s φ := by
  unfold ev; rw [← avg_mul]; congr 1; funext A; exact integral_const_mul _ _

end sample

/-! ### Second-order expansions -/

/-- The third-order remainder of `f` at `Q` for the second-order term `q`. -/
def rem (f : E → ℝ) (q : E → E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (Q X : E) : ℝ := f (Q+X)-f Q-fderiv ℝ f Q X-q Q X X

/-- The function `f` is bounded, once differentiable and has the second-order term `q`, uniformly. -/
structure Expansion (f : E → ℝ) (q : E → E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (C : ℝ) : Prop where
  smooth : ContDiff ℝ 1 f
  bound : ∀ Q, ‖f Q‖ ≤ C
  slope : ∀ Q, ‖fderiv ℝ f Q‖ ≤ C
  curve : ∀ Q X, |q Q X X| ≤ C*‖X‖^2
  rest : ∀ Q X, |rem f q Q X| ≤ C*‖X‖^3

/-- The difference of `f` across a coin with direction `v`, if the coin has the value `b` at `Q`. -/
def jump (f : E → ℝ) (v : E) (b : Bool) (Q : E) : ℝ := if b then f Q-f (Q-v) else f (Q+v)-f Q

/-- The error if the jump at a coin is replaced by its first two terms. -/
def cost (f : E → ℝ) (q : E → E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (v : E) (b : Bool) (Q : E) : ℝ :=
  |rem f q Q (if b then -v else v)|+if b then 2*|q Q v v| else 0

lemma jump_cost (f : E → ℝ) (q : E → E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (v : E) (b : Bool) (Q : E) :
    |jump f v b Q-fderiv ℝ f Q v-q Q v v| ≤ cost f q v b Q := by
  cases b
  · simp [jump, cost, rem]
  · have : jump f v true Q-fderiv ℝ f Q v-q Q v v = -rem f q Q (-v)-2*q Q v v := by
      simp only [jump, rem, ite_true, map_neg, LinearMap.neg_apply, ← sub_eq_add_neg]; ring
    rw [this, cost, ite_eq_left rfl, ite_eq_left rfl, ← abs_neg (rem _ _ _ _)]
    exact (abs_sub _ _).trans (by rw [abs_mul, abs_two])

/-! ### The interpolation -/

section flow
variable (e : I → E) (u : ι → E) (m : E) {f : E → ℝ} {q : E → E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {C s : ℝ}

/-- The integrand of the derivative. -/
def defect (f : E → ℝ) (q : E → E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (γ : ℝ) (A : ι → Bool) (Q : E) : ℝ :=
  ∑ i, q Q (e i) (e i)-γ*(∑ k, jump f (u k) (A k) Q-fderiv ℝ f Q (∑ k, u k))

lemma defect_le {γ : ℝ} (hγ : 0 ≤ γ) (A : ι → Bool) (Q : E) : |defect e u f q γ A Q| ≤
    |∑ i, q Q (e i) (e i)-γ*∑ k, q Q (u k) (u k)|+γ*∑ k, cost f q (u k) (A k) Q := by
  have : defect e u f q γ A Q = (∑ i, q Q (e i) (e i)-γ*∑ k, q Q (u k) (u k))
      -γ*∑ k, (jump f (u k) (A k) Q-fderiv ℝ f Q (u k)-q Q (u k) (u k)) := by
    rw [defect, map_sum]; simp only [sum_sub_distrib]; ring
  rw [this]
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul, abs_of_nonneg hγ]
  gcongr
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => jump_cost f q _ _ Q)

/-- For fixed coins the mean over the noise is differentiable in the time. -/
lemma point_deriv (hf : Expansion f q C) {P : ℝ → ℝ} {γ : ℝ} (hs : 0 < s) (hP : HasDerivAt P (-γ) s) (A : ι → Bool) :
    Integrable (fun g => ∑ i, q (point e u m (P s) s A g) (e i) (e i)
        +γ*fderiv ℝ f (point e u m (P s) s A g) (∑ k, u k)) (std I) ∧
      HasDerivAt (fun r => heat e f (coins u m (P r) A, √r)) (∫ g, (∑ i, q (point e u m (P s) s A g) (e i) (e i)
        +γ*fderiv ℝ f (point e u m (P s) s A g) (∑ k, u k)) ∂std I) s := by
  have ss := Real.sqrt_pos.2 hs
  obtain ⟨D, hD, Dv⟩ := heat_deriv e hf.smooth hf.slope hf.bound (coins u m (P s) A, √s)
  obtain ⟨int, time⟩ := heat_time e hf.smooth hf.bound hf.rest (B := ∑ i, C*‖e i‖^2) (fun Q =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hf.curve Q _)) ss hD
  obtain ⟨int', slope⟩ := Dv (∑ k, u k, 0)
  simp only [zero_smul, add_zero] at int' slope
  refine ⟨int.add (int'.const_mul γ), ?_⟩
  have mean : HasDerivAt (fun r => coins u m (P r) A) (γ • ∑ k, u k) s := by
    refine (HasDerivAt.fun_sum fun k _ =>
      ((hP.const_sub (if A k then (1:ℝ) else 0)).smul_const (u k))).const_add m |>.congr_deriv ?_
    simp [smul_sum]
  refine (hD.comp_hasDerivAt s (mean.prodMk (Real.hasDerivAt_sqrt hs.ne'))).congr_deriv ?_
  have split : ((γ • ∑ k, u k, 1/(2*√s)) : E × ℝ) =
      γ • ((∑ k, u k, 0) : E × ℝ)+(1/(2*√s)) • ((0:E), (1:ℝ)) := by
    ext <;> simp
  rw [split, map_add, map_smul, map_smul, time, slope, smul_eq_mul, smul_eq_mul]
  refine Eq.trans ?_ (integral_add int (int'.const_mul γ)).symm
  rw [integral_const_mul]
  field_simp; exact add_comm _ _

end flow

end SparseEdge.MicroLaw.Replace
