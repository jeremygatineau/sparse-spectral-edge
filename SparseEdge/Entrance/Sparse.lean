module

public import SparseEdge.Entrance.Mixture
public import SparseEdge.Entrance.Waves
public import SparseEdge.Matrix.Tilt

@[expose] public section


/-! # The entrance law for the tilted sparse matrices

`Sparse` states what is known at one size: the trace bound `Inner` and the refined identity with
its covariance, for all shifts and widths. The primary widths are k = 1, 2, 3, the auxiliary ones
k/2. We use two consequences.

* `primary_wave`: all primary coordinates satisfy the same equation for waves. Hence they converge,
  together with the score, to the Gaussian line (`entrance_law`).
* `bend_rate`: the wave 1 bounds the second differences by a negative power of the time. -/
open MeasureTheory ProbabilityTheory Topology Set Filter
open scoped ContDiff
noncomputable section
namespace SparseEdge.MicroLaw.Drift
open SingularValues

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

/-- A shift, one of the three primary widths, and whether the width is halved. -/
abbrev Idx (Γ : Type*) := Γ × Fin 3 × Bool

/-- The squared width of an index. -/
def wd (α : Idx Γ) : ℝ := ((α.2.1:ℝ)+1)/(if α.2.2 then 2 else 1)
/-- The indices whose width is not halved. -/
def prim (α : Idx Γ) : Prop := α.2.2 = false

omit [Fintype Γ] [DecidableEq Γ] in
/-- The squared widths lie in (0, 3]. -/
lemma wd_bound (α : Idx Γ) : 0 < wd α ∧ wd α ≤ 3 := by
  obtain ⟨r,j,b⟩ := α
  fin_cases j <;> cases b <;> norm_num [wd]

open Resolvent in
/-- The normalized trace of the mixture theorem is a regularized count over its prediction. -/
lemma ratio_reg {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) {a T k : ℝ} (ha : 0 < a) (ht : 0 < T) (hk : 0 < k) :
    ratio T (matrixTest Q a T k) = reg (√k*T*a) Q/(k*T) := by
  rw [ratio,matrixTest_eq _ _ _ hk,reg_diag (by positivity),sum_imagDiag (by positivity),Finset.mul_sum]
  rw [sub_div,div_self ht.ne',add_sub_cancel,Finset.sum_div,Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp
  rw [Real.sq_sqrt hk.le,mul_comm]

/-- All traces at one sample, with the score. -/
def sampleAt (d : ℝ) (T a : ℕ → ℝ) (z : Γ → ℕ → ℂ) (n : ℕ) (A : Sample n) : Pt (Idx Γ) :=
  (fun α => matrixTest (tiltedQ d (T n) (z α.1 n) A) (a n) (T n) (wd α), S d T n A)

/-- The explicit cutoff over all shifts and widths. -/
def cutoff (d : ℝ) (T a : ℕ → ℝ) (z : Γ → ℕ → ℂ) (n : ℕ) (A : Sample n) : ℝ :=
  cut (T n) (sampleAt d T a z n A)

/-- The trace box at the entrance: every Y/√k lies in [1/2,2]. -/
def Inner (d : ℝ) (T a : ℕ → ℝ) (z : Γ → ℕ → ℂ) (n : ℕ) (A : Sample n) : Prop :=
  ∀ α : Idx Γ, 1/2 ≤ ratio (T n) ((sampleAt d T a z n A).1 α) ∧ ratio (T n) ((sampleAt d T a z n A).1 α) ≤ 2

omit [DecidableEq Γ] in
/-- `loss` from the trace estimate. -/
lemma cutoff_loss {d : ℝ} {T a : ℕ → ℝ} {z : Γ → ℕ → ℂ} {n : ℕ} {e : ℝ}
    (h : (tiltedLaw d T n).real {A | ¬ Inner d T a z n A} ≤ e) :
    (∫ A, 1-cutoff d T a z n A ∂tiltedLaw d T n) ≤ e := by
  refine le_trans ?_ h
  rw [← integral_indicator_one (Set.toFinite _).measurableSet]
  refine integral_mono Integrable.of_finite Integrable.of_finite fun A => ?_
  by_cases q : Inner d T a z n A
  · simp [cutoff, cut_one q, q]
  · have := (cut_mem (T n) (sampleAt d T a z n A)).1
    simp only [cutoff, Set.indicator_of_mem (show A ∈ {A | ¬ Inner d T a z n A} from q), Pi.one_apply]
    linarith

/-- The sparse inputs at one size: the trace estimate, the refined identity, the crude bound and the covariance. -/
structure Sparse (d : ℝ) (T a : ℕ → ℝ) (z : Γ → ℕ → ℂ) (o : Γ → ℕ → ℝ) (e D : ℕ → ℝ) (n : ℕ) : Prop where
  small : 0 ≤ e n ∧ e n ≤ 1
  crude : 1 ≤ D n
  trace : (tiltedLaw d T n).real {A | ¬ Inner d T a z n A} ≤ e n
  identity : ∃ Om, Identity (tiltedLaw d T n) (sampleAt d T a z n) wd (fun α => o α.1 n) prim (T n)
    (d/(d-1)) (1/(d-1)) (1/√d) (e n) (D n) Om

variable {d : ℝ} {T a : ℕ → ℝ} {z : Γ → ℕ → ℂ} {o : Γ → ℕ → ℝ} {O : ℝ} {e D : ℕ → ℝ}

/-- The primary coordinates U_{r,k} = V_{r,k}+o_r+ck, k = 1, 2, 3, and the score. -/
abbrev primary (d : ℝ) (T a : ℕ → ℝ) (z : Γ → ℕ → ℂ) (o : Γ → ℕ → ℝ) :
    ∀ n, Sample n → (Γ × Fin 3 → ℝ) × ℝ :=
  traceVector (fun r n => tiltedQ d (T n) (z r n)) a T o (d/(d-1)) (S d T)

/-- The error e+D/T tends to zero if it does so after multiplication by a power of the time. -/
lemma small_of_rate (ht : ∀ n, 0 < T n) (hT : Tendsto T atTop atTop)
    (inp : ∀ᶠ n in atTop, Sparse d T a z o e D n) {ε : ℝ} (hε : 0 ≤ ε)
    (rate : Tendsto (fun n => T n^ε*(e n+D n/T n)) atTop (𝓝 0)) :
    Tendsto (fun n => e n+D n/T n) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ rate
  all_goals filter_upwards [inp, hT.eventually_ge_atTop 1] with n i t
  all_goals have δ : 0 ≤ e n+D n/T n := add_nonneg i.small.1 (div_nonneg (by linarith [i.crude]) (ht n).le)
  · exact δ
  · exact le_mul_of_one_le_left δ (Real.one_le_rpow t hε)

/-- The equation for waves in the primary coordinates at one size, for any statistic `s` that satisfies the refined
identity with the constant ρ. The constant C does not depend on the size. -/
lemma statistic_wave (hd : 1 < d) (O ρ : ℝ) (ξ : Γ × Fin 3 → ℝ) (t : ℝ) : ∃ C, ∀ {T a : ℕ → ℝ} {z : Γ → ℕ → ℂ}
      {o : Γ → ℕ → ℝ} {s : ∀ n, Sample n → ℝ} {n : ℕ} {e D : ℝ}
      {Om : Idx Γ → Idx Γ → (Pt (Idx Γ) → ℂ) → ℂ}, (∀ r, |o r n| ≤ O) → 1 ≤ T n → 0 ≤ e → e ≤ 1 → 1 ≤ D →
      Identity (tiltedLaw d T n) (fun A => ((sampleAt d T a z n A).1, s n A)) wd (fun α => o α.1 n) prim (T n)
        (d/(d-1)) (1/(d-1)) ρ e D Om → ∀ y ∈ Icc (0:ℝ) 1, ∀ k,
      let u := traceVector (fun r n => tiltedQ d (T n) (z r n)) a T o (d/(d-1)) s n
      let f w := (cutoff d T a z n w : ℂ)*Complex.exp ((y*∑ k, ξ k*(u w).1 k+t*(u w).2 : ℝ)*Complex.I)
      ‖∫ w, ((u w).1 k : ℂ)*f w ∂tiltedLaw d T n-
        Complex.I*(1/(d-1)*(y*∑ k, ξ k)+ρ*t : ℝ)*∫ w, f w ∂tiltedLaw d T n‖ ≤ C*(e+D/T n) := by
  obtain ⟨C, hC⟩ := Identity.waves (Idx Γ) O (d/(d-1)*3) (∑ k, |ξ k|+|t|+|ρ*t|)
  have c0 : 0 < d/(d-1) := div_pos (by linarith) (by linarith)
  refine ⟨C, fun {T a z o s n e D Om} ho hn e0 e1 D1 q y hy k => ?_⟩
  let ξ' (α : Idx Γ) : ℝ := if α.2.2 then 0 else y*ξ (α.1, α.2.1)
  let b := y*∑ k : Γ × Fin 3, ξ k*(o k.1 n+d/(d-1)*(k.2+1))
  have sum (f : Idx Γ → ℝ) : ∑ α, ξ' α*f α = y*∑ k : Γ × Fin 3, ξ k*f (k.1, k.2, false) := by
    simp [Fintype.sum_prod_type, ξ', Finset.mul_sum, mul_assoc]
  have wk (k : Γ × Fin 3) : wd (k.1, k.2, false) = k.2+1 := by simp [wd]
  let u := traceVector (fun r n => tiltedQ d (T n) (z r n)) a T o (d/(d-1)) s n
  have w (A : Sample n) : wave ξ' t b ((sampleAt d T a z n A).1, s n A) =
      Complex.exp ((y*∑ k, ξ k*(u A).1 k+t*(u A).2 : ℝ)*Complex.I) := by
    rw [wave, phase_apply, sum]
    congr 3
    simp only [b, u, traceVector, sampleAt, wk, mul_add, Finset.sum_add_distrib]
    ring
  have := hC q hn e0 e1 D1 (fun α => ho α.1) (fun α => ?_) (ξ := ξ') (t := t) b ?_ ?_
    (α := (k.1, k.2, false)) rfl
  · have s1 : ∑ β, ξ' β = y*∑ k, ξ k := by simpa using sum 1
    simp only [w, s1] at this
    refine le_trans (le_of_eq ?_) this
    congr 3
    funext A
    simp only [u, traceVector, sampleAt, wk, cutoff, cut]
  · rw [abs_of_pos (mul_pos c0 (wd_bound α).1)]
    exact mul_le_mul_of_nonneg_left (wd_bound α).2 c0.le
  · have : ∑ β, |ξ' β| = y*∑ k, |ξ k| := by
      simp [Fintype.sum_prod_type, ξ', apply_ite abs, abs_mul, abs_of_nonneg hy.1, Finset.mul_sum]
    rw [this]
    gcongr
    exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => abs_nonneg _) hy.2
  · intro β hβ
    simp only [prim, Bool.not_eq_false] at hβ
    simp [ξ', hβ]

section
variable (hd : 1 < d) (hT : Tendsto T atTop atTop) (ho : ∀ r i, |o r i| ≤ O)
  (inp : ∀ᶠ n in atTop, Sparse d T a z o e D n)
include hd hT ho inp

/-- The equation for waves in the primary coordinates. -/
lemma primary_wave (ξ : Γ × Fin 3 → ℝ) (t : ℝ) : ∃ C, ∀ᶠ n in atTop, ∀ y ∈ Icc (0:ℝ) 1, ∀ k,
      let u := primary d T a z o n
      let f w := (cutoff d T a z n w : ℂ)*Complex.exp ((y*∑ k, ξ k*(u w).1 k+t*(u w).2 : ℝ)*Complex.I)
      ‖∫ w, ((u w).1 k : ℂ)*f w ∂tiltedLaw d T n-
        Complex.I*(1/(d-1)*(y*∑ k, ξ k)+1/√d*t : ℝ)*∫ w, f w ∂tiltedLaw d T n‖ ≤ C*(e n+D n/T n) := by
  obtain ⟨C, hC⟩ := statistic_wave (Γ := Γ) hd O (1/√d) ξ t
  refine ⟨C, ?_⟩
  filter_upwards [inp, hT.eventually_ge_atTop 1] with n i hn y hy k
  obtain ⟨Om, q⟩ := i.identity
  exact hC (fun r => ho r n) hn i.small.1 i.small.2 i.crude q y hy k

/-- **The entrance law.** The primary coordinates and the score converge to the Gaussian line. -/
theorem entrance_law (ht : ∀ n, 0 < T n) (slow : Tendsto (fun n : ℕ => T n/√n) atTop (𝓝 0))
    (small : Tendsto (fun n => e n+D n/T n) atTop (𝓝 0)) :
    TendstoInDistribution (primary d T a z o) atTop (fun p : ℝ × ℝ => (fun _ => p.1, p.2))
      (tiltedLaw d T) (gaussPair (1/(d-1)) (1/√d)) := by
  have d1 : 0 < d-1 := by linarith
  have hr : (1/√d)^2 ≤ 1/(d-1) := by
    rw [div_pow, Real.sq_sqrt (by linarith), one_pow]
    exact one_div_le_one_div_of_le d1 (by linarith)
  refine law_of_waves (χ := cutoff d T a z) hr (fun n w => (cut_mem _ _).2) ?_
    (tilt_char (by linarith) slow) small fun ξ t => primary_wave hd hT ho inp ξ t
  refine squeeze_zero' (.of_forall fun n => integral_nonneg fun w => sub_nonneg.2 (cut_mem _ _).2) ?_ small
  filter_upwards [inp] with n i
  exact (cutoff_loss i.trace).trans (le_add_of_nonneg_right (div_nonneg (by linarith [i.crude]) (ht n).le))

/-- **The rate for the second differences.** The wave 1 gives E χ U_{r,k} = O(e+D/T), and the second
difference in k of the coordinates U_{r,k} is the one of the traces. -/
lemma bend_rate (ha : ∀ n, 0 < a n) (ht : ∀ n, 0 < T n) {ε : ℝ}
    (rate : Tendsto (fun n => T n^ε*(e n+D n/T n)) atTop (𝓝 0)) (r : Γ) :
    Tendsto (fun n => T n^ε*∫ w, min 1 (matrixBend (tiltedQ d (T n) (z r n) w) (a n) (T n)) ∂tiltedLaw d T n)
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := primary_wave hd hT ho inp 0 0
  refine squeeze_zero' (.of_forall fun n => mul_nonneg (Real.rpow_nonneg (ht n).le _)
    (integral_nonneg fun w => le_min zero_le_one (matrixBend_nonneg _ (ha n) (ht n)))) ?_
    (by simpa using rate.const_mul (1+4*C))
  filter_upwards [hC, inp] with n h i
  let u k w := (primary d T a z o n w).1 k
  let χ := cutoff d T a z n
  have b (k) : |∫ w, u k w*χ w ∂tiltedLaw d T n| ≤ C*(e n+D n/T n) := by
    have := h 0 ⟨le_rfl, zero_le_one⟩ k
    simpa [← Complex.ofReal_mul, integral_complex_ofReal] using this
  have p (w) : min 1 (matrixBend (tiltedQ d (T n) (z r n) w) (a n) (T n)) ≤
      (1-χ w)+(u (r,0) w*χ w-2*(u (r,1) w*χ w)+u (r,2) w*χ w) := by
    have e : matrixBend (tiltedQ d (T n) (z r n) w) (a n) (T n) = u (r,0) w-2*u (r,1) w+u (r,2) w := by
      simp [u, primary, traceVector, matrixBend]; ring_nf
    have hχ : χ w ∈ Icc (0:ℝ) 1 := cut_mem _ _
    rw [e, show u (r,0) w*χ w-2*(u (r,1) w*χ w)+u (r,2) w*χ w = (u (r,0) w-2*u (r,1) w+u (r,2) w)*χ w by ring]
    generalize u (r,0) w-2*u (r,1) w+u (r,2) w = y
    nlinarith only [mul_le_mul_of_nonneg_left (min_le_left 1 y) (sub_nonneg.2 hχ.2),
      mul_le_mul_of_nonneg_left (min_le_right 1 y) hχ.1]
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (ht n).le _)
  integrate p
  have l := cutoff_loss i.trace
  mean_simp at l
  have δ : 0 ≤ D n/T n := div_nonneg (by linarith [i.crude]) (ht n).le
  linarith [abs_le.1 (b (r,0)), abs_le.1 (b (r,1)), abs_le.1 (b (r,2))]


end

end SparseEdge.MicroLaw.Drift
