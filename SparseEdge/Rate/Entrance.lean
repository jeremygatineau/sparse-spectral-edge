module

public import SparseEdge.Rate.Main
public import SparseEdge.Rate.Vector

@[expose] public section


/-! # The entrance law at any fixed power of n

An error D/T means a bound by C(ε) n^ε/T for every sufficiently small
positive ε. No separation of the shifts is required. The same error works
for the common equation and the smooth vector comparison.
-/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ContDiff
noncomputable section
namespace SparseEdge.MicroLaw.Rate
open Drift Closing

variable {Γ : Type} [Fintype Γ] [DecidableEq Γ]
  {d : ℝ≥0} {z : Γ → ℕ → ℂ} {o : Γ → ℕ → ℝ} {O θ ε : ℝ}
  (hd : 1 < (d:ℝ)) (ho : ∀ i n, |o i n| ≤ O)
  (rad : ∀ᶠ n : ℕ in atTop, ∀ i, ‖z i n‖^2 = 1+o i n/√n)
  (θ8 : θ ≤ 1/8) (e0 : 0 < ε) (eθ : ε ≤ θ)
include hd ho rad θ8 e0 eθ

/-- The balance with the same subpower loss on both errors. -/
theorem sparse_power : ∀ᶠ n in atTop, Sparse d (power θ) scale z o
    (fun m => (m:ℝ)^ε/power θ m) (fun m => (m:ℝ)^ε) n := by
  have t0 := e0.trans_le eθ
  obtain ⟨C,_,h⟩ := TraceLaw.entrance_at hd ho rad t0 θ8
  refine sparse_balance_at (ζ := ε/65) (by positivity) (by linarith) θ8 ?_ ?_ hd ho rad ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    rw [power_eq t0.le hn, ← Real.rpow_sub (by linarith), show 65*(ε/65) = ε by ring]
    exact ⟨le_rfl, Real.rpow_le_one_of_one_le_of_nonpos n1 (by linarith)⟩
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
  · filter_upwards [h, subpower_small (Green.Micro.sp_const C) e0] with n hn hc
    exact hn.trans (div_le_div_of_nonneg_right hc (power_pos _ _).le)

/-- The common equation with the cutoff and score estimates on the same scale. -/
theorem common_power (τ : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    let δ := C*((n:ℝ)^ε/power θ n)
    Tested (tiltedLaw d (power θ) n) (sampleAt d (power θ) scale z n)
      (fun α => o α.1 n+d/(d-1)*wd α) prim (power θ n) (1/(d-1)) (1/√d) δ ∧
    (∫ w, 1-cutoff d (power θ) scale z n w ∂tiltedLaw d (power θ) n) ≤ δ ∧
    ‖(∫ w, Complex.exp ((τ*S d (power θ) n w : ℝ)*Complex.I) ∂tiltedLaw d (power θ) n)-
      (Real.exp (-(τ^2/2)) : ℂ)‖ ≤ δ := by
  have c0 : 0 < (d:ℝ)/(d-1) := div_pos (by linarith) (by linarith)
  obtain ⟨C,C0,h⟩ := identity_tests (Idx Γ) O ((d:ℝ)/(d-1)*3) 1 zero_le_one
  obtain ⟨B,B0,hB⟩ := score_rate hd τ
  refine ⟨2*C+1+B, by positivity, ?_⟩
  filter_upwards [sparse_power hd ho rad θ8 e0 eθ, hB, power_slow θ8, eventually_gt_atTop 0] with n i sc t8 hn
  have big : 1 ≤ (n:ℝ)^ε := Real.one_le_rpow (by exact_mod_cast hn) e0.le
  have t := power_pos θ n
  have a : 0 ≤ (n:ℝ)^ε/power θ n := by positivity
  obtain ⟨Om,q⟩ := i.identity
  have key := h q (power_one _ _) i.small.1 i.small.2 i.crude (fun α => ho α.1 n) (fun α => by
    rw [abs_of_pos (mul_pos c0 (wd_bound α).1)]; exact mul_le_mul_of_nonneg_left (wd_bound α).2 c0.le)
    (by rw [abs_of_nonneg (by positivity)]; exact (div_le_one (by positivity)).2 (Real.one_le_sqrt.2 hd.le))
  refine ⟨fun φ M tf free α ha => (key φ M tf free α ha).trans (mul_le_mul_of_nonneg_left ?_ tf.nonneg),
    (cutoff_loss i.trace).trans (le_mul_of_one_le_left a (by linarith)), ?_⟩
  · nlinarith [mul_nonneg B0 a]
  · refine (sc _ (power_one _ _) t8).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((show B ≤ 2*C+1+B by linarith).trans
      (le_mul_of_one_le_right (by positivity) big)) t.le

/-- G.7(ii), uniform over smooth tests of all primary coordinates, including tests depending on n. -/
theorem entrance_power [Nonempty Γ] (τ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (F : (Γ × Fin 3 → ℝ) → ℝ) (M : ℝ), ContDiff ℝ 3 F →
      (∀ k : ℕ, k ≤ 3 → ∀ y, ‖iteratedFDeriv ℝ k F y‖ ≤ M) →
    ‖(∫ w, Complex.exp ((τ*S d (power θ) n w : ℝ)*Complex.I)*
        (F (primary d (power θ) scale z o n w).1 : ℂ) ∂tiltedLaw d (power θ) n)-
      ∫ p, Complex.exp ((τ*p.2 : ℝ)*Complex.I)*(F (fun _ => p.1) : ℂ) ∂gaussPair (1/(d-1)) (1/√d)‖ ≤
        C*M*((n:ℝ)^ε/power θ n) := by
  have d1 : 0 < (d:ℝ)-1 := by linarith
  have v0 : 0 < 1/((d:ℝ)-1) := by positivity
  have hr : (1/√(d:ℝ))^2 ≤ 1/((d:ℝ)-1) := by
    rw [div_pow, Real.sq_sqrt (by linarith), one_pow]; exact one_div_le_one_div_of_le d1 (by linarith)
  let r (j : Γ × Fin 3) : Idx Γ := (j.1,j.2,false)
  obtain ⟨C,C0,hC⟩ := Tested.vector τ v0 hr r
  obtain ⟨B,B0,hB⟩ := common_power hd ho rad θ8 e0 eθ τ
  refine ⟨C*B, by positivity, ?_⟩
  filter_upwards [hB, eventually_gt_atTop 0] with n h hn F M hf bd
  have t := power_pos θ n
  obtain ⟨a,b,c⟩ := h
  obtain ⟨i⟩ := ‹Nonempty Γ›
  have q := hC a (by positivity) ⟨(i,0,false), rfl⟩ (fun _ => rfl) b c hf bd
  simp only [r, sampleAt, primary, traceVector, wd, Bool.false_eq_true, ↓reduceIte, div_one, add_assoc] at q ⊢
  exact q.trans_eq (by ring)

end SparseEdge.MicroLaw.Rate
