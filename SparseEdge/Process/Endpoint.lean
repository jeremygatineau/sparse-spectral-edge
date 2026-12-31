module

public import SparseEdge.Balance.Close
public import SparseEdge.Noise.UpperTail
public import SparseEdge.Process.Separated
public import SparseEdge.Process.Traces

@[expose] public section


/-! # Noisy counts at concrete scales

`noisy_count`: the trace bound along the noisy flow. By the trace law the count at a width η between n^(-9/20) and
n^(-1/3) is at most of order nη^(4/3) for every tilt s ≤ n^(1/8) (`TraceLaw.sparse_count_at`). The Gaussian noise of the
flow is added once. By `noise_tail` it lifts the count at most by a small power of n. `wide` is the case
η = n^(-9/20). -/
open MeasureTheory Filter Topology Finset
open scoped NNReal ComplexConjugate
noncomputable section
namespace SparseEdge.MicroLaw.Closing
open Signed Drift Replace Process SingularValues Resolvent
variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

section wide
variable {z : Γ → ℕ → ℂ} {o : Γ → ℕ → ℝ} {O : ℝ} {d : ℝ≥0}

/-- Upper tails of the noisy count are measurable. -/
lemma noisy_above {n : ℕ} (s t u M : ℝ) (z : ℂ) (N : Noise) :
    MeasurableSet {x : Sample n × Gauss n N | M < reg u (tiltedQ d s z x.1+perturb N t x.2)} :=
  measurableSet_lt measurable_const (measurable_reg fun j k =>
    ((measurable_of_finite fun A : Sample n => tiltedQ d s z A j k).comp measurable_fst).add
      ((perturb_meas _ _ j k).comp measurable_snd))

/-- The trace bound along the flow needs the noisy count of one matrix at a time. The width u and the bound R are free. -/
lemma wide_of_counts {n : ℕ} {a s u R p : ℝ} (ha : 0 < a) (hu : 0 < u) (x : Γ → ℂ) (Z : Γ → Noise)
    (count : ∀ i, ((bernoulliMatrix n (tilt d s n)).prod (std (Fin n × Fin n × Fin (Z i).c))).real
      {y | R < reg (a*u) (tiltedQ d s (x i) y.1+perturb (Z i) (a*√s) y.2)} ≤ p) :
    noisy d a x Z n s ((wideBad Γ n u R).indicator fun _ => 1) ≤ Fintype.card Γ*p := by
  let E := fun i => {y : Sample n × Gauss n (Z i) | R < reg (a*u) (tiltedQ d s (x i) y.1+perturb (Z i) (a*√s) y.2)}
  rw [noisy_event _ _ _ _ _ (wide_open hu _)]
  refine (measureReal_mono (s₂ := ⋃ i, slotSample Z i ⁻¹' E i) ?_).trans
    ((measureReal_iUnion_fintype_le _).trans ((sum_le_sum (g := fun _ => p) fun i _ => ?_).trans_eq ?_))
  · rintro y ⟨i,hi⟩
    refine Set.mem_iUnion.mpr ⟨i,?_⟩
    have eq := (scale_res hu ((draw d a x Z n s y.1 y.2).1 i) ha).2
    rw [draw_scale ha] at eq
    exact lt_of_lt_of_eq hi eq.symm
  · rw [(slot_law d s Z i).measureReal_preimage (noisy_above _ _ _ _ _ _).nullMeasurableSet]
    exact count i
  · rw [sum_const,card_univ,nsmul_eq_mul]

omit [Fintype Γ] [DecidableEq Γ] in
/-- **The count with noise at a free width η.** Without noise the count is at most 4nη^(4/3) (`sparse_count_at`). The noise
does not lift it above A times nη^(4/3), up to a power of 1/A of any order. -/
theorem noisy_count_times (hd : 1 < (d:ℝ)) (ho : ∀ i n, |o i n| ≤ O)
    (rad : ∀ᶠ n : ℕ in atTop, ∀ i, ‖z i n‖^2 = 1+o i n/√n) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ s ∈ Set.Icc 0 ((n:ℝ)^(1/8:ℝ)), ∀ σ ∈ Set.Icc 0 ((n:ℝ)^(1/8:ℝ)),
    ∀ i, ∀ η ∈ Set.Icc ((n:ℝ)^(-(9/20):ℝ)) ((n:ℝ)^(-(1/3):ℝ)), ∀ (N : Noise) (k : ℕ)
      (A : ℝ), 4*((k+1)*(8*k+18)) ≤ A → A ≤ (n:ℝ)^(1/40:ℝ) →
      ((bernoulliMatrix n (tilt d s n)).prod (std (Fin n × Fin n × Fin N.c))).real
        {x | A*(n*η^(4/3:ℝ)) < reg η (tiltedQ d s (z i n) x.1+perturb N (((n:ℝ)^(-(1/4):ℝ))^3*√σ) x.2)} ≤
      C/(n*η^(4/3:ℝ))+2^(k+2)*(5/A)^(2*(k+1)) := by
  obtain ⟨C,C0,count⟩ := TraceLaw.sparse_count_at hd ho rad
  refine ⟨C,C0,?_⟩
  filter_upwards [count,eventually_gt_atTop 0] with n sparse hn s hs σ hσ i η ⟨w0,w1⟩ N k A hA A1
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have np : (0:ℝ) < n := by linarith
  have ηp : 0 < η := (by positivity : 0 < (n:ℝ)^(-(9/20):ℝ)).trans_le w0
  have k1 : 1 ≤ 4*(((k:ℝ)+1)*(8*k+18)) := by
    have := Nat.cast_nonneg (α := ℝ) k
    nlinarith [mul_nonneg this this]
  have A0 : 0 < A := by linarith
  have q1 : 1 ≤ n*η^(4/3:ℝ) := by scale [n1,w0]
  set q := n*η^(4/3:ℝ) with hq
  set K := 4*(((k:ℝ)+1)*(8*k+18))
  let W := {B : Sample n | 4*q < reg η (tiltedQ d s (z i n) B)}
  have mW : MeasurableSet W := (Set.toFinite W).measurableSet
  refine (measureReal_mono (s₂ := Prod.fst ⁻¹' W ∪ (_ ∩ Prod.fst ⁻¹' Wᶜ)) fun x hx =>
    (em (x.1 ∈ W)).imp id fun h => ⟨hx,h⟩).trans ((measureReal_union_le _ _).trans ?_)
  refine add_le_add ?_ (prod_tail _ _ ((noisy_above _ _ _ _ _ _).inter (measurable_fst mW.compl))
    (by positivity) fun B => ?_)
  · rw [measurePreserving_fst.measureReal_preimage mW.nullMeasurableSet]
    exact sparse s hs i η ⟨w0,w1⟩
  by_cases hB : B ∈ W
  · refine (measureReal_mono (s₂ := ∅) fun g hg => (hg.2 hB).elim).trans ?_
    rw [measureReal_empty]; positivity
  have low : reg η (tiltedQ d s (z i n) B) ≤ 4*q := le_of_not_gt hB
  have pos := reg_nonneg ηp (tiltedQ d s (z i n) B)
  have tail := noise_tail N (tiltedQ d s (z i n) B) k ηp (by nlinarith : 1 ≤ A*q)
    (by positivity : 0 ≤ ((n:ℝ)^(-(1/4):ℝ))^3*√σ) ?_
  · refine (measureReal_mono fun g hg => ?_).trans (tail.trans ?_)
    · exact (le_of_lt hg.1 : A*q ≤ _)
    gcongr 2^(k+2)*?_^_
    rw [div_le_div_iff₀ (by positivity) A0]
    nlinarith
  · rw [mul_pow,Real.sq_sqrt hσ.1]
    calc K*(A*q)*((((n:ℝ)^(-(1/4):ℝ))^3)^2*σ) ≤ A*(A*q)*((((n:ℝ)^(-(1/4):ℝ))^3)^2*(n:ℝ)^(1/8:ℝ)) := by
          have s0 := hσ.1; have := hσ.2; gcongr
      _ ≤ _ := by rw [hq]; scale [n1,w0,A1,A0]

omit [Fintype Γ] [DecidableEq Γ] in
/-- The count along the diagonal of the two times. -/
theorem noisy_count (hd : 1 < (d:ℝ)) (ho : ∀ i n, |o i n| ≤ O)
    (rad : ∀ᶠ n : ℕ in atTop, ∀ i, ‖z i n‖^2 = 1+o i n/√n) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ s ∈ Set.Icc 0 ((n:ℝ)^(1/8:ℝ)), ∀ i, ∀ η ∈ Set.Icc ((n:ℝ)^(-(9/20):ℝ)) ((n:ℝ)^(-(1/3):ℝ)), ∀ (N : Noise) (k : ℕ)
      (A : ℝ), 4*((k+1)*(8*k+18)) ≤ A → A ≤ (n:ℝ)^(1/40:ℝ) →
      ((bernoulliMatrix n (tilt d s n)).prod (std (Fin n × Fin n × Fin N.c))).real
        {x | A*(n*η^(4/3:ℝ)) < reg η (tiltedQ d s (z i n) x.1+perturb N (((n:ℝ)^(-(1/4):ℝ))^3*√s) x.2)} ≤
      C/(n*η^(4/3:ℝ))+2^(k+2)*(5/A)^(2*(k+1)) := by
  obtain ⟨C,C0,count⟩ := noisy_count_times hd ho rad
  exact ⟨C,C0,count.mono fun n h s hs => h s hs s hs⟩

/-- **The trace along the noisy flow**, at the single width n^(-9/20). -/
theorem wide (hd : 1 < (d:ℝ)) (ho : ∀ i n, |o i n| ≤ O)
    (rad : ∀ᶠ n : ℕ in atTop, ∀ i, ‖z i n‖^2 = 1+o i n/√n) (Z : Γ → Noise) :
    WideTrace d time scale z Z := by
  obtain ⟨C,C0,count⟩ := noisy_count hd ho rad
  filter_upwards [count,slow,scaling,eventually_gt_atTop 0,root_large.eventually_ge_atTop 672,
    root_large.eventually_ge_atTop (Fintype.card Γ*(C+2^5*5^8))] with n count slow sc hn big big' s hs
  have y1 := root_one n
  have y0 := root_pos n
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hy : root40 n = (n:ℝ)^(1/40:ℝ) := max_eq_right (Real.one_le_rpow h1 (by norm_num))
  obtain ⟨e40,e30,-⟩ := root_scale hn
  have width : scale n*root40 n^12 = 1/root40 n^18 := by rw [sc,e30]; field_simp
  have mass : (n:ℝ)*(1/root40 n^18)^(4/3:ℝ) = root40 n^16 := by rw [e40]; scale []
  refine (wide_of_counts (p := (C+2^5*5^8)/root40 n^7) (scale_pos n) (by positivity) _ Z fun i => ?_).trans ?_
  · have key := count s ⟨hs.1.le,hs.2.le.trans slow⟩ i (1/root40 n^18)
      ⟨by rw [hy]; scale [h1],by rw [hy]; scale [h1]⟩ (Z i) 3 (root40 n) (by norm_num; linarith) hy.le
    rw [mass,← sc,← pow_succ'] at key
    rw [width]
    refine key.trans ?_
    rw [add_div]
    refine add_le_add (div_le_div_of_nonneg_left C0 (by positivity) (pow_le_pow_right₀ y1 (by decide))) ?_
    calc 2^(3+2)*(5/root40 n)^(2*(3+1)) = 2^5*5^8/root40 n^8 := by rw [div_pow]; ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ y1 (by decide))
  · rw [← mul_div_assoc]
    exact (div_le_div_of_nonneg_right big' (by positivity : 0 ≤ root40 n^7)).trans_eq (by field_simp)

end wide

end SparseEdge.MicroLaw.Closing
