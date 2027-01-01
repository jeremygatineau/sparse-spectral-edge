module

public import SparseEdge.Nearby.DataLaw
public import SparseEdge.Rate.Entrance
public import SparseEdge.Prediction.Interface

@[expose] public section


/-! # One shift near the unit circle at the time n^θ

Let T = n^θ with 0 < θ ≤ 1/8. For a unit number v and w in a disk let K_w be the scaled matrix `nearbyAt` of the graph
retained at the time T, and F_v(w) = T K_w⁻¹. For one w, with probability at least 1 - T^(-1/8),

  ‖F_v(w)‖² = ‖F_u(0)‖² - 2 Re v̄w + o(1),   ‖F_v(w)F_v(w)*‖² = d/(d-1) + o(1),   T²‖K_w⁻¹‖² ≤ T^(-1/4),

and ‖F_u(0)‖² - T is the first primary coordinate of the entrance law up to o(1) (`Good`, `good_uniform`). So the trace and
the score converge in law to the Gaussian pair (`trace_law`), and ‖F_u(0)‖² - T is of lower order than √T (`trace_tight`).
The case θ = 1/16 is `Nearby/DataShift` and `Nearby/DataLaw`. -/
open MeasureTheory ProbabilityTheory Topology Set Filter Matrix Metric
open scoped NNReal Matrix.Norms.Frobenius ComplexConjugate
noncomputable section
namespace SparseEdge.Prediction.Early
open MicroLaw MicroLaw.Drift MicroLaw.Closing SingularValues Resolvent
open Nearby (field slopeOf coordinate_close bend_tail list_norms law_shift)

/-- The matrices form a pencil. -/
lemma nearby_pencil (θ d : ℝ) (v w : ℂ) (n : ℕ) (A : Sample n) :
    Eigen.pencil (nearbyAt θ d v 0 n A) (slopeOf n) w = nearbyAt θ d v w n A := by
  ext i j
  by_cases h : i = j <;> simp [Eigen.pencil, nearbyAt, tiltedQ, shifted, slopeOf, h] <;> ring

/-- The scaled inverse F_v(w) = T K_w⁻¹. -/
def inverse (θ d : ℝ) (v w : ℂ) (n : ℕ) (A : Sample n) : Matrix (Fin n) (Fin n) ℂ :=
  field (power θ n) (nearbyAt θ d v 0 n A) (slopeOf n) w

lemma inverse_eq (θ d : ℝ) (v w : ℂ) (n : ℕ) (A : Sample n) :
    inverse θ d v w n A = (power θ n:ℂ) • (nearbyAt θ d v w n A)⁻¹ := by
  rw [inverse, field, nearby_pencil]

/-- The event of the one-shift estimate. -/
structure Good (θ d δ : ℝ) (u v w : ℂ) (n : ℕ) (A : Sample n) : Prop where
  det : (nearbyAt θ d v w n A).det ≠ 0
  two : |‖inverse θ d v w n A‖^2-‖inverse θ d u 0 n A‖^2+2*(conj v*w).re| ≤ δ
  four : |‖inverse θ d v w n A*(inverse θ d v w n A)ᴴ‖^2-d/(d-1)| ≤ δ
  small : (power θ n*Pencil.opNorm (nearbyAt θ d v w n A)⁻¹)^2 ≤ power θ n^(-(1/4):ℝ)
  base : |‖inverse θ d u 0 n A‖^2-power θ n-
    (matrixTest (tiltedQ d (power θ n) u A) (Closing.scale n) (power θ n) 1+d/(d-1))| ≤ δ

variable {θ : ℝ}

/-- The rate of the balance with a small loss. -/
lemma fast_rate (θ0 : 0 < θ) : Tendsto (fun n : ℕ => power θ n^(1-1/32:ℝ)*
    ((n:ℝ)^(θ/64)/power θ n+(n:ℝ)^(θ/64)/power θ n)) atTop (𝓝 0) := by
  have q := ((tendsto_rpow_neg_atTop (show 0 < θ/64 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul 2
  rw [mul_zero] at q
  refine q.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  change 2*(n:ℝ)^(-(θ/64)) = _
  rw [power_eq θ0.le hn, ← Real.rpow_mul n0.le, ← two_mul, ← Real.rpow_sub n0, mul_left_comm, ← Real.rpow_add n0]
  congr 2; ring

section
variable (θ0 : 0 < θ) (θ8 : θ ≤ 1/8) {d : ℝ≥0} (hd : 1 < (d:ℝ)) {u : ℕ → ℂ} (hu : ∀ n, ‖u n‖ = 1)
include θ0 θ8 hd hu

section
variable {v : ℕ → ℂ} (hv : ∀ n, ‖v n‖ = 1)
include hv

/-- **The one-shift estimate along a sequence.** -/
theorem good_sequence {ρ δ : ℝ} (hδ : 0 < δ)
    {ω : ℕ → ℂ} (hω : ∀ n, ‖ω n‖ ≤ ρ) :
    ∀ᶠ n in atTop, (tiltedLaw d (power θ) n).real {A | ¬ Good θ d δ (u n) (v n) (ω n) n A} ≤ power θ n^(-(1/8):ℝ) := by
  have d0 : (0:ℝ) < d := one_pos.trans hd
  have ρ0 : 0 ≤ ρ := (norm_nonneg _).trans (hω 0)
  let z : Bool → ℕ → ℂ := fun b n => if b then v n+ω n/√n else u n
  let o : Bool → ℕ → ℝ := fun b n => if b then 2*(conj (v n)*ω n).re+‖ω n‖^2/√n else 0
  have vω (n) : |(conj (v n)*ω n).re| ≤ ρ := (Complex.abs_re_le_norm _).trans (by
    rw [norm_mul, Complex.norm_conj, hv, one_mul]; exact hω n)
  have q (n : ℕ) : 0 ≤ ‖ω n‖^2/√n ∧ ‖ω n‖^2/√n ≤ ρ^2/√n :=
    ⟨by positivity, by gcongr; exact hω n⟩
  have ho : ∀ r n, |o r n| ≤ 2*ρ+ρ^2 := fun r n => by
    cases r
    · simp only [o]; simp; positivity
    · simp only [o, ite_true]
      have a := abs_le.1 (vω n)
      have b : ρ^2/√n ≤ ρ^2 := by
        rcases n.eq_zero_or_pos with rfl | h
        · simp; positivity
        · exact div_le_self (sq_nonneg _) (Real.one_le_sqrt.2 (by exact_mod_cast h))
      exact abs_le.2 ⟨by linarith [(q n).1, sq_nonneg ρ], by linarith [(q n).2]⟩
  have rad : ∀ᶠ n : ℕ in atTop, ∀ r, ‖z r n‖^2 = 1+o r n/√n := by
    filter_upwards [eventually_gt_atTop 0] with n hn r
    have s0 : (√n:ℝ) ≠ 0 := by positivity
    cases r
    · simp [z, o, hu]
    · have e : ‖v n+ω n/√n‖^2 = ‖v n‖^2+2*(conj (v n)*(ω n/√n)).re+‖ω n/√n‖^2 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add]
        have : (conj (v n)*(ω n/√n)).re = (v n*conj (ω n/√n)).re := by
          rw [← Complex.conj_re, map_mul, Complex.conj_conj]
        rw [this]; ring
      have r1 : (conj (v n)*(ω n/√n)).re = (conj (v n)*ω n).re/√n := by
        rw [← mul_div_assoc, Complex.div_ofReal_re]
      have r2 : ‖ω n/(√n:ℂ)‖ = ‖ω n‖/√n := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      simp only [z, o, ite_true]
      rw [e, r1, r2, hv]; field_simp; ring
  have inp := Rate.sparse_power hd ho rad θ8 (by positivity : 0 < θ/64) (by linarith)
  have fast := fast_rate θ0
  let E (n : ℕ) := (n:ℝ)^(θ/64)
  have T0 := power_pos θ
  have δ8 : 0 < δ/8 := by positivity
  obtain ⟨C₁, c1⟩ := coordinate_close hd (power_large θ0) ho inp (true,0) (false,0) δ8
  obtain ⟨C₂, c2⟩ := coordinate_close hd (power_large θ0) ho inp (true,1) (true,0) δ8
  obtain ⟨C₃, c3⟩ := coordinate_close hd (power_large θ0) ho inp (false,1) (false,0) δ8
  have b := fun r => bend_tail (κ := 3/4) hd (power_large θ0) ho inp scale_pos T0 (by norm_num) fast r
    (c := 1/12) (by norm_num) (by norm_num)
  have pw (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n => power θ n^(-ε)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hε).comp (power_large θ0)
  have l1 := ((pw (1/32) (by norm_num)).const_mul (|C₁|+|C₂|+|C₃|+2)).eventually_le_const
    (u := 1) (by simp)
  have l2 := ((pw (3/4) (by norm_num)).const_mul 4).eventually_le_const (u := δ/8) (by simpa using δ8)
  have l3 : ∀ᶠ n : ℕ in atTop, ρ^2/√n ≤ δ/8 := ((tendsto_const_nhds.div_atTop
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))).eventually_le_const δ8
  filter_upwards [c1, c2, c3, b true, b false, l1, l2, l3, fast.eventually_le_const one_pos, inp] with
    n c1 c2 c3 b1 b2 l1 l2 l3 lr inp
  set P := tiltedLaw d (power θ) n
  let U := primary (d:ℝ) (power θ) Closing.scale z o n
  let B (r : Bool) (A : Sample n) := matrixBend (tiltedQ d (power θ n) (z r n) A) (Closing.scale n) (power θ n)
  let E₁ := {A : Sample n | δ/8 ≤ |(U A).1 (true,0)-(U A).1 (false,0)|}
  let E₂ := {A : Sample n | δ/8 ≤ |(U A).1 (true,1)-(U A).1 (true,0)|}
  let E₃ := {A : Sample n | δ/8 ≤ |(U A).1 (false,1)-(U A).1 (false,0)|}
  let E₄ := {A : Sample n | 1/12*power θ n^(-(3/4):ℝ) ≤ B true A}
  let E₅ := {A : Sample n | 1/12*power θ n^(-(3/4):ℝ) ≤ B false A}
  have sub : {A | ¬ Good θ d δ (u n) (v n) (ω n) n A} ⊆ E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅ := by
    intro A hA
    by_contra h
    simp only [mem_union, not_or, E₁, E₂, E₃, E₄, E₅, mem_ofPred_eq, not_le] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    have T0n := T0 n
    have t1 : power θ n^(-(1/4):ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (le_max_left _ _) (by norm_num)
    have t3 : (power θ n^(-(1/4):ℝ))^3 = power θ n^(-(3/4):ℝ) := by
      rw [← Real.rpow_mul_natCast T0n.le]; norm_num
    have key (r : Bool) (hr : B r A < 1/12*power θ n^(-(3/4):ℝ)) (hU : |(U A).1 (r,1)-(U A).1 (r,0)| < δ/8) :=
      list_of_bend (tiltedQ d (power θ n) (z r n) A) (scale_pos n) T0n (d/(d-1)) t1
          (by rw [t3]; change 12*B r A < _; linarith)
        (Real.rpow_nonneg T0n.le _)
    have def2 (r : Bool) : (U A).1 (r,1)-(U A).1 (r,0) = matrixTest (tiltedQ d (power θ n) (z r n) A) (Closing.scale n)
        (power θ n) 2-matrixTest (tiltedQ d (power θ n) (z r n) A) (Closing.scale n) (power θ n) 1+d/(d-1) := by
      simp [U, primary, traceVector]; ring_nf
    have def1 (r : Bool) : (U A).1 (r,0) = matrixTest (tiltedQ d (power θ n) (z r n) A) (Closing.scale n) (power θ n) 1+
        d/(d-1)+o r n := by
      simp [U, primary, traceVector]; ring
    obtain ⟨p1, e1, s1⟩ := key true h4 h2
    obtain ⟨p2, e2, -⟩ := key false h5 h3
    obtain ⟨det, n2, n4, op⟩ := list_norms (scale_pos n) T0n fun j => (p1 j).1
    obtain ⟨-, m2, -, -⟩ := list_norms (scale_pos n) T0n fun j => (p2 j).1
    have f1 : inverse θ d (v n) (ω n) n A = (power θ n:ℂ) • ((Closing.scale n:ℂ)⁻¹ • tiltedQ d (power θ n) (z true n) A)⁻¹ := by
      rw [inverse_eq, nearbyAt]; simp [z]
    have f2 : inverse θ d (u n) 0 n A = (power θ n:ℂ) • ((Closing.scale n:ℂ)⁻¹ • tiltedQ d (power θ n) (z false n) A)⁻¹ := by
      rw [inverse_eq, nearbyAt]; simp [z]
    rw [← def2] at e1 s1 e2
    change |_| ≤ _+48*B true A at e1 s1
    change |_| ≤ _+48*B false A at e2
    have e1 := abs_le.1 e1
    have e2 := abs_le.1 e2
    have h1 := abs_lt.1 h1
    have d1 := def1 true
    have d2 := def1 false
    have o1 : o true n = 2*(conj (v n)*ω n).re+‖ω n‖^2/√n := by simp [o]
    have o2 : o false n = 0 := by simp [o]
    obtain ⟨q1, q2⟩ := q n
    have small : (power θ n*Pencil.opNorm (nearbyAt θ d (v n) (ω n) n A)⁻¹)^2 ≤ power θ n^(-(1/4):ℝ) := by
      have := op _ (Real.rpow_nonneg T0n.le (-(1/4))) fun j => (p1 j).2.le
      simpa [nearbyAt, z] using this
    refine hA ⟨by simpa [nearbyAt, z] using det, ?_, ?_, small, ?_⟩
    · rw [f1, f2, n2, m2]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · rw [f1, n4]; exact s1.trans (by linarith)
    · have : matrixTest (tiltedQ d (power θ n) (u n) A) (Closing.scale n) (power θ n) 1+d/(d-1) = (U A).1 (false,0) := by
        rw [d2, o2, add_zero]; rfl
      rw [f2, m2, this]
      exact abs_le.2 ⟨by linarith, by linarith⟩
  have δ0 : 0 ≤ E n/power θ n+E n/power θ n := add_nonneg inp.small.1 inp.small.1
  have rr : E n/power θ n+E n/power θ n ≤ power θ n^(-(1-1/32):ℝ) := by
    rw [Real.rpow_neg (T0 n).le, ← one_div, le_div_iff₀' (Real.rpow_pos_of_pos (T0 n) _)]; exact lr
  have T1 : 1 ≤ power θ n := le_max_left _ _
  have up (x : ℝ) (h : x ≤ -(5/32)) : power θ n^x ≤ power θ n^(-(5/32):ℝ) := Real.rpow_le_rpow_of_exponent_le T1 h
  have cr (C : ℝ) : C*(E n/power θ n+E n/power θ n) ≤ |C| * power θ n^(-(5/32):ℝ) :=
    mul_le_mul (le_abs_self C) (rr.trans (up _ (by norm_num))) δ0 (abs_nonneg _)
  calc P.real {A | ¬ Good θ d δ (u n) (v n) (ω n) n A} ≤ P.real E₁+P.real E₂+P.real E₃+P.real E₄+P.real E₅ := by
        refine (measureReal_mono sub).trans ?_
        have a1 := measureReal_union_le (μ := P) (E₁ ∪ E₂ ∪ E₃ ∪ E₄) E₅
        have a2 := measureReal_union_le (μ := P) (E₁ ∪ E₂ ∪ E₃) E₄
        have a3 := measureReal_union_le (μ := P) (E₁ ∪ E₂) E₃
        have a4 := measureReal_union_le (μ := P) E₁ E₂
        linarith
    _ ≤ (|C₁|+|C₂|+|C₃|+2)*power θ n^(-(5/32):ℝ) := by
        have b1 := b1.trans (up _ (by norm_num))
        have b2 := b2.trans (up _ (by norm_num))
        have := c1.trans (cr _)
        have := c2.trans (cr _)
        have := c3.trans (cr _)
        linarith
    _ = (|C₁|+|C₂|+|C₃|+2)*power θ n^(-(1/32):ℝ)*power θ n^(-(1/8):ℝ) := by
        rw [mul_assoc, ← Real.rpow_add (T0 n)]; norm_num
    _ ≤ _ := mul_le_of_le_one_left (by positivity) l1
/-- **The one-shift estimate, uniformly in a disk.** -/
theorem good_uniform {ρ δ : ℝ} (hρ : 0 ≤ ρ)
    (hδ : 0 < δ) : ∀ᶠ n in atTop, ∀ w ∈ closedBall (0:ℂ) ρ,
      (tiltedLaw d (power θ) n).real {A | ¬ Good θ d δ (u n) (v n) w n A} ≤ power θ n^(-(1/8):ℝ) := by
  classical
  let bad n w := w ∈ closedBall (0:ℂ) ρ ∧ ¬ (tiltedLaw d (power θ) n).real {A | ¬ Good θ d δ (u n) (v n) w n A} ≤ power θ n^(-(1/8):ℝ)
  let ω n := if h : ∃ w, bad n w then h.choose else 0
  have hω n : ‖ω n‖ ≤ ρ := by
    by_cases h : ∃ w, bad n w
    · simp only [ω, h, dite_true]; exact mem_closedBall_zero_iff.1 h.choose_spec.1
    · simpa [ω, h] using hρ
  filter_upwards [good_sequence θ0 θ8 hd hu hv hδ hω] with n hn w hw
  by_contra c
  have h : ∃ w, bad n w := ⟨w, hw, c⟩
  exact h.choose_spec.2 (by simpa only [ω, h, dite_true] using hn)
/-- The one-shift estimate holds with high probability. -/
lemma good_eventually {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ : 0 < δ) {w : ℂ} (hw : w ∈ closedBall (0:ℂ) ρ) :
    ∀ᶠ x in inProbability (tiltedLaw d (power θ)) atTop, Good θ d δ (u x.1) (v x.1) w x.1 x.2 :=
  eventually_inProbability.2 (squeeze_zero' (.of_forall fun _ => measureReal_nonneg)
    ((good_uniform θ0 θ8 hd hu hv hρ hδ).mono fun n h => h w hw)
    ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/8)).comp (power_large θ0)))
end

/-- The trace is a primary coordinate, up to an error which tends to zero in probability. -/
theorem trace_primary : Tendsto (fun x : Σ n, Sample n => ‖inverse θ d (u x.1) 0 x.1 x.2‖^2-power θ x.1-
    (primary d (power θ) Closing.scale (fun (_ : Unit) => u) (fun _ _ => 0) x.1 x.2).1 ((),0))
      (inProbability (tiltedLaw d (power θ)) atTop) (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [good_eventually θ0 θ8 hd hu hu le_rfl (half_pos hε) (mem_closedBall_self le_rfl)] with x g
  rw [dist_zero_right, Real.norm_eq_abs]
  have := g.base
  simp only [primary, traceVector, Fin.val_zero, Nat.cast_zero, zero_add, add_zero, mul_one]
  exact this.trans_lt (half_lt_self hε)

/-- **The law of the trace and the score.** -/
theorem trace_law : TendstoInDistribution (fun n A => (‖inverse θ d (u n) 0 n A‖^2-power θ n, S d (power θ) n A)) atTop id
    (tiltedLaw d (power θ)) (gaussPair (1/((d:ℝ)-1)) (1/√(d:ℝ))) := by
  let z : Unit → ℕ → ℂ := fun _ => u
  let o : Unit → ℕ → ℝ := fun _ _ => 0
  have ho : ∀ r n, |o r n| ≤ 0 := by simp [o]
  have rad : ∀ᶠ n : ℕ in atTop, ∀ r, ‖z r n‖^2 = 1+o r n/√n := .of_forall fun n r => by simp [z, o, hu]
  have inp := Rate.sparse_power hd ho rad θ8 (by positivity : 0 < θ/64) (by linarith)
  have small := small_of_rate (power_pos θ) (power_large θ0) inp (by norm_num) (fast_rate θ0)
  have law := entrance_law hd (power_large θ0) ho inp (power_pos θ) (Replace.time_small (power_pos θ) (power_slow θ8)) small
  have law' := law.continuous_comp (g := fun y => (y.1 ((),0), y.2)) (by fun_prop)
  refine law_shift (X := fun n A => ((primary d (power θ) Closing.scale z o n A).1 ((),0), S d (power θ) n A)) law' ?_
  have p := ((trace_primary θ0 θ8 hd hu).prodMk_nhds (tendsto_const_nhds (x := (0:ℝ))))
  exact p.congr fun x => by rw [Prod.mk_sub_mk, sub_self]

/-- The trace differs from T by a tight random variable. -/
theorem trace_bounded : Eigen.BoundedInLaw (tiltedLaw d (power θ)) fun n A => ‖inverse θ d (u n) 0 n A‖^2-power θ n := by
  intro ε hε
  obtain ⟨K, hK, h⟩ := tight_of_law (trace_law θ0 θ8 hd hu) hε
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  refine ⟨C, .of_forall fun n => (measureReal_mono (s₂ := {A | _ ∉ K}) fun A hA hK => ?_).trans (h n)⟩
  exact (show C < _ from hA).not_ge ((norm_fst_le _).trans (hC _ hK))

/-- The trace differs from T by at most a √T with high probability, for every a > 0. -/
theorem trace_tight {a : ℝ} (ha : 0 < a) : ∀ᶠ x in inProbability (tiltedLaw d (power θ)) atTop,
    |‖inverse θ d (u x.1) 0 x.1 x.2‖^2-power θ x.1| ≤ a*√(power θ x.1) := by
  refine eventually_inProbability.2 (Metric.tendsto_nhds.2 fun ε hε => ?_)
  obtain ⟨C, hC⟩ := trace_bounded θ0 θ8 hd hu _ (half_pos hε)
  filter_upwards [hC, ((Real.tendsto_sqrt_atTop.comp (power_large θ0)).const_mul_atTop ha).eventually_ge_atTop C] with n h hn
  rw [dist_zero_right, Real.norm_of_nonneg measureReal_nonneg]
  exact ((measureReal_mono fun A hA => hn.trans_lt (not_le.1 hA)).trans h).trans_lt (half_lt_self hε)

end

end SparseEdge.Prediction.Early
