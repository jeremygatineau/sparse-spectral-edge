module

public import SparseEdge.Perron.PathSequence
public import SparseEdge.Walks.PathCouplFill
public import SparseEdge.Rate.Replacement

@[expose] public section


/-! # Conditional replacement against arbitrary retained graph observables

The joint law on common uniforms is exactly the law of first drawing
the retained graph and then filling its vacant edges. -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped NNReal ComplexConjugate ContDiff
noncomputable section
namespace SparseEdge.Limit.PathRound
open MicroLaw MicroLaw.Closing MicroLaw.Drift MicroLaw.Replace MicroLaw.Replace.Decor Walks
open Perron.PathCoupling Resolvent
open SingularValues hiding scale

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {J : Type} [Fintype J] [DecidableEq J]
  {η : J → ℝ} {F : Γ → (J → ℝ) → ℝ} {d : ℝ≥0} {v : Γ → ℂ} {z : Γ → ℕ → ℂ}

private lemma weighted_conditional {a T : ℝ} {x : Γ → ℂ} {Z : Γ → Noise} {n : ℕ}
    {W : Sample n → ℝ} {B : ℝ} (b : ∀ A, |W A| ≤ B) (hd : 0 < (d:ℝ)) (dn : (d:ℝ) < n) (t : 0 ≤ T)
    (η : J → ℝ) (F : Γ → (J → ℝ) → ℝ) :
    |(∫ A, W A.2*(∏ r, F r (fun j => reg (η j) (((a:ℂ)⁻¹) • shifted d (x r) A.1)))
      ∂Walks.PathCoupling.joint n (edgeProb (d:ℝ).toNNReal n) (tilt d T n)) -
      ∫ A, W A*(∏ r, smoothMean (Z r) η (F r) (tiltedQ d T (x r) A) a T) ∂bernoulliMatrix n (tilt d T n)| ≤
      B*Rate.conditionalError d a T x Z n (fun _ => η)
        (Replace.joint (J := fun _ : Γ => J) (fun _ => 1) F) := by
  let r := tilt d T n
  have q := tilt_le hd dn.le t
  have rr : (r:ℝ) < 1 := q.trans_lt ((div_lt_one (hd.trans dn)).2 dn)
  have eq : edgeProb (d:ℝ).toNNReal n = tilt d 0 n :=
    Subtype.ext ((edgeProb_eq hd dn.le).trans (tilt_zero hd dn.le).symm)
  have qr : r ≤ tilt d 0 n := by change (r:ℝ) ≤ _; rw [tilt_zero hd dn.le]; exact q
  let f := Replace.joint (J := fun _ : Γ => J) (fun _ => 1) F
  let w := fun A : Fin n × Fin n → Bool => W fun i j => A (i,j)
  have zero (A : Sample n) :
      (∏ i, F i (fun j => reg (η j) (((a:ℂ)⁻¹) • shifted d (x i) A))) =
        f (coords (fun _ => η) (draw d a x Z n 0 A 0)) := by
    have u : ∀ i, tiltedQ d 0 (x i) A = shifted d (x i) A := fun i => by
      unfold tiltedQ; rw [tilt_zero hd dn.le]; ext i j; simp
    simp [f,Replace.joint,coords,draw,u]
  have endpt := noisyW_end (J := fun _ : Γ => J) (η := fun _ => η) d a x Z n T w (fun _ => 1) F
  simp only [one_mul] at endpt
  unfold w at endpt
  rw [eq, Walks.PathCoupling.joint_filling qr rr W (fun A => ∏ i, F i (fun j => reg (η j) (((a:ℂ)⁻¹) • shifted d (x i) A))), ← endpt]
  simp only [zero]
  rw [noisyW, matrix_avg, ← avg_sub, Rate.conditionalError, ← avg_mul]
  refine (avg_abs r.2.1 r.2.2 _).trans (avg_mono r.2.1 r.2.2 fun A => ?_)
  change |w A * _ - w A * _| ≤ _
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_right (b _) (abs_nonneg _)

set_option maxHeartbeats 500000 in
/-- All deterministic moving shifts and all uniformly bounded retained weights. -/
theorem replace_weight (hd : 1 < (d:ℝ)) (hv : ∀ r, ‖v r‖ = 1)
    (conv : ∀ r, Tendsto (z r) atTop (𝓝 (v r)))
    (distinct : ∀ r l, r ≠ l → v r ≠ v l ∧ v r ≠ conj (v l))
    {p : Γ → ℝ} (lim : ∀ r, Tendsto (offset z r) atTop (𝓝 (p r)))
    (he : ∀ j, 0 < η j) (hf : ∀ r, ContDiff ℝ ∞ (F r)) (hs : ∀ r, HasCompactSupport (F r))
    {W : ∀ n, Sample n → ℝ} {B : ℝ} (bd : ∀ n A, |W n A| ≤ B) :
    Tendsto (fun n => (∫ A, W n A.2*(∏ r, F r (fun j => reg (η j)
      (((scale n:ℂ)⁻¹) • shifted d (z r n) A.1))) ∂law d n) -
      ∫ A, W n A*(∏ r, smoothMean (symmetry (v r)) η (F r)
        (tiltedQ d (time n) (z r n) A) (scale n) (time n)) ∂tiltedLaw d time n) atTop (𝓝 0) := by
  obtain ⟨O, ho⟩ := offset_bound lim
  have rad := radial_eq z
  have near : ∀ᶠ n : ℕ in atTop, ∀ i, |‖z i n‖-1| ≤ 1/(n:ℝ)^(1/4:ℝ) := by
    simpa only [Signed.radial_distance, Real.rpow_neg (Nat.cast_nonneg _), one_div] using Signed.radial_near ho rad
  obtain ⟨g, A⟩ := apart_of_limits (Z := fun r => symmetry (v r)) (by norm_num : (0:ℝ) < 1/4) hv conv near
    distinct fun r => by
      unfold symmetry
      split_ifs with h
      · exact .inl rfl
      · refine .inr ⟨rfl, fun e => h ?_⟩
        have := congrArg Complex.im e
        rw [Complex.conj_im] at this
        linarith
  obtain ⟨L,ρ,hρ,tame⟩ := tame_product (J := fun _ : Γ => J) (flat_const 1) hf hs
  obtain ⟨C,C0,est⟩ := Rate.conditional_generator_rate hd ho rad A (η := fun _ => η)
    (fun _ => he) hρ tame (by norm_num : (0:ℝ) < 1/1000) le_rfl
  have B0 := (abs_nonneg _).trans (bd 0 default)
  refine squeeze_zero_norm' ?_ (show Tendsto (fun n : ℕ => B*(C*(n:ℝ)^(-(1/16):ℝ))) atTop (𝓝 0) from by
    simpa using (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/16)).comp
      tendsto_natCast_atTop_atTop).const_mul C).const_mul B)
  filter_upwards [est, tendsto_natCast_atTop_atTop.eventually_gt_atTop (d:ℝ)] with n en dn
  have n1 : (1:ℝ) ≤ n := (hd.trans dn).le
  have pos := time_pos n
  have top : time n ≤ (n:ℝ)^(1/8:ℝ) := max_le (Real.one_le_rpow n1 (by norm_num))
    (Real.rpow_le_rpow_of_exponent_le n1 (by norm_num))
  have e := (en (time n) pos top 1
    (Real.rpow_le_one_of_one_le_of_nonpos n1 (by norm_num)) le_rfl).1
  simp only [one_mul, one_pow, div_one, Rate.unitError] at e
  rw [Real.norm_eq_abs]
  exact (weighted_conditional (d := d) (Z := fun r => symmetry (v r)) (x := fun r => z r n)
    (a := scale n) (bd n) (by linarith) dn pos.le η F).trans
      (mul_le_mul_of_nonneg_left (e.trans (mul_le_mul_of_nonneg_left (by scale [pos,top,n1]) C0)) B0)

end SparseEdge.Limit.PathRound
