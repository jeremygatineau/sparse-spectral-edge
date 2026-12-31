module

public import SparseEdge.Assembly.Mix
public import SparseEdge.Assembly.Radius
public import SparseEdge.Nearby.FirstInputs

@[expose] public section


/-! # Step 1: the graph and the model have the same counts

The counts of the pencils of the graph at finitely many shifts v_r + w_i/√n and widths κ_i, jointly with H_n, have
asymptotically the same law as those of the model, jointly with the score S of the thinned matrix, for all numbers H_n
and S for which the graph can be replaced by the thinned matrix with one Gaussian matrix for each direction
(`same_counts_of_replacement`). The replacement itself is in `Assembly/Replace`. Given the thinned matrix
the means over the noises depend only on the traces of degree two and four (`Pencil.pencil_data_sym`), up to small
errors. With probability tending to one these traces are the same for the two families, by `First.thinned_data` and `Levels` (`direction_close`). -/

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped NNReal ComplexConjugate ContDiff
noncomputable section
namespace SparseEdge.Assembly
open Resolvent MicroLaw MicroLaw.Drift MicroLaw.Closing Eigen Nearby Pencil Replace
open SingularValues hiding scale

/-! ### The noise and the symmetry of a direction -/

/-- The mean of g² for an entry g of the noise of a direction. -/
def square (v : ℂ) : ℝ := if v.im = 0 then 1 else 0

lemma symmetry_index {k : ℕ} (v : ℂ) {σ : Fin k → Fin k} {κ : Fin k → ℝ} (h : ∀ q, κ (σ q) = κ q) :
    Symmetry (symmetry v) (square v) σ κ := by
  unfold symmetry square
  split
  · exact .real h
  · exact ⟨complex_square.trans (by simp), fun h => (h rfl).elim, fun h => (h rfl).elim⟩

lemma symmetry_noise {v : ℂ} : symmetry v = realNoise ∨ symmetry v = complexNoise ∧ v ≠ conj v := by
  unfold symmetry; split_ifs with h
  exacts [.inl rfl, .inr ⟨rfl, fun e => h (Complex.conj_eq_iff_im.1 e.symm)⟩]

lemma closed_of_real {v : ℂ} {k : ℕ} {n : Type*} {σ : Fin k → Fin k} {Δ : Fin k → Matrix n n ℂ}
    (h : v.im = 0 → ∀ q, Δ (σ q) = (Δ q).map conj) : Closed (square v) σ Δ := fun t => h (by
  by_contra c; exact t (by simp [square, c]))

/-- At a real direction the thinned matrices at conjugate points are conjugate. -/
lemma nearby_conj (d : ℝ) {v : ℂ} (hv : v.im = 0) (w : ℂ) (n : ℕ) (A : Sample n) :
    nearby d v (conj w) n A = (nearby d v w n A).map conj := by
  ext i j
  have : conj v = v := Complex.conj_eq_iff_im.2 hv
  by_cases h : i = j <;> simp [nearby, tiltedQ, shifted, h, this] <;> ring

/-! ### One direction -/
section
variable {Γ : Type*} {d : ℝ≥0} (hd : 1 < (d:ℝ)) {v : Γ → ℂ} {u : ℂ}
  {m : ℕ → ℕ} {B : ∀ n, Γ → ℝ → Matrix (Fin (m n)) (Fin (m n)) ℂ} {l : ℕ → Γ → ℂ}
  {k : ℕ} {w : Fin k → ℂ} {κ : Fin k → ℝ}
include hd

/-- **The means over the noise of one direction** are close with high probability. -/
theorem direction_close [Finite Γ] (z : ℕ → Γ → ℂ) (hz : ∀ n r, ‖z n r‖ = 1)
    (lim : ∀ r, Tendsto (fun n => z n r) atTop (𝓝 (v r))) (real : ∀ r, (v r).im = 0 → ∀ n, (z n r).im = 0) (hu : ‖u‖ = 1)
    (lev : Levels d v m B l) (hκ : ∀ i, 0 < κ i) (closed : ∀ i, ∃ j, w j = conj (w i) ∧ κ j = κ i) (r : Γ)
    {G : (Fin k → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G) (hs : HasCompactSupport G) :
    Tendsto (fun x : Σ n, Sample n =>
      pencilMean (symmetry (v r)) κ G (time x.1) (fun i => nearby d (z x.1 r) (w i) x.1 x.2)-
      pencilMean (symmetry (v r)) κ G (time x.1) (fun i => pencil (B x.1 r (radial d u x.1 x.2)) (l x.1 r) (w i)))
      (inProbability (tiltedLaw d time) atTop) (𝓝 0) := by
  choose σ hσ hκσ using closed
  have d1 : 0 < (d:ℝ)-1 := sub_pos.2 hd
  have c0 : 0 ≤ (d:ℝ)/(d-1) := by positivity
  obtain ⟨E, δ, E0, d0, main⟩ := pencil_data_sym (symmetry_index (v r) hκσ) hκ hG hs (by norm_num : (0:ℝ) < 1/48)
    ((d:ℝ)/(d-1))
  obtain ⟨-, data, adm⟩ := First.thinned_data hd hz hu
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  set a := η/(4*(E+1))
  have a0 : 0 < a := by positivity
  have small : ∀ᶠ n in atTop, time n^(-δ) ≤ a :=
    ((tendsto_rpow_neg_atTop d0).comp time_large).eventually_le_const a0
  let ρ := ∑ i, ‖w i‖
  have hw (i) : w i ∈ Metric.closedBall (0:ℂ) ρ := mem_closedBall_zero_iff.2
    (Finset.single_le_sum (f := fun i => ‖w i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i))
  have g' := eventually_all.2 fun i => eventually_all.2 fun j => lev.gram r (w i) (w j) (a/4) (by positivity)
  have shift := eventually_all.2 fun i => eventually_all.2 fun j =>
    (tendsto_iff_norm_sub_tendsto_zero.1
      ((((Complex.continuous_conj.tendsto _).comp (lim r)).mul_const (w i)).add
        ((lim r).mul_const (conj (w j))))).eventually_le_const (half_pos a0)
  have q' := eventually_all.2 fun i₁ => eventually_all.2 fun i₂ => eventually_all.2 fun i₃ => eventually_all.2 fun i₄ =>
    lev.quart r (w i₁) (w i₂) (w i₃) (w i₄) a a0
  filter_upwards [radial_common hd hu, data ρ (a/4) (by positivity) (by positivity), adm r w,
    tendsto_index.eventually shift, tendsto_index.eventually (small.and ((lev.admissible r w).and (g'.and q')))] with ⟨n, A⟩ e D M shift ⟨s, M', g', q'⟩
  have p := radial_le d u n A
  have T1 : 1 ≤ time n := le_max_left _ _
  have key := main (Fin n) (Fin (m n)) (fun i => nearby d (z n r) (w i) n A)
    (fun i => pencil (B n r (radial d u n A)) (l n r) (w i)) (time n) ((d:ℝ)/(d-1)) a
    (closed_of_real fun h i => by rw [hσ, nearby_conj _ (real r h n)]) (closed_of_real fun h i => by rw [hσ, lev.closed n r h])
    T1 c0 le_rfl a0.le M (M' _ p) (fun i j => ?_)
    (fun i₁ i₂ i₃ i₄ => (D.quart r _ (hw i₁) _ (hw i₂) _ (hw i₃) _ (hw i₄)).trans (by linarith))
    fun i₁ i₂ i₃ i₄ => q' i₁ i₂ i₃ i₄ _ p
  · rw [dist_zero_right, Real.norm_eq_abs]
    refine key.trans_lt ?_
    calc E*(a+time n^(-δ)) ≤ (E+1)*(a+a) := by gcongr; linarith
      _ = η/2 := by simp only [a]; field_simp; ring
      _ < η := half_lt_self hη
  · have x := D.gram r _ (hw i) _ (hw j)
    have y := g' i j _ p
    have e : radial d u n A = common d u n A := e
    rw [← e] at x
    have b : ‖(time n+radial d u n A-conj (z n r)*w i-z n r*conj (w j) : ℂ)-
        (time n+radial d u n A-conj (v r)*w i-v r*conj (w j))‖ ≤ a/2 := by
      rw [norm_sub_rev]
      convert shift i j using 2
      simp only [Function.comp_apply]
      ring
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (le_trans (add_le_add x
      ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add b ((norm_sub_rev _ _).trans_le y)))) ?_)
    linarith
end

/-! ### All directions -/

/-- The mean of a wave in H times a bounded real variable, by its real and imaginary parts. -/
lemma mean_wave {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {H X : Ω → ℝ}
    (mH : Measurable H) (mX : Measurable X) {C : ℝ} (hX : ∀ x, |X x| ≤ C) (τ : ℝ) :
    ∫ x, Complex.exp (τ*H x*Complex.I)*X x ∂P =
      ((∫ x, Real.cos (τ*H x)*X x ∂P : ℝ) : ℂ)+((∫ x, Real.sin (τ*H x)*X x ∂P : ℝ) : ℂ)*Complex.I := by
  have i {g : ℝ → ℝ} (hg : Continuous g) (g1 : ∀ x, |g x| ≤ 1) : Integrable (fun x => ((g (τ*H x)*X x : ℝ) : ℂ)) P := by
    have m : Measurable fun x => g (τ*H x)*X x := (hg.measurable.comp (mH.const_mul τ)).mul mX
    refine .of_bound (Complex.measurable_ofReal.comp m).aestronglyMeasurable C (.of_forall fun x => ?_)
    rw [Complex.norm_real, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (g1 _)).trans (hX x)
  have i1 := i Real.continuous_cos Real.abs_cos_le_one
  have i2 := (i Real.continuous_sin Real.abs_sin_le_one).mul_const Complex.I
  have e (x : Ω) : Complex.exp (τ*H x*Complex.I)*X x =
      ((Real.cos (τ*H x)*X x : ℝ) : ℂ)+((Real.sin (τ*H x)*X x : ℝ) : ℂ)*Complex.I := by
    rw [← Complex.ofReal_mul, Complex.exp_mul_I]
    push_cast; ring
  rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_mul_const, ← integral_add i1 i2]
  exact integral_congr_ae (.of_forall e)

variable {Γ : Type*} [Fintype Γ] {d : ℝ≥0} {v : Γ → ℂ} {u : ℂ}
  {m : ℕ → ℕ} {B : ∀ n, Γ → ℝ → Matrix (Fin (m n)) (Fin (m n)) ℂ} {l : ℕ → Γ → ℂ}

omit [Fintype Γ] in
/-- The matrices of the model are measurable. -/
lemma measurable_model (hB : ∀ n r, Measurable (B n r)) (n : ℕ) (r : Γ) :
    Measurable (modelPencil d u v B n r) := by
  have a : Measurable fun y : Sample n × Noises v (m n) => B n r (radial d u n y.1) :=
    (hB n r).comp ((measurable_of_finite (radial d u n)).comp measurable_fst)
  have b : Measurable fun y : Sample n × Noises v (m n) => (symmetry (v r)).mat (y.2 r) :=
    (measurable_mat _).comp ((measurable_pi_apply r).comp measurable_snd)
  exact measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => (a.eval_matrix (i := i) (j := j)).add
    ((b.eval_matrix (i := i) (j := j)).const_smul (√(time n)))

variable [DecidableEq Γ]

omit [DecidableEq Γ] in
/-- **Step 1 for any scores** H on the graph and H' on the thinned matrix, given the replacement of the removed
edges by noise in tests of the counts and of waves in these scores. -/
theorem same_counts_of_replacement (z : ℕ → Γ → ℂ) (hz : ∀ n r, ‖z n r‖ = 1)
    (lim : ∀ r, Tendsto (fun n => z n r) atTop (𝓝 (v r))) (real : ∀ r, (v r).im = 0 → ∀ n, (z n r).im = 0)
    {H H' : ∀ n, Sample n → ℝ}
    (rep : ∀ {k : ℕ} (w : Fin k → ℂ) {κ : Fin k → ℝ}, (∀ i, 0 < κ i) → ∀ {F : (Γ × Fin k → ℝ) → ℝ}, ContDiff ℝ ∞ F →
      HasCompactSupport F → ∀ τ : ℝ, ∀ g ∈ ({Real.cos, Real.sin} : Set (ℝ → ℝ)), Tendsto (fun n =>
        ∫ A, g (τ*H n A)*F (fun q => reg (κ q.2) ((scale n:ℂ)⁻¹ • shifted d (z n q.1+w q.2/√n) A)) ∂graphLaw d n-
        ∫ A, g (τ*H' n A)*∫ N, F (fun q => reg (κ q.2) ((scale n:ℂ)⁻¹ • tiltedQ d (time n) (z n q.1+w q.2/√n) A+
          √(time n) • (symmetry (v q.1)).mat (N q.1)))
          ∂(Measure.pi fun r => std (Fin n × Fin n × Fin (symmetry (v r)).c))
          ∂tiltedLaw d time n) atTop (𝓝 0))
    (hd : 1 < (d:ℝ)) (hu : ‖u‖ = 1)
    (lev : Levels d v m B l) :
    SameCounts (graphLaw d) (modelLaw d v m) (fun n => graphPencil d (z n) n) (modelPencil d u v B) graphSlope l H
      fun n y => H' n y.1 := by
  intro k w κ hκ closed F hF hs τ
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hF.continuous
  have mc (n) : Measurable fun (y : Sample n × Noises v (m n)) (q : Γ × Fin k) =>
      reg (κ q.2) (pencil (modelPencil d u v B n q.1 y) (l n q.1) (w q.2)) := measurable_pi_iff.2 fun q =>
    measurable_reg fun i j => (((measurable_model lev.measurable n q.1).eval_matrix (i := i) (j := j)).sub_const _)
  have mS (n) : Measurable fun y : Sample n × Noises v (m n) => H' n y.1 :=
    (measurable_of_finite (H' n)).comp measurable_fst
  let Δ (x : Σ n, Sample n) (r : Γ) (i : Fin k) := nearby d (z x.1 r) (w i) x.1 x.2
  let Δ' (x : Σ n, Sample n) (r : Γ) (i : Fin k) := pencil (B x.1 r (radial d u x.1 x.2)) (l x.1 r) (w i)
  let Z (r : Γ) := symmetry (v r)
  have close : Tendsto (fun x => mixMean Z κ F (time x.1) (Δ x)-mixMean Z κ F (time x.1) (Δ' x))
      (inProbability (tiltedLaw d time) atTop) (𝓝 0) := mixMean_close (m := fun x : Σ n, Sample n => x.1)
    (m' := fun x : Σ n, Sample n => m x.1) Z
    (fun r G hG hs => direction_close hd z hz lim real hu lev hκ closed r hG hs) hF.continuous hs
  -- the statement for the real and the imaginary part of the wave
  have part {g : ℝ → ℝ} (hg : g ∈ ({Real.cos, Real.sin} : Set (ℝ → ℝ))) : Tendsto (fun n =>
      ∫ A, g (τ*H n A)*F (fun q => reg (κ q.2) (pencil (graphPencil d (z n) n q.1 A) (graphSlope n q.1) (w q.2)))
        ∂graphLaw d n-
      ∫ y, g (τ*H' n y.1)*F (fun q => reg (κ q.2) (pencil (modelPencil d u v B n q.1 y) (l n q.1) (w q.2)))
        ∂modelLaw d v m n) atTop (𝓝 0) := by
    have cg : Continuous g := by rcases hg with rfl | rfl <;> fun_prop
    have hD (x) : ‖g x‖ ≤ 1 := by
      rcases hg with rfl | rfl
      exacts [Real.abs_cos_le_one x, Real.abs_sin_le_one x]
    have first := rep w hκ hF hs τ g hg
    have second := mean_small (P := tiltedLaw d time) (B := 1*(C+C)) (trace_law hd hu)
      (f := fun x => g (τ*H' x.1 x.2)*(mixMean Z κ F (time x.1) (Δ x)-mixMean Z κ F (time x.1) (Δ' x)))
      (fun x => ?_) fun K _ => (bdd_le_mul_tendsto_zero' 1 (.of_forall fun x => hD _) close).mono_left inf_le_left
    · refine (by simpa using first.add second : Tendsto _ _ _).congr fun n => ?_
      have fubini : ∫ y, g (τ*H' n y.1)*F (fun q => reg (κ q.2)
          (pencil (modelPencil d u v B n q.1 y) (l n q.1) (w q.2))) ∂modelLaw d v m n =
          ∫ A, g (τ*H' n A)*mixMean Z κ F (time n) (Δ' ⟨n, A⟩) ∂tiltedLaw d time n := by
        rw [modelLaw, integral_prod]
        · refine integral_congr_ae (.of_forall fun A => ?_)
          simp only [model_pencil]
          rw [integral_const_mul]; rfl
        · refine .of_bound (((cg.measurable.comp ((mS n).const_mul τ)).mul
            (hF.continuous.measurable.comp (mc n))).aestronglyMeasurable) (1*C) (.of_forall fun y => ?_)
          rw [norm_mul]
          exact mul_le_mul (hD _) (hC _) (norm_nonneg _) ((norm_nonneg _).trans (hD 0))
      rw [fubini]
      simp only [mul_sub, FiniteMean.sub, graph_pencil]
      have e : ∫ A, g (τ*H' n A)*mixMean Z κ F (time n) (Δ ⟨n, A⟩) ∂tiltedLaw d time n =
        ∫ A, g (τ*H' n A)*∫ N, F (fun l => reg (κ l.2)
          ((scale n:ℂ)⁻¹ • tiltedQ d (time n) (z n l.1+w l.2/√n) A+√(time n) • (Z l.1).mat (N l.1)))
          ∂(Measure.pi fun r => std (Fin n × Fin n × Fin (Z r).c)) ∂tiltedLaw d time n := rfl
      rw [e]
      ring
    · rw [abs_mul]
      exact mul_le_mul (hD _) ((abs_sub _ _).trans (add_le_add (mixMean_bound Z κ hC _ _) (mixMean_bound Z κ hC _ _)))
        (abs_nonneg _) ((norm_nonneg _).trans (hD 0))
  have c := (Complex.continuous_ofReal.tendsto 0).comp (part (.inl rfl))
  have s := ((Complex.continuous_ofReal.tendsto 0).comp (part (.inr rfl))).mul_const Complex.I
  refine (by simpa using c.add s : Tendsto _ _ _).congr fun n => ?_
  have a := mean_wave (P := graphLaw d n) (H := H n) (X := fun A => F fun q => reg (κ q.2)
    (pencil (graphPencil d (z n) n q.1 A) (graphSlope n q.1) (w q.2))) (measurable_of_finite _) (measurable_of_finite _)
    (fun _ => hC _) τ
  have b := mean_wave (P := modelLaw d v m n) (H := fun y => H' n y.1) (X := fun y => F fun q => reg (κ q.2)
    (pencil (modelPencil d u v B n q.1 y) (l n q.1) (w q.2))) (mS n) (hF.continuous.measurable.comp (mc n))
    (fun _ => hC _) τ
  refine Eq.trans ?_ (congrArg₂ (· - ·) a b).symm
  ring

end SparseEdge.Assembly
