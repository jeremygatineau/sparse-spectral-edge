module

public import SparseEdge.Prediction.SplitsStatCount

@[expose] public section


/-! # Statistics of coupled Ginibre matrices

The statistics are continuous in the score, in probability (`ginibre_move`), and the statistics of the model of the graph
at the scores p_n → q are close to those of the Ginibre matrices at the score q (`model_move`). Two families of Ginibre
matrices with arbitrary couplings have the same limits of all statistics, if they have the same counts (`reads_agree`). -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Prediction
open Bulk.EdgeMixed (space distLaw)
open SingularValues hiding scale
open MicroLaw MicroLaw.Closing Eigen Limit Assembly Nearby Bulk Bulk.JointEdge

/-- Close statistics have close means. -/
lemma mean_move {I : Type*} [Fintype I] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X Y : ∀ n, Ω n → I → ℝ} (mX : ∀ n, Measurable (X n)) (mY : ∀ n, Measurable (Y n))
    (sub : ∀ i, Tendsto (fun x : Σ n, Ω n => X x.1 x.2 i-Y x.1 x.2 i) (inProbability P atTop) (𝓝 0))
    (F : (I → ℝ) →ᵇ ℝ) {L : ℝ≥0} (hF : LipschitzWith L F) :
    Tendsto (fun n => ∫ ω, F (X n ω) ∂P n-∫ ω, F (Y n ω) ∂P n) atTop (𝓝 0) :=
  EdgeCompare.perturb_mean (Z := fun _ _ => 0) mX mY (fun _ => measurable_const) sub
    (F.compContinuous ⟨Prod.snd, continuous_snd⟩) (by simpa using! hF.comp LipschitzWith.prod_snd)

/-- The truncated value of P_n in the model. -/
def cutRoot (d : ℝ) (n : ℕ) (p : ℝ) : ℝ := if |p| ≤ cutoff d 1 n then p else 0

/-- The statistic of the model at the value p of P_n. -/
def modelRead (d : ℝ) (v : ℂ) (m : ℕ → ℕ) (n : ℕ) (p : ℝ) (g : space (symmetry v) (m n)) : Statistic → ℝ
  | .view q => q.observe d p (pencilAt (symmetry v) (m n) g)
  | .count w κ _ => Resolvent.reg κ (pencil (Ginibre.base (symmetry v) (time n) (cutRoot d n p) g)
      (Ginibre.slope v (time n) (m n)) w)

/-- The statistic is a view or a count of one pencil. -/
def statRead {Γ Θ : Type*} (d : ℝ) (v : ℂ) (p : ℝ) (r : Γ) (x : Record Γ Θ) : Statistic → ℝ
  | .view q => q.observe d p (x.2 r)
  | .count w κ _ => (x.2 r).count (recenter (d/(d-1)) v p w) (κ/√√(d/(d-1)))

variable {d : ℝ} {v : ℂ}

lemma statRead_ginibre {Γ Θ : Type*} (d : ℝ) (v : ℂ) (p : ℝ) (r : Γ) {m : ℕ} (g : space (symmetry v) m) (x : Record Γ Θ)
    (h : x.2 r = pencilAt (symmetry v) m g) (s : Statistic) : statRead d v p r x s = s.ginibre d v p m g := by
  cases s <;> simp only [statRead, h] <;> rfl

lemma measurable_statistic (d : ℝ) (v : ℂ) (p : ℝ) (m : ℕ) (s : Statistic) :
    Measurable fun g : space (symmetry v) m => s.ginibre d v p m g := by
  cases s with
  | view q => exact observe_meas (Limit.symmetry_cases v) d p m q
  | count w κ _ => exact measurable_pointCount (Limit.symmetry_cases v) _ m _

/-- The statistics of the model are measurable. -/
lemma measurable_modelRead (d : ℝ) (v : ℂ) (m : ℕ → ℕ) (n : ℕ) (p : ℝ) (s : Statistic) :
    Measurable fun g : space (symmetry v) (m n) => modelRead d v m n p g s := by
  cases s with
  | view q => exact observe_meas (Limit.symmetry_cases v) d p (m n) q
  | count w κ pos =>
    refine ((Eigen.reg_continuous pos).comp (continuous_matrix fun x y => ?_)).measurable
    simp only [pencil, Ginibre.base, Ginibre.shifted, Noise.mat, Matrix.of_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply]
    fun_prop

/-- The views are stable in the score. -/
private lemma view_move (q : View) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) {p : ℕ → ℝ} {p₀ : ℝ}
    (hp : Tendsto p atTop (𝓝 p₀)) : Tendsto (fun x : Σ n, space (symmetry v) (m n) =>
      q.observe d (p x.1) (pencilAt _ (m x.1) x.2)-q.observe d p₀ (pencilAt _ (m x.1) x.2))
      (inProbability (fun n => distLaw (symmetry v) (m n)) atTop) (𝓝 0) :=
  PairPerturb.by_score (P := fun n => distLaw (symmetry v) (m n)) (X := fun _ _ => 0)
    (Y := fun n g => q.observe d (p n) (pencilAt _ (m n) g)-q.observe d p₀ (pencilAt _ (m n) g))
    (fun ε he => ⟨0, by simp [he.le]⟩) (PairPerturb.tight_of_input (points_input (Limit.symmetry_cases v) hm) ())
    fun u g hu _ _ bound => view_along d (A := fun n => pencilAt _ (m (u n)) (g n)) bound (hp.comp hu) q

variable (hd : 1 < d)
include hd

private lemma ratio_pos' : 0 < d/(d-1) := div_pos (by linarith) (by linarith)

/-- **The statistics are continuous in the score**, in probability. -/
theorem ginibre_move (s : Statistic) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) {p : ℕ → ℝ} {p₀ : ℝ}
    (hp : Tendsto p atTop (𝓝 p₀)) : Tendsto (fun x : Σ n, space (symmetry v) (m n) =>
      s.ginibre d v (p x.1) (m x.1) x.2-s.ginibre d v p₀ (m x.1) x.2)
      (inProbability (fun n => distLaw (symmetry v) (m n)) atTop) (𝓝 0) := by
  cases s with
  | view q => exact view_move q hm hp
  | count w κ pos =>
    have k : 0 < κ/√√(d/(d-1)) := div_pos pos (Real.sqrt_pos.2 (Real.sqrt_pos.2 (ratio_pos' hd)))
    have c : Continuous fun p : ℝ => recenter (d/(d-1)) v p w := by unfold recenter; fun_prop
    have t := count_move (Limit.symmetry_cases v) (.of_forall fun _ => k) k tendsto_const_nhds hm ((c.tendsto _).comp hp)
    exact t.congr fun _ => rfl

omit hd in
/-- **The statistics of the model** at scores p_n → q are close to those of the Ginibre matrices at the score q. -/
theorem model_move {d : ℝ≥0} (hd : 1 < (d:ℝ)) (hv : ‖v‖ = 1) {m : ℕ → ℕ} (size : Sized d m) (s : Statistic) {u : ℕ → ℕ}
    (hu : Tendsto u atTop atTop) {p : ℕ → ℝ} {p₀ : ℝ} (hp : Tendsto p atTop (𝓝 p₀)) :
    Tendsto (fun x : Σ n, space (symmetry v) (m (u n)) =>
      modelRead d v m (u x.1) (p x.1) x.2 s-s.ginibre d v p₀ (m (u x.1)) x.2)
      (inProbability (fun n => distLaw (symmetry v) (m (u n))) atTop) (𝓝 0) := by
  have hm := (sized_large hd size).comp hu
  cases s with
  | view q => exact view_move q hm hp
  | count w κ pos =>
    have c0 := ratio_pos' hd
    have cp : (√((d:ℝ)/(d-1)):ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 c0).ne'
    have hT := time_large.comp hu
    have small : ∀ᶠ n in atTop, |p n| ≤ |p₀|+1 := hp.abs.eventually_le_const (lt_add_one _)
    have eq : ∀ᶠ n in atTop, cutRoot d (u n) (p n) = p n := by
      filter_upwards [small, (tendsto_natCast_atTop_atTop.comp ((cutoff_large hd (norm_one (α := ℂ))).comp
        hu)).eventually_ge_atTop (|p₀|+1)] with n a b
      exact ite_eq_left (a.trans b)
    have half : ∀ᶠ n in atTop, |cutRoot d (u n) (p n)| ≤ time (u n)/2 := by
      filter_upwards [small, eq, hT.eventually_ge_atTop (2*(|p₀|+1))] with n a e b
      rw [e]; simp only [Function.comp_apply] at b; linarith
    have drift : Tendsto (fun n => drift (time (u n)) (d/(d-1)) (cutRoot d (u n) (p n))) atTop
        (𝓝 (p₀/(2*√(d/(d-1))))) := by
      have z := ((((hp.pow 2).const_mul 2).div_atTop hT).div_const (√((d:ℝ)/(d-1))))
      rw [zero_div] at z
      refine PairPerturb.close_real (hp.div_const _) z ?_
      filter_upwards [half, eq] with n h e
      rw [e] at h ⊢
      exact drift_near (time_pos _) h
    have point : Tendsto (fun n => (conj v*w/(√((d:ℝ)/(d-1)):ℂ)-(Assembly.drift (time (u n)) (d/(d-1))
        (cutRoot d (u n) (p n)):ℂ))/(dilation (time (u n)) (d/(d-1)) (m (u n)):ℂ)) atTop (𝓝 (recenter (d/(d-1)) v p₀ w)) := by
      have t := (drift.ofReal.const_sub (conj v*w/(√((d:ℝ)/(d-1)):ℂ))).div ((PairPerturb.dil_lim hd size).comp hu)
        one_ne_zero
      convert! t using 2
      rw [recenter]; push_cast; field_simp
    have wide : Tendsto (fun n => κ/(√(time (u n))/√√(m (u n)))) atTop (𝓝 (κ/√√((d:ℝ)/(d-1)))) := by
      have t := (scale_limit hd size (κ/√√((d:ℝ)/(d-1)))).comp hu
      have p : ((d:ℝ)/(d-1))^(-(1/4):ℝ) = (√√((d:ℝ)/(d-1)))⁻¹ := by
        rw [Real.rpow_neg c0.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul c0.le]; norm_num
      have e : JointEdge.width d (κ/√√((d:ℝ)/(d-1))) = κ := by
        rw [JointEdge.width, p, div_inv_eq_mul, div_mul_cancel₀ _ (Real.sqrt_pos.2 (Real.sqrt_pos.2 c0)).ne']
      rwa [e] at t
    have mpos := hm.eventually_gt_atTop 0
    have t := count_move (Limit.symmetry_cases v) (m := fun n => m (u n)) (mpos.mono fun n h => div_pos pos (div_pos
      (Real.sqrt_pos.2 (time_pos _)) (Real.sqrt_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 h)))))
      (div_pos pos (Real.sqrt_pos.2 (Real.sqrt_pos.2 c0))) wide hm point
    refine t.congr' ?_
    filter_upwards [tendsto_index.eventually (mpos.and half)] with x h
    have T := time_pos (u x.1)
    have p0 : 0 < time (u x.1)+cutRoot d (u x.1) (p x.1) := by linarith [(abs_le.1 h.2).1]
    exact congrArg (·-_) (model_count (symmetry v) T c0 p0 h.1 hv w pos x.2).symm

/-! ### Couplings with the same counts -/

section agree
variable {ι I : Type} [Fintype ι] [Fintype I] {Ω Ω' : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  [∀ n, MeasurableSpace (Ω' n)] {P : ∀ n, Measure (Ω n)} {P' : ∀ n, Measure (Ω' n)} [∀ n, IsProbabilityMeasure (P n)]
  [∀ n, IsProbabilityMeasure (P' n)] {m m' : ℕ → ℕ} {G : ∀ n, ι → Ω n → space (symmetry v) (m n)}
  {G' : ∀ n, ι → Ω' n → space (symmetry v) (m' n)}

/-- **Families of Ginibre matrices with the same counts have the same statistics.** Only the laws of the single matrices
are prescribed. -/
theorem reads_agree (hm : Tendsto m atTop atTop) (hm' : Tendsto m' atTop atTop)
    (law : ∀ n i, MeasurePreserving (G n i) (P n) (distLaw _ (m n)))
    (law' : ∀ n i, MeasurePreserving (G' n i) (P' n) (distLaw _ (m' n)))
    (same : EdgeFamily.Agreement (J := Empty) P P' (EdgeFamily.canonical (fun _ : ι => symmetry v) m G)
      (EdgeFamily.canonical (fun _ : ι => symmetry v) m' G') (fun n _ => edgeSlope (m n)) (fun n _ => edgeSlope (m' n))
      (fun _ _ => Empty.elim) fun _ _ => Empty.elim)
    (s : I → Statistic) (k : I → ι) (ok : ∀ i, (s i).Fits v) (p : ℝ) (F : (I → ℝ) →ᵇ ℝ) {L : ℝ≥0}
    (hF : LipschitzWith L F) :
    Tendsto (fun n => ∫ ω, F (fun i => (s i).ginibre d v p (m n) (G n (k i) ω)) ∂P n-
      ∫ ω, F (fun i => (s i).ginibre d v p (m' n) (G' n (k i) ω)) ∂P' n) atTop (𝓝 0) := by
  rcases isEmpty_or_nonempty I with e | e
  · have h (x y : I → ℝ) : F x = F y := congrArg F (Subsingleton.elim _ _)
    refine tendsto_const_nhds.congr fun n => ?_
    simp [h _ 0]
  have : Nonempty ι := e.map k
  have kind := Limit.symmetry_cases v
  have l := canonical_family (P := P) (N := fun _ : ι => symmetry v) (fun _ => kind) hm law
  have r := canonical_family (P := P') (N := fun _ : ι => symmetry v) (fun _ => kind) hm' law'
  have key := transfer_tests l r (X := fun _ _ => Empty.elim) (X' := fun _ _ => Empty.elim) (fun _ => measurable_const)
    (fun _ => measurable_const) (compareCounts_of_lipschitz l r (fun _ => measurable_const) (fun _ => measurable_const)
      (fun j => j.elim) (fun j => j.elim) same) (fun i x => statRead d v p (k i) x (s i))
    (fun n i => ?_) (fun n i => ?_) (fun i => ?_) F hF
  · refine key.congr fun n => congrArg₂ (· - ·) ?_ ?_ <;> refine integral_congr_ae (.of_forall fun ω => congrArg F
      (funext fun i => statRead_ginibre d v p (k i) _ _ rfl (s i)))
  · exact (congrArg Measurable (funext fun ω => statRead_ginibre d v p (k i) (G n (k i) ω) _ rfl (s i))).mpr
      ((measurable_statistic d v p (m n) (s i)).comp (law n (k i)).measurable)
  · exact (congrArg Measurable (funext fun ω => statRead_ginibre d v p (k i) (G' n (k i) ω) _ rfl (s i))).mpr
      ((measurable_statistic d v p (m' n) (s i)).comp (law' n (k i)).measurable)
  · have oki := ok i
    cases h : s i with
    | count w κ pos =>
      exact (Probe.reg (k i) (recenter (d/(d-1)) v p w) _
        (div_pos pos (Real.sqrt_pos.2 (Real.sqrt_pos.2 (ratio_pos' hd))))).readable
    | view q =>
      rw [h] at oki
      let tr : Probe Unit Unit → Probe ι Empty
        | .aux _ => .zero (k i) 0 ⟨contDiff_const, HasCompactSupport.zero⟩
        | .zero _ f tf => .zero (k i) f tf
        | .reg _ w b hb => .reg (k i) w b hb
      refine readable_pull (view_readable hm hm' d p q (valid oki)) (fun x => (fun _ => 0, fun _ => x.2 (k i))) tr
        (fun a x => ?_) (fun n => law n (k i)) (fun n => law' n (k i)) (fun _ _ => rfl) (fun _ _ => rfl)
      cases a with
      | aux => simp [tr, Probe.read, statistic]
      | _ => rfl

end agree
end SparseEdge.Prediction
