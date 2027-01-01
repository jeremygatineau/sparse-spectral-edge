module

public import SparseEdge.Process.NoisyMixture
public import SparseEdge.Walks.Growth
public import SparseEdge.Walks.LimitWaves

@[expose] public section


/-! # The joint limit of the singular values and the number of walks

`walk_limit` is the joint limit. Take a sequence of sizes on which the configurations at all shifts and the
growth rate of the number of walks (`walkState`) converge in law. Then there is a pair (P,S) with P Gaussian of
variance 1/(d-1) and E|P-S|² ≤ d⁻ᵏ/(d-1), S is the limit of the growth rate, and given (P,S) the configurations are
independent with the laws of `microscopic_process`. Every sequence of sizes contains such a sequence (`walk_subseq`).

The pair comes from the thinned matrices (`walk_pair`). The growth rate is replaced by the walk statistic
(`growth_swap`), the removed edges by Gaussian noise (`WalkReplacement`), and the rest is `mixture_of_pair`. The two inputs that are
proved elsewhere are collected in `WalkInputs`. -/
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ComplexConjugate ContDiff
noncomputable section
namespace SparseEdge.Walks
open MicroLaw MicroLaw.Drift MicroLaw.Process MicroLaw.Replace MicroLaw.Closing Resolvent
open SingularValues hiding scale test

/-- **The two estimates for the walk statistic** at the shifts z and the number k of steps: the refined identity for the
thinned matrix with errors that tend to zero, and the replacement of the removed edges by
Gaussian noise. Here T = n^(1/16). -/
structure WalkInputs {Γ : Type*} [Fintype Γ] [DecidableEq Γ] (d : ℝ) (k : ℕ) (z : Γ → ℕ → ℂ) (Z : Γ → Noise) :
    Prop where
  balance : ∃ e D : ℕ → ℝ, Tendsto (fun n => e n+D n/time n) atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, WalkBalance d time scale z (offset z) e D k n
  replacement : WalkReplacement d time scale z Z k

/-- The inputs from a balance with a power saving in T. -/
lemma WalkInputs.of_rate {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {d : ℝ} {k : ℕ} {z : Γ → ℕ → ℂ} {Z : Γ → Noise}
    {e D : ℕ → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (rate : Tendsto (fun n => time n^ε*(e n+D n/time n)) atTop (𝓝 0))
    (bal : ∀ᶠ n in atTop, WalkBalance d time scale z (offset z) e D k n) (rep : WalkReplacement d time scale z Z k) :
    WalkInputs d k z Z := by
  have pos : ∀ᶠ n in atTop, 0 ≤ e n+D n/time n := bal.mono fun n i =>
    add_nonneg i.small.1 (div_nonneg (zero_le_one.trans i.crude) (time_pos n).le)
  refine ⟨⟨e, D, squeeze_zero' pos (pos.mono fun n h => ?_) rate, bal⟩, rep⟩
  exact le_mul_of_one_le_left h (Real.one_le_rpow (le_max_left _ _) hε)

/-- A bounded function that tends to zero in probability has small mean. -/
lemma mean_of_probability {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)] [∀ i, Finite (Ω i)]
    [∀ i, MeasurableSingletonClass (Ω i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {f : (Σ i, Ω i) → ℝ} {B : ℝ} (hB : ∀ x, |f x| ≤ B) (h : Tendsto f (inProbability P atTop) (𝓝 0)) :
    Tendsto (fun i => ∫ w, f ⟨i, w⟩ ∂P i) atTop (𝓝 0) :=
  mean_small (X := fun _ _ => (0:ℝ)) (X' := fun _ : Unit => (0:ℝ)) (P' := Measure.dirac ())
    ⟨fun _ => aemeasurable_const, aemeasurable_const,
      tendsto_const_nhds.congr fun i => Subtype.ext (by simp [Measure.map_const])⟩ hB fun _ _ => h.mono_left inf_le_left

variable {Γ : Type*} [Fintype Γ] {d : ℝ} {a : ℕ → ℝ} {z : Γ → ℕ → ℂ} {k : ℕ}
  {J : Type} [Fintype J] {η : J → ℝ} {F : Γ → (J → ℝ) → ℝ} {g : ℝ → ℝ}

/-- The configurations at all shifts together with the walk statistic. -/
def statState (d : ℝ) (a : ℕ → ℝ) (z : Γ → ℕ → ℂ) (k n : ℕ) (w : Sample n) : State Γ :=
  (fun r => cloud (scaled d a z n r w), walkStat d (d/n) k w)

/-- Tests of a random state of the sparse matrix. -/
lemma sparseLaw_test {n : ℕ} (X : Sample n → State Γ) (hg : Good η F g) :
    ∫ y, test η F g y ∂(sparseLaw d n X : Measure (State Γ)) =
      ∫ w, test η F g (X w) ∂bernoulliMatrix n (edgeProb d.toNNReal n) := by
  obtain ⟨φ, hφ⟩ := hg.exists_eq
  rw [← hφ]
  exact integral_map (Measurable.of_discrete (f := X)).aemeasurable φ.continuous.aestronglyMeasurable

/-- A flat function of one variable is Lipschitz. -/
lemma flat_lipschitz (hg : Flat g) : ∃ L : ℝ, 0 ≤ L ∧ ∀ x y, |g x-g y| ≤ L*|x-y| := by
  obtain ⟨L, hL⟩ := hg.2 1
  have hL' (x : ℝ) : ‖fderiv ℝ g x‖ ≤ L := by simpa using hL x
  refine ⟨L, (norm_nonneg _).trans (hL' 0), fun x y => ?_⟩
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun x _ => hg.1.differentiable (by simp) x) (fun x _ => hL' x) (Set.mem_univ y) (Set.mem_univ x)

/-- **The growth rate may be replaced by the walk statistic** in all tests. -/
lemma growth_swap (hd : 0 < d) (hk : 1 ≤ k) (hg : Good η F g) :
    Tendsto (fun n => ∫ y, test η F g y ∂(sparseLaw d n (walkState d a z k n) : Measure (State Γ))-
      ∫ y, test η F g y ∂(sparseLaw d n (statState d a z k n) : Measure (State Γ))) atTop (𝓝 0) := by
  simp only [sparseLaw_test _ hg, ← FiniteMean.sub]
  obtain ⟨φ, hφ⟩ := hg.exists_eq
  obtain ⟨L, L0, hL⟩ := flat_lipschitz hg.flat
  choose A hA using fun r => (hg.supp r).exists_bound_of_continuous (hg.smooth r).continuous
  refine mean_of_probability (P := fun n => bernoulliMatrix n (edgeProb d.toNNReal n)) (B := ‖φ‖+‖φ‖)
    (f := fun x : Σ n, Sample n => test η F g (walkState d a z k x.1 x.2)-test η F g (statState d a z k x.1 x.2))
    (fun x => ?_) ?_
  · rw [← hφ]
    exact (abs_sub _ _).trans (add_le_add (φ.norm_coe_le_norm _) (φ.norm_coe_le_norm _))
  · have lim := ((growth_sub_walkStat_tendsto hd hk).abs.const_mul L).mul_const (∏ r, A r)
    rw [abs_zero, mul_zero, zero_mul] at lim
    refine squeeze_zero_norm (fun x => ?_) lim
    simp only [test, walkState, statState, ← sub_mul, norm_mul, norm_prod]
    exact mul_le_mul (hL _ _) (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun r _ => hA r _)
      (prod_nonneg fun _ _ => norm_nonneg _) (by positivity)

/-- The second moment of the walk statistic of the sparse matrix. -/
lemma sparse_second_moment (hd : 0 < d) (k : ℕ) :
    Tendsto (fun n : ℕ => ∫ w, walkStat d (d/n) k w^2 ∂bernoulliMatrix n (edgeProb d.toNNReal n)) atTop
      (𝓝 (walkVar d k)) := by
  refine (walkStat_second_moment (p := fun n => edgeProb d.toNNReal n) hd (edgeProb_degree hd) k).congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop d] with n hn
  rw [edgeProb_eq hd hn]

lemma time_slow : Tendsto (fun n : ℕ => time n/√n) atTop (𝓝 0) := time_small time_pos slow

variable [DecidableEq Γ] [Nonempty Γ]

/-- **The joint limit with the number of walks**. Along every sequence φ of sizes on which
the configurations and the growth rate of the number of walks converge in law, the limit is the mixture of the laws of
`microscopic_process` over a pair (P,S). Here P is Gaussian with variance 1/(d-1), E|P-S|² ≤ d⁻ᵏ/(d-1), and S is the limit of
the growth rate. The shifts are near the unit circle at offsets with limits p, and real at real directions. That the
directions are distinct and not conjugate enters only through `WalkInputs`. -/
theorem walk_limit {d : ℝ≥0} (hd : 1 < (d:ℝ)) (z : Γ → ℕ → ℂ) (v : Γ → ℂ)
    (real : ∀ r, (v r).im = 0 → ∀ n, (z r n).im = 0)
    {p : Γ → ℝ} (lim : ∀ r, Tendsto (offset z r) atTop (𝓝 (p r)))
    (hk : 1 ≤ k) (inp : WalkInputs d k z fun r => symmetry (v r))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {ν : ProbabilityMeasure (State Γ)}
    (conv : Tendsto (fun i => sparseLaw d (φ i) (walkState d scale z k (φ i))) atTop (𝓝 ν)) :
    ∃ μ : ProbabilityMeasure (ℝ × ℝ), (μ : Measure (ℝ × ℝ)).map Prod.fst = gaussianReal 0 (1/((d:ℝ)-1)).toNNReal ∧
      Integrable (fun x => (x.1-x.2)^2) (μ : Measure (ℝ × ℝ)) ∧
      ∫ x, (x.1-x.2)^2 ∂(μ : Measure (ℝ × ℝ)) ≤ (1/d)^k/((d:ℝ)-1) ∧
      ν = mixtureOf p (fun r => symmetry_kind (v r)) (ratio_pos hd) (μ : Measure (ℝ × ℝ)) := by
  have d0 : (0:ℝ) < d := zero_lt_one.trans hd
  obtain ⟨O, ho⟩ := offset_bound lim
  have sp := sparse_balance hd ho (radial_eq z) (TraceLaw.entrance hd ho (radial_eq z))
  obtain ⟨e, D, small, bal⟩ := inp.balance
  obtain ⟨_, ψ, hψ, stat⟩ := thin_subseq d0 time_slow k φ
  have hθ : Tendsto (fun i => φ (ψ i)) atTop atTop := (hφ.comp hψ).tendsto_atTop
  obtain ⟨μ, fst, int, gap, law⟩ := walk_pair hd time_pos time_large time_slow ho small bal hθ stat
  have : T2Space (ProbabilityMeasure (State Γ)) := TopologicalSpace.t2Space_of_metrizableSpace
  refine ⟨μ, fst, int, gap, tendsto_nhds_unique (conv.comp hψ.tendsto_atTop) (tendsto_of_tests ?_)⟩
  intro J _ _ η F g hg
  obtain ⟨G, hG⟩ := hg.flat.2 0
  have hG' (x) : |g x| ≤ G := by simpa using hG x
  have kind (r) : symmetry (v r) = complexNoise ∨ symmetry (v r) = realNoise ∧ ∀ n, (z r n).im = 0 := by
    unfold symmetry
    split_ifs with h
    · exact .inr ⟨rfl, real r h⟩
    · exact .inl rfl
  have s1 := growth_swap (a := scale) (z := z) d0 hk hg
  have s2 := inp.replacement J η F g hg _ (flat_const 1)
  simp only [one_mul] at s2
  have s3 := smooth_sub_list (J := fun _ : Γ => J) (η := fun _ => η) hd Closing.scale_pos time_pos time_large z
    (offset z) ho fine crude sp (by norm_num : (0:ℝ) < 1/8) rate (fun _ => hg.pos) hg.smooth hg.supp
    (fun r => symmetry (v r)) kind hG' (thinStat d time k)
  have s4 := mixture_of_pair (J := fun _ : Γ => J) (η := fun _ => η) (P := fun i => tiltedLaw d time (φ (ψ i)))
    (Q := fun r i => tiltedQ d (time (φ (ψ i))) (z r (φ (ψ i)))) (a := fun i => scale (φ (ψ i)))
    (T := fun i => time (φ (ψ i))) (s := fun i => thinStat d time k (φ (ψ i))) (o := fun r i => offset z r (φ (ψ i)))
    (c := d/(d-1)) (μ := μ) (fun i => Closing.scale_pos _) (fun i => time_pos _) (time_large.comp hθ) (ratio_pos hd).le
    (by norm_num : (0:ℝ) < 1/8) (fun r i => ho r _) law
    (fun r => (bend_rate hd time_large ho sp Closing.scale_pos time_pos rate r).comp hθ)
    (fun _ => hg.pos) hg.smooth hg.supp (fun r => symmetry (v r)) hg.flat.1.continuous hG'
  have s5 := ((pair_offsets (J := fun _ : Γ => J) (η := fun _ => η) (μ := (μ : Measure (ℝ × ℝ))) (ratio_pos hd).le
    (fun _ => hg.pos) hg.smooth hg.supp (fun r => symmetry (v r)) hg.flat.1.continuous hG').tendsto p).comp
      ((tendsto_pi_nhds.2 lim).comp hθ)
  rw [mixtureOf_test p _ (ratio_pos hd) _ hg]
  have total := (((s1.add (s2.add s3)).comp hθ).add s4).add s5
  simp only [add_zero, zero_add] at total
  refine total.congr fun i => ?_
  have e : ∫ y, test η F g y ∂(sparseLaw d (φ (ψ i)) (statState d scale z k (φ (ψ i))) : Measure (State Γ)) =
      ∫ w, g (walkStat d (d/(φ (ψ i) : ℕ)) k w)*∏ r, F r (fun j => reg (η j)
        (((scale (φ (ψ i)) : ℂ)⁻¹) • shifted d (z r (φ (ψ i))) w))
        ∂bernoulliMatrix (φ (ψ i)) (edgeProb (d:ℝ).toNNReal (φ (ψ i))) := by
    rw [sparseLaw_test _ hg]
    refine integral_congr_ae (.of_forall fun w => ?_)
    simp only [test, statState, cloud_trace _ (hg.pos _), scaled]
  simp only [Function.comp_apply, e]
  ring

/-- **Subsequences for `walk_limit` exist**: the joint laws of the configurations and the growth rate are tight. -/
theorem walk_subseq {d : ℝ≥0} (hd : 1 < (d:ℝ)) (z : Γ → ℕ → ℂ) (v : Γ → ℂ) (hv : ∀ r, ‖v r‖ = 1)
    (converges : ∀ r, Tendsto (z r) atTop (𝓝 (v r)))
    (distinct : ∀ r l, r ≠ l → v r ≠ v l ∧ v r ≠ conj (v l))
    (real : ∀ r, (v r).im = 0 → ∀ n, (z r n).im = 0)
    {p : Γ → ℝ} (lim : ∀ r, Tendsto (offset z r) atTop (𝓝 (p r))) (hk : 1 ≤ k) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ (ν : ProbabilityMeasure (State Γ)) (ψ : ℕ → ℕ), StrictMono ψ ∧
      Tendsto (fun i => sparseLaw d (φ (ψ i)) (walkState d scale z k (φ (ψ i)))) atTop (𝓝 ν) := by
  have d0 : (0:ℝ) < d := zero_lt_one.trans hd
  have clouds := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (microscopic_process hd z v hv converges distinct real lim).1 continuous_fst
  obtain ⟨C, hC⟩ := (sparse_second_moment d0 k).bddAbove_range
  have square := tight_of_square (P := fun i => bernoulliMatrix (φ i) (edgeProb (d:ℝ).toNNReal (φ i)))
    (X := fun i => walkStat d (d/(φ i : ℕ)) k) (C := C) fun i => hC ⟨φ i, rfl⟩
  have tight : IsTightMeasureSet (Set.range fun i =>
      (sparseLaw d (φ i) (statState d scale z k (φ i)) : Measure (State Γ))) := by
    refine .prodMk ?_ ?_
    · refine (tight_of_tendsto clouds).subset ?_
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      refine ⟨φ i, ?_⟩
      exact (Measure.map_map measurable_fst .of_discrete).trans
        (Measure.map_map (g := Prod.fst) (f := statState d scale z k (φ i)) measurable_fst .of_discrete).symm
    · refine square.subset ?_
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, (Measure.map_map (g := Prod.snd) (f := statState d scale z k (φ i)) measurable_snd .of_discrete).symm⟩
  obtain ⟨ν, ψ, hψ, conv⟩ := subseq_of_tight tight
  refine ⟨ν, ψ, hψ, tendsto_of_tests fun J _ _ η F g hg => ?_⟩
  obtain ⟨f, hf⟩ := hg.exists_eq
  have c := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 conv f
  have s := (growth_swap (a := scale) (z := z) d0 hk hg).comp (hφ.comp hψ).tendsto_atTop
  rw [hf] at c
  simpa [Function.comp_def] using s.add c

end SparseEdge.Walks
