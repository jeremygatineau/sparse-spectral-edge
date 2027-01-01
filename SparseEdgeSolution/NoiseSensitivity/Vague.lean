module

public import SparseEdgeSolution.NoiseSensitivity.Definitions
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section


/-! # The vague topology on windows

Countably many smooth functions with compact support determine vague convergence (`exists_probes`). So the space of
windows is embedded in `ℕ → ℝ × ℝ` by countably many integrals (`embedding`). -/
open MeasureTheory Filter Topology Set Metric
open scoped ContDiff CompactlySupported
noncomputable section
namespace SparseEdge.NoiseSensitivity

section probes
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The smooth functions with support in the closed ball of radius N. -/
def smoothIn (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (N : ℕ) : Set C(E, ℝ) :=
  {f | ContDiff ℝ ∞ f ∧ Function.support f ⊆ closedBall 0 N}

lemma smoothIn_compact {N : ℕ} {f : C(E, ℝ)} (hf : f ∈ smoothIn E N) : HasCompactSupport f :=
  .of_support_subset_isCompact (isCompact_closedBall 0 (N : ℝ)) hf.2

/-- A bump function which is one on the closed ball of radius N. -/
lemma exists_bump (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (N : ℕ) :
    ∃ f ∈ smoothIn E (N + 2), (∀ x, 0 ≤ f x) ∧ ∀ x ∈ closedBall (0 : E) N, f x = 1 := by
  let b : ContDiffBump (0 : E) := ⟨N + 1, N + 2, by positivity, by linarith⟩
  refine ⟨⟨b, b.continuous⟩, ⟨b.contDiff, fun x hx => ?_⟩, fun x => b.nonneg, fun x hx => ?_⟩
  · have := b.support_eq ▸ (show x ∈ Function.support b from hx)
    rw [mem_ball] at this
    rw [mem_closedBall]
    push_cast
    exact this.le
  · exact b.one_of_mem_closedBall (closedBall_subset_closedBall (by simp [b]) hx)

/-- Countably many smooth functions approximate all continuous functions with compact support. -/
lemma exists_dense (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ g : ℕ → C(E, ℝ), (∀ j, ContDiff ℝ ∞ (g j) ∧ HasCompactSupport (g j)) ∧
      ∀ f : C(E, ℝ), HasCompactSupport f → ∃ b, (∀ x, 0 ≤ g b x) ∧
        ∀ ε > 0, ∃ j, ∀ x, |f x - g j x| ≤ ε * g b x := by
  choose χ hχ pos one using exists_bump E
  have (N : ℕ) : ∃ s : Set C(E, ℝ), s ⊆ smoothIn E N ∧ s.Countable ∧ smoothIn E N ⊆ closure s :=
    (TopologicalSpace.IsSeparable.of_separableSpace (smoothIn E N)).exists_countable_dense_subset
  choose s sub count dense using this
  let T : Set C(E, ℝ) := range χ ∪ ⋃ N, s N
  have cT : T.Countable := (countable_range χ).union (countable_iUnion count)
  obtain ⟨g, hg⟩ := cT.exists_eq_range ⟨χ 0, .inl ⟨0, rfl⟩⟩
  have mem (f) (hf : f ∈ T) : ∃ j, g j = f := by rw [hg] at hf; exact hf
  refine ⟨g, fun j => ?_, fun f cf => ?_⟩
  · have : g j ∈ T := hg ▸ mem_range_self j
    rcases this with ⟨N, e⟩ | h
    · rw [← e]; exact ⟨(hχ N).1, smoothIn_compact (hχ N)⟩
    · obtain ⟨N, h⟩ := mem_iUnion.1 h
      exact ⟨(sub N h).1, smoothIn_compact (sub N h)⟩
  obtain ⟨R, hR⟩ := cf.isBounded.subset_closedBall 0
  obtain ⟨N, hN⟩ := exists_nat_ge R
  have sf : Function.support f ⊆ closedBall 0 (N : ℝ) :=
    (subset_tsupport f).trans (hR.trans (closedBall_subset_closedBall hN))
  obtain ⟨b, hb⟩ := mem (χ N) (.inl ⟨N, rfl⟩)
  refine ⟨b, by rw [hb]; exact pos N, fun ε he => ?_⟩
  obtain ⟨u, su, near, supp⟩ := f.continuous.exists_contDiff_approx (E := E) ⊤ (ε := fun _ => ε / 2) continuous_const
    fun _ => half_pos he
  let u' : C(E, ℝ) := ⟨u, su.continuous⟩
  have hu : u' ∈ smoothIn E N := ⟨su, supp.trans sf⟩
  have nb : {w : C(E, ℝ) | ∀ x ∈ closedBall (0 : E) N, dist (u' x) (w x) < ε / 2} ∈ 𝓝 u' :=
    (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 tendsto_id _ (isCompact_closedBall 0 (N : ℝ)))
      |> Metric.tendstoUniformlyOn_iff.1 |> fun h => h (ε / 2) (half_pos he)
  obtain ⟨w, hw, ws⟩ := mem_closure_iff_nhds.1 (dense N hu) _ nb
  obtain ⟨j, hj⟩ := mem w (.inr (mem_iUnion.2 ⟨N, ws⟩))
  refine ⟨j, fun x => ?_⟩
  rw [hj, hb]
  by_cases hx : x ∈ closedBall (0 : E) N
  · rw [one N x hx, mul_one]
    have a := near x
    have c := hw x hx
    rw [Real.dist_eq] at a c
    change |u x - w x| < _ at c
    rw [abs_sub_comm] at a
    calc |f x - w x| = |(f x - u x) + (u x - w x)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  · rw [Function.notMem_support.1 fun h => hx (sf h), Function.notMem_support.1 fun h => hx ((sub N ws).2 h)]
    simpa using mul_nonneg he.le (pos N x)

variable [MeasurableSpace E] [BorelSpace E]

/-- **Countably many smooth functions determine vague convergence** of locally finite measures. -/
theorem exists_probes (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    ∃ g : ℕ → C(E, ℝ), (∀ j, ContDiff ℝ ∞ (g j) ∧ HasCompactSupport (g j)) ∧
      ∀ {A : Type} (l : Filter A) (μ : A → Measure E) (ν : Measure E), (∀ a, IsLocallyFiniteMeasure (μ a)) →
        IsLocallyFiniteMeasure ν → (∀ j, Tendsto (fun a => ∫ x, g j x ∂μ a) l (𝓝 (∫ x, g j x ∂ν))) →
        ∀ f : C(E, ℝ), HasCompactSupport f → Tendsto (fun a => ∫ x, f x ∂μ a) l (𝓝 (∫ x, f x ∂ν)) := by
  obtain ⟨g, hg, near⟩ := exists_dense E
  refine ⟨g, hg, fun {A} l μ ν hμ hν h f cf => ?_⟩
  obtain ⟨b, pos, app⟩ := near f cf
  have int (ρ : Measure E) (hρ : IsLocallyFiniteMeasure ρ) (u : C(E, ℝ)) (cu : HasCompactSupport u) : Integrable u ρ :=
    u.continuous.integrable_of_hasCompactSupport cu
  have diff (ρ : Measure E) (hρ : IsLocallyFiniteMeasure ρ) {ε : ℝ} {j : ℕ} (e : ∀ x, |f x - g j x| ≤ ε * g b x) :
      |∫ x, f x ∂ρ - ∫ x, g j x ∂ρ| ≤ ε * ∫ x, g b x ∂ρ := by
    rw [← integral_sub (int ρ hρ f cf) (int ρ hρ _ (hg j).2), ← integral_const_mul]
    exact norm_integral_le_of_norm_le (f := fun x => f x - g j x) ((int ρ hρ _ (hg b).2).const_mul ε) (.of_forall e)
  let M := ∫ x, g b x ∂ν
  have M0 : 0 ≤ M := integral_nonneg pos
  refine Metric.tendsto_nhds.2 fun δ hδ => ?_
  let ε := δ / (2 * (2 * M + 1) + 2)
  have hε : 0 < ε := by positivity
  obtain ⟨j, hj⟩ := app ε hε
  filter_upwards [Metric.tendsto_nhds.1 (h j) (δ / 2) (half_pos hδ), Metric.tendsto_nhds.1 (h b) 1 one_pos] with a h1 h2
  have d1 := diff (μ a) (hμ a) hj
  have d2 := diff ν hν hj
  rw [Real.dist_eq] at h1 h2 ⊢
  have h2' : ∫ x, g b x ∂μ a ≤ M + 1 := by linarith [(abs_lt.1 h2).2]
  have t : ε * (2 * (2 * M + 1) + 2) = δ := div_mul_cancel₀ _ (by positivity)
  have d1' := d1.trans (mul_le_mul_of_nonneg_left h2' hε.le)
  have d2' : |∫ x, f x ∂ν - ∫ x, g j x ∂ν| ≤ ε * M := d2
  rw [abs_lt] at h1 ⊢
  rw [abs_le] at d1' d2'
  constructor <;> nlinarith
end probes

/-! ### The space of windows -/

/-- The points in the plane and the triples have countable families of probes. -/
def probe : ℕ → C(ℂ, ℝ) := (exists_probes ℂ).choose
def probe₂ : ℕ → C(ℂ × ℂ × ℂ, ℝ) := (exists_probes (ℂ × ℂ × ℂ)).choose

lemma probe_smooth (j : ℕ) : ContDiff ℝ ∞ (probe j) ∧ HasCompactSupport (probe j) := (exists_probes ℂ).choose_spec.1 j
lemma probe₂_smooth (j : ℕ) : ContDiff ℝ ∞ (probe₂ j) ∧ HasCompactSupport (probe₂ j) :=
  (exists_probes (ℂ × ℂ × ℂ)).choose_spec.1 j

/-- The integrals of all probes. -/
def readings (w : Window) (j : ℕ) : ℝ × ℝ := (∫ x, probe j x ∂w.1.1, ∫ x, probe₂ j x ∂w.1.2)

/-- The integrals of all functions with compact support. -/
abbrev integrals (w : Window) (f : C_c(ℂ, ℝ) × C_c(ℂ × ℂ × ℂ, ℝ)) : ℝ × ℝ := (∫ x, f.1 x ∂w.1.1, ∫ x, f.2 x ∂w.1.2)

lemma inducing_integrals : IsInducing integrals := ⟨rfl⟩

lemma continuous_window (f : C_c(ℂ, ℝ)) (g : C_c(ℂ × ℂ × ℂ, ℝ)) :
    Continuous fun w : Window => (∫ x, f x ∂w.1.1, ∫ x, g x ∂w.1.2) :=
  (continuous_apply (f, g)).comp inducing_integrals.continuous

/-- Convergence of all readings is vague convergence. -/
theorem tendsto_window {A : Type} {l : Filter A} {u : A → Window} {w : Window}
    (h : Tendsto (fun a => readings (u a)) l (𝓝 (readings w))) : Tendsto u l (𝓝 w) := by
  rw [inducing_integrals.nhds_eq_comap, tendsto_comap_iff, tendsto_pi_nhds]
  rw [tendsto_pi_nhds] at h
  rintro ⟨f, g⟩
  exact ((exists_probes ℂ).choose_spec.2 l _ _ (fun a => (u a).2.1) w.2.1 (fun j => (h j).fst_nhds)
    f.toContinuousMap f.hasCompactSupport).prodMk_nhds
    ((exists_probes (ℂ × ℂ × ℂ)).choose_spec.2 l _ _ (fun a => (u a).2.2) w.2.2 (fun j => (h j).snd_nhds)
      g.toContinuousMap g.hasCompactSupport)

lemma continuous_readings : Continuous readings := continuous_pi fun j =>
  continuous_window ⟨probe j, (probe_smooth j).2⟩ ⟨probe₂ j, (probe₂_smooth j).2⟩

theorem inducing : IsInducing readings := isInducing_iff_nhds.2 fun w =>
  le_antisymm (continuous_readings.tendsto w).le_comap (tendsto_window (l := comap readings (𝓝 (readings w))) tendsto_comap)

theorem readings_injective : Function.Injective readings := fun w w' e => by
  have t : Tendsto (fun _ : Unit => w) ⊤ (𝓝 w') := tendsto_window (by rw [e]; exact tendsto_const_nhds)
  have s : Tendsto (fun _ : Unit => w) ⊤ (𝓝 w) := tendsto_const_nhds
  have key (f : C_c(ℂ, ℝ)) (g : C_c(ℂ × ℂ × ℂ, ℝ)) :=
    tendsto_nhds_unique (((continuous_window f g).tendsto w').comp t) (((continuous_window f g).tendsto w).comp s)
  have := w.2.1; have := w.2.2; have := w'.2.1; have := w'.2.2
  refine Subtype.ext (Prod.ext ?_ ?_)
  · exact Measure.ext_of_integral_eq_on_compactlySupported fun f => (congrArg Prod.fst (key f 0)).symm
  · exact Measure.ext_of_integral_eq_on_compactlySupported fun g => (congrArg Prod.snd (key 0 g)).symm

/-- **Windows are determined by their readings**, with the topology. -/
theorem embedding : IsEmbedding readings := ⟨inducing, readings_injective⟩

instance : BorelSpace Window := ⟨rfl⟩
instance : SecondCountableTopology Window := embedding.secondCountableTopology
instance : TopologicalSpace.MetrizableSpace Window := embedding.metrizableSpace

end SparseEdge.NoiseSensitivity
