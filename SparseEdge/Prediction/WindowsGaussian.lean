module

public import SparseEdge.Prediction.WindowsCountable
public import SparseEdge.Prediction.MixedLaw

@[expose] public section


/-! # Windows of correlated Gaussian matrices

Each of the copies √ρ G_0 + √(1-ρ) G_i is a standard Gaussian matrix (`copy_law`). So the windows of all copies are tight,
and the law `coupled` is a limit along a sequence of sizes (`coupled_spec`). At τ = 0 the copies are equal
(`gaussian_equal`), and at τ = ∞ they are independent at each size (`copies_infinite`). -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Prediction
open Bulk.EdgeMixed (space distLaw)
open scoped Bulk.EdgePositive
set_option synthInstance.maxSize 1024
open SingularValues MicroLaw MicroLaw.Drift MicroLaw.Closing MicroLaw.Process Assembly Bulk Bulk.JointEdge
  Bulk.EdgeMarks Bulk.EdgeIndependent Limit Eigen

local instance : BorelSpace Window := Prod.borelSpace

variable {N : Noise} {ι : Type} [Fintype ι] {m : ℕ}

/-! ### One copy -/

/-- **Each copy is a standard Gaussian matrix.** -/
theorem copy_law {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (i : ι) :
    MeasurePreserving (copy (N := N) (m := m) ρ i) (sharedLaw N ι m) (distLaw N m) := by
  classical
  rw [show copy (N := N) (m := m) ρ i = mixed (sharedRow ρ) i from funext (copy_mixed ρ i)]
  exact mixed_copy (.inr (by simp [sharedRow_corr h0 h1]))

lemma correlation_mem (m : ℕ) (τ : ℝ≥0∞) : 0 ≤ correlation m τ ∧ correlation m τ ≤ 1 := by
  unfold correlation
  split_ifs
  · simp
  · have := ENNReal.toReal_nonneg (a := τ)
    exact ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩

variable (kind : N = complexNoise ∨ N = realNoise) (D : Disks)

lemma copies_marginal (τ : ℝ≥0∞) (m : ℕ) (i : ι) :
    (finiteCopies N D ι τ m : Measure (ι → Window)).map (fun x => x i) = finite N D m := by
  have c := correlation_mem m τ
  change ((sharedLaw N ι m).map _).map _ = (distLaw N m).map (sample N D m)
  rw [Measure.map_map (measurable_pi_apply i) (measurable_windows D _), ← (copy_law c.1 c.2 i).map_eq,
    Measure.map_map (sample_meas N D m) (measurable_copy _ i)]
  rfl

include kind in
/-- The windows of all copies are tight. -/
theorem copies_tight (τ : ℝ≥0∞) : IsTightMeasureSet
    {((μ : ProbabilityMeasure (ι → Window)) : Measure (ι → Window)) | μ ∈ range (finiteCopies N D ι τ)} := by
  refine tight_pi fun i => (tight kind D).subset ?_
  rintro _ ⟨_, ⟨_, ⟨m, rfl⟩, rfl⟩, rfl⟩
  exact ⟨_, ⟨m, rfl⟩, (copies_marginal D τ m i).symm⟩

include kind in
/-- The law `coupled` is a limit along a subsequence of sizes. -/
theorem coupled_spec (τ : ℝ≥0∞) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (finiteCopies N D ι τ ∘ s) atTop (𝓝 (coupled N D ι τ)) := by
  have h : ∃ μ : ProbabilityMeasure (ι → Window), ∃ s : ℕ → ℕ, StrictMono s ∧
      Tendsto (finiteCopies N D ι τ ∘ s) atTop (𝓝 μ) := by
    obtain ⟨μ, _, s, hs, t⟩ := (isCompact_closure_of_isTightMeasureSet (copies_tight kind D τ)).tendsto_subseq
      (x := finiteCopies N D ι τ) fun m => subset_closure (mem_range_self m)
    exact ⟨μ, s, hs, t⟩
  rw [coupled, dite_eq_left h]
  exact h.choose_spec

/-! ### Views -/

section views
variable {J : Type} (d p : ℝ) (q : J → View) (k : J → ι)

/-- The views of the copies, read from the windows. -/
def shown (x : ι → Window) (j : J) : ℝ := (q j).read d p (x (k j))

omit [Fintype ι] in
lemma continuous_shown : Continuous (shown d p q k) :=
  continuous_pi fun j => ((q j).continuous d p).comp (continuous_apply (k j))

end views

/-- An own view does not read the score. -/
lemma own_read {q : View} (h : OwnView q) (d p p' : ℝ) (x : Window) : q.read d p x = q.read d p' x := by
  cases q with
  | trace => rfl
  | zero f tf own => cases (show own = true from h); rfl
  | mark f cf S out own => cases (show own = true from h); rfl

/-! ### The two ends -/

/-- **At τ = 0 the copies are equal.** No hypothesis on the counts is used. -/
theorem gaussian_equal (kind : N = complexNoise ∨ N = realNoise) (D : Disks) :
    ∀ᵐ x ∂(coupled N D ι 0 : Measure (ι → Window)), ∀ i j, x i = x j := by
  obtain ⟨s, hs, l⟩ := coupled_spec (ι := ι) kind D 0
  let A : Set (ι → Window) := {x | ∀ i j, x i = x j}
  have cA : IsClosed A := by
    simp only [A, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (continuous_apply i) (continuous_apply j)
  have one : ∀ᶠ n in atTop, ((finiteCopies N D ι 0 ∘ s) n : Measure (ι → Window)) A = 1 := by
    filter_upwards [hs.tendsto_atTop.eventually_gt_atTop 0] with n hn
    have c : correlation (s n) 0 = 1 := by
      have : 0 < √(s n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
      simp [correlation, this.ne']
    change ((sharedLaw N ι (s n)).map _) A = 1
    rw [Measure.map_apply (measurable_windows D _) cA.measurableSet, c,
      show windows (ι := ι) N D (s n) 1 ⁻¹' A = univ from eq_univ_of_forall fun g i j => by simp [windows, copy],
      measure_univ]
  have h := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto l cA
  rw [limsup_congr one, limsup_const] at h
  exact (prob_compl_eq_zero_iff cA.measurableSet).2 (le_antisymm prob_le_one h)

private lemma tail_law (N : Noise) (m : ℕ) :
    MeasurePreserving (fun (g : Shared N ι m) i => g (some i)) (sharedLaw N ι m) (Measure.pi fun _ => distLaw N m) := by
  have ind := iIndepFun_pi (μ := fun _ : Option ι => distLaw N m) (X := fun _ => id) fun _ => aemeasurable_id
  refine ⟨Measurable.of_eval fun i => measurable_pi_apply (some i), ?_⟩
  refine ((iIndepFun_iff_map_fun_eq_pi_map fun i => (measurable_pi_apply (some i)).aemeasurable).1
    (ind.precomp (Option.some_injective ι))).trans ?_
  exact congrArg Measure.pi (funext fun i => (measurePreserving_eval _ (some i)).map_eq)

/-- The copies at correlation zero are independent. -/
lemma copies_infinite (D : Disks) (m : ℕ) : (finiteCopies N D ι ∞ m : Measure (ι → Window)) =
    (Measure.pi fun _ : ι => distLaw N m).map fun g i => sample N D m (g i) := by
  have e : windows (ι := ι) N D m (correlation m ∞) = (fun g i => sample N D m (g i)) ∘ fun g i => g (some i) := by
    funext g i
    simp [windows, copy, correlation]
  change (sharedLaw N ι m).map _ = _
  rw [e, ← (tail_law N m).map_eq]
  exact (Measure.map_map (Measurable.of_eval fun i => (sample_meas N D m).comp (measurable_pi_apply i))
    (tail_law N m).measurable).symm

end SparseEdge.Prediction
