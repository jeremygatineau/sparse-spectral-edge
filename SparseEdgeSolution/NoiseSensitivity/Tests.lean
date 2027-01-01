module

public import SparseEdgeSolution.NoiseSensitivity.Completions
public import SparseEdge.Prediction.RefreshFixed

@[expose] public section


/-! # Local statistics as tests of the library -/
open MeasureTheory ProbabilityTheory Filter Topology Set Metric Matrix
open scoped CompactlySupported NNReal ENNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.NoiseSensitivity
open SparseEdge SparseEdge.Assembly SparseEdge.Bulk.JointEdge SparseEdge.Bulk.EdgeMarks
  SparseEdge.Bulk.EdgeIndependent SparseEdge.MicroLaw
open SparseEdge.Prediction (keep retention copiesLaw coupled experimentCopies scaled OwnView)
open scoped SparseEdge.Bulk.EdgePositive
set_option synthInstance.maxSize 1024

local instance : BorelSpace Stored := Prod.borelSpace

variable {𝓔 : Family}
variable {Γ : Type} [Fintype Γ] {d : ℝ≥0} {v : Γ → ℂ} {z : Γ → ℕ → ℂ} {r : ℕ → unitInterval} {h : ℝ≥0∞} {D : Disks}

/-! ### Configurations -/

lemma finite_mem (K : Field) {I : Type} [Fintype I] (x : I → ℂ) (o : I → I → ℂ) : finiteWindow K x o ∈ configurations K := by
  refine ⟨I, inferInstance, x, o, (Measure.sum_fintype _).symm, ?_⟩
  cases K
  · rfl
  · change ∑ i, ∑ j, Measure.dirac (x i, x j, o i j) = Measure.sum fun p : I × I => _
    rw [Measure.sum_fintype, Fintype.sum_prod_type]

lemma place_mem {K : Field} {w : Window} (hw : w ∈ configurations K) (d : ℝ≥0) (C : Circle) (p : ℝ) :
    place d C p w ∈ configurations K := by
  cases C
  · exact hw
  obtain ⟨I, hI, x, o, h1, h2⟩ := hw
  set t : ℂ := ((p / (2 * √((d : ℝ) / (d - 1))) : ℝ) : ℂ)
  refine ⟨I, hI, fun i => x i + t, o, ?_, ?_⟩
  · change w.1.1.map (Homeomorph.addRight t) = _
    rw [h1, Measure.map_sum (Homeomorph.addRight t).continuous.aemeasurable]
    exact congrArg Measure.sum (funext fun i => Measure.map_dirac' (Homeomorph.addRight t).measurable _)
  · change w.1.2.map ((Homeomorph.addRight t).prodCongr ((Homeomorph.addRight t).prodCongr (.refl ℂ))) = _
    rw [h2]
    cases K
    · exact Measure.map_zero _
    · rw [Measure.map_sum (Homeomorph.continuous _).aemeasurable]
      exact congrArg Measure.sum (funext fun i => Measure.map_dirac' (Homeomorph.measurable _) _)

/-- The families of windows which consist of points. -/
def pointed (v : Γ → ℂ) : Set (Γ → Window) := {w | ∀ s, w s ∈ configurations (fieldAt (v s))}

omit [Fintype Γ] in
lemma graph_pointed (C : Circle) {n : ℕ} (A : Graph n) : windows d C v z A ∈ pointed v := fun _ => finite_mem _ _ _

/-! ### One copy -/

/-- The windows of one copy at the score p. -/
def seen (d : ℝ≥0) (C : Circle) (v : Γ → ℂ) (p : ℝ) (y : Γ → Stored) (s : Γ) : Window :=
  place d C p (toWindow (fieldAt (v s)) (y s))

lemma product_good (v : Γ → ℂ) (D : Disks) : ∀ᵐ y ∂product v D, ∀ s, Good (fieldAt (v s)) (y s) := by
  have one (N : Noise) (kind : N = complexNoise ∨ N = realNoise) (K : Field) (h : N = K.noise) :
      ∀ᵐ x ∂(joint kind D : Measure Stored), Good K x := by
    subst h; exact joint_good K D
  exact ae_all_iff.2 fun s => (measurePreserving_eval (fun s => (joint (Limit.symmetry_cases (v s)) D : Measure Stored)) s
    ).quasiMeasurePreserving.ae (one _ _ _ (symmetry_eq _))

/-- The limiting experiment for one copy. -/
theorem limitLaw_one (hd : 1 < d) (h𝓔 : IsCriticalFamily 𝓔) (D : Disks) :
    limitLaw 𝓔 d v 1 0 = (experiment (d : ℝ) v D).map fun x => (x.1.1, fun s _ => toWindow (fieldAt (v s)) (x.2 s)) := by
  have one (N : Noise) (kind : N = complexNoise ∨ N = realNoise) (K : Field) (h : N = K.noise) :
      AEMeasurable (fun (y : Stored) (_ : Fin 1) => toWindow K y) (joint kind D : Measure Stored) ∧
      (𝓔 1 K 0 : Measure (Fin 1 → Window)) = (joint kind D : Measure Stored).map fun y _ => toWindow K y := by
    subst h
    have m : AEMeasurable (toWindow K) (joint K.kind D : Measure Stored) :=
      toWindow_measurable K measurable_id (joint_good K D)
    refine ⟨aemeasurable_pi_iff.2 fun _ => m, ?_⟩
    have c : Measurable fun (w : Window) (_ : Fin 1) => w := measurable_pi_iff.2 fun _ => measurable_id
    have a := critLaw_marginal K D (Fin 1) 0 0
    rw [← family_eq h𝓔] at a
    have b := congrArg (Measure.map fun (w : Window) (_ : Fin 1) => w) a
    rw [Measure.map_map c (measurable_pi_apply 0), single] at b
    have i : ((fun (w : Window) (_ : Fin 1) => w) ∘ fun x : Fin 1 → Window => x 0) = id := by
      funext x i; rw [Subsingleton.elim i 0]; rfl
    rw [i, Measure.map_id] at b
    rw [b, AEMeasurable.map_map_of_aemeasurable c.aemeasurable m]; rfl
  refine limitLaw_image hd 1 0 (fun s => (one _ _ _ (symmetry_eq _)).1) fun s => ?_
  rw [ENNReal.zero_div]
  exact (one _ _ _ (symmetry_eq _)).2

/-! ### The test -/

/-- The list of the views, and their directions. -/
abbrev look (v : Γ → ℂ) (C : Circle) (j : Γ × ℕ × Bool) : View := view (fieldAt (v j.1)) C j.2

omit [Fintype Γ] in
lemma observe_trace (hd : 1 < d) (hz : Directions v z) (C : Circle) {n : ℕ} (A : Graph n) :
    Prediction.observe d (fun n s => z s n) Prod.fst (look v C) n A = trace (windows d C v z A) :=
  trace_gather fun s => gather_actual hd C (fieldAt (v s)) (fun n s => z s n) s (hz.unit _ _) A

omit [Fintype Γ] in
lemma read_trace (C : Circle) {y : Γ → Stored} (g : ∀ s, Good (fieldAt (v s)) (y s)) (p : ℝ) :
    Prediction.readAll d Prod.fst (look v C) p y = trace (seen d C v p y) :=
  trace_gather fun s => gather_read (g s) d C p

/-- A local statistic as a test of the library, with the same means. -/
structure Lift (𝓔 : ∀ k : ℕ, Field → ℝ≥0∞ → ProbabilityMeasure (Fin k → Window)) (d : ℝ≥0) (v : Γ → ℂ) (z : Γ → ℕ → ℂ)
    (C : Circle) (D : Disks) (Y : (Γ → Window) → ℝ) (g : (Γ × ℕ × Bool → ℝ) → ℝ) : Prop where
  measurable : Measurable g
  eq : ∀ w, g (trace w) = Y w
  forecast : Prediction.Forecast d v (fun n s => z s n) D Prod.fst (look v C) g
  refresh : Prediction.RefreshForecast d (fun n A => g (Prediction.observe d (fun n s => z s n) Prod.fst (look v C) n A))
    (Prediction.forecast d v D Prod.fst (look v C) g)

theorem exists_lift (hd : 1 < d) (hz : Directions v z) (h𝓔 : IsCriticalFamily 𝓔) {C : Circle} {Y : (Γ → Window) → ℝ}
    (hY : IsLocalStatistic 𝓔 d v C Y) (D : Disks) : ∃ g, Lift 𝓔 d v z C D Y g := by
  obtain ⟨B, hB⟩ := hY.bounded
  have he := (embedding_trace Γ).isInducing
  obtain ⟨g, mg, gB, ge⟩ := exists_factor he hY.measurable hB
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hB fun _ => empty)
  have hd' : 1 < (d : ℝ) := by exact_mod_cast hd
  have S (ι : Type) [Fintype ι] := Prediction.successive_splits hd' (dirs hz) D ι
  have K := Prediction.critical_completions hd' (dirs hz) D (Fin 1)
  have ok := fun j : Γ × ℕ × Bool => view_fits (v j.1) C j.2
  have bB : ∀ y, |g y| ≤ B := fun y => (gB y).resolve_right B0.not_gt
  suffices G : (∀ p, ∀ᵐ y ∂product v D, Prediction.readAll d Prod.fst (look v C) p y ∈ trace '' pointed v) ∧
      (∀ n A, Prediction.observe d (fun n s => z s n) Prod.fst (look v C) n A ∈ trace '' pointed v) ∧
      ∀ᵐ x ∂experiment (d : ℝ) v D, ContinuousWithinAt g (trace '' pointed v)
        (Prediction.readAll d Prod.fst (look v C) x.1.1 x.2) by
    obtain ⟨full, graphs, c⟩ := G
    obtain ⟨P, cQ⟩ := Prediction.predicts_within (fun ι _ => S ι) K ok full hd' graphs mg bB c
    have e := Prediction.testMean_views (fun ι _ => S ι) K ok mg
    exact ⟨g, mg, ge, Prediction.forecast_within (fun ι _ => S ι) K ok full hd' graphs mg bB c,
      Prediction.refresh_predicts hd' P (e ▸ Prediction.testMean_measurable (fun ι _ => S ι) ok mg)
        (e ▸ Prediction.testMean_bound bB) cQ⟩
  refine ⟨fun p => ?_, fun n A => ?_, ?_⟩
  · filter_upwards [product_good v D] with y hy
    rw [read_trace C hy]
    exact mem_image_of_mem _ fun s => place_mem (toWindow_mem (hy s)) d C p
  · rw [observe_trace hd hz]; exact mem_image_of_mem _ (graph_pointed C A)
  · have c := hY.continuous
    rw [limitLaw_one hd h𝓔 D] at c
    have m : AEMeasurable (fun x : Score × (Γ → Stored) =>
        ((x.1.1, fun s _ => toWindow (fieldAt (v s)) (x.2 s)) : ℝ × (Γ → Fin 1 → Window))) (experiment (d : ℝ) v D) :=
      measurable_fst.fst.aemeasurable.prodMk (aemeasurable_pi_iff.2 fun s => aemeasurable_pi_iff.2 fun _ =>
        toWindow_measurable _ ((measurable_pi_apply s).comp measurable_snd)
          ((Measure.quasiMeasurePreserving_snd.ae (product_good v D)).mono fun _ g => g s))
    filter_upwards [ae_of_ae_map m c, Measure.quasiMeasurePreserving_snd.ae (product_good v D)] with x hx hy
    rw [read_trace C hy, ContinuousWithinAt, ← he.map_nhdsWithin_eq, tendsto_map'_iff, ge]
    have e : limitWindows d C ((x.1.1, fun s _ => toWindow (fieldAt (v s)) (x.2 s)) : ℝ × (Γ → Fin 1 → Window)) 0 =
        seen d C v x.1.1 x.2 := funext fun s => limit_place d C _ 0 s
    rw [e] at hx
    exact hx.tendsto.congr fun w => (ge w).symm

end SparseEdge.NoiseSensitivity
