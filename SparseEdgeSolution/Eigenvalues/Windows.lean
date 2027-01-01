module

public import SparseEdgeSolution.Eigenvalues.Edge
public import SparseEdge.Bulk.JointCylinder

@[expose] public section

/-!
# Convergence of windows from convergence of sums

If finitely many sums over pairs of points converge jointly in law, then the ordered windows converge in law
(`windows_limit`). The windows may be ordered in any way at equal distances.
-/

noncomputable section
namespace SparseEdge.EigenvalueLimits
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open Bulk Bulk.EdgePositive Bulk.EdgeIndependent Bulk.EdgeMarks Limit.WindowPencil
set_option synthInstance.maxSize 1024

/-- The window `w` orders the lists `x`. -/
def Orders (κ : ℝ × ℂ) (w : Window) (x : ℕ → ListSpace) : Prop := ∃ N y, Ordered κ w x N y

/-- The window orders infinite lists, and all distances are different. -/
structure Strict (κ : ℝ × ℂ) (w : Window) (x : ℕ → ListSpace) : Prop where
  untied : ∀ R, Untied κ.2 (x R)
  ordered : ∃ y, Ordered κ w x ⊤ y ∧ StrictMono fun j => ‖y j + κ.2‖

lemma Untied.injective {b : ℂ} {x : ListSpace} (h : Untied b x) : Function.Injective x.2.1 :=
  fun p q e => h (by simp only [e])

/-- A reading: one of the families of lists, a disk, and a function of pairs of points in the disk. -/
abbrev Key (Γ : Type*) [Fintype Γ] :=
  Fin (Fintype.card Γ) × (Σ R : ℕ, {f : TestFn // Continuous f ∧ Spatial f R})

/-- The value of a reading, brought to a bounded interval. -/
def value {Γ : Type*} [Fintype Γ] (x : Γ → ℕ → ListSpace) (k : Key Γ) : ℝ :=
  Real.arctan (readPair k.2.2.1 0 (x ((Fintype.equivFin Γ).symm k.1) k.2.1))

lemma continuous_value {Γ : Type*} [Fintype Γ] : Continuous (value (Γ := Γ)) :=
  continuous_pi fun k => Real.continuous_arctan.comp ((readPair_cont k.2.2.2.1 0).comp
    ((continuous_apply k.2.1).comp (continuous_apply _)))

/-- The empty family is ordered by the zero window. -/
lemma orders_empty (κ : ℝ × ℂ) : Orders κ 0 fun _ => put 0 0 := by
  refine ⟨0, 0, ⟨fun j h => absurd h (by simp), fun i j _ h => absurd h (by simp), fun j _ => ⟨rfl, fun k => ⟨rfl, rfl⟩⟩,
    fun R => ⟨fun p => p.elim0, ⟨fun p => p.elim0, fun p => p.elim0, fun j h => absurd h.1 (by simp)⟩,
      fun p => p.elim0⟩⟩⟩

section
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q] {Γ : Type*} [Fintype Γ]
  {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
  [SecondCountableTopology E]

/-- Parameters, lists and windows such that the windows order the lists. -/
abbrev Data (κ : Γ → E → ℝ × ℂ) :=
  {z : E × (Γ → ℕ → ListSpace) × (Γ → Window) // ∀ i, Orders (κ i z.1) (z.2.2 i) (z.2.1 i)}

open Classical in
/-- Replace the lists by empty ones on a null set. -/
def patch {Ω : Type*} (κ : Γ → E → ℝ × ℂ) (S : Set Ω) (r : Ω → E) (x : Ω → Γ → ℕ → ListSpace) (w : Ω → Γ → Window)
    (h : ∀ ω, ω ∉ S → ∀ i, Orders (κ i (r ω)) (w ω i) (x ω i)) (ω : Ω) : Data κ :=
  if hω : ω ∈ S then ⟨(r ω, fun _ _ => put 0 0, 0), fun _ => orders_empty _⟩ else ⟨(r ω, x ω, w ω), h ω hω⟩

/-- The parameters and the windows. -/
def forget {κ : Γ → E → ℝ × ℂ} (z : Data κ) : E × (Γ → Window) := (z.1.1, z.1.2.2)

omit [Fintype Γ] [TopologicalSpace E] [BorelSpace E] [TopologicalSpace.PseudoMetrizableSpace E] [SecondCountableTopology E] in
lemma measurable_patch {Ω : Type*} [MeasurableSpace Ω] {κ : Γ → E → ℝ × ℂ} {S : Set Ω} (hS : MeasurableSet S)
    {r : Ω → E} {x : Ω → Γ → ℕ → ListSpace} {w : Ω → Γ → Window} (mr : Measurable r) (mw : Measurable w) (h) :
    Measurable (forget ∘ patch κ S r x w h) := by
  classical
  have e : forget ∘ patch κ S r x w h = fun ω => (r ω, if ω ∈ S then 0 else w ω) := by
    funext ω
    by_cases hω : ω ∈ S <;> simp [forget, patch, hω]
  rw [e]
  exact mr.prodMk (Measurable.ite hS measurable_const mw)

/-- **Ordered windows converge in law** together with the parameters if all finite families of readings do. -/
theorem windows_limit (κ : Γ → E → ℝ × ℂ) {r : ∀ n, Ω n → E} {x : ∀ n, Ω n → Γ → ℕ → ListSpace}
    {w : ∀ n, Ω n → Γ → Window} {r₀ : Ω' → E} {x₀ : Ω' → Γ → ℕ → ListSpace} {w₀ : Ω' → Γ → Window}
    (mr : ∀ n, Measurable (r n)) (mw : ∀ n, Measurable (w n)) (mr₀ : Measurable r₀) (mw₀ : Measurable w₀)
    (hO : ∀ n, ∀ᵐ ω ∂P n, ∀ i, Orders (κ i (r n ω)) (w n ω i) (x n ω i))
    (h₀ : ∀ᵐ ω ∂Q, ∀ i, ContinuousAt (κ i) (r₀ ω) ∧ Strict (κ i (r₀ ω)) (w₀ ω i) (x₀ ω i))
    (fin : ∀ (I : Type) [Fintype I] (k : I → Key Γ), TendstoInDistribution
      (fun n ω => (r n ω, fun i => value (x n ω) (k i))) atTop (fun ω => (r₀ ω, fun i => value (x₀ ω) (k i))) P Q) :
    TendstoInDistribution (fun n ω => (r n ω, w n ω)) atTop (fun ω => (r₀ ω, w₀ ω)) P Q := by
  classical
  -- change the data on null sets
  let bad (n : ℕ) := {ω | ¬∀ i, Orders (κ i (r n ω)) (w n ω i) (x n ω i)}
  let S (n : ℕ) := toMeasurable (P n) (bad n)
  have S0 (n : ℕ) : P n (S n) = 0 := (measure_toMeasurable _).trans (ae_iff.1 (hO n))
  have hS (n : ℕ) (ω) (h : ω ∉ S n) : ∀ i, Orders (κ i (r n ω)) (w n ω i) (x n ω i) :=
    not_not.1 fun c => h (subset_toMeasurable _ _ c)
  let bad₀ := {ω | ¬∀ i, ContinuousAt (κ i) (r₀ ω) ∧ Strict (κ i (r₀ ω)) (w₀ ω i) (x₀ ω i)}
  let S₀ := toMeasurable Q bad₀
  have S00 : Q S₀ = 0 := (measure_toMeasurable _).trans (ae_iff.1 h₀)
  have hS₀ (ω) (h : ω ∉ S₀) : ∀ i, ContinuousAt (κ i) (r₀ ω) ∧ Strict (κ i (r₀ ω)) (w₀ ω i) (x₀ ω i) :=
    not_not.1 fun c => h (subset_toMeasurable _ _ c)
  let X (n : ℕ) : Ω n → Data κ := patch κ (S n) (r n) (x n) (w n) (hS n)
  let Y : Ω' → Data κ := patch κ S₀ r₀ x₀ w₀ fun ω h i => (hS₀ ω h i).2.ordered.imp' (fun _ => ⊤) fun y h => ⟨y, h.1⟩
  have eX (n : ℕ) {ω} (h : ω ∉ S n) : (X n ω).1 = (r n ω, x n ω, w n ω) := by simp only [X, patch, dite_eq_right h]
  have eY {ω} (h : ω ∉ S₀) : (Y ω).1 = (r₀ ω, x₀ ω, w₀ ω) := by simp only [Y, patch, dite_eq_right h]
  have aX (n : ℕ) : ∀ᵐ ω ∂P n, (X n ω).1 = (r n ω, x n ω, w n ω) :=
    (measure_eq_zero_iff_ae_notMem.1 (S0 n)).mono fun ω h => eX n h
  have aY : ∀ᵐ ω ∂Q, ω ∉ S₀ := measure_eq_zero_iff_ae_notMem.1 S00
  have s1 : SecondCountableTopology ListSpace := inferInstance
  have s2 : SecondCountableTopology (Γ → ℕ → ListSpace) := inferInstance
  have s3 : SecondCountableTopology (Γ → Window) := inferInstance
  have s4 : SecondCountableTopology (E × (Γ → ℕ → ListSpace) × (Γ → Window)) := inferInstance
  have s5 : SecondCountableTopology (Data κ) := IsEmbedding.subtypeVal.secondCountableTopology
  have main := Bulk.JointEdge.Disk.cylinder (P := P) (Q := Q) (X := X) (Y := Y) forget
    (fun n => measurable_patch (measurableSet_toMeasurable _ _) (mr n) (mw n) _)
    (measurable_patch (measurableSet_toMeasurable _ _) mr₀ mw₀ _)
    (fun z => z.1.1) (continuous_fst.comp continuous_subtype_val) (fun z => value z.1.2.1)
    (continuous_value.comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)))
    (fun I _ k => (fin I k).congr
      (fun n => (aX n).mono fun ω h => by simp only [h]) (aY.mono fun ω h => by simp only [eY h])) ?_
  · exact main.congr (fun n => (aX n).mono fun ω h => by simp only [Function.comp_apply, forget, h])
      (aY.mono fun ω h => by simp only [Function.comp_apply, forget, eY h])
  filter_upwards [aY] with ω hω
  have good := hS₀ ω hω
  simp only [forget, eY hω]
  have lr : Tendsto (fun z : Data κ => z.1.1)
      (comap (fun z : Data κ => (z.1.1, value z.1.2.1)) (𝓝 (r₀ ω, value (x₀ ω)))) (𝓝 (r₀ ω)) :=
    (continuous_fst.tendsto (r₀ ω, value (x₀ ω))).comp tendsto_comap
  have lv : Tendsto (fun z : Data κ => value z.1.2.1)
      (comap (fun z : Data κ => (z.1.1, value z.1.2.1)) (𝓝 (r₀ ω, value (x₀ ω)))) (𝓝 (value (x₀ ω))) :=
    (continuous_snd.tendsto (r₀ ω, value (x₀ ω))).comp tendsto_comap
  refine lr.prodMk_nhds (tendsto_pi_nhds.2 fun i => ?_)
  obtain ⟨c, u, y₀, o, st⟩ := good i
  choose N y hy using fun z : Data κ => z.2 i
  refine tendsto_window (x := fun z : Data κ => z.1.2.1 i) hy o st (fun R f cf sf => ?_) (c.tendsto.comp lr)
    fun R => (u R).injective
  have h := tendsto_pi_nhds.1 lv (Fintype.equivFin Γ i, ⟨R, f, cf, sf⟩)
  simp only [value, Equiv.symm_apply_apply] at h
  have t := (Real.continuousAt_tan.2 (Real.cos_arctan_pos (readPair f 0 (x₀ ω i R))).ne').tendsto.comp h
  simpa only [Function.comp_def, Real.tan_arctan] using t
end

end SparseEdge.EigenvalueLimits
