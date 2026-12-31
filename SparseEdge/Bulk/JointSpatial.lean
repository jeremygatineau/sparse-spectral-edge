module

public import SparseEdge.Bulk.JointCloud
public import SparseEdge.Bulk.EdgeSpatial

@[expose] public section


/-! # Entry cutoff removal with singular clouds and first points retained -/
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Bulk.JointEdge
open Eigen Assembly Limit Limit.WindowPencil MicroLaw MicroLaw.Closing MicroLaw.Drift
  EdgeCompare EdgeIndependent EdgeMixed Perron Own Nearby Walks MicroLaw.Process
open EdgeMarks
open scoped EdgePositive
local instance : BorelSpace Window := Prod.borelSpace
set_option synthInstance.maxSize 1024

variable {Γ I J : Type*} [Fintype Γ] [Fintype I] [Fintype J] {d : ℝ≥0} {v : Γ → ℂ}

abbrev RecordSpace (Γ J : Type*) := CloudCoordinates.State Γ J × (Γ → ℝ)
abbrev Source (Γ : Type*) := Score × (Γ → Window)

def fullGraph (d : ℝ≥0) (z : ℕ → Γ → ℂ) (a : J → Γ) (q : J → View) (n : ℕ) (A : Sample n) :
    RecordSpace Γ J :=
  (observed d z a q n A,fun r => ⨅ j, SingularValues.singularValues
    (MicroLaw.Closing.edgeMatrix d ((√(perronRoot A/d) : ℝ)*z n r) A) j)

def fullLimit (d : ℝ) (a : J → Γ) (q : J → View) (x : Source Γ) : RecordSpace Γ J :=
  (outcome d a q x,fun i => (x.2 i).1.first)

def extra (d : ℝ) (r : I → Γ) (f : I → TestFn) (S : I → ℝ) (o : I → Bool)
    (x : Source Γ) (i : I) :=
  translated (S i) (f i) (shift d (o i) x.1.1) (x.2 (r i)).2.2

omit [Fintype Γ] [Fintype I] in
lemma extra_meas (d : ℝ) (r : I → Γ) {f : I → TestFn} (cf : ∀ i, Continuous (f i))
    (S : I → ℝ) (o : I → Bool) : Measurable (extra d r f S o) := by
  refine Measurable.of_eval fun i => ?_
  have m : Measurable fun x : Source Γ => (shift d (o i) x.1.1,(x.2 (r i)).2.2) :=
    ((View.ct d (o i)).measurable.comp measurable_fst.fst).prodMk
      (((measurable_pi_apply (r i)).comp measurable_snd).snd.snd)
  exact (translated_measurable _ (cf i)).comp m

def split (y : RecordSpace Γ (J ⊕ I)) : RecordSpace Γ J × (I → ℝ) :=
  ((((y.1.1.1,fun j => y.1.1.2 (.inl j)),y.1.2),y.2),fun i => y.1.1.2 (.inr i))

variable [DecidableEq Γ] (hd : 1 < (d:ℝ)) (hv : ∀ i, ‖v i‖ = 1)
    (distinct : ∀ r s, r ≠ s → v r ≠ v s ∧ v r ≠ conj (v s))
    (z : ℕ → Γ → ℂ) (hz : ∀ n r, ‖z n r‖ = 1)
    (lim : ∀ r, Tendsto (fun n => z n r) atTop (𝓝 (v r)))
    (real : ∀ r, (v r).im = 0 → ∀ n, (z n r).im = 0)
    (D : Disks) (a : J → Γ) (q : J → View) (ok : ∀ i, ViewFits (v (a i)) (q i))
include hd hv distinct hz lim real ok

theorem spatial (r : I → Γ) (nr : ∀ i, (v (r i)).im ≠ 0)
    {f : I → TestFn} (cf : ∀ i, Continuous (f i))
    (S : I → ℝ) (out : ∀ i, Spatial (f i) (S i)) (o : I → Bool) :
    TendstoInDistribution (fun n A => (fullGraph d z a q n A,graphValues d z r f o n A))
      atTop (fun x => (fullLimit d a q x,extra d r f S o x)) (graphLaw d) (experiment d v D) := by
  have m : Measurable (fullLimit d a q) :=
    (measurable_with_firsts (show Continuous (fun x : CloudCoordinates.State Γ J => x.2)
      from continuous_snd)).comp (outcome_meas d a q)
  refine remove_cutoff hd hv distinct z hz lim real (experiment d v D)
    (fullGraph d z a q) (fullLimit d a q) (fun x => x.1.1) (fun x r => (x.2 r).2.2) r nr cf S out o
    (fun u cu => m.prodMk (extra_meas d r cu S o)) ?_
  intro u cu su hu
  let w := fun i => View.mark (u i) (cu i) (S i) ⟨su i,hu i⟩ (o i)
  have h := joint_edge hd hv distinct z hz lim real D (Sum.elim a r) (Sum.elim q w) (Sum.rec ok nr)
  exact h.continuous_comp (show Continuous (split (Γ := Γ) (I := I) (J := J)) by unfold split; fun_prop)

end SparseEdge.Bulk.JointEdge
