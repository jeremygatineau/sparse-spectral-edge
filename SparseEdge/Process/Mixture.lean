module

public import SparseEdge.Entrance.Character
public import SparseEdge.Gauss.Limit
public import SparseEdge.Process.Proper

@[expose] public section


/-! # The mixture law

`mixture` is the limit law. Draw a Gaussian pair (P,S). Given (P,S) the configurations are
independent with the laws L(P-o_r,c) of `gaussLaw`, and the score is S. So each configuration has the edge law of a
Ginibre matrix at a random radius, which P determines. This family is weakly continuous in (P,S), because its tests
are, so it is a kernel. The tests of the mixture (`mixture_test`) and its almost sure properties (`mixture_ae`) are
those of the pieces, averaged over the pair. -/

open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
open scoped ContDiff Matrix.Norms.Frobenius
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.MicroLaw.Process
open SingularValues Replace

/-- Weakly continuous families of probability measures are measurable. -/
lemma measurable_of_weak {X E : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [HasOuterApproxClosed E]
    {κ : X → ProbabilityMeasure E} (h : Continuous κ) : Measurable fun x => (κ x : Measure E) :=
  .measure_of_isPiSystem_of_isProbabilityMeasure BorelSpace.measurable_eq isPiSystem_isOpen fun _ hs =>
    (lowerSemicontinuous_iff_le_liminf.2 fun x =>
      ProbabilityMeasure.le_liminf_measure_open_of_tendsto (h.tendsto x) hs).measurable

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] (Z : Γ → Noise) (o : Γ → ℝ) (c : ℝ) {ϑ : Γ → ℝ}

/-- Independent configurations with laws L(P-o_r,c), and the value S. -/
def piece (p : ℝ × ℝ) : ProbabilityMeasure (State Γ) :=
  ⟨(Measure.pi fun r => (gaussLaw (Z r) (p.1-o r) c : Measure Cloud)).prod (Measure.dirac p.2), inferInstance⟩

variable {Z c} {J : Type} [Fintype J] [DecidableEq J] {η : J → ℝ} {F : Γ → (J → ℝ) → ℝ} {g : ℝ → ℝ}

lemma piece_test (h : ∀ r, Kind (Z r) (ϑ r)) (hc : 0 < c) (p : ℝ × ℝ) (hg : Good η F g) :
    ∫ y, test η F g y ∂(piece Z o c p : Measure (State Γ)) = g p.2*∏ r, limitA (Z r) η (F r) (p.1-o r) c := by
  simp only [test, mul_comm (g _)]
  refine (integral_prod_mul (fun x : Γ → Cloud => ∏ r, F r fun j => (x r).trace (η j)) g).trans ?_
  rw [integral_dirac, integral_fintype_prod_eq_prod (fun r (w : Cloud) => F r fun j => w.trace (η j))]
  exact congrArg (· * _) (prod_congr rfl fun r _ => gaussLaw_test (h r) hc _ hg.pos (hg.smooth r) (hg.supp r))

lemma piece_continuous (h : ∀ r, Kind (Z r) (ϑ r)) (hc : 0 < c) : Continuous (piece Z o c) := by
  refine continuous_iff_seqContinuous.2 fun x p hx => tendsto_of_tests fun J _ _ η F g hg => ?_
  simp only [Function.comp_apply, piece_test o h hc _ hg]
  have q : Continuous fun p : ℝ × ℝ => g p.2*∏ r, limitA (Z r) η (F r) (p.1-o r) c :=
    (hg.flat.1.continuous.comp continuous_snd).mul (continuous_finsetProd _ fun r _ =>
      (limitA_continuous hg.pos (hg.smooth r) (hg.supp r) (Z r) hc.le).comp (continuous_fst.sub continuous_const))
  exact (q.tendsto p).comp hx

/-- The same family as a kernel. -/
def pieceK (h : ∀ r, Kind (Z r) (ϑ r)) (hc : 0 < c) : Kernel (ℝ × ℝ) (State Γ) :=
  ⟨fun p => (piece Z o c p : Measure (State Γ)), measurable_of_weak (piece_continuous o h hc)⟩

instance (h : ∀ r, Kind (Z r) (ϑ r)) (hc : 0 < c) : IsMarkovKernel (pieceK o h hc) :=
  ⟨fun p => inferInstanceAs (IsProbabilityMeasure (piece Z o c p : Measure (State Γ)))⟩

/-- **The mixture law** over a pair (P,S) of law μ. -/
def mixtureOf (h : ∀ r, Kind (Z r) (ϑ r)) (hc : 0 < c) (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] :
    ProbabilityMeasure (State Γ) := ⟨μ.bind (pieceK o h hc), inferInstance⟩

/-- **The mixture law** over the Gaussian pair with variances v and 1 and covariance ρ. -/
def mixture (h : ∀ r, Kind (Z r) (ϑ r)) (hc : 0 < c) (v ρ : ℝ) : ProbabilityMeasure (State Γ) :=
  mixtureOf o h hc (gaussPair v ρ)

/-- The mean of a bounded continuous function over a mixture is the average of its means over the pieces. -/
lemma mixtureOf_integral (h : ∀ r, Kind (Z r) (ϑ r)) (hc : 0 < c) (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (φ : BoundedContinuousFunction (State Γ) ℝ) : ∫ y, φ y ∂(mixtureOf o h hc μ : Measure (State Γ)) =
      ∫ p, ∫ y, φ y ∂(piece Z o c p : Measure (State Γ)) ∂μ := by
  have i := φ.integrable (mixtureOf o h hc μ : Measure (State Γ))
  have e : (mixtureOf o h hc μ : Measure (State Γ)) = (pieceK o h hc ∘ₖ Kernel.const Unit μ) () :=
    Measure.comp_eq_comp_const_apply
  rw [e] at i ⊢
  rw [Kernel.integral_comp i, Kernel.const_apply]
  rfl

/-- The tests of a mixture are the averages of the limits `limitA`. -/
theorem mixtureOf_test (h : ∀ r, Kind (Z r) (ϑ r)) (hc : 0 < c) (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hg : Good η F g) : ∫ y, test η F g y ∂(mixtureOf o h hc μ : Measure (State Γ)) =
      ∫ p, g p.2*∏ r, limitA (Z r) η (F r) (p.1-o r) c ∂μ := by
  obtain ⟨φ, hφ⟩ := hg.exists_eq
  rw [← hφ, mixtureOf_integral, hφ]
  exact integral_congr_ae (.of_forall fun p => piece_test o h hc p hg)

/-- The tests of the mixture are the averages of the limits `limitA`. -/
theorem mixture_test (h : ∀ r, Kind (Z r) (ϑ r)) (hc : 0 < c) (v ρ : ℝ) (hg : Good η F g) :
    ∫ y, test η F g y ∂(mixture o h hc v ρ : Measure (State Γ)) =
      ∫ p, g p.2*∏ r, limitA (Z r) η (F r) (p.1-o r) c ∂(gaussPair v ρ) := mixtureOf_test o h hc _ hg

/-- **Almost surely every configuration of the mixture has no mass at infinity, is not empty and has no point at
zero.** -/
theorem mixture_ae (h : ∀ r, Kind (Z r) (ϑ r)) (hc : 0 < c) (v ρ : ℝ) :
    ∀ᵐ y ∂(mixture o h hc v ρ : Measure (State Γ)), ∀ r, (y.1 r).loss = 0 ∧ 0 < (y.1 r).pt 0 ∧ (y.1 r).pt 0 < 1 := by
  rw [ae_all_iff]; intro r
  have ms : MeasurableSet {w : Cloud | w.loss = 0 ∧ 0 < w.pt 0 ∧ w.pt 0 < 1} := by
    have m := (Cloud.continuous_pt 0).measurable
    exact (measurableSet_eq_fun Cloud.measurable_loss (measurable_const (a := 0))).inter
      ((measurableSet_lt (measurable_const (a := 0)) m).inter (measurableSet_lt m (measurable_const (a := 1))))
  have pr : Measurable fun y : State Γ => y.1 r := (measurable_pi_apply r).comp measurable_fst
  refine Measure.ae_comp_of_ae_ae (κ := pieceK o h hc) (μ := gaussPair v ρ) (pr ms) (.of_forall fun p => ?_)
  have a := (gaussLaw_loss (h r) hc (p.1-o r)).and
    ((gaussLaw_nonempty (h r) hc (p.1-o r)).and (gaussLaw_pos (h r) hc (p.1-o r)))
  have b := (Measure.quasiMeasurePreserving_eval (μ := fun r => (gaussLaw (Z r) (p.1-o r) c : Measure Cloud)) r).ae a
  exact (Measure.quasiMeasurePreserving_fst (ν := Measure.dirac p.2)).ae b

end SparseEdge.MicroLaw.Process
