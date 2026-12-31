module

public import SparseEdge.Noise.TraceForms
public import SparseEdge.Gauss.Heat

@[expose] public section


/-! # Linear forms of the fresh Gaussian and Bernoulli list including the loop -/
noncomputable section
open MeasureTheory ProbabilityTheory Matrix Finset Real
open scoped NNReal ComplexConjugate
namespace SparseEdge.TraceLaw.Noisy
open MicroLaw MicroLaw.Drift MicroLaw.Signed MicroLaw.Signed.NoisyClose Green Green.Micro Resolvent SingularValues

lemma integral_preserved {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} {ν : Measure Y} {φ : X → Y}
    (h : MeasurePreserving φ μ ν) {g : Y → E} (m : AEStronglyMeasurable g ν) :
    ∫ x, g (φ x) ∂μ = ∫ y, g y ∂ν := by
  have a := integral_map h.measurable.aemeasurable (by rw [h.map_eq]; exact m :
    AEStronglyMeasurable g (μ.map φ))
  rw [h.map_eq] at a
  exact a.symm

lemma discrete_first {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Finite X]
    [MeasurableSingletonClass X] {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y}
    [IsProbabilityMeasure ν] {f : X × Y → ℝ} (m : Measurable f)
    (i : ∀ x, Integrable (fun y => f (x,y)) ν) : Integrable f (μ.prod ν) :=
  (integrable_prod_iff m.aestronglyMeasurable).2 ⟨.of_forall i,.of_finite⟩

namespace Trial
variable {n : ℕ} {d : ℝ≥0} {L : ℝ} (S : Trial d n L)
abbrev Fresh (S : Trial d n L) := Loop S.F × ListDraw n S.F
abbrev ν := freshLaw n S.F S.p
abbrev ι := Fin S.F.c ⊕ (Fin n × Fin S.F.c)

def loop (x : Loop S.F) : ℂ :=
  (centerBit d S.p x.1 : ℂ) + ∑ l, (x.2 l:ℂ)*((S.t:ℂ)*S.F.e l)

def linear (c : ℂ) (a : Fin n → ℂ) (x : S.Fresh) := S.loop x.1*c+∑ j, S.row x.2 j*a j

def rearrange (x : (Bool × (Fin n → Bool)) × (S.ι → ℝ)) : S.Fresh :=
  ((x.1.1,fun i => x.2 (.inl i)), (x.1.2,fun i => x.2 (.inr i)))

lemma rearrange_law : MeasurePreserving S.rearrange ((Green.Micro.fresh n S.p).prod (std _)) S.ν :=
  (Noisy.zip (bernoulliMeasure true false S.p) (bitLaw (Fin n) S.p) (std (Fin S.F.c)) (std (Fin n × Fin S.F.c))).comp
    ((MeasurePreserving.id (Green.Micro.fresh n S.p)).prod (std_split (Equiv.refl S.ι)))

def vec (c : ℂ) (a : Fin n → ℂ) : S.ι → ℂ := Sum.elim
  (fun l => (S.t:ℂ)*S.F.e l*c) fun p => (S.t:ℂ)*S.F.e p.2*a p.1

lemma separate (c : ℂ) (a : Fin n → ℂ) (x : Bool × (Fin n → Bool)) (g : S.ι → ℝ) :
    S.linear c a (S.rearrange (x,g)) = withLoop d S.p c a x + noise (S.vec c a) g := by
  simp only [linear,rearrange,loop,row,bits,rowDraw,Pi.add_apply,withLoop,noise,vec,
    Fintype.sum_sum_type,Fintype.sum_prod_type,Sum.elim_inl,Sum.elim_inr,add_mul,
    Finset.sum_mul,sum_add_distrib,mul_assoc,Complex.real_smul]
  abel

lemma vec_norm (c : ℂ) (a : Fin n → ℂ) :
    ∑ p, ‖S.vec c a p‖^2 = S.t^2*(‖c‖^2+∑ j, ‖a j‖^2) := by
  simp only [vec,Fintype.sum_sum_type,Fintype.sum_prod_type,Sum.elim_inl,Sum.elim_inr,
    norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,← Finset.sum_mul,← Finset.mul_sum,
    S.F.unit,mul_one,mul_add]

lemma linear_meas (c : ℂ) (a : Fin n → ℂ) : Measurable (S.linear c a) := by
  have u : Measurable fun x : S.Fresh => (centerBit d S.p x.1.1 : ℂ) :=
    (measurable_of_finite fun b => (centerBit d S.p b : ℂ)).comp measurable_fst.fst
  have v (i : Fin n) : Measurable fun x : S.Fresh => S.bits x.2.1 i :=
    (measurable_of_finite fun y => S.bits y i).comp measurable_snd.fst
  unfold linear loop row rowDraw
  simp only [Pi.add_apply]
  fun_prop

lemma linear_second (c : ℂ) (a : Fin n → ℂ) :
    Integrable (fun x => ‖S.linear c a x‖^2) S.ν ∧
    ∫ x, ‖S.linear c a x‖^2 ∂S.ν = (bitVar d S.p+S.t^2)*(‖c‖^2+∑ i, ‖a i‖^2) := by
  have m := ((S.linear_meas c a).norm.pow_const 2)
  have i : Integrable (fun x => ‖S.linear c a (S.rearrange x)‖^2)
      ((Green.Micro.fresh n S.p).prod (std _)) := by
    refine discrete_first (m.comp S.rearrange_law.measurable) fun x => ?_
    simp only [S.separate]
    exact (affine_square (withLoop d S.p c a x) (S.vec c a)).1
  refine ⟨(S.rearrange_law.integrable_comp m.aestronglyMeasurable).1 i,?_⟩
  rw [← integral_preserved S.rearrange_law m.aestronglyMeasurable,integral_prod _ i]
  simp only [S.separate,noise,(affine_square _ _).2,FiniteMean.add,withLoop_second,FiniteMean.const,S.vec_norm]
  ring

lemma linear_zero (c : ℂ) (a : Fin n → ℂ) (z : ℂ) :
    Integrable (fun x => (z*S.linear c a x).re) S.ν ∧
    ∫ x, (z*S.linear c a x).re ∂S.ν = 0 := by
  let B := Complex.reCLM.toLinearMap.comp (LinearMap.mul ℝ ℂ z)
  have h := std_lin B (S.vec c a)
  have m : Measurable fun x => (z*S.linear c a x).re :=
    Complex.measurable_re.comp ((S.linear_meas c a).const_mul z)
  have i : Integrable (fun x => (z*S.linear c a (S.rearrange x)).re)
      ((Green.Micro.fresh n S.p).prod (std _)) := by
    refine discrete_first (m.comp S.rearrange_law.measurable) fun x => ?_
    simp only [S.separate,mul_add,Complex.add_re]
    exact (integrable_const _).add h.1
  refine ⟨(S.rearrange_law.integrable_comp m.aestronglyMeasurable).1 i,?_⟩
  rw [← integral_preserved S.rearrange_law m.aestronglyMeasurable,integral_prod _ i]
  have e (x) : ∫ g, (z*S.linear c a (S.rearrange (x,g))).re ∂std _ = (z*withLoop d S.p c a x).re := by
    simp only [S.separate,mul_add,Complex.add_re]
    change ∫ g, _ + B (∑ i, g i • S.vec c a i) ∂std _ = _
    rw [integral_add (integrable_const _) h.1,h.2]; simp
  simp only [e]
  refine (Complex.reCLM.integral_comp_comm (φ := fun x => z*withLoop d S.p c a x) .of_finite).trans ?_
  rw [integral_const_mul,withLoop_mean,mul_zero,map_zero]

end Trial
end SparseEdge.TraceLaw.Noisy
