module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import SparseEdge.Walks.Moment

@[expose] public section


/-! # The common uniforms for two nested Bernoulli graphs -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
noncomputable section
namespace SparseEdge.Walks.PathCoupling
open SingularValues
variable {n : ℕ}

abbrev Uniforms (n : ℕ) := Fin n → Fin n → unitInterval

def bit (p u : unitInterval) : Bool := decide (u < p)

lemma bit_meas (p : unitInterval) : Measurable (bit p) := by
  have eq : bit p = fun u => if u ∈ Set.Iio p then true else false := by
    ext u
    simp [bit]
  rw [eq]
  exact Measurable.ite measurableSet_Iio measurable_const measurable_const

lemma bit_map (p : unitInterval) : volume.map (bit p) = bernoulliMeasure true false p := by
  refine Measure.ext_of_singleton fun b => ?_
  rw [Measure.map_apply (bit_meas p) (measurableSet_singleton _)]
  cases b
  · rw [show bit p ⁻¹' {false} = Set.Ici p by ext; simp [bit], unitInterval.volume_Ici]
    simp [ENNReal.coe_nnreal_eq]
  · rw [show bit p ⁻¹' {true} = Set.Iio p by ext; simp [bit], unitInterval.volume_Iio]
    simp [ENNReal.coe_nnreal_eq]

def graph (p : unitInterval) (u : Uniforms n) : Sample n := fun i j => bit p (u i j)

lemma graph_meas (p : unitInterval) : Measurable (graph (n := n) p) :=
  Measurable.of_eval fun i => Measurable.of_eval fun j =>
    (bit_meas p).comp ((measurable_pi_apply j).comp (measurable_pi_apply i))

lemma graph_map (p : unitInterval) :
    (volume : Measure (Uniforms n)).map (graph p) = bernoulliMatrix n p := by
  have row := Measure.pi_map_pi (μ := fun _ : Fin n => (volume : Measure unitInterval))
    (f := fun _ => bit p) (fun _ => (bit_meas p).aemeasurable)
  simp_rw [bit_map] at row
  have m : Measurable (fun x : Fin n → unitInterval => fun j => bit p (x j)) :=
    Measurable.of_eval fun j => (bit_meas p).comp (measurable_pi_apply j)
  have a := Measure.pi_map_pi (μ := fun _ : Fin n => Measure.pi fun _ : Fin n => (volume : Measure unitInterval))
    (f := fun _ x j => bit p (x j)) (fun _ => m.aemeasurable)
  simp_rw [row] at a
  exact a

def joint (n : ℕ) (p q : unitInterval) : Measure (Sample n × Sample n) :=
  (volume : Measure (Uniforms n)).map fun u => (graph p u, graph q u)

instance (p q : unitInterval) : IsProbabilityMeasure (joint n p q) :=
  (Measure.isProbabilityMeasure_map_iff ((graph_meas p).prodMk (graph_meas q)).aemeasurable).2 inferInstance

lemma fst_map (p q : unitInterval) : (joint n p q).map Prod.fst = bernoulliMatrix n p := by
  rw [joint, Measure.map_map measurable_fst ((graph_meas p).prodMk (graph_meas q))]
  exact graph_map p

lemma snd_map (p q : unitInterval) : (joint n p q).map Prod.snd = bernoulliMatrix n q := by
  rw [joint, Measure.map_map measurable_snd ((graph_meas p).prodMk (graph_meas q))]
  exact graph_map q

def x (p u : unitInterval) : ℝ := (if bit p u then 1 else 0) - (p:ℝ)

lemma bit_mean (p : unitInterval) : ∫ u, x p u = 0 := by
  have a := integral_map (μ := volume) (bit_meas p).aemeasurable
    (f := fun b : Bool => (if b then (1:ℝ) else 0) - p) (measurable_of_finite _).aestronglyMeasurable
  rw [bit_map, integral_bernoulliMeasure] at a
  exact a.symm.trans (by simp; ring)

lemma bit_cross (p q : unitInterval) (h : q ≤ p) : ∫ u, x p u*x q u = (q:ℝ)*(1-p) := by
  have int (r : unitInterval) : Integrable (x r) volume :=
    (integrable_map_measure (measurable_of_finite (fun b : Bool => (if b then (1:ℝ) else 0) - r)).aestronglyMeasurable
      (bit_meas r).aemeasurable).mp .of_finite
  have eq (u) : x p u*x q u = (1-(p:ℝ))*x q u - (q:ℝ)*x p u + (q:ℝ)*(1-p) := by
    unfold x bit
    by_cases hu : u < q
    · simp [hu, hu.trans_le h]
    · by_cases hp : u < p <;> simp [hu, hp]; ring
  simp_rw [eq]
  rw [integral_add (show Integrable (fun u => (1-(p:ℝ))*x q u - (q:ℝ)*x p u) volume from ((int q).const_mul _).sub ((int p).const_mul _)) (integrable_const _),
    integral_sub ((int q).const_mul _) ((int p).const_mul _), integral_const_mul, integral_const_mul,
    bit_mean, bit_mean]
  simp

end SparseEdge.Walks.PathCoupling
