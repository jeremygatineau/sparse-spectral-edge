module

public import SparseEdge.Assembly.Radial
public import SparseEdge.Assembly.Edge

@[expose] public section


/-! # The eigenvalues of the directed graph near the circle

Let A have independent Bernoulli(d/n) entries, d > 1, let B = A/√d and c = d/(d-1), and let H_n be the centered and
normalized number of edges. Fix finitely many directions v_r on the unit circle, no two equal or complex conjugate. The
points v_r = ±1 are allowed. We consider the points √(n/c) v̄_r (λ_j(B) - v_r) (`graphPoints`).

By `zeros_merge` and `model_limit` the means of functions of these points and of a combination s P_n + t H_n can be
compared with means over Ginibre matrices, moved by P/(2√c). `universality_of_means` is the last step: if this holds for
all s and t, and the points of real and circular Gaussian matrices of even size converge in law to point processes
(`EdgeLimit`), then the pair and the points converge jointly in law to (P, H) and to the points of independent such
processes E_r, all moved by the same P/(2√c). The comparison is carried out in the folder `Own`, with the Perron root for
P_n, and the edge limits of Gaussian matrices are proved in the folder `Limit`.

Convergence is tested by the sums of finitely many smooth functions with compact support. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Assembly
open MicroLaw MicroLaw.Closing Eigen

variable {Γ : Type*} [Fintype Γ] {d : ℝ≥0} {v : Γ → ℂ} {Ω : Γ → Type*} [∀ r, MeasurableSpace (Ω r)]
  {P : ∀ r, Measure (Ω r)} [∀ r, IsProbabilityMeasure (P r)] {E : ∀ r, Ω r → Measure ℂ} (mE : ∀ r, Measurable (E r))
  (fE : ∀ r ω, IsLocallyFiniteMeasure (E r ω)) {k : ℕ} (r : Fin k → Γ) (f : Fin k → ℂ → ℝ) (tf : ∀ i, Test (f i))
include mE fE tf

omit [Fintype Γ] in
/-- The sums over the moved points are measurable, jointly in the translation and the points. -/
lemma measurable_sums : Measurable fun (x : ℝ × ∀ r, Ω r) i => ∫ y, f i (y+x.1) ∂E (r i) (x.2 (r i)) :=
  Measurable.of_eval fun i => (measurable_translate (mE (r i)) (fE (r i)) (tf i)).comp
    (f := fun x : ℝ × ∀ r, Ω r => (x.1, x.2 (r i))) (by fun_prop)

/-- **From means to convergence in law**, relative to the edge limits of Gaussian matrices. Let E_r be point processes,
given by their counting measures on probability spaces (Ω_r, P_r), which are the edge limits of real (v_r = ±1) or
circular matrices of even size. Let X_n be a pair of numbers of the graph and Y_n a vector. If the means of the functions
of s X_n.1 + t X_n.2 and Y_n are close to those over Ginibre matrices for all s and t, then (X_n, Y_n) converges in law to
(P, H) and the sums over the points of the E_r, moved by P/(2√c). Here x = ((P, H), ω), and (P, H) is independent of the
E_r. -/
theorem universality_of_means (hd : 1 < (d:ℝ)) (edge : ∀ r, EdgeLimit (symmetry (v r)) (P r) (E r))
    {X : ∀ n, Sample n → ℝ × ℝ} {Y : ∀ n, Sample n → Fin k → ℝ}
    (means : ∀ (s t : ℝ) (F : ℝ × (Fin k → ℝ) →ᵇ ℝ) (L : ℝ≥0), LipschitzWith L F →
      Tendsto (fun n => ∫ A, F (s*(X n A).1+t*(X n A).2, Y n A) ∂graphLaw d n-
        ∫ y, movedMean v r f F (evenSize d n) 1 (y.1/(2*√((d:ℝ)/(d-1))), s*y.1+t*y.2)
          ∂gaussPair (1/((d:ℝ)-1)) (1/√(d:ℝ))) atTop (𝓝 0)) :
    TendstoInDistribution (fun n A => (X n A, Y n A)) atTop
      (fun x : (ℝ × ℝ) × ∀ r, Ω r => (x.1, fun i => ∫ y, f i (y+(x.1.1/(2*√((d:ℝ)/(d-1))) : ℝ)) ∂E (r i) (x.2 (r i))))
      (graphLaw d) ((gaussPair (1/((d:ℝ)-1)) (1/√(d:ℝ))).prod (Measure.pi P)) := by
  set a := 2*√((d:ℝ)/(d-1))
  set ν := gaussPair (1/((d:ℝ)-1)) (1/√(d:ℝ))
  let S (x : (ℝ × ℝ) × ∀ r, Ω r) : Fin k → ℝ := fun i => ∫ y, f i (y+(x.1.1/a : ℝ)) ∂E (r i) (x.2 (r i))
  have mS : Measurable S := (measurable_sums mE fE r f tf).comp
    (f := fun x : (ℝ × ℝ) × ∀ r, Ω r => (x.1.1/a, x.2)) (by fun_prop)
  refine law_of_lines (fun n => .of_discrete) (measurable_fst.prodMk mS) fun s t => ?_
  let Z (x : (ℝ × ℝ) × ∀ r, Ω r) : ℝ × (Fin k → ℝ) := (s*x.1.1+t*x.1.2, S x)
  have mZ : Measurable Z := Measurable.prodMk (by fun_prop) mS
  have mX (n : ℕ) : Measurable fun A : Sample n => (s*(X n A).1+t*(X n A).2, Y n A) := .of_discrete
  refine ⟨fun n => (mX n).aemeasurable, mZ.aemeasurable, tendsto_iff_forall_lipschitz_integral_tendsto.2 ?_⟩
  rintro F₀ ⟨C, hC⟩ ⟨L, hL⟩
  let F : ℝ × (Fin k → ℝ) →ᵇ ℝ := ⟨⟨F₀, hL.continuous⟩, C, hC⟩
  have large : Tendsto (fun n : ℕ => ⌊(n:ℝ)^(1/8:ℝ)/((d:ℝ)/(d-1))/2+1/2⌋₊) atTop atTop := by
    have c0 : 0 < (d:ℝ)/(d-1) := div_pos (by linarith) (by linarith)
    exact tendsto_nat_floor_atTop.comp (tendsto_atTop_add_const_right _ _
      ((((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).comp tendsto_natCast_atTop_atTop).atTop_div_const
        c0).atTop_div_const two_pos))
  have lim : Tendsto (fun n => ∫ y, movedMean v r f F (evenSize d n) 1 (y.1/a, s*y.1+t*y.2) ∂ν) atTop
      (𝓝 (∫ y, ∫ ω, F (Z (y, ω)) ∂Measure.pi P ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun _ => ‖F‖)
      (fun n => ((measurable_movedMean v r F tf one_ne_zero _).comp
        (f := fun y : ℝ × ℝ => (y.1/a, s*y.1+t*y.2)) (by fun_prop)).aestronglyMeasurable) (integrable_const _)
      (fun n => .of_forall fun y => movedMean_bound v r f F _ _ _)
      (.of_forall fun y => moved_limit mE fE edge r tf F large (y.1/a, s*y.1+t*y.2))
  have key := (means s t F L hL).add lim
  rw [zero_add] at key
  have e := integral_prod (μ := ν) (ν := Measure.pi P) (fun x => F (Z x))
    (.of_bound (F.continuous.measurable.comp mZ).aestronglyMeasurable ‖F‖ (.of_forall fun x => F.norm_coe_le_norm _))
  rw [← e] at key
  have i1 := integral_map (μ := ν.prod (Measure.pi P)) mZ.aemeasurable
    F.continuous.measurable.aestronglyMeasurable
  rw [← i1] at key
  refine key.congr fun n => (sub_add_cancel _ _).trans ?_
  exact (integral_map (μ := graphLaw d n) (mX n).aemeasurable F.continuous.measurable.aestronglyMeasurable).symm

end SparseEdge.Assembly
