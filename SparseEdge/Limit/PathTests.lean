module

public import SparseEdge.Process.Converge
public import Mathlib.Topology.UrysohnsBounded

@[expose] public section


/-! # Testing the joint law with an arbitrary Polish factor

Use marginal tightness and a separating algebra, without asking the
countable product of real lines to admit a compact exhaustion. -/
open MeasureTheory Filter Topology Finset
open scoped BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Limit.PathRound
open MicroLaw MicroLaw.Process

variable {E : Type*} [MeasurableSpace E] [TopologicalSpace E] [PolishSpace E] [BorelSpace E]
  {Γ : Type*} [Fintype Γ]

private def paired (f : E →ᵇ ℝ) (φ : State Γ →ᵇ ℝ) : (E × (Γ → Cloud)) →ᵇ ℝ :=
  f.compContinuous ⟨Prod.fst,continuous_fst⟩ * φ.compContinuous ⟨fun a => (a.2,0), by fun_prop⟩

private def jointTests (E Γ : Type*) [TopologicalSpace E] [Fintype Γ] :
    Set ((E × (Γ → Cloud)) →ᵇ ℝ) := {f | ∃ g, ∃ φ ∈ tests Γ, f = paired g φ}

omit [MeasurableSpace E] [PolishSpace E] [BorelSpace E] in
private lemma pair_mul : ∀ f ∈ jointTests E Γ, ∀ g ∈ jointTests E Γ, f*g ∈ jointTests E Γ := by
  rintro _ ⟨g,φ,hφ,rfl⟩ _ ⟨h,ψ,hψ,rfl⟩
  refine ⟨g*h,φ*ψ,tests_mul _ hφ _ hψ,?_⟩
  ext x
  change g x.1*φ (x.2,0)*(h x.1*ψ (x.2,0)) = g x.1*h x.1*(φ (x.2,0)*ψ (x.2,0))
  ring

omit [MeasurableSpace E] [BorelSpace E] in
private lemma pair_sep (x y : E × (Γ → Cloud)) (ne : x ≠ y) :
    ∃ f ∈ jointTests E Γ, f x ≠ f y := by
  by_cases eq : x.2 = y.2
  · have d : x.1 ≠ y.1 := fun h => ne (Prod.ext h eq)
    obtain ⟨g,hx,hy,_⟩ := exists_bounded_zero_one_of_closed isClosed_singleton isClosed_singleton
      (Set.disjoint_singleton.2 d)
    obtain ⟨φ,hφ,_,one,_⟩ := exists_bump one_pos (fun r => (y.2 r).trace 1) 0 one_pos one_lt_two
    refine ⟨_,⟨g,φ,hφ,rfl⟩,?_⟩
    change g x.1*φ (x.2,0) ≠ g y.1*φ (y.2,0)
    rw [show g x.1 = 0 from hx (Set.mem_singleton _), show g y.1 = 1 from hy (Set.mem_singleton _),
      zero_mul,one_mul, one _ (fun _ => by simp) (by simp)]
    exact zero_ne_one
  · obtain ⟨φ,hφ,sep⟩ := tests_sep (x.2,0) (y.2,0) (fun e => eq (congrArg Prod.fst e))
    refine ⟨_,⟨1,φ,hφ,rfl⟩,?_⟩
    change (1:ℝ)*φ (x.2,0) ≠ 1*φ (y.2,0)
    simpa using sep

private lemma tight_class {𝒯 : Set (E →ᵇ ℝ)}
    (mul : ∀ f ∈ 𝒯, ∀ g ∈ 𝒯, f*g ∈ 𝒯) (sep : ∀ x y, x ≠ y → ∃ f ∈ 𝒯, f x ≠ f y)
    {μ : ℕ → ProbabilityMeasure E} {ν : ProbabilityMeasure E}
    (tight : IsTightMeasureSet (Set.range fun n => (μ n : Measure E)))
    (h : ∀ f ∈ 𝒯, Tendsto (fun n => ∫ x, f x ∂(μ n : Measure E)) atTop (𝓝 (∫ x, f x ∂(ν : Measure E)))) :
    Tendsto μ atTop (𝓝 ν) := by
  let A : StarSubalgebra ℝ (E →ᵇ ℝ) :=
    { Algebra.adjoin ℝ 𝒯 with star_mem' := fun {f} hf => (show star f = f by ext; simp) ▸ hf }
  have closed (f) (hf : f ∈ Submonoid.closure 𝒯) : f = 1 ∨ f ∈ 𝒯 := by
    induction hf using Submonoid.closure_induction with
    | mem f hf => exact .inr hf
    | one => exact .inl rfl
    | mul f g _ _ a b =>
      rcases a, b with ⟨rfl | a, rfl | b⟩
      exacts [.inl (one_mul _), .inr (by rwa [one_mul]), .inr (by rwa [mul_one]), .inr (mul _ a _ b)]
  have all (f) (hf : f ∈ Submodule.span ℝ (Submonoid.closure 𝒯 : Set (E →ᵇ ℝ))) :
      Tendsto (fun n => ∫ x, f x ∂(μ n : Measure E)) atTop (𝓝 (∫ x, f x ∂(ν : Measure E))) := by
    induction hf using Submodule.span_induction with
    | mem f hf => rcases closed f hf with rfl | hf; exacts [by simp, h f hf]
    | zero => simp
    | add f g _ _ a b => simpa only [FunLike.coe_add, Pi.add_apply,
        fun ρ : ProbabilityMeasure E => integral_add (f.integrable (ρ : Measure E)) (g.integrable _)] using a.add b
    | smul c f _ a => simpa only [FunLike.coe_smul, Pi.smul_apply, integral_smul] using a.const_smul c
  refine ProbabilityMeasure.tendsto_of_tight_of_separatesPoints ℝ tight (A := A) (fun x y n => ?_) fun f hf => ?_
  · obtain ⟨f, hf, d⟩ := sep x y n
    exact ⟨f, ⟨_, ⟨f, Algebra.subset_adjoin hf, rfl⟩, rfl⟩, d⟩
  · exact all f (Algebra.adjoin_eq_span ℝ 𝒯 ▸ hf)

/-- Count tests times arbitrary bounded continuous functions of the marks. -/
theorem joint_tests {μ : ℕ → ProbabilityMeasure (E × (Γ → Cloud))} {ν : ProbabilityMeasure (E × (Γ → Cloud))}
    (tight : IsTightMeasureSet (Set.range fun n => (μ n : Measure (E × (Γ → Cloud)))))
    (h : ∀ (f : E →ᵇ ℝ) (J : Type) [Fintype J] [DecidableEq J] (η : J → ℝ)
      (F : Γ → (J → ℝ) → ℝ) (g : ℝ → ℝ), Good η F g →
      Tendsto (fun n => ∫ x, f x.1*test η F g (x.2,0) ∂(μ n : Measure (E × (Γ → Cloud)))) atTop
        (𝓝 (∫ x, f x.1*test η F g (x.2,0) ∂(ν : Measure (E × (Γ → Cloud)))))) :
    Tendsto μ atTop (𝓝 ν) := by
  refine tight_class pair_mul pair_sep tight ?_
  rintro _ ⟨f,φ,⟨J,_,_,η,F,g,good,eq⟩,rfl⟩
  have a := h f J η F g good
  rw [← eq] at a
  exact a

end SparseEdge.Limit.PathRound
