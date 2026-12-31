module

public import SparseEdge.Process.Converge

@[expose] public section


/-! # Determining the joint law of a scalar and a process state

Multiply the trace and score tests by continuous functions of compact
support in a second scalar variable. -/

open MeasureTheory Filter Topology Metric Finset
open scoped BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Limit
open MicroLaw MicroLaw.Process

abbrev Triple (Γ : Type*) := (ℝ × ℝ) × (Γ → Cloud)

variable {Γ : Type*} [Fintype Γ]

def paired (g : ℝ →ᵇ ℝ) (φ : State Γ →ᵇ ℝ) : Triple Γ →ᵇ ℝ :=
  (g.compContinuous ⟨fun x => x.1.1, by fun_prop⟩) *
    (φ.compContinuous ⟨fun x => (x.2,x.1.2), by fun_prop⟩)

omit [Fintype Γ] in
lemma paired_apply (g : ℝ →ᵇ ℝ) (φ : State Γ →ᵇ ℝ) (x : Triple Γ) :
    paired g φ x = g x.1.1*φ (x.2,x.1.2) := rfl

private def pairedTests (Γ : Type*) [Fintype Γ] : Set (Triple Γ →ᵇ ℝ) :=
  {f | ∃ (g : ℝ →ᵇ ℝ), HasCompactSupport g ∧ ∃ φ ∈ tests Γ, f = paired g φ}

private lemma paired_mul : ∀ f ∈ pairedTests Γ, ∀ g ∈ pairedTests Γ, f*g ∈ pairedTests Γ := by
  rintro _ ⟨g, sg, φ, hφ, rfl⟩ _ ⟨h, _, ψ, hψ, rfl⟩
  refine ⟨g*h, sg.mul_right (f' := ⇑h), φ*ψ, tests_mul _ hφ _ hψ, ?_⟩
  ext x
  simp only [mul_apply, paired_apply]
  ring

private def bumpTest {x : ℝ} (f : ContDiffBump x) : ℝ →ᵇ ℝ :=
  .ofNormedAddCommGroup f f.continuous 1 fun y => by
    rw [Real.norm_of_nonneg f.nonneg]; exact f.le_one

private lemma paired_sep (x y : Triple Γ) (ne : x ≠ y) : ∃ f ∈ pairedTests Γ, f x ≠ f y := by
  by_cases eq : x.1.1 = y.1.1
  · let f : ContDiffBump x.1.1 := ⟨1,2,one_pos,one_lt_two⟩
    obtain ⟨φ, hφ, sep⟩ := tests_sep (x.2,x.1.2) (y.2,y.1.2) (by
      intro h
      obtain ⟨e1,e2⟩ := Prod.mk.inj h
      exact ne (Prod.ext (Prod.ext eq e2) e1))
    refine ⟨_, ⟨bumpTest f, f.hasCompactSupport, φ, hφ, rfl⟩, ?_⟩
    change f x.1.1 * φ (x.2,x.1.2) ≠ f y.1.1 * φ (y.2,y.1.2)
    rw [← eq, f.one_of_mem_closedBall (mem_closedBall_self f.rIn_pos.le), one_mul, one_mul]
    exact sep
  · have p := dist_pos.2 (Ne.symm eq)
    let f : ContDiffBump x.1.1 := ⟨dist y.1.1 x.1.1/2, _, half_pos p, half_lt_self p⟩
    obtain ⟨φ,hφ,_,one,_⟩ := exists_bump one_pos (fun r => (x.2 r).trace 1) x.1.2 one_pos one_lt_two
    refine ⟨_, ⟨bumpTest f, f.hasCompactSupport, φ, hφ, rfl⟩, ?_⟩
    change f x.1.1 * φ (x.2,x.1.2) ≠ f y.1.1 * φ (y.2,y.1.2)
    rw [f.one_of_mem_closedBall (mem_closedBall_self f.rIn_pos.le), f.zero_of_le_dist le_rfl, one _ (fun _ => by simp) (by simp), one_mul, zero_mul]
    exact one_ne_zero

theorem triple_tests {μ : ℕ → ProbabilityMeasure (Triple Γ)} {ν : ProbabilityMeasure (Triple Γ)}
    (h : ∀ (g : ℝ →ᵇ ℝ), HasCompactSupport g → ∀ φ ∈ tests Γ,
      Tendsto (fun n => ∫ x, paired g φ x ∂(μ n : Measure (Triple Γ))) atTop
        (𝓝 (∫ x, paired g φ x ∂(ν : Measure (Triple Γ))))) : Tendsto μ atTop (𝓝 ν) := by
  let K (R : ℕ) : Set (Triple Γ) := {x | |x.1.1| ≤ R ∧ |x.1.2| ≤ R ∧ ∀ r, (x.2 r).mass ≤ R}
  refine tendsto_of_class paired_mul paired_sep (K := K) (fun R => ?_) (fun R S le y hy => ?_) ?_ (fun R => ?_) ?_
  · have c := isCompact_Icc (a := -(R:ℝ)) (b := R)
    convert! (c.prod c).prod (isCompact_univ_pi fun _ : Γ => Cloud.isCompact_mass R) using 1
    ext x; simp [K, abs_le, Prod.le_def, and_assoc, and_left_comm, and_comm]
  · have h : (R:ℝ) ≤ S := Nat.cast_le.2 le
    exact ⟨hy.1.trans h, hy.2.1.trans h, fun r => (hy.2.2 r).trans h⟩
  · refine Set.eq_univ_of_forall fun y => ?_
    obtain ⟨R, hR⟩ := exists_nat_ge (∑ r, (y.2 r).mass+|y.1.1|+|y.1.2|)
    have s := sum_nonneg fun r (_ : r ∈ univ) => (y.2 r).mass_nonneg
    have := abs_nonneg y.1.1
    have := abs_nonneg y.1.2
    refine Set.mem_iUnion.2 ⟨R, by linarith, by linarith, fun r => ?_⟩
    linarith [single_le_sum (fun r _ => (y.2 r).mass_nonneg) (mem_univ r)]
  · let f : ContDiffBump (0:ℝ) := ⟨R+1/2,R+1,by positivity,by linarith⟩
    obtain ⟨φ,hφ,bd,one,zero⟩ := exists_bump one_pos (fun _ : Γ => 0) 0 (ρ := R+1/2) (R := R+1)
      (by positivity) (by linarith)
    simp only [Cloud.trace_one, sub_zero, abs_of_nonneg (Cloud.mass_nonneg _)] at one zero
    refine ⟨_, ⟨bumpTest f, f.hasCompactSupport, φ, hφ, rfl⟩, fun x =>
      ⟨mul_nonneg f.nonneg (bd _).1, (mul_le_of_le_one_left (bd _).1 f.le_one).trans (bd _).2⟩, ?_, ?_⟩
    · intro x hx
      change f x.1.1*φ (x.2,x.1.2) = 1
      rw [f.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (show |x.1.1| ≤ R+1/2 by linarith [hx.1])),
        one _ (fun r => by dsimp; linarith [hx.2.2 r]) (by dsimp; linarith [hx.2.1]), one_mul]
    · intro x hx
      change f x.1.1*φ (x.2,x.1.2) = 0
      simp only [K, Set.mem_ofPred_eq, Nat.cast_add, Nat.cast_one, not_and_or, not_forall, not_le] at hx
      rcases hx with a | b
      · rw [f.zero_of_le_dist (by rw [dist_zero_right]; exact a.le), zero_mul]
      · rw [zero _ (b.symm.imp (fun ⟨r, hr⟩ => ⟨r, hr.le⟩) le_of_lt), mul_zero]
  · rintro f ⟨g,sg,φ,hφ,rfl⟩
    exact h g sg φ hφ

end SparseEdge.Limit
