module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # `mean_simp` and `integrate`: means on finite probability spaces

On a finite space every function is integrable, so linearity and monotonicity of the mean need no side
conditions. These tools supply that fact once.

* `mean_simp` expands `∫ x, … ∂P` by linearity: sums, differences, finite sums, constant factors and
  constants. `mean_simp [f, g]` also unfolds or rewrites with `f` and `g`, and `at h` works as for `simp`.
* `integrate h` takes the mean of a pointwise bound `h : ∀ x, f x ≤ g x`. For a goal `∫ x, f x ∂P ≤ B`
  it leaves `∫ x, g x ∂P ≤ B` with the left side expanded. With `h : ∀ x, |f x| ≤ g x` or
  `h : ∀ x, ‖f x‖ ≤ g x` it treats goals about `|∫ x, f x ∂P|` or `‖∫ x, f x ∂P‖`.

      example (h : ∀ x, f x ≤ 2*g x+c) (hg : ∫ x, g x ∂P ≤ 1) : ∫ x, f x ∂P ≤ 2*1+c := by
        integrate h   -- the goal is now 2*∫ x, g x ∂P + c ≤ 2*1+c
        gcongr

* `FiniteMean.coordinate_mul` separates one coordinate of a product space from a function of the others.
  If the coordinate is centered, the mean of the product is zero (`FiniteMean.centered_mul`). In moments of
  independent entries this replaces case distinctions about coinciding indices. -/

open MeasureTheory ProbabilityTheory Function
namespace SparseEdge.FiniteMean

/-! ### Linearity and monotonicity -/

section
variable {Ω E : Type*} [MeasurableSpace Ω] [Finite Ω] [MeasurableSingletonClass Ω] {P : Measure Ω}
  [IsFiniteMeasure P] [NormedAddCommGroup E]

lemma mono {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) : ∫ x, f x ∂P ≤ ∫ x, g x ∂P := integral_mono .of_finite .of_finite h

variable [NormedSpace ℝ E]

lemma add (f g : Ω → E) : ∫ x, f x+g x ∂P = ∫ x, f x ∂P+∫ x, g x ∂P := integral_add .of_finite .of_finite
lemma sub (f g : Ω → E) : ∫ x, f x-g x ∂P = ∫ x, f x ∂P-∫ x, g x ∂P := integral_sub .of_finite .of_finite

lemma sum {ι : Type*} (s : Finset ι) (f : ι → Ω → E) : ∫ x, ∑ i ∈ s, f i x ∂P = ∑ i ∈ s, ∫ x, f i x ∂P :=
  integral_finsetSum s fun _ _ => .of_finite

lemma norm_le {f : Ω → E} {g : Ω → ℝ} (h : ∀ x, ‖f x‖ ≤ g x) : ‖∫ x, f x ∂P‖ ≤ ∫ x, g x ∂P :=
  norm_integral_le_of_norm_le .of_finite (ae_of_all _ h)

lemma abs_le {f g : Ω → ℝ} (h : ∀ x, |f x| ≤ g x) : |∫ x, f x ∂P| ≤ ∫ x, g x ∂P := norm_le (f := f) h

end

lemma const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (c : ℝ) :
    ∫ _, c ∂P = c := by simp

/-! ### One coordinate of a product space -/

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  [∀ i, Finite (Ω i)] [∀ i, MeasurableSingletonClass (Ω i)] {P : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (P i)] {i : ι} {g : Ω i → ℝ} {f : (∀ j, Ω j) → ℝ}

/-- A coordinate is independent of every function `f` of the other coordinates. -/
theorem coordinate_mul (h : ∀ x b, f (update x i b) = f x) :
    ∫ x, g (x i)*f x ∂Measure.pi P = (∫ b, g b ∂P i)*∫ x, f x ∂Measure.pi P := by
  obtain ⟨x₀⟩ := (Measure.pi P).nonempty_of_neZero
  let s : Finset ι := {i}ᶜ
  let F (y : ∀ j : s, Ω j) := f fun j => if hj : j ∈ s then y ⟨j, hj⟩ else x₀ j
  have e : f = fun x => F fun j => x j := funext fun x => (h x (x₀ i)).symm.trans <| congrArg f <| funext fun j => by
    by_cases hj : j = i
    · subst hj; simp [s]
    · simp [s, hj]
  have ind : IndepFun (fun (x : ∀ j, Ω j) (j : ({i} : Finset ι)) => x j) (fun x (j : s) => x j) (Measure.pi P) :=
    (iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id).indepFun_finset {i} s disjoint_compl_right
      fun j => measurable_pi_apply j
  have ind := (ind.comp (φ := fun y => g (y ⟨i, Finset.mem_singleton_self i⟩)) (measurable_of_finite _)
    (measurable_of_finite F)).integral_fun_mul_eq_mul_integral (measurable_of_finite _).aestronglyMeasurable
      (measurable_of_finite _).aestronglyMeasurable
  rw [← integral_comp_eval (i := i) (measurable_of_finite g).aestronglyMeasurable, e]
  exact ind

/-- A centered coordinate is orthogonal to every function of the other coordinates. -/
theorem centered_mul (h0 : ∫ b, g b ∂P i = 0) (h : ∀ x b, f (update x i b) = f x) :
    ∫ x, g (x i)*f x ∂Measure.pi P = 0 := by
  rw [coordinate_mul h, h0, zero_mul]

end
end SparseEdge.FiniteMean

/-- `mean_simp` expands means on finite spaces by linearity; `mean_simp [h₁, …]` uses further rules. -/
syntax "mean_simp" (" [" Lean.Parser.Tactic.simpLemma,* "]")? (Lean.Parser.Tactic.location)? : tactic

open SparseEdge in
macro_rules
  | `(tactic| mean_simp $[$l]?) => `(tactic| mean_simp [] $[$l]?)
  | `(tactic| mean_simp [$rules,*] $[$l]?) => `(tactic| simp only [FiniteMean.add, FiniteMean.sub, FiniteMean.sum,
      FiniteMean.const, integral_const_mul, integral_mul_const, integral_div, integral_neg, $rules,*] $[$l]?)

open SparseEdge in
/-- `integrate h` takes the mean of the pointwise bound `h` and expands it. See the header of this file. -/
macro "integrate " h:term : tactic => `(tactic| (
  first
    | refine (FiniteMean.mono $h).trans ?_
    | refine (FiniteMean.abs_le $h).trans ?_
    | refine (FiniteMean.norm_le $h).trans ?_
  try mean_simp))
