module

public import SparseEdge.Limit.PathOriginal

@[expose] public section


/-! # The linear combinations in the mixed integration by parts lemma

All shifts and all real polynomial arguments can be selected anew at each
size. The family of summands, fixed lengths and real weights are fixed.
The two fixed-length specializations use the original observables.
-/
open MeasureTheory Filter
open scoped NNReal
noncomputable section
namespace SparseEdge.Limit.PathPolynomial
open MicroLaw MicroLaw.Drift MicroLaw.Closing MicroLaw.Rate Walks Walks.PathPolynomial
open Green.Micro (sp_const)

variable {Γ : Type} [Fintype Γ] [DecidableEq Γ] {ι : Type*} [Fintype ι]
  {d : ℝ≥0} {O θ ε : ℝ}

/-- The test sees the one scalar sum, with the same signed weights in the
coefficient of its derivative. It is allowed to depend on all the counts. -/
def Mixed (d : ℝ≥0) (θ ε : ℝ) (n : ℕ) (z : Γ → ℂ) (o : Γ → ℝ)
    (terms : ι → Term) (weights : ι → ℝ) (labels : Idx Γ → Prop := prim) : Prop :=
  ∀ x : ι → ℝ, (∀ i, |x i| ≤ 1) →
    Tested (tiltedLaw d (power θ) n)
      (combinationSample d (power θ) (fun r _ => z r) n terms weights x)
      (fun α => o α.1+d/(d-1)*wd α) labels (power θ n) (1/(d-1)) (coefficient d terms weights x)
      ((n:ℝ)^ε/power θ n)

/-- Uniform D/T estimate at every label, including the auxiliary ones, for an arbitrary fixed
finite combination of polynomials, simple coefficients and walks. -/
theorem uniform_combination_all (hd : 1 < (d:ℝ)) (hO : 0 ≤ O)
    (θ8 : θ ≤ 1/8) (e0 : 0 < ε) (eθ : ε ≤ θ) (terms : ι → Term) (weights : ι → ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ (z : Γ → ℂ) (o : Γ → ℝ),
      (∀ r, |o r| ≤ O) → (∀ r, ‖z r‖^2 = 1+o r/√n) →
      Mixed d θ ε n z o terms weights (fun _ => True) ∧
      ∀ i : Idx Γ, (∫ w, cutoff d (power θ) scale (fun r _ => z r) n w *
        |(sampleAt d (power θ) scale (fun r _ => z r) n w).1 i| ∂tiltedLaw d (power θ) n) ≤ (n:ℝ)^ε := by
  classical
  let bad (n : ℕ) (z : Γ → ℂ) (o : Γ → ℝ) := (∀ r, |o r| ≤ O) ∧
    (∀ r, ‖z r‖^2 = 1+o r/√n) ∧ ¬Mixed d θ ε n z o terms weights (fun _ => True)
  have choose_at (n : ℕ) : ∃ (z : Γ → ℂ) (o : Γ → ℝ), (∀ r, |o r| ≤ O) ∧
      (∀ r, ‖z r‖^2 = 1+o r/√n) ∧ ((∃ z o, bad n z o) → ¬Mixed d θ ε n z o terms weights (fun _ => True)) := by
    by_cases h : ∃ z o, bad n z o
    · obtain ⟨z,o,a,b,q⟩ := h
      exact ⟨z,o,a,b,fun _ => q⟩
    exact ⟨fun _ => 1, fun _ => 0, by simp [hO], by simp, fun e => (h e).elim⟩
  choose z o a b c using choose_at
  let Q (r : Γ) (n : ℕ) := z n r
  let Δ (r : Γ) (n : ℕ) := o n r
  have ho (r) (n) : |Δ r n| ≤ O := a n r
  have rad : ∀ᶠ n in atTop, ∀ r, ‖Q r n‖^2 = 1+Δ r n/√n := .of_forall b
  obtain ⟨A,_,s⟩ := combination_stein_all hd ho rad θ8 (show 0 < ε/2 by positivity) (by linarith) terms weights
  filter_upwards [s,loss_rate (sp_const A) e0 θ,uniform_estimates (Γ := Γ) hd hO θ8 e0 eθ]
    with n ste loss out z' o' a' b'
  refine ⟨?_,(out z' o' a' b').2.1⟩
  by_contra h
  apply c n ⟨z',o',a',b',h⟩
  exact fun x hx φ M tφ free α hα => (ste x hx φ M tφ free α hα).trans
    (mul_le_mul_of_nonneg_left loss tφ.nonneg)

/-- Uniform D/T estimate at every primary label for an arbitrary fixed
finite combination of polynomials, simple coefficients and walks. -/
theorem uniform_combination (hd : 1 < (d:ℝ)) (hO : 0 ≤ O)
    (θ8 : θ ≤ 1/8) (e0 : 0 < ε) (eθ : ε ≤ θ) (terms : ι → Term) (weights : ι → ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ (z : Γ → ℂ) (o : Γ → ℝ),
      (∀ r, |o r| ≤ O) → (∀ r, ‖z r‖^2 = 1+o r/√n) →
      Mixed d θ ε n z o terms weights ∧
      ∀ i : Idx Γ, (∫ w, cutoff d (power θ) scale (fun r _ => z r) n w *
        |(sampleAt d (power θ) scale (fun r _ => z r) n w).1 i| ∂tiltedLaw d (power θ) n) ≤ (n:ℝ)^ε := by
  filter_upwards [uniform_combination_all (Γ := Γ) hd hO θ8 e0 eθ terms weights] with n h z o ho rad
  obtain ⟨q,r⟩ := h z o ho rad
  exact ⟨fun x hx φ M tφ _ α _ => q x hx φ M tφ (fun _ h => (h trivial).elim) α trivial, r⟩

/-- At each fixed positive length j+1 the simple coefficient and the
walk sum with returns have exactly the same derivative coefficient. -/
theorem fixed_length_stein (hd : 1 < (d:ℝ)) (hO : 0 ≤ O)
    (θ8 : θ ≤ 1/8) (e0 : 0 < ε) (eθ : ε ≤ θ) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (z : Γ → ℂ) (o : Γ → ℝ),
      (∀ r, |o r| ≤ O) → (∀ r, ‖z r‖^2 = 1+o r/√n) →
      let p := tilt d (power θ n) n
      let withStat (f : Sample n → ℝ) := Tested (tiltedLaw d (power θ) n)
        (fun A => ((sampleAt d (power θ) scale (fun r _ => z r) n A).1, f A))
        (fun α => o α.1+d/(d-1)*wd α) prim (power θ n) (1/(d-1)) ((1/d)^(j+1))
        ((n:ℝ)^ε/power θ n)
      withStat (PathCoupling.coeff d p j) ∧
      withStat (fun A => √n*walkMean d p (j+1) A) := by
  have at_term (t : Term) := uniform_combination (Γ := Γ) hd hO θ8 e0 eθ (fun _ : Unit => t) (fun _ => 1)
  filter_upwards [at_term (.path j),at_term (.walk j)] with n path walk z o ho rad
  have a := (path z o ho rad).1 (fun _ => 0) (by simp)
  have b := (walk z o ho rad).1 (fun _ => 0) (by simp)
  rw [singleton_sample,singleton_coefficient] at a b
  exact ⟨a,b⟩

end SparseEdge.Limit.PathPolynomial
