module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Topology

@[expose] public section


/-! # Recovering a kernel on a disk

For a holomorphic kernel written in coordinates (w, v̄), it suffices to know
its diagonal. Restrict to a complex line through the desired pair and the
midpoint of the two points on the diagonal. The real slice lies on the
diagonal. This avoids a multivariate series expansion.
-/
open Filter Topology Metric Set
open scoped ComplexConjugate
noncomputable section
namespace SparseEdge.Eigen

/-- Holomorphy along the lines used for complex polarization. -/
def AnalyticKernel (R : ℝ) (K : ℂ → ℂ → ℂ) : Prop :=
  ∀ p q : ℂ, AnalyticOnNhd ℂ (fun t => K (p+t*q) (conj p+t*conj q))
    {t | ‖p+t*q‖ < R ∧ ‖conj p+t*conj q‖ < R}

private lemma line_convex (p q : ℂ) (R : ℝ) :
    Convex ℝ {t : ℂ | ‖p+t*q‖ < R} := by
  intro x hx y hy a b ha hb hab
  have h := convex_ball (0:ℂ) R (show p+x*q ∈ ball (0:ℂ) R from mem_ball_zero_iff.2 hx)
    (show p+y*q ∈ ball (0:ℂ) R from mem_ball_zero_iff.2 hy) ha hb hab
  change ‖p+(a • x+b • y)*q‖ < R
  convert mem_ball_zero_iff.1 h using 2
  simp only [Complex.real_smul]
  have e : (a:ℂ)+b = 1 := by exact_mod_cast hab
  linear_combination -p * e

/-- The diagonal of a holomorphic kernel determines all mixed entries. -/
theorem AnalyticKernel.ext {R : ℝ} {K L : ℂ → ℂ → ℂ}
    (hk : AnalyticKernel R K) (hl : AnalyticKernel R L)
    (diag : ∀ x : ℂ, ‖x‖ < R → K x (conj x) = L x (conj x))
    {x y : ℂ} (hx : ‖x‖ < R) (hy : ‖y‖ < R) : K x (conj y) = L x (conj y) := by
  let p := (x+y)/2
  let q := (y-x)*Complex.I/2
  have hp : ‖p‖ < R := by
    unfold p
    rw [norm_div, Complex.norm_ofNat]
    linarith [norm_add_le x y]
  let U := {t : ℂ | ‖p+t*q‖ < R ∧ ‖conj p+t*conj q‖ < R}
  have connected : IsPreconnected U :=
    ((line_convex p q R).inter (line_convex (conj p) (conj q) R)).isPreconnected
  have zero : (0:ℂ) ∈ U := by simp [U, hp]
  have left : p+Complex.I*q = x := by
    unfold p q
    linear_combination (y-x)/2 * Complex.I_sq
  have right : conj p+Complex.I*conj q = conj y := by
    unfold p q
    simp only [map_div₀, map_ofNat, map_sub, map_add, map_mul, Complex.conj_I]
    linear_combination (conj x-conj y)/2 * Complex.I_sq
  have mem : Complex.I ∈ U := by simp [U, left, right, hx, hy]
  have h := (hk p q).eqOn_of_preconnected_of_frequently_eq (hl p q) connected zero
  suffices freq : ∃ᶠ t : ℂ in 𝓝[≠] 0,
      K (p+t*q) (conj p+t*conj q) = L (p+t*q) (conj p+t*conj q) by
    simpa only [left, right] using h freq mem
  have lim : Tendsto Complex.ofReal (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    simpa using (Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
      (s := {(0:ℝ)}ᶜ) (t := {(0:ℂ)}ᶜ) (x := 0) fun x hx => by simpa using hx)
  have small : ∀ᶠ t : ℂ in 𝓝[≠] 0, ‖p+t*q‖ < R := by
    have c : Continuous fun t : ℂ => ‖p+t*q‖ := by fun_prop
    exact ((c.tendsto 0).eventually_lt_const (by simpa using hp)).filter_mono nhdsWithin_le_nhds
  intro ne
  obtain ⟨t, ht, nt⟩ := (lim.eventually (small.and ne)).exists
  apply nt
  simpa using diag _ ht

end SparseEdge.Eigen
