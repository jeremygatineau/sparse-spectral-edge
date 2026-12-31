module

public import SparseEdge.Gauss.Lists

@[expose] public section


/-! # The limit law of the Gaussian lists

`limitA N η F p c` is the limit of the means over the lists of equal weights with the excess Σb-u = p and Σb² → c
(`canon_limit`). Every list has nearly the mean L(p,c) with its own parameters, up to a multiple of Σb³ + 1/u
(`gaussian_limit`). The function L is bounded by the test, it is globally Lipschitz in (p,c), and it is smooth: the
partial derivatives are `limitP` and `limitC`, and `limitA_taylor` bounds the error of second order. All constants
depend on the test only. -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ContDiff
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.MicroLaw
open Added

variable {J : Type*} [Fintype J] [DecidableEq J] {N : Noise} {η : J → ℝ} {F : (J → ℝ) → ℝ}

/-- The mean for 16ᵏ equal weights with Σb² = c+4^(-k) and the excess p. -/
def canon (N : Noise) (η : J → ℝ) (F : (J → ℝ) → ℝ) (p c : ℝ) (k : ℕ) : ℝ :=
  mean N η F (fun _ : Fin (16^k) => √(c+1/4^k)/4^k) (4^k*√(c+1/4^k)-p)

/-- **The functional L(p,c)** of the limit law. -/
def limitA (N : Noise) (η : J → ℝ) (F : (J → ℝ) → ℝ) : ℝ → ℝ → ℝ := lim (mval N η F)
/-- The derivative of L in p. -/
def limitP (N : Noise) (η : J → ℝ) (F : (J → ℝ) → ℝ) : ℝ → ℝ → ℝ := lim (cf 1 (mval N η F))
/-- The derivative of L in c. -/
def limitC (N : Noise) (η : J → ℝ) (F : (J → ℝ) → ℝ) : ℝ → ℝ → ℝ := lim (quad (mval N η F))

section
variable (he : ∀ j, 0 < η j) (hF : ContDiff ℝ ∞ F) (hs : HasCompactSupport F)
include he hF hs

lemma mval_fam (N : Noise) : Fam (Means N η) (mval N η F) := .base ⟨F, hF, hs, rfl⟩

/-- **The mean of every list with positive weights** is close to the value of L at the parameters of the list. -/
theorem gaussian_limit (N : Noise) : ∃ E : ℝ, 0 ≤ E ∧ ∀ (n : Type) [Fintype n] [DecidableEq n] (b : n → ℝ)
    (u p c : ℝ), 0 ≤ c → (∀ i, 0 < b i) → 1 ≤ u →
      |mean N η F b u-limitA N η F p c| ≤ E*(|∑ i, b i-u-p|+|∑ i, b i^2-c|+∑ i, b i^3+1/u) := by
  obtain ⟨E, E0, h⟩ := (mval_fam he hF hs N).near (means_base he N)
  refine ⟨E, E0, fun n _ _ b u p c hc hb hu => ?_⟩
  have := (h p c hc).2 (univ.val.map b) u (fun x hx => by
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx; exact hb i) hu
  rw [mval_map hF.continuous]
  simp only [Added.sq, Added.cube, Multiset.map_map, Function.comp_def] at this
  exact this

/-- The lists of equal weights converge. -/
lemma canon_limit (N : Noise) (p : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (canon N η F p c) atTop (𝓝 (limitA N η F p c)) := by
  obtain ⟨_, -, h⟩ := (mval_fam he hF hs N).near (means_base he N)
  refine (h p c hc).1.congr fun k => ?_
  rw [canon, mval_map hF.continuous, cl, ct]
  congr 1
  rw [Fin.univ_val_map, List.ofFn_const]; rfl

/-- The limit is bounded by the test. -/
lemma limitA_bound {A : ℝ} (hA : ∀ r, ‖F r‖ ≤ A) {p c : ℝ} (hc : 0 ≤ c) : |limitA N η F p c| ≤ A :=
  le_of_tendsto (canon_limit he hF hs N p hc).abs (Eventually.of_forall fun _ => mean_bound hA _ _)

/-- **L is Lipschitz**, with one constant for all p and c. -/
theorem limitA_lipschitz (N : Noise) : ∃ E : ℝ, 0 ≤ E ∧ ∀ p c p' c', 0 ≤ c → 0 ≤ c' →
    |limitA N η F p' c'-limitA N η F p c| ≤ E*(|p'-p|+|c'-c|) :=
  (mval_fam he hF hs N).lim_lipschitz (means_base he N)

/-- **Taylor's formula for L**, with one constant for all p and c. -/
theorem limitA_taylor (N : Noise) : ∃ E : ℝ, 0 ≤ E ∧ ∀ p c p' c', 0 ≤ c → 0 ≤ c' →
    |limitA N η F p' c'-limitA N η F p c-(p'-p)*limitP N η F p c-(c'-c)*limitC N η F p c| ≤
      E*((p'-p)^2+(c'-c)^2) :=
  (mval_fam he hF hs N).taylor (means_base he N)

/-- The limit is continuous in the excess. -/
lemma limitA_continuous (N : Noise) {c : ℝ} (hc : 0 ≤ c) : Continuous fun p => limitA N η F p c :=
  continuous_iff_continuousAt.2 fun p => ((mval_fam he hF hs N).lim_deriv (means_base he N) hc p).continuousAt

end

end SparseEdge.MicroLaw
