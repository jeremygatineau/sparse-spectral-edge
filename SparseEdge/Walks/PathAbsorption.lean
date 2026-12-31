module

public import SparseEdge.Walks.PathPolynomial
public import SparseEdge.Rate.Tests

@[expose] public section


/-! # Absorbing the tail of the path sum at 32 times the trace cutoff -/
open MeasureTheory
noncomputable section
namespace SparseEdge.Walks.PathPolynomial
open SingularValues MicroLaw.Drift MicroLaw.Rate

def outside (L u : ℝ) : ℝ := if L < |u| then 1 else 0

def capped (u : ℝ) := min 1 (u^2)

variable {L C v ε : ℝ} {l : ℝ → ℝ}

/-- Rescaling a smooth cutoff by 32 for use in the path variable. -/
def truncated (l : ℝ → ℝ) (z : ℝ) := z*l (z/32)

lemma tail_point (hL : 0 < L) (hl : ∀ z, l z ∈ Set.Icc (0:ℝ) 1)
    (one : ∀ z, |z| ≤ L → l z = 1) {a : ℝ} (ha : |a| ≤ 2*L) (z : ℝ) :
    (32*L)^2 * outside (32*L) z ≤ 4*(a-z)^2 ∧
    |a*(z-truncated l z)| ≤ (a-z)^2/8 := by
  unfold outside truncated
  by_cases h : 32*L < |z|
  · rw [ite_eq_left h, mul_one]
    have b : 16*|a| ≤ |z| := by linarith
    have t : |z| ≤ |a-z| + |a| := by
      simpa [abs_sub_comm z] using abs_add_le (z-a) a
    have c : 15*|a| ≤ |a-z| := by linarith
    have e : |z| ≤ 2*|a-z| := by linarith [abs_nonneg a]
    constructor
    · nlinarith [sq_abs (a-z), mul_self_le_mul_self (by positivity : 0 ≤ 32*L) (h.le.trans e)]
    · rw [abs_mul, ← mul_one_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hl _).2)]
      calc
        _ ≤ |a| * |z| := by
          gcongr
          exact mul_le_of_le_one_right (abs_nonneg _) (by linarith [(hl (z/32)).1])
        _ ≤ |a-z|/15 * (16*|a-z|/15) := by gcongr <;> linarith
        _ ≤ _ := by nlinarith [sq_abs (a-z), sq_nonneg (a-z)]
  · rw [ite_eq_right h, one _ (by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 32)]; linarith [not_lt.mp h])]
    simp only [mul_one, sub_self, mul_zero, abs_zero]; constructor <;> positivity

variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {χ U Z : Ω → ℝ}

lemma absorb (hL : 0 < L) (hCL : 32*C ≤ (32*L)^2)
    (hl : ∀ z, l z ∈ Set.Icc (0:ℝ) 1) (one : ∀ z, |z| ≤ L → l z = 1)
    (support : ∀ z, 2*L ≤ |z| → l z = 0) (hc : ∀ w, χ w ∈ Set.Icc (0:ℝ) 1)
    (loss : (∫ w, 1-χ w ∂P) ≤ ε) (tail : (∫ w, outside L (U w) ∂P) ≤ ε)
    (second : (∫ w, Z w ^ 2 ∂P) ≤ v)
    (upper : (∫ w, χ w*(U w*l (U w))^2 ∂P) ≤ v+ε)
    (mixed : v-ε-C*(∫ w, χ w*outside (32*L) (Z w) ∂P) ≤
      ∫ w, χ w*(U w*l (U w))*truncated l (Z w) ∂P) :
    (∫ w, capped (U w-Z w) ∂P) ≤ 8*ε := by
  let A (w) := U w*l (U w)
  let B (w) := χ w*(A w-Z w)^2
  have ha (w) : |A w| ≤ 2*L := by
    by_cases h : 2*L ≤ |U w|
    · simp [A, support _ h]; positivity
    dsimp only [A]
    rw [ abs_mul, abs_of_nonneg (hl _).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hl _).2).trans (not_le.mp h).le
  have point (w) :
      B w ≤ χ w*(A w)^2 + (Z w)^2 - 2*(χ w*A w*truncated l (Z w)) -
        2*C*(χ w*outside (32*L) (Z w)) + 1/2*B w := by
    obtain ⟨h1,h2⟩ := tail_point hL hl one (ha w) (Z w)
    have o : 0 ≤ outside (32*L) (Z w) := by unfold outside; split <;> norm_num
    have u := (mul_le_mul_of_nonneg_right hCL o).trans h1
    have q := mul_le_mul_of_nonneg_left u (hc w).1
    have r := mul_le_mul_of_nonneg_left (abs_le.mp h2).1 (hc w).1
    have s := mul_le_of_le_one_left (sq_nonneg (Z w)) (hc w).2
    unfold B
    linarith only [q,r,s]
  have b : (∫ w, B w ∂P) ≤ 6*ε := by
    have e := integral_mono (μ := P) .of_finite .of_finite point
    mean_simp at e
    unfold A at e
    linarith only [mixed, upper, second, e]
  have q (w) : capped (U w-Z w) ≤ B w + (1-χ w) + outside L (U w) := by
    unfold outside
    split
    · exact (min_le_left _ _).trans (by
        have : 0 ≤ B w := mul_nonneg (hc w).1 (sq_nonneg _)
        linarith [(hc w).2])
    · rename_i h
      simp only [B, A, one _ (not_lt.mp h), mul_one, add_zero]
      have e := mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) ((U w-Z w)^2)) (hc w).1
      have e' := mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) ((U w-Z w)^2)) (sub_nonneg.mpr (hc w).2)
      unfold capped; linarith only [e,e']
  refine (integral_mono .of_finite .of_finite q).trans ?_
  rw [FiniteMean.add, FiniteMean.add]
  linarith

end SparseEdge.Walks.PathPolynomial
