module

public import SparseEdge.Matrix.CenteredList
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Quadratic forms in a list with nonzero mean

The lists of a vertex are rows of independent bits, with centered entries ξᵢ. Under the tilted
law their mean μ is not zero, so the forms are

    `shiftForm` = η+∑ᵢⱼ (ξᵢ+μ)(ξⱼ+μ) Kᵢⱼ.

The mean enters only the constant part `shiftMean` and the linear part `slopes`; the diagonal and
hollow parts are those of the centered case (`shiftForm_expand`). The three parts are orthogonal,
which gives the exact products `shiftForm_mul` and `shiftForm_score`. For a positive kernel the mean
is at most (Var+nμ²) times the trace (`shiftMean_le`). -/
noncomputable section
open MeasureTheory Finset
open scoped NNReal
namespace SparseEdge.MicroLaw.Drift
open SingularValues Green Green.Micro

variable {n : ℕ} (d : ℝ≥0) (p : unitInterval) (μ η : ℝ) (K L : Matrix (Fin n) (Fin n) ℝ)

/-- The centered entries ξᵢ = (bit-p)/√d of a list, and their linear forms ℓ a = ∑ aᵢξᵢ. -/
local notation "ξ" => Green.Micro.coord d p
local notation "ℓ" => Green.Micro.lin d p

/-- η + yᵀKy, where y has entries (bit-p)/√d + μ. -/
def shiftForm (x : Fin n → Bool) := η + ∑ i, ∑ j, (ξ i x+μ)*(ξ j x+μ)*K i j

/-- The linear coefficient: the diagonal fluctuation and the mean correction. -/
def slopes (i : Fin n) := bitSlope d p*K i i+μ*∑ j, (K i j+K j i)

/-- The mean of `shiftForm`. -/
def shiftMean := η+bitVar d p*(∑ i, K i i)+μ^2*∑ i, ∑ j, K i j

lemma shiftForm_expand (x : Fin n → Bool) :
    shiftForm d p μ η K x = shiftMean d p μ η K+ℓ (slopes d p μ K) x+cross d p K x := by
  have q := quadratic_expand d p K η x
  have t (i j : Fin n) : (ξ i x+μ)*(ξ j x+μ)*K i j =
      ξ i x*ξ j x*K i j+ξ i x*(μ*K i j)+ξ j x*(μ*K i j)+μ^2*K i j := by ring
  have c : ∑ i, ∑ j, ξ j x*(μ*K i j) = ∑ i, ∑ j, ξ i x*(μ*K j i) := sum_comm
  have e (i : Fin n) : ξ i x*(bitSlope d p*K i i) = bitSlope d p*(ξ i x*K i i) := by ring
  simp only [quadratic, quadMean, Green.Micro.lin, Matrix.diag_apply] at q
  simp only [shiftForm, t]
  simp only [shiftMean, Green.Micro.lin, slopes, e, c, mul_add, mul_sum, sum_add_distrib] at q ⊢
  linarith

lemma lin_pair (a b : Fin n → ℝ) : ∫ x, ℓ a x*ℓ b x ∂bitLaw (Fin n) p = bitVar d p*∑ i, a i*b i := by
  have h := lin_second d p (a+b)
  have e (x) : ℓ (a+b) x = ℓ a x+ℓ b x := by simp [Green.Micro.lin, mul_add, sum_add_distrib]
  simp only [e, Pi.add_apply, add_sq, mul_assoc (2:ℝ), sum_add_distrib, ← mul_sum] at h
  mean_simp [lin_second] at h
  linarith

/-- The mean of the form. -/
theorem shiftForm_mean : ∫ x, shiftForm d p μ η K x ∂bitLaw (Fin n) p = shiftMean d p μ η K := by
  mean_simp [shiftForm_expand, Green.Micro.lin_mean, cross_mean, add_zero]

/-- The product at two widths or shifts. Only the hollow parts retain an integral. -/
theorem shiftForm_mul (η' : ℝ) :
    ∫ x, shiftForm d p μ η K x*shiftForm d p μ η' L x ∂bitLaw (Fin n) p =
      shiftMean d p μ η K*shiftMean d p μ η' L+
        bitVar d p*(∑ i, slopes d p μ K i*slopes d p μ L i)+∫ x, cross d p K x*cross d p L x ∂bitLaw (Fin n) p := by
  mean_simp [shiftForm_expand, add_mul, mul_add, mul_comm (cross d p K _) (ℓ _ _), lin_pair, lin_cross,
    Green.Micro.lin_mean, cross_mean]
  ring

/-- The pairing of a form with a linear form of the same list. -/
theorem shiftForm_lin (a : Fin n → ℝ) :
    ∫ x, ℓ a x*shiftForm d p μ η K x ∂bitLaw (Fin n) p = bitVar d p*∑ i, a i*slopes d p μ K i := by
  mean_simp [shiftForm_expand, mul_add, lin_pair, lin_cross, Green.Micro.lin_mean]
  ring

/-- **Score pairing.** The centered incoming count sees the diagonal and the constant direction. -/
theorem shiftForm_score :
    ∫ x, (∑ i, ξ i x)*shiftForm d p μ η K x ∂bitLaw (Fin n) p =
      bitVar d p*(bitSlope d p*(∑ i, K i i)+2*μ*∑ i, ∑ j, K i j) := by
  have o (x : Fin n → Bool) : ∑ i, ξ i x = ℓ (fun _ => 1) x := by simp [Green.Micro.lin]
  mean_simp [o, shiftForm_expand, mul_add, lin_pair, lin_cross, Green.Micro.lin_mean]
  simp only [slopes, mul_add, sum_add_distrib, ← mul_sum, one_mul, sum_comm (f := fun i j => K j i)]
  ring

/-- For a positive kernel the mean of the form is at most η+(Var+nμ²) tr K. -/
theorem shiftMean_le (h : ∀ y : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, y i*y j*K i j) :
    shiftMean d p μ η K ≤ η+(bitVar d p+n*μ^2)*∑ i, K i i := by
  have s : 0 ≤ ∑ a : Fin n, ∑ b : Fin n, (K a a+K b b-K a b-K b a) := by
    refine sum_nonneg fun a _ => sum_nonneg fun b _ => ?_
    have q := h (Pi.single a 1-Pi.single b 1)
    simp [Pi.single_apply, sub_mul, mul_sub, sum_sub_distrib] at q
    linarith
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_sum, sum_comm (f := fun a b => K b a)] at s
  unfold shiftMean
  nlinarith [mul_nonneg (sq_nonneg μ) s]

/-- The case η = 0: the mean of a positive form in noncentered bits. -/
theorem positive_mean (h : ∀ y : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, y i*y j*K i j) :
    ∫ x, ∑ i, ∑ j, (ξ i x+μ)*(ξ j x+μ)*K i j ∂bitLaw (Fin n) p ≤
      (bitVar d p+n*μ^2)*∑ i, K i i := by
  simpa [shiftForm, ← shiftForm_mean] using shiftMean_le d p μ 0 K h

/-- Cauchy–Schwarz on a finite probability space. -/
lemma abs_mean_mul {Ω : Type*} [MeasurableSpace Ω] [Finite Ω] [MeasurableSingletonClass Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (f g : Ω → ℝ) : |∫ x, f x*g x ∂P| ≤ √((∫ x, f x^2 ∂P)*∫ x, g x^2 ∂P) := by
  have q (t : ℝ) : 0 ≤ (∫ x, f x^2 ∂P)*(t*t)+(2*∫ x, f x*g x ∂P)*t+∫ x, g x^2 ∂P := by
    have := integral_nonneg (μ := P) fun x => sq_nonneg (f x*t+g x)
    have e (x) : (f x*t+g x)^2 = f x^2*(t*t)+2*(f x*g x)*t+g x^2 := by ring
    mean_simp [Pi.zero_apply, e] at this
    exact this
  have := discrim_le_zero q
  exact Real.abs_le_sqrt (by unfold discrim at this; linarith)

/-- Hollow products by Cauchy–Schwarz and the Hilbert–Schmidt norm. -/
theorem cross_pair :
    |∫ x, cross d p K x*cross d p L x ∂bitLaw (Fin n) p| ≤
      2*bitVar d p^2*√((∑ i, ∑ j, K i j^2)*∑ i, ∑ j, L i j^2) := by
  have v : 0 ≤ 2*bitVar d p^2 := by positivity
  refine (abs_mean_mul _ _).trans ((Real.sqrt_le_sqrt (mul_le_mul (cross_bound d p K) (cross_bound d p L)
    (integral_nonneg fun _ => sq_nonneg _) (by positivity))).trans_eq ?_)
  rw [mul_mul_mul_comm, ← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq v]

end SparseEdge.MicroLaw.Drift
