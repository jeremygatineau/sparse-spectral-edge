module

public import SparseEdge.Balance.Form
public import SparseEdge.Matrix.Entries
public import SparseEdge.Matrix.Tilt
public import SparseEdge.Vertex.Spectral
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Exchangeability and the product of two forms

The balance to second order starts from `tilted_balance`: a relabelling of the vertices preserves the tilted law, so
the diagonal of the resolvent at one vertex has the same mean as its average, also after multiplication with a
symmetric test. `shiftForm_product` evaluates the mean of a product of two incident forms, at different shifts and
widths, with explicit errors. Both statements are finite and need no spectral regularity. -/
noncomputable section
open Matrix MeasureTheory Finset
open scoped NNReal ComplexConjugate
namespace SparseEdge.MicroLaw.Drift
open SingularValues Green Green.Micro Resolvent

/-! ### Exchangeability under the tilt -/
section exchange
variable {n : ℕ}

/-- A relabelling of the sample relabels the matrix. -/
lemma tiltedQ_relabel (d t : ℝ) (z : ℂ) (σ : Equiv.Perm (Fin n)) (A : Sample n) :
    tiltedQ d t z (relabel σ A) = (tiltedQ d t z A).submatrix σ σ := by
  rw [tiltedQ, shifted_relabel]; rfl

/-- A covariant family of statistics of the vertices has the same mean at each vertex. -/
theorem tilted_vertex (d : ℝ) (T : ℕ → ℝ) (X : Sample n → Fin n → ℝ)
    (cov : ∀ σ A i, X (relabel σ A) i = X A (σ i)) (j k : Fin n) :
    ∫ A, X A j ∂tiltedLaw d T n = ∫ A, X A k ∂tiltedLaw d T n := by
  have eq : (tiltedLaw d T n).map (relabel (Equiv.swap j k)) = tiltedLaw d T n := pi_pi_map_relabel _ _
  have r := congrArg (fun μ => ∫ A, X A k ∂μ) eq
  rw [integral_map (measurable_of_finite _).aemeasurable (measurable_of_finite _).aestronglyMeasurable] at r
  simpa only [cov, Equiv.swap_apply_right] using r

/-- The starting identity of both balances. F may contain the full diagonal event, any cutoff in the
traces at finitely many shifts and widths, and the score. -/
theorem tilted_balance (d : ℝ) (T : ℕ → ℝ) (t : ℝ) (z : ℂ) (η : ℝ)
    (F : Sample n → ℝ) (inv : ∀ σ A, F (relabel σ A) = F A) (k : Fin n) :
    ∫ A, F A*(imagDiag η (tiltedQ d t z A) k-(∑ j, imagDiag η (tiltedQ d t z A) j)/n)
      ∂tiltedLaw d T n = 0 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos k).ne'
  have v (j : Fin n) := tilted_vertex d T (fun A i => F A*imagDiag η (tiltedQ d t z A) i)
    (fun σ A i => by rw [inv, tiltedQ_relabel, imagDiag_submatrix _ _ _]) j k
  mean_simp [mul_sub, ← mul_div_assoc, mul_sum, v, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp; simp

end exchange

/-! ### The product formula with explicit errors -/
section product
variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {H H' : Matrix ι ι ℂ}

/-- Cauchy–Schwarz with bounds for the two squares. -/
lemma abs_sum_mul {a b : Fin n → ℝ} {A B : ℝ} (ha : ∑ i, a i^2 ≤ A) (hb : ∑ i, b i^2 ≤ B) :
    |∑ i, a i*b i| ≤ √(A*B) :=
  (Real.abs_le_sqrt (sum_mul_sq_le_sq_mul_sq _ _ _)).trans (Real.sqrt_le_sqrt
    (mul_le_mul ha hb (by positivity) ((by positivity : 0 ≤ ∑ i, a i^2).trans ha)))

/-- **Product formula.** Two incident forms at possibly different shifts and widths. The leading
term contains the paired diagonals. The three errors are the diagonal–constant pairing, the
constant–constant pairing and the hollow pairing. -/
theorem shiftForm_product (h : H.IsHermitian) (h' : H'.IsHermitian) {η η' : ℝ} (he : 0 < η) (he' : 0 < η')
    {u u' : Fin n → ι} (hu : Function.Injective u) (hu' : Function.Injective u')
    (d : ℝ≥0) (p : unitInterval) (μ : ℝ) :
    let K := imagBlock H η u
    let L := imagBlock H' η' u'
    let k := (∑ i, ∑ j, K i j)/η
    let l := (∑ i, ∑ j, L i j)/η'
    |(∫ x, shiftForm d p μ η K x*shiftForm d p μ η' L x ∂bitLaw (Fin n) p)-
        (shiftMean d p μ η K*shiftMean d p μ η' L+bitVar d p*bitSlope d p^2*∑ i, K i i*L i i)| ≤
      bitVar d p*(2*(|bitSlope d p*μ| : ℝ)*(√((∑ i, K i i^2)*l)+√((∑ i, L i i^2)*k))+4*μ^2*√(k*l))+
      2*bitVar d p^2*√((∑ i, K i i)/η*((∑ i, L i i)/η')) := by
  intro K L k l
  -- half the sums over a row and a column, the slopes of the mean
  let r (i : Fin n) := (∑ j, (K i j+K j i))/2
  let s (i : Fin n) := (∑ j, (L i j+L j i))/2
  have half {H : Matrix ι ι ℂ} (h : H.IsHermitian) {η : ℝ} (he : 0 < η) {u : Fin n → ι}
      (hu : Function.Injective u) :
      ∑ i, ((∑ j, (imagBlock H η u i j+imagBlock H η u j i))/2)^2 ≤ (∑ i, ∑ j, imagBlock H η u i j)/η := by
    simp only [div_pow, ← sum_div]
    rw [le_div_iff₀' he]
    linarith [imagBlock_constant h he hu]
  have b1 : |∑ i, K i i*s i| ≤ √((∑ i, K i i^2)*l) := abs_sum_mul le_rfl (half h' he' hu')
  have b2 : |∑ i, L i i*r i| ≤ √((∑ i, L i i^2)*k) := abs_sum_mul le_rfl (half h he hu)
  have b3 : |∑ i, r i*s i| ≤ √(k*l) := abs_sum_mul (half h he hu) (half h' he' hu')
  have b4 : |∫ x, cross d p K x*cross d p L x ∂bitLaw (Fin n) p| ≤
      2*bitVar d p^2*√((∑ i, K i i)/η*((∑ i, L i i)/η')) := by
    refine (cross_pair d p K L).trans ?_
    gcongr
    · exact div_nonneg (imagBlock_trace h he u) he.le
    · exact (le_div_iff₀' he).2 (imagBlock_frobenius h he hu)
    · exact (le_div_iff₀' he').2 (imagBlock_frobenius h' he' hu')
  have e : ∑ i, slopes d p μ K i*slopes d p μ L i = bitSlope d p^2*(∑ i, K i i*L i i)+
      2*(bitSlope d p*μ)*(∑ i, K i i*s i+∑ i, L i i*r i)+4*μ^2*∑ i, r i*s i := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by simp only [slopes, r, s]; ring
  have v := bitVar_nonneg d p
  rw [shiftForm_mul, e]
  generalize ∑ i, K i i*s i = X at *
  generalize ∑ i, L i i*r i = Y at *
  generalize ∑ i, r i*s i = Z at *
  generalize ∫ x, cross d p K x*cross d p L x ∂bitLaw (Fin n) p = C at *
  calc _ = |bitVar d p*(2*(bitSlope d p*μ)*(X+Y)+4*μ^2*Z)+C| := by congr 1; ring
    _ ≤ |bitVar d p*(2*(bitSlope d p*μ)*(X+Y)+4*μ^2*Z)| + |C| := abs_add_le _ _
    _ ≤ bitVar d p*(|2*(bitSlope d p*μ)*(X+Y)| + |4*μ^2*Z|)+|C| := by
      rw [abs_mul, abs_of_nonneg v]; gcongr; exact abs_add_le _ _
    _ = bitVar d p*(2*|bitSlope d p*μ| * |X+Y| +4*μ^2*|Z|)+|C| := by
      rw [abs_mul, abs_mul 2, abs_two, abs_mul (4*μ^2), abs_of_nonneg (by positivity : 0 ≤ 4*μ^2)]
    _ ≤ _ := by gcongr; exact (abs_add_le _ _).trans (add_le_add b1 b2)

end product
end SparseEdge.MicroLaw.Drift
