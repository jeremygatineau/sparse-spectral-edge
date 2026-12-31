module

public import SparseEdge.Bulk.SpectralTest
public import SparseEdge.Bulk.FlatSchur
public import SparseEdge.Bulk.SchurWeight
public import SparseEdge.Bulk.Projective

@[expose] public section


/-! # The partial Schur formula for a circular matrix with a source

Varying one entry counts marked roots. In the line chart the remaining
columns can be integrated as a fresh smaller matrix with compressed mean.
The factor `π⁻¹/n!` is for one choice of a root of a matrix of size `n+1`. -/

noncomputable section
open MeasureTheory Matrix Polynomial Finset
open scoped ENNReal Real
namespace SparseEdge.Bulk
open Assembly

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "J" => Unit ⊕ ι

/-- The Gaussian density for the prescribed image of the selected line,
with the constant taken out. -/
def lineWeight (M : Matrix (J) (J) ℂ) (z : ℂ) (x : ι → ℂ) : ℝ :=
  Real.exp (-(∑ i, ‖z * chartVec x i - (M *ᵥ chartVec x) i‖^2))

/-- Source of the matrix on the orthogonal complement of a marked eigenline. -/
def compress (M : Matrix (J) (J) ℂ) (x : ι → ℂ) : Matrix ι ι ℂ :=
  (chartV x)ᴴ * M * chartV x

lemma chartMatrix_roots (x : ι → ℂ) (z : ℂ) (b : Matrix (J) ι ℂ) :
    eigenvalues (chartMatrix x z b) = z ::ₘ eigenvalues ((chartV x)ᴴ * b) := by
  have h := (chartMatrix x z b).charpoly_monic.ne_zero
  rw [chartMatrix_charpoly] at h
  rw [eigenvalues, chartMatrix_charpoly, roots_mul h, roots_X_sub_C, Multiset.singleton_add]
  rfl

private lemma line_density (M : Matrix (J) (J) ℂ) (z : ℂ) (x : ι → ℂ) :
    ENNReal.ofReal ((1 + ∑ i, ‖x i‖ ^ 2)⁻¹) ^ (Fintype.card ι + 1) *
      ENNReal.ofReal (∏ i, weight (z * chartVec x i - (M *ᵥ chartVec x) i) ^ 2) =
    ENNReal.ofReal (1/(π * (Fintype.card ι).factorial)) *
      (ENNReal.ofReal (chartDensity x) * ENNReal.ofReal (lineWeight M z x)) := by
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (chartDensity_pos x).le, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [weight_sq, prod_div_distrib, ← Real.exp_sum, prod_const, card_univ,
    Fintype.card_sum, Fintype.card_unit, sum_neg_distrib, chartDensity, lineWeight]
  rw [pow_add, pow_one]
  have fac : ((Fintype.card ι).factorial : ℝ) ≠ 0 := by positivity
  field_simp
  rw [pow_add, pow_one]

private def withSource (M : Matrix (J) (J) ℂ)
    (F : Matrix (J) (J) ℂ → ℂ → ℝ≥0∞) (A : Matrix (J) (J) ℂ) (z : ℂ) :=
  ENNReal.ofReal (∏ i, ∏ j, weight (A i j - M i j) ^ 2) * F A z

omit [DecidableEq ι] in
private lemma weight_measurable (M : Matrix (J) (J) ℂ)
    {F : Matrix (J) (J) ℂ → ℂ → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    Measurable (Function.uncurry (withSource M F)) := by
  apply Measurable.mul _ hF
  unfold weight
  fun_prop

private lemma source_to_area (M : Matrix (J) (J) ℂ)
    {F : Matrix (J) (J) ℂ → ℂ → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    (∫⁻ G, let A := M + Matrix.of G
       (A.charpoly.roots.map (F A)).sum ∂gaussMat (J) (J)) =
    ∫⁻ A : J → J → ℂ, ((Matrix.of A).charpoly.roots.map (withSource M F (Matrix.of A))).sum := by
  refine (lintegral_gaussMat_shift (fun i j => M i j) (measurable_marked_sum hF)).trans ?_
  exact lintegral_congr fun _ => Multiset.sum_map_mul_left.symm

private lemma integrate_free (M : Matrix (J) (J) ℂ) (x : ι → ℂ) (z : ℂ)
    {F : Matrix (J) (J) ℂ → ℂ → ℝ≥0∞} {H : Matrix ι ι ℂ → ℝ≥0∞}
    (hH : Measurable H) (eq : ∀ b, F (chartMatrix x z b) z = H ((chartV x)ᴴ * b)) :
    (∫⁻ b : J → ι → ℂ, ENNReal.ofReal (‖((chartV x)ᴴ * Matrix.of b).charpoly.eval z‖ ^ 2) *
      withSource M F (chartMatrix x z (Matrix.of b)) z) =
      ENNReal.ofReal (∏ i, weight (z * chartVec x i - (M *ᵥ chartVec x) i) ^ 2) *
        ∫⁻ G, let A := compress M x + Matrix.of G
          ENNReal.ofReal (‖A.charpoly.eval z‖ ^ 2) * H A ∂gaussMat ι ι := by
  have hm : Measurable (fun A : Matrix ι ι ℂ => ENNReal.ofReal (‖A.charpoly.eval z‖ ^ 2) * H A) :=
    ((continuous_eval_charpoly.comp (continuous_id.prodMk (continuous_const (y := z)))).norm.pow
      2).measurable.ennreal_ofReal.mul hH
  refine Eq.trans ?_ (lintegral_schurGaussian M x z hm)
  refine lintegral_congr fun b => ?_
  rw [withSource, eq, mul_left_comm]

lemma continuous_compress (M : Matrix (J) (J) ℂ) : Continuous (compress M) := by
  apply continuous_matrix
  intro i j
  have h := continuous_chartV (ι := ι)
  simp only [compress, Matrix.mul_apply, Matrix.conjTranspose_apply]
  fun_prop

lemma continuous_lineWeight (M : Matrix (J) (J) ℂ) :
    Continuous (Function.uncurry (lineWeight M)) := by
  have h := continuous_chartVec (ι := ι)
  change Continuous (fun p : ℂ × (ι → ℂ) => lineWeight M p.1 p.2)
  simp only [lineWeight, mulVec, dotProduct]
  fun_prop

/-- Select an occurrence and evaluate a test on all remaining occurrences. -/
def markedSum (F : ℂ → Multiset ℂ → ℝ≥0∞) (Z : Multiset ℂ) :=
  (Z.map (fun z => F z (Z.erase z))).sum

/-- One step of partial Schur integration with an arbitrary deterministic source.
The extra determinant belongs to the remaining spectrum. -/
theorem source_schur (M : Matrix (J) (J) ℂ)
    {F : ℂ → Multiset ℂ → ℝ≥0∞} (hF : SpectralTest F) :
    (∫⁻ G, markedSum F (eigenvalues (M + Matrix.of G)) ∂gaussMat (J) (J)) =
      ∫⁻ z : ℂ, ENNReal.ofReal (1/(π * (Fintype.card ι).factorial)) *
        ∫⁻ x, ENNReal.ofReal (lineWeight M z x) *
          (∫⁻ G, let A := compress M x + Matrix.of G
            ENNReal.ofReal (‖A.charpoly.eval z‖^2) * F z (eigenvalues A) ∂gaussMat ι ι)
          ∂chartLaw ι := by
  let f (A : Matrix (J) (J) ℂ) (z : ℂ) := F z ((eigenvalues A).erase z)
  have mf : Measurable (Function.uncurry f) := hF.measurable_mark
  refine (source_to_area M mf).trans ((lintegral_flatSchur (weight_measurable M mf)).trans ?_)
  refine lintegral_congr fun z => ?_
  let H (A : Matrix ι ι ℂ) := F z (eigenvalues A)
  have mH : Measurable H := hF.measurable_roots.comp (measurable_const.prodMk measurable_id)
  have mw : Measurable (fun A : Matrix ι ι ℂ => ENNReal.ofReal (‖A.charpoly.eval z‖^2) * H A) :=
    ((continuous_eval_charpoly.comp (continuous_id.prodMk (continuous_const (y := z)))).norm.pow
      2).measurable.ennreal_ofReal.mul mH
  have me : Measurable (fun x => ENNReal.ofReal (lineWeight M z x) *
      ∫⁻ G, let A := compress M x + Matrix.of G
        ENNReal.ofReal (‖A.charpoly.eval z‖^2) * F z (eigenvalues A) ∂gaussMat ι ι) := by
    refine ((continuous_lineWeight M).measurable.comp
      (measurable_const.prodMk measurable_id)).ennreal_ofReal.mul ?_
    apply Measurable.lintegral_prod_right
    exact mw.comp (((continuous_compress M).measurable.comp measurable_fst).add
      ((Matrix.measurable_of ι ι ℂ).comp measurable_snd))
  rw [lintegral_chartLaw me, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  have e (b : Matrix (J) ι ℂ) : f (chartMatrix x z b) z = H ((chartV x)ᴴ * b) := by
    simp only [f, H, chartMatrix_roots, Multiset.erase_cons_head]
  rw [integrate_free M x z mH e, ← mul_assoc, line_density]
  simp only [mul_assoc, H]

end SparseEdge.Bulk
