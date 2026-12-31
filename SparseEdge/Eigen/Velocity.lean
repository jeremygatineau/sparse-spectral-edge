module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import SparseEdge.Gauss.Quadratic
public import Mathlib.Analysis.RCLike.Extend
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

@[expose] public section


open MeasureTheory ProbabilityTheory Filter Topology Matrix Finset
open scoped ComplexConjugate MatrixOrder ComplexOrder BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Eigen.Velocity
open MicroLaw

variable {I J K : Type*} [Fintype J]

/-- A complex vector of linear forms of independent standard real Gaussians. -/
def draw (A : Matrix I J ℂ) (g : J → ℝ) : I → ℂ := A *ᵥ (fun j => (g j : ℂ))

lemma continuous_draw (A : Matrix I J ℂ) : Continuous (draw A) := by
  unfold draw mulVec dotProduct
  fun_prop

private lemma cross (a b : J → ℂ) :
    ∫ g, (∑ j, a j*(g j:ℂ))*(∑ j, b j*(g j:ℂ)) ∂std J = ∑ j, a j*b j := by
  classical
  have e (g : J → ℝ) (i j) : a i*g i*(b j*g j) = a i*b j*((g i*g j : ℝ):ℂ) := by
    push_cast; ring
  simp only [sum_mul_sum, e]
  have m (i j : J) : Integrable (fun g : J → ℝ => a i*b j*((g i*g j : ℝ):ℂ)) (std J) := (white_std i j).1.ofReal.const_mul (a i*b j)
  rw [integral_finsetSum univ fun i _ => integrable_finsetSum univ fun j _ => m i j]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum univ fun j _ => m i j]
  simp only [integral_const_mul, integral_complex_ofReal]
  have v (j : J) : ∫ g : J → ℝ, g i * g j ∂std J = if i = j then 1 else 0 := (white_std i j).2
  simp [v, apply_ite]

theorem covariance (A : Matrix I J ℂ) (i j : I) :
    ∫ g, draw A g i*conj (draw A g j) ∂std J = (A*Aᴴ) i j := by
  simpa only [draw, mulVec, dotProduct, map_sum, map_mul, Complex.conj_ofReal, Matrix.mul_apply,
    conjTranspose_apply, Complex.star_def] using cross (A i) (fun k => conj (A j k))

theorem relation (A : Matrix I J ℂ) (i j : I) :
    ∫ g, draw A g i*draw A g j ∂std J = (A*Aᵀ) i j :=
  cross (A i) (A j)

variable [Fintype I]

private lemma projected_variance (A : Matrix I J ℂ) (h : A*Aᵀ = 0) (t : I → ℂ) :
    ∑ j, ((t ᵥ* A) j).re^2 = (t ⬝ᵥ (A*Aᴴ) *ᵥ star t).re/2 := by
  have e : t ᵥ* A ⬝ᵥ t ᵥ* A = 0 := by
    rw [← dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h, zero_mulVec, dotProduct_zero]
  rw [← mulVec_mulVec, dotProduct_mulVec, ← star_vecMul, ← add_zero (t ᵥ* A ⬝ᵥ star (t ᵥ* A)), ← e]
  generalize t ᵥ* A = u
  simp only [dotProduct, ← sum_add_distrib, Complex.re_sum, sum_div, Pi.star_apply, Complex.star_def]
  exact sum_congr rfl fun j _ => by simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

/-- With vanishing relation matrix, every real projection is a Gaussian of variance
one half of the corresponding Hermitian form. -/
theorem projection (A : Matrix I J ℂ) (h : A*Aᵀ = 0) (t : I → ℂ) :
    (std J).map (fun g => (t ⬝ᵥ draw A g).re) =
      gaussianReal 0 ((t ⬝ᵥ (A*Aᴴ) *ᵥ star t).re/2).toNNReal := by
  rw [← projected_variance A h, ← std_linear]
  congr 1; funext g
  rw [draw, dotProduct_mulVec]
  simp only [ dotProduct, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

/-- A circular Gaussian vector is determined by its covariance, even when singular.
The two numbers of underlying real coordinates may differ. -/
theorem law_eq [Fintype K] {A : Matrix I J ℂ} {B : Matrix I K ℂ}
    (h : A*Aᴴ = B*Bᴴ) (a : A*Aᵀ = 0) (b : B*Bᵀ = 0) :
    (std J).map (draw A) = (std K).map (draw B) := by
  classical
  have ma := (continuous_draw A).measurable
  have mb := (continuous_draw B).measurable
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  let D : StrongDual ℂ (I → ℂ) := L.extendRCLike
  let t (i : I) := D (fun j => if i = j then 1 else 0)
  have eq (x : I → ℂ) : L x = (t ⬝ᵥ x).re := by
    have e : D x = x ⬝ᵥ t := LinearMap.pi_apply_eq_sum_univ D.toLinearMap x
    rw [dotProduct_comm, ← e]
    exact (StrongDual.re_extendRCLike_apply (𝕜 := ℂ) L x).symm
  have maps : ((std J).map (draw A)).map L = ((std K).map (draw B)).map L := by
    rw [Measure.map_map L.continuous.measurable ma, Measure.map_map L.continuous.measurable mb]
    simp only [Function.comp_def, eq, projection A a, projection B b, h]
  rw [charFunDual_apply, charFunDual_apply]
  have wave := congrArg (fun μ : Measure ℝ => ∫ x, Complex.exp (x*Complex.I) ∂μ) maps
  simpa only [integral_map L.continuous.measurable.aemeasurable
    (show AEStronglyMeasurable (fun x : ℝ => Complex.exp (x*Complex.I)) _ by fun_prop)] using wave

def circular (A : Matrix I J ℂ) : Matrix I (J × Bool) ℂ :=
  of fun i j => A i j.1 * (if j.2 then Complex.I else 1) / (Real.sqrt 2 : ℂ)

private lemma scale : (Real.sqrt 2 : ℂ)^2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

omit [Fintype I] in
theorem circular_cov (A : Matrix I J ℂ) : circular A * (circular A)ᴴ = A*Aᴴ := by
  ext i k
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool, circular,
    of_apply, conjTranspose_apply, Complex.star_def, map_div₀, map_mul,
    Complex.conj_ofReal]
  refine sum_congr rfl fun j _ => ?_
  simp only [Bool.false_eq_true, ↓reduceIte, map_one, Complex.conj_I]
  rw [div_mul_div_comm, div_mul_div_comm, ← sq, scale]
  linear_combination -(A i j * conj (A k j) / 2) * Complex.I_sq

omit [Fintype I] in
theorem circular_rel (A : Matrix I J ℂ) : circular A * (circular A)ᵀ = 0 := by
  ext i k
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool, circular,
    of_apply, transpose_apply, Matrix.zero_apply]
  refine sum_eq_zero fun j _ => ?_
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [div_mul_div_comm, div_mul_div_comm, ← sq, scale]
  linear_combination (A i j * A k j / 2) * Complex.I_sq

open scoped Matrix.Norms.L2Operator
variable [DecidableEq I]

/-- Continuous extension of the positive square root from covariance matrices. -/
def root (G : Matrix I I ℂ) := CFC.sqrt (CFC.abs G)

theorem continuous_root : Continuous (root (I := I)) :=
  CFC.continuousOn_sqrt.comp_continuous CFC.continuous_abs (fun G => CFC.abs_nonneg G)

theorem root_cov {G : Matrix I I ℂ} (h : 0 ≤ G) : root G * (root G)ᴴ = G := by
  unfold root
  rw [CFC.abs_of_nonneg G h, (CFC.sqrt_nonneg G).posSemidef.isHermitian.eq,
    CFC.sqrt_mul_sqrt_self G h]

theorem gram_law (A : Matrix I J ℂ) :
    (std (J × Bool)).map (draw (circular A)) =
    (std (I × Bool)).map (draw (circular (root (A*Aᴴ)))) := by
  apply law_eq _ (circular_rel _) (circular_rel _)
  rw [circular_cov, circular_cov, root_cov (posSemidef_self_mul_conjTranspose A).nonneg]

variable {E : Type*} [TopologicalSpace E]

def attach (x : (E × Matrix I I ℂ) × (I × Bool → ℝ)) :=
  (x.1, draw (circular (root x.1.2)) x.2)

theorem continuous_attach : Continuous (attach (I := I) (E := E)) := by
  have hr : Continuous (fun x : (E × Matrix I I ℂ) × (I × Bool → ℝ) => root x.1.2) :=
    continuous_root.comp (continuous_snd.comp continuous_fst)
  unfold attach draw mulVec dotProduct circular
  simp only [of_apply]
  fun_prop

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [TopologicalSpace.PseudoMetrizableSpace E]

/-- The joint law with arbitrary auxiliary data and independent Gaussian noise. -/
def marked (μ : ProbabilityMeasure (E × Matrix I I ℂ)) :=
  (μ.prod (⟨std (I × Bool), inferInstance⟩ : ProbabilityMeasure (I × Bool → ℝ))).map
    (attach (E := E) (I := I))

theorem marked_limit {μ : ℕ → ProbabilityMeasure (E × Matrix I I ℂ)}
    {ν : ProbabilityMeasure (E × Matrix I I ℂ)} (h : Tendsto μ atTop (𝓝 ν)) :
    Tendsto (fun n => marked (μ n)) atTop (𝓝 (marked ν)) := by
  let γ : ProbabilityMeasure (I × Bool → ℝ) := ⟨std _, inferInstance⟩
  have t : Tendsto (fun n => (μ n).prod γ) atTop (𝓝 (ν.prod γ)) :=
    (ProbabilityMeasure.continuous_prod.tendsto (ν,γ)).comp (h.prodMk_nhds tendsto_const_nhds)
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ t continuous_attach

end SparseEdge.Eigen.Velocity
