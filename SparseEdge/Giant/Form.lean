module

public import SparseEdge.Matrix.CenteredList
public import SparseEdge.Rows.Law

@[expose] public section


/-! # Matrices as maps, and the matrix of the centered entries

Let Z be the matrix of the centered entries (Aᵢⱼ-p)/√d and v their variance. For a fixed matrix K and a fixed vector s the
mean of ‖KZs‖² is v‖K‖²‖s‖², with the Frobenius norm ‖K‖ (`apply_second`). -/
open MeasureTheory Finset Matrix
open scoped NNReal InnerProductSpace
noncomputable section
namespace SparseEdge.Giant
open SingularValues Green Green.Micro

variable {n : ℕ}

/-- A matrix as a map of the Euclidean space. -/
abbrev lift (Q : Matrix (Fin n) (Fin n) ℂ) : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
  toEuclideanLin Q

lemma lift_mul (P Q : Matrix (Fin n) (Fin n) ℂ) (w : EuclideanSpace ℂ (Fin n)) : lift (P*Q) w = lift P (lift Q w) :=
  WithLp.ofLp_injective _ (by simp [mulVec_mulVec])

lemma lift_adj (Q : Matrix (Fin n) (Fin n) ℂ) (v w : EuclideanSpace ℂ (Fin n)) :
    ⟪lift Qᴴ v, w⟫_ℂ = ⟪v, lift Q w⟫_ℂ := by
  rw [lift, toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

lemma norm_lift (Q : Matrix (Fin n) (Fin n) ℂ) (w : EuclideanSpace ℂ (Fin n)) :
    ‖lift Q w‖^2 = ∑ i, ‖∑ j, Q i j*w j‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]; rfl

/-- The matrix with all entries one. -/
def ones : Matrix (Fin n) (Fin n) ℂ := of fun _ _ => 1

variable (d : ℝ≥0) (p : unitInterval)

/-- The matrix of the centered entries. -/
def noise (A : Sample n) : Matrix (Fin n) (Fin n) ℂ := .of fun i j => (centerBit d p (A i j) : ℂ)

/-- The square of the Frobenius norm. -/
def frob {α β : Type*} [Fintype α] [Fintype β] (X : Matrix α β ℂ) : ℝ := ∑ i, ∑ j, ‖X i j‖^2

/-- The square of the norm of a column. -/
def colSq (X : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) : ℝ := ∑ i, ‖X i j‖^2

lemma frob_col (X : Matrix (Fin n) (Fin n) ℂ) : frob X = ∑ j, colSq X j := sum_comm

private lemma norm_two (z : ℂ) : ‖z‖^2 = z.re^2+z.im^2 := by rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]

/-- A complex linear form in a list. -/
lemma linear_second {N : ℕ} (a : Fin N → ℂ) :
    ∫ x, ‖∑ i, (coord d p i x : ℂ)*a i‖^2 ∂bitLaw (Fin N) p = bitVar d p*∑ i, ‖a i‖^2 := by
  have e (x : Fin N → Bool) : ‖∑ i, (coord d p i x : ℂ)*a i‖^2 =
      lin d p (fun i => (a i).re) x^2+lin d p (fun i => (a i).im) x^2 := by
    simp [norm_two, lin, Complex.re_sum, Complex.im_sum]
  mean_simp [e, lin_second]
  simp only [norm_two, sum_add_distrib]; ring

/-- The entries of the matrix as one list. -/
lemma list_law : MeasurePreserving (fun (A : Sample n) (k : Fin (n*n)) => A (finProdFinEquiv.symm k).1
    (finProdFinEquiv.symm k).2) (bernoulliMatrix n p) (bitLaw (Fin (n*n)) p) :=
  MicroLaw.Replace.Decor.uncurry_law _ finProdFinEquiv.symm

/-- **The linear part.** The mean of ‖KZs‖² is v ‖K‖² ‖s‖². -/
theorem apply_second (K : Matrix (Fin n) (Fin n) ℂ) (s : Fin n → ℂ) :
    ∫ A, ∑ g, ‖(K *ᵥ noise d p A *ᵥ s) g‖^2 ∂bernoulliMatrix n p = bitVar d p*(frob K*∑ a, ‖s a‖^2) := by
  let e := finProdFinEquiv (m := n) (n := n)
  have one (g : Fin n) : ∫ A, ‖(K *ᵥ noise d p A *ᵥ s) g‖^2 ∂bernoulliMatrix n p =
      bitVar d p*∑ i, ∑ a, ‖K g i*s a‖^2 := by
    have h := linear_second d p fun k => K g (e.symm k).1*s (e.symm k).2
    rw [e.symm.sum_comp fun q : Fin n × Fin n => ‖K g q.1*s q.2‖^2, Fintype.sum_prod_type] at h
    rw [← h, ← (list_law p).map_eq, integral_map (list_law p).measurable.aemeasurable
      (measurable_of_finite _).aestronglyMeasurable]
    refine congrArg _ (funext fun A => ?_)
    congr 2
    refine Eq.trans ?_ (e.symm.sum_comp fun q : Fin n × Fin n =>
      (centerBit d p (A q.1 q.2) : ℂ)*(K g q.1*s q.2)).symm
    simp only [mulVec, dotProduct, noise, of_apply, mul_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => by ring
  mean_simp [one]
  simp only [frob, ← mul_sum, norm_mul, mul_pow, sum_mul]

end SparseEdge.Giant
