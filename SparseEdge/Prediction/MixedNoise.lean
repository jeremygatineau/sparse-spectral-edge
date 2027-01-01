module

public import SparseEdge.Prediction.MixedLaw

@[expose] public section


/-! # One Gaussian matrix for copies with given correlations

The copies G_i = Σ_k a_ik G_k of independent Gaussian matrices are blocks of one larger Gaussian matrix N̂, multiplied by
rotations. For a unit vector b in ℝ^K the matrix

    U_b = (1 - bbᵀ   b)
          (  -bᵀ     0)

is orthogonal with last column (b,0) (`rowTurn`). The count is invariant under U_b, so the count of U_i (R ⊕ Δ_q) + √T N̂
is that of (R ⊕ Δ_q) + √T U_i*N̂. As R → ∞ it tends to the count of Δ_q + √T G_i (`rowTurned_mean`). So `mixedMean` is a
limit of means with one noise. -/
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ComplexConjugate
noncomputable section
namespace SparseEdge.Prediction
open Bulk.EdgeMixed (space distLaw)
open Resolvent MicroLaw Pencil

variable {ι K I n : Type} [DecidableEq K] [DecidableEq n]

/-! ### The rotations -/

/-- The column b of multiples of the identity. -/
def rowBlock (n : Type) [DecidableEq n] (b : K → ℝ) : Matrix (K × n) n ℂ :=
  of fun p y => if p.2 = y then (b p.1:ℂ) else 0

variable [Fintype K] [Fintype n]

/-- The rotation with the last column (b,0). -/
def rowTurn (n : Type) [DecidableEq n] [Fintype n] (b : K → ℝ) : Matrix ((K × n) ⊕ n) ((K × n) ⊕ n) ℂ :=
  fromBlocks (1-rowBlock n b*(rowBlock n b)ᴴ) (rowBlock n b) (-(rowBlock n b)ᴴ) 0

omit [DecidableEq K] in
lemma rowBlock_mul (b : K → ℝ) (Y : Matrix (K × n) n ℂ) :
    (rowBlock n b)ᴴ*Y = of fun x y => ∑ k, (b k:ℂ)*Y (k, x) y := by
  ext x y
  simp [rowBlock, Matrix.mul_apply, conjTranspose_apply, apply_ite, Fintype.sum_prod_type]

omit [DecidableEq K] in
lemma rowBlock_pair (b c : K → ℝ) : (rowBlock n b)ᴴ*rowBlock n c = ((∑ k, b k*c k : ℝ):ℂ) • 1 := by
  rw [rowBlock_mul]
  ext x y
  by_cases h : x = y <;> simp [rowBlock, h]

omit [Fintype K] in
lemma rowTurn_conj (b : K → ℝ) : (rowTurn n b).map conj = rowTurn n b := by
  have p : (rowBlock n b).map conj = rowBlock n b := by
    ext x y; by_cases h : x.2 = y <;> simp [rowBlock, h]
  have p' : (rowBlock n b)ᴴ.map conj = (rowBlock n b)ᴴ := by
    ext x y; by_cases h : y.2 = x <;> simp [rowBlock, h]
  have m : (1-rowBlock n b*(rowBlock n b)ᴴ).map conj = 1-rowBlock n b*(rowBlock n b)ᴴ := by
    rw [Matrix.map_sub _ (fun x y => map_sub conj x y), Matrix.map_mul, p, p']
    congr 1; exact Matrix.map_one _ (map_zero _) (map_one _)
  have q : (-(rowBlock n b)ᴴ).map conj = -(rowBlock n b)ᴴ := by
    conv_rhs => rw [← p']
    ext x y; simp
  rw [rowTurn, fromBlocks_map, m, p, q, Matrix.map_zero _ (map_zero _)]

lemma rowTurn_unitary {b : K → ℝ} (h : ∑ k, b k*b k = 1) : (rowTurn n b)ᴴ*rowTurn n b = 1 := by
  have p : (rowBlock n b)ᴴ*rowBlock n b = 1 := by rw [rowBlock_pair, h, Complex.ofReal_one, one_smul]
  have q (X : Matrix n (K × n) ℂ) : (rowBlock n b)ᴴ*(rowBlock n b*X) = X := by rw [← Matrix.mul_assoc, p, Matrix.one_mul]
  rw [rowTurn, fromBlocks_conjTranspose, fromBlocks_multiply, ← fromBlocks_one]
  simp [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, p, q]

/-- The scalar products of the last columns are the correlations. -/
lemma rowTurn_block (b c : K → ℝ) :
    ((rowTurn n b)ᴴ*rowTurn n c).toBlocks₂₂ = ((∑ k, b k*c k : ℝ):ℂ) • 1 := by
  rw [rowTurn, rowTurn, fromBlocks_conjTranspose, fromBlocks_multiply, toBlocks_fromBlocks₂₂, rowBlock_pair]
  simp

/-! ### The noise -/

/-- The independent noises as coordinates of the large Gaussian matrix. -/
def lastColumn (N : Noise) (g : ((K × n) ⊕ n) × ((K × n) ⊕ n) × Fin N.c → ℝ) (k : K) : n × n × Fin N.c → ℝ :=
  fun p => g (.inl (k, p.1), .inr p.2.1, p.2.2)

private def columnSplit (c : Type) : (K × (n × n × c)) ⊕ ((n × n × c) ⊕ (((K × n) ⊕ n) × (K × n) × c)) ≃
    ((K × n) ⊕ n) × ((K × n) ⊕ n) × c where
  toFun := Sum.elim (fun p => (.inl (p.1, p.2.1), .inr p.2.2.1, p.2.2.2))
    (Sum.elim (fun p => (.inr p.1, .inr p.2.1, p.2.2)) fun p => (p.1, .inl p.2.1, p.2.2))
  invFun := fun
    | (.inl (k, x), .inr y, a) => .inl (k, x, y, a)
    | (.inr x, .inr y, a) => .inr (.inl (x, y, a))
    | (p, .inl q, a) => .inr (.inr (p, q, a))
  left_inv := by rintro (⟨k, x, y, a⟩ | ⟨x, y, a⟩ | ⟨p | p, q, a⟩) <;> rfl
  right_inv := by rintro ⟨p | p, q | q, a⟩ <;> rfl

omit [DecidableEq K] [DecidableEq n] in
lemma lastColumn_law (N : Noise) : MeasurePreserving (lastColumn (K := K) (n := n) N) (std _)
    (Measure.pi fun _ => std (n × n × Fin N.c)) := by
  have c : MeasurePreserving (MeasurableEquiv.curry K (n × n × Fin N.c) ℝ) (std _)
      (Measure.pi fun _ => std (n × n × Fin N.c)) := by
    refine ⟨MeasurableEquiv.measurable _, ?_⟩
    simpa only [Measure.infinitePi_eq_pi] using
      Measure.infinitePi_map_curry fun _ : K => fun _ : n × n × Fin N.c => gaussianReal 0 1
  exact c.comp (measurePreserving_fst.comp (std_split (columnSplit (K := K) (n := n) (Fin N.c))))

/-- The block of the rotated noise is the copy. -/
lemma rowTurn_noise {m : ℕ} (N : Noise) (a : ι → K → ℝ) (i : ι)
    (g : ((K × Fin m) ⊕ Fin m) × ((K × Fin m) ⊕ Fin m) × Fin N.c → ℝ) :
    ((rowTurn (Fin m) (a i))ᴴ*N.mat g).toBlocks₂₂ = N.mat (mixed a i (lastColumn N g)) := by
  rw [← fromBlocks_toBlocks (N.mat g), rowTurn, fromBlocks_conjTranspose, fromBlocks_multiply, toBlocks_fromBlocks₂₂,
    rowBlock_mul]
  ext x y
  simp only [conjTranspose_zero, Matrix.zero_mul, add_zero, of_apply, toBlocks₁₂, Noise.mat, mixed, lastColumn,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-! ### The large family -/

/-- The family U_i (R ⊕ Δ_q). -/
def rowTurned (a : ι → K → ℝ) (R : ℝ) (Δ : I → Matrix n n ℂ) (q : ι × I) : Matrix ((K × n) ⊕ n) ((K × n) ⊕ n) ℂ :=
  rowTurn n (a q.1)*fromBlocks ((R:ℂ) • 1) 0 0 (Δ q.2)

/-- **Correlated copies from one noise.** The mean for the copies is the limit of the means of the large family. -/
theorem rowTurned_mean {m : ℕ} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I] {a : ι → K → ℝ}
    (ha : ∀ i, rowCorr a i i = 1) (N : Noise) {κ : I → ℝ} (hκ : ∀ q, 0 < κ q) {F : (ι × I → ℝ) → ℝ} (hF : Continuous F)
    (hs : HasCompactSupport F) (T : ℝ) (Δ : I → Matrix (Fin m) (Fin m) ℂ) :
    Tendsto (fun R => pencilMean N (fun q : ι × I => κ q.2) F T (rowTurned a R Δ)) atTop
      (𝓝 (mixedMean N κ F T a Δ)) := by
  obtain ⟨A, hA⟩ := hF.bounded_above_of_compact_support hs
  have c : Continuous fun g : K → space N m => F fun q : ι × I => reg (κ q.2) (Δ q.2+√T • N.mat (mixed a q.1 g)) := by
    refine hF.comp (continuous_pi fun q => (reg_continuous (hκ q.2)).comp (continuous_const.add
      (Continuous.const_smul ?_ √T)))
    refine continuous_matrix fun x y => ?_
    simp only [Noise.mat, of_apply, mixed]
    fun_prop
  have limit : mixedMean N κ F T a Δ = ∫ g, F (fun q : ι × I => reg (κ q.2) (Δ q.2+
      (√T • ((rowTurn (Fin m) (a q.1))ᴴ*N.mat g)).toBlocks₂₂))
        ∂(std (((K × Fin m) ⊕ Fin m) × ((K × Fin m) ⊕ Fin m) × Fin N.c)) := by
    have law : MeasurePreserving (lastColumn N) (std _) (partsLaw N K m) := lastColumn_law N
    rw [mixedMean, ← law.map_eq, integral_map law.measurable.aemeasurable c.aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun g => congrArg F (funext fun q => congrArg (reg (κ q.2)) ?_))
    rw [← rowTurn_noise]; rfl
  rw [limit]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => A)
    (.of_forall fun R => (test_continuous (fun q : ι × I => hκ q.2) hF T _).aestronglyMeasurable)
    (.of_forall fun R => .of_forall fun g => hA _) (integrable_const _) (.of_forall fun g => ?_)
  refine (hF.tendsto _).comp (tendsto_pi_nhds.2 fun q => ?_)
  have u := rowTurn_unitary (n := Fin m) (ha q.1)
  have e (R : ℝ) : reg (κ q.2) (rowTurned a R Δ q+√T • N.mat g)
      = reg (κ q.2) (fromBlocks ((R:ℂ) • 1) 0 0 (Δ q.2)+√T • ((rowTurn (Fin m) (a q.1))ᴴ*N.mat g)) := by
    rw [← reg_unitary (hκ q.2) u (fromBlocks _ _ _ _+_), rowTurned, Matrix.mul_add, Matrix.mul_smul,
      ← Matrix.mul_assoc (rowTurn _ _), mul_eq_one_comm.1 u, Matrix.one_mul]
  simp only [e]
  refine reg_fill (hκ q.2) (U := fun R : ℝ => ((R⁻¹ : ℝ):ℂ) • 1) ?_ ?_ tendsto_const_nhds _
  · filter_upwards [eventually_gt_atTop 0] with R hR
    rw [smul_mul_smul_comm, ← Complex.ofReal_mul, mul_inv_cancel₀ hR.ne']; simp
  · have := (Complex.continuous_ofReal.tendsto _).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
    simpa using this.smul_const (1 : Matrix (K × Fin m) (K × Fin m) ℂ)

end SparseEdge.Prediction
