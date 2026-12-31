module

public import SparseEdge.Gauss.Block
public import SparseEdge.Gauss.Moment

@[expose] public section


/-! # Second moments of the Gaussian noise

A family of random variables is `White` if it is orthonormal in L². Then E B(Σξᵢvᵢ, Σξᵢvᵢ) = Σ B(vᵢ,vᵢ) for every
bilinear form B (`White.bilin`). The coordinates of a standard vector are white, and so are the products of the
coordinates of two of them. This gives the expectation of a quadratic form of a Gaussian matrix. A rank-one matrix yx
with independent Gaussian factors has the same expectation, for real and for circular complex noise (`rank_quad`).
Here the field `iso` of `Noise` is used. `gram_rows` is the mean of V*V for the added rows V. -/
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.MicroLaw

section white
variable {I I' Ω Ω' : Type*} [Fintype I] [Fintype I'] [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω}
  {ν : Measure Ω'} {E : Type*} [AddCommGroup E] [Module ℝ E]

open Classical in
/-- An orthonormal family in L². -/
def White (μ : Measure Ω) (ξ : I → Ω → ℝ) : Prop := ∀ i j,
  Integrable (fun ω => ξ i ω*ξ j ω) μ ∧ ∫ ω, ξ i ω*ξ j ω ∂μ = if i = j then 1 else 0

/-- **The expectation of a bilinear form along the diagonal.** -/
lemma White.bilin {ξ : I → Ω → ℝ} (h : White μ ξ) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (v : I → E) :
    Integrable (fun ω => B (∑ i, ξ i ω • v i) (∑ i, ξ i ω • v i)) μ ∧
    ∫ ω, B (∑ i, ξ i ω • v i) (∑ i, ξ i ω • v i) ∂μ = ∑ i, B (v i) (v i) := by
  have e : ∀ ω, B (∑ i, ξ i ω • v i) (∑ i, ξ i ω • v i) = ∑ j, ∑ i, ξ i ω*ξ j ω*B (v i) (v j) := fun ω => by
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
  have i := fun i j => (h i j).1.mul_const (B (v i) (v j))
  simp only [e]
  refine ⟨integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => i b a, ?_⟩
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => i b a]
  refine sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => i b a]
  rw [sum_eq_single a (fun b _ hb => by simp [integral_mul_const, (h _ _).2, hb]) (by simp)]
  simp [integral_mul_const, (h _ _).2]

/-- Products of two independent white families. -/
lemma White.prod [SFinite μ] [SFinite ν] {ξ : I → Ω → ℝ} {ζ : I' → Ω' → ℝ} (h : White μ ξ) (h' : White ν ζ) :
    White (μ.prod ν) fun (p : I × I') ω => ξ p.1 ω.1*ζ p.2 ω.2 := fun p q => by
  have e : (fun ω : Ω × Ω' => ξ p.1 ω.1*ζ p.2 ω.2*(ξ q.1 ω.1*ζ q.2 ω.2))
      = fun ω => (ξ p.1 ω.1*ξ q.1 ω.1)*(ζ p.2 ω.2*ζ q.2 ω.2) := by ext; ring
  refine ⟨by rw [e]; exact (h p.1 q.1).1.mul_prod (h' p.2 q.2).1, ?_⟩
  rw [e, integral_prod_mul (fun x => ξ p.1 x*ξ q.1 x) (fun y => ζ p.2 y*ζ q.2 y), (h _ _).2, (h' _ _).2]
  by_cases a : p.1 = q.1 <;> by_cases b : p.2 = q.2 <;> simp [Prod.ext_iff, a, b]

/-- The coordinates of a standard vector have all moments. -/
lemma std_coord (i : I) (p : ℝ≥0∞) (hp : p ≠ ∞) : MemLp (fun g : I → ℝ => g i) p (std I) := by
  lift p to NNReal using hp
  exact (memLp_id_gaussianReal p).comp_measurePreserving (measurePreserving_eval (fun _ : I => gaussianReal 0 1) i)

lemma std_mean (i : I) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ g : I → ℝ, f (g i) ∂(std I) = ∫ x, f x ∂(gaussianReal 0 1) := by
  have mp := measurePreserving_eval (fun _ : I => gaussianReal 0 1) i
  rw [← mp.map_eq, integral_map mp.measurable.aemeasurable hf.aestronglyMeasurable]

/-- The coordinates of a standard vector are white. -/
lemma white_std : White (std I) fun i g => g i := fun p q => by
  refine ⟨(std_coord p 2 (by simp)).integrable_mul (std_coord q 2 (by simp)), ?_⟩
  split_ifs with h
  · subst h
    have v := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id.aemeasurable] at v
    simp only [id, integral_id_gaussianReal, sub_zero] at v
    rw [std_mean p (f := fun x => x*x) (by fun_prop)]
    simpa [sq] using v
  · have i := iIndepFun_pi (μ := fun _ : I => gaussianReal 0 1) (X := fun _ x => x) fun _ => aemeasurable_id
    refine ((i.indepFun h).integral_fun_mul_eq_mul_integral (std_coord p 1 (by simp)).aestronglyMeasurable
      (std_coord q 1 (by simp)).aestronglyMeasurable).trans ?_
    rw [std_mean p (f := fun x => x) (by fun_prop), integral_id_gaussianReal, zero_mul]

/-- A linear function has mean zero. -/
lemma std_lin (L : E →ₗ[ℝ] ℝ) (v : I → E) :
    Integrable (fun g => L (∑ i, g i • v i)) (std I) ∧ ∫ g, L (∑ i, g i • v i) ∂(std I) = 0 := by
  have i := fun i : I => ((std_coord i 1 (by simp)).integrable le_rfl).mul_const (L (v i))
  simp only [map_sum, map_smul, smul_eq_mul]
  refine ⟨integrable_finsetSum _ fun a _ => i a, ?_⟩
  rw [integral_finsetSum _ fun a _ => i a]
  exact sum_eq_zero fun a _ => by
    rw [integral_mul_const, std_mean a (f := fun x => x) (by fun_prop), integral_id_gaussianReal, zero_mul]

/-- The coordinates of two independent standard vectors together. -/
lemma white_pair : White ((std I).prod (std I')) (Sum.elim (fun i ω => ω.1 i) fun i ω => ω.2 i) := by
  have c : ∀ (i : I) (j : I'), Integrable (fun ω : (I → ℝ) × (I' → ℝ) => ω.1 i*ω.2 j) ((std I).prod (std I')) ∧
      ∫ ω, ω.1 i*ω.2 j ∂((std I).prod (std I')) = 0 := fun i j =>
    ⟨((std_coord i 1 (by simp)).integrable le_rfl).mul_prod ((std_coord j 1 (by simp)).integrable le_rfl), by
      rw [integral_prod_mul (fun x : I → ℝ => x i) (fun y : I' → ℝ => y j),
        std_mean i (f := fun x => x) (by fun_prop), integral_id_gaussianReal, zero_mul]⟩
  rintro (i | i) (j | j) <;> simp only [Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ite_false]
  · refine ⟨(white_std i j).1.comp_fst _, ?_⟩
    rw [integral_fun_fst (fun x : I → ℝ => x i*x j), (white_std i j).2]; by_cases h : i = j <;> simp [h]
  · exact c i j
  · simpa only [mul_comm] using c j i
  · refine ⟨(white_std i j).1.comp_snd _, ?_⟩
    rw [integral_fun_snd (fun x : I' → ℝ => x i*x j), (white_std i j).2]; by_cases h : i = j <;> simp [h]

end white

section matrix
variable {ι κ n : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype n] [DecidableEq n]
  (N : Noise)

/-- The noise matrix as a sum over matrix units. -/
lemma mat_basis (g : ι × κ × Fin N.c → ℝ) : N.mat g = ∑ p, g p • single p.1 p.2.1 (N.e p.2.2) := by
  ext i j
  simp only [Noise.mat, of_apply, Matrix.sum_apply, Matrix.smul_apply, single_apply, Fintype.sum_prod_type]
  rw [sum_eq_single i (fun i' _ h => by simp [h]) (by simp),
    sum_eq_single j (fun j' _ h => by simp [h]) (by simp)]
  simp [Complex.real_smul]

/-- The expectation of a quadratic form of the noise. -/
def diagSum (B : Matrix ι κ ℂ →ₗ[ℝ] Matrix ι κ ℂ →ₗ[ℝ] ℝ) : ℝ :=
  ∑ p : ι × κ × Fin N.c, B (single p.1 p.2.1 (N.e p.2.2)) (single p.1 p.2.1 (N.e p.2.2))

/-- The rank-one matrix yx of an added column and row. -/
def rankOne (g : (Unit × n × Fin N.c → ℝ) × (n × Unit × Fin N.c → ℝ)) : Matrix n n ℂ := N.mat g.2*N.mat g.1

/-- **The rank-one matrix has the covariance of the noise.** -/
lemma rank_quad (B : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ →ₗ[ℝ] ℝ) :
    Integrable (fun g => B (rankOne N g) (rankOne N g)) ((std (Unit × n × Fin N.c)).prod (std (n × Unit × Fin N.c))) ∧
    ∫ g, B (rankOne N g) (rankOne N g) ∂((std (Unit × n × Fin N.c)).prod (std (n × Unit × Fin N.c)))
      = diagSum N B := by
  let v : (Unit × n × Fin N.c) × (n × Unit × Fin N.c) → Matrix n n ℂ := fun P =>
    single P.2.1 P.1.2.1 (N.e P.2.2.2*N.e P.1.2.2)
  have b : ∀ g, rankOne N g = ∑ P, (g.1 P.1*g.2 P.2) • v P := fun g => by
    refine .trans ?_ (Fintype.sum_prod_type fun P => (g.1 P.1*g.2 P.2) • v P).symm
    rw [rankOne, mat_basis N g.1, mat_basis N g.2, Matrix.mul_sum]
    refine sum_congr rfl fun p _ => (Matrix.sum_mul _ _ _).trans (sum_congr rfl fun q _ => ?_)
    simp [v]; congr 1; ring
  have w := (white_std.prod white_std).bilin B v
  simp only [← b] at w
  refine ⟨w.1, w.2.trans ?_⟩
  have iso : ∀ i j : n, ∑ a, ∑ b, B (single i j (N.e a*N.e b)) (single i j (N.e a*N.e b))
      = ∑ a, B (single i j (N.e a)) (single i j (N.e a)) := fun i j =>
    N.iso (B.compl₁₂ (Matrix.singleLinearMap ℝ i j) (Matrix.singleLinearMap ℝ i j))
  simp only [diagSum, v, Fintype.sum_prod_type, univ_unique, sum_singleton, ← iso]
  refine (sum_congr rfl fun j _ => ?_).trans sum_comm
  exact sum_comm.trans (sum_congr rfl fun i _ => sum_comm)

/-- The mean of V*V for the added rows V is the unit matrix. -/
lemma gram_rows (T : Matrix (n ⊕ n) (n ⊕ n) ℂ →ₗ[ℝ] ℝ) :
    Integrable (fun g : (Unit × n × Fin N.c → ℝ) × (n × Unit × Fin N.c → ℝ) =>
      T ((rows (N.mat g.1) (N.mat g.2))ᴴ*rows (N.mat g.1) (N.mat g.2))) ((std _).prod (std _)) ∧
    ∫ g : (Unit × n × Fin N.c → ℝ) × (n × Unit × Fin N.c → ℝ),
      T ((rows (N.mat g.1) (N.mat g.2))ᴴ*rows (N.mat g.1) (N.mat g.2)) ∂((std _).prod (std _)) = T 1 := by
  let B : Matrix (Unit ⊕ Unit) (n ⊕ n) ℂ →ₗ[ℝ] Matrix (Unit ⊕ Unit) (n ⊕ n) ℂ →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun a b => T (aᴴ*b)) (fun a a' b => by rw [conjTranspose_add, Matrix.add_mul, map_add])
    (fun t a b => by rw [conjTranspose_smul, star_trivial, Matrix.smul_mul, map_smul])
    (fun a b b' => by rw [Matrix.mul_add, map_add]) (fun t a b => by rw [Matrix.mul_smul, map_smul])
  let v : (Unit × n × Fin N.c) ⊕ (n × Unit × Fin N.c) → Matrix (Unit ⊕ Unit) (n ⊕ n) ℂ :=
    Sum.elim (fun p => rows (single p.1 p.2.1 (N.e p.2.2)) 0) fun p => rows 0 (single p.1 p.2.1 (N.e p.2.2))
  have b : ∀ g : (Unit × n × Fin N.c → ℝ) × (n × Unit × Fin N.c → ℝ), rows (N.mat g.1) (N.mat g.2)
      = ∑ i, Sum.elim (fun i (ω : (Unit × n × Fin N.c → ℝ) × (n × Unit × Fin N.c → ℝ)) => ω.1 i)
        (fun i ω => ω.2 i) i g • v i := fun g => by
    rw [mat_basis N g.1, mat_basis N g.2, Fintype.sum_sum_type]
    ext (i | i) (j | j) <;> simp [rows, v, Matrix.sum_apply, conjTranspose_sum, single_apply]
  have w := white_pair.bilin B v
  simp only [← b] at w
  refine ⟨w.1, w.2.trans ?_⟩
  have o : ∑ i, (v i)ᴴ*v i = 1 := by
    have u : ∑ a, conj (N.e a)*N.e a = 1 := by
      simpa [← Complex.ofReal_pow, ← Complex.ofReal_sum, Complex.conj_mul'] using congrArg ((↑) : ℝ → ℂ) N.unit
    ext (i | i) (j | j) <;> simp [Fintype.sum_sum_type, Matrix.sum_apply, v, rows, fromBlocks_multiply,
      fromBlocks_conjTranspose, Fintype.sum_prod_type]
    all_goals
      by_cases h : i = j
      · subst h
        rw [sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
        simpa [mul_comm] using u
      · rw [one_apply_ne (by simpa using h)]
        refine sum_eq_zero fun k _ => sum_eq_zero fun a _ => single_apply_of_ne _ _ _ _ _ fun q => ?_
        exact h (q.1.symm.trans q.2)
  rw [← o, map_sum]; rfl

end matrix

end SparseEdge.MicroLaw
