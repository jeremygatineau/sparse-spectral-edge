module

public import SparseEdge.Matrix.Entries
public import SparseEdge.Matrix.Lists
public import SparseEdge.Resolvent.Vertex
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The two inputs of a vertex, given the rest of the matrix

Let `A` be the matrix of edges on `n+1` vertices and `k` a vertex. The edges at `k` (`edgesAt`) form a list
of independent bits, and this list is independent of the edges between the others (`cutBits k A`) (`edge_split`). Given
the others, the inputs

  `V = lowerInput = η + ∑ Aⱼₖ Im Dⱼⱼ/d`,  `U = upperInput = η + ∑ Aₖⱼ Im D'ⱼⱼ/d`

are weighted sums of disjoint parts of the list, where `D`, `D'` are the two diagonal blocks of the
resolvent of the others. Both have the same mean `B = common`. Hence `E V = E B`, `E UV = E B²`,
`E UV² = E BV²` and `E V² = E B² + p(1-p) E∑wⱼ²` (`lower_first`, `upper_mul`, `lower_second`). Transposition
of the matrix exchanges `U` and `V` (`inputs_exchange`).

The Schur complement at `k` is `approx z U V` up to the loop and a quadratic form without diagonal in the
edges at `k`. `loss` is the sum of the errors of the four entries, and `loss_mean` bounds its mean. -/
noncomputable section
open Matrix Finset MeasureTheory ProbabilityTheory Function
open scoped NNReal ComplexConjugate
namespace SparseEdge.Green
open SingularValues Resolvent

variable {n : ℕ} {η : ℝ} {d : ℝ≥0}

/-! ### The edges at a vertex -/

/-- The edges into `k` on the first copy of the other vertices and the edges out of `k` on the second copy. -/
def edgesAt (k : Fin (n+1)) (A : Sample (n+1)) : Copy n → Bool :=
  Sum.elim (fun i => A (k.succAbove i) k) (fun i => A k (k.succAbove i))

/-- The edges at `k` are independent of the others. -/
theorem edge_split (p : unitInterval) (k : Fin (n+1)) : MeasurePreserving (fun A => (cutBits k A, edgesAt k A))
    (bernoulliMatrix (n+1) p) ((bernoulliMatrix n p).prod (bitLaw (Copy n) p)) := by
  have join := (measurePreserving_sumPiEquivProdPi_symm fun _ : Copy n => bernoulliMeasure true false p).comp
    ((MeasurePreserving.id (bitLaw (Fin n) p)).prod
      (measurePreserving_snd (μ := bernoulliMeasure true false p) (ν := bitLaw (Fin n) p)))
  exact ((MeasurePreserving.id _).prod join).comp (vertex_split k p)

/-- Average over the edges at `k` first. -/
theorem split_mean (k : Fin (n+1)) (F : Sample n → (Copy n → Bool) → ℝ) :
    ∫ A, F (cutBits k A) (edgesAt k A) ∂matrixLaw d (n+1) =
      ∫ A, ∫ x, F (cutBits k A) x ∂bitLaw (Copy n) (edgeProb d (n+1)) ∂matrixLaw d (n+1) := by
  have h := edge_split (edgeProb d (n+1)) k
  have h' := measurePreserving_fst.comp h
  have a := integral_map (μ := matrixLaw d (n+1)) h.measurable.aemeasurable
    (f := fun q => F q.1 q.2) (measurable_of_finite _).aestronglyMeasurable
  have b := integral_map (μ := matrixLaw d (n+1)) h'.measurable.aemeasurable
    (f := fun b => ∫ x, F b x ∂bitLaw (Copy n) (edgeProb d (n+1))) (measurable_of_finite _).aestronglyMeasurable
  rw [h.map_eq, integral_prod _ .of_finite] at a
  rw [h'.map_eq] at b
  exact a.symm.trans b

/-! ### The inputs -/

/-- The weights of the edges into a new vertex: diagonal entries of the resolvent of the other vertices. -/
def inWeight (d : ℝ≥0) (z : ℂ) (η : ℝ) (b : Sample n) : Copy n → ℝ :=
  Sum.elim (fun j => imagDiag η (shifted d z b) j/d) fun _ => 0

/-- The weights of the edges out of a new vertex. They come from the second copy of the vertices. -/
def outWeight (d : ℝ≥0) (z : ℂ) (η : ℝ) (b : Sample n) : Copy n → ℝ :=
  Sum.elim (fun _ => 0) fun j => (res η (shifted d z b) (.inr j) (.inr j)).im/d

/-- The input `U` of the edges out of `k`. -/
def upperInput (k : Fin (n+1)) (d : ℝ≥0) (z : ℂ) (η : ℝ) (A : Sample (n+1)) : ℝ :=
  weighted η (outWeight d z η (cutBits k A)) (edgesAt k A)

/-- The input `V` of the edges into `k`. -/
def lowerInput (k : Fin (n+1)) (d : ℝ≥0) (z : ℂ) (η : ℝ) (A : Sample (n+1)) : ℝ :=
  weighted η (inWeight d z η (cutBits k A)) (edgesAt k A)

/-- The mean of both inputs, given the other edges. -/
def common (k : Fin (n+1)) (d : ℝ≥0) (z : ℂ) (η : ℝ) (A : Sample (n+1)) : ℝ :=
  η+edgeProb d (n+1)*∑ j, inWeight d z η (cutBits k A) j

variable {k : Fin (n+1)} {z : ℂ} {A : Sample (n+1)}

/-- The input of the edges out of `k`, without the edges that have weight zero. -/
lemma upper_eq : upperInput k d z η A = η+∑ j, if A k (k.succAbove j) then
    (res η (shifted d z (cutBits k A)) (.inr j) (.inr j)).im/d else 0 := by
  have h (w : Fin n → ℝ) (x : Copy n → Bool) :
      weighted η (Sum.elim (fun _ => 0) w) x = η+∑ j, if x (.inr j) then w j else 0 := by
    simp [weighted, Fintype.sum_sum_type]
  exact h _ _

/-- The input of the edges into `k`, without the edges that have weight zero. -/
lemma lower_eq : lowerInput k d z η A = η+∑ j, if A (k.succAbove j) k then
    imagDiag η (shifted d z (cutBits k A)) j/d else 0 := by
  have h (w : Fin n → ℝ) (x : Copy n → Bool) :
      weighted η (Sum.elim w fun _ => 0) x = η+∑ j, if x (.inl j) then w j else 0 := by
    simp [weighted, Fintype.sum_sum_type]
  exact h _ _

lemma weight_nonneg (he : 0 < η) (b : Sample n) (j : Copy n) :
    0 ≤ inWeight d z η b j ∧ 0 ≤ outWeight d z η b j := by
  rcases j with j | j
  · exact ⟨div_nonneg (diagonal_pos (herm_isHermitian _) he (.inl j)).le d.2, le_rfl⟩
  · exact ⟨le_rfl, div_nonneg (diagonal_pos (herm_isHermitian _) he (.inr j)).le d.2⟩

/-- Both inputs are at least `η`. -/
lemma input_pos (he : 0 < η) : η ≤ upperInput k d z η A ∧ η ≤ lowerInput k d z η A := by
  constructor <;> refine le_add_of_nonneg_right (sum_nonneg fun j _ => ?_) <;> split_ifs
  exacts [(weight_nonneg he _ j).2, le_rfl, (weight_nonneg he _ j).1, le_rfl]

/-- `E V φ(B) = E B φ(B)` for `φ = 1`. -/
lemma lower_first : ∫ A, lowerInput k d z η A ∂matrixLaw d (n+1) = ∫ A, common k d z η A ∂matrixLaw d (n+1) :=
  (split_mean k fun b x => weighted η (inWeight d z η b) x).trans
    (integral_congr_ae (ae_of_all _ fun _ => (weighted_moments _ _ _).first))

/-- `E V² = E B² + p(1-p) E ∑ wⱼ²`. -/
lemma lower_second : ∫ A, lowerInput k d z η A^2 ∂matrixLaw d (n+1) = ∫ A, common k d z η A^2 ∂matrixLaw d (n+1)+
    (edgeProb d (n+1) : ℝ)*(1-edgeProb d (n+1))*∫ A, ∑ j, inWeight d z η (cutBits k A) j^2 ∂matrixLaw d (n+1) := by
  rw [← integral_const_mul, ← FiniteMean.add]
  exact (split_mean k fun b x => weighted η (inWeight d z η b) x^2).trans
    (integral_congr_ae (ae_of_all _ fun _ => (weighted_moments _ _ _).second))

/-- Next to a function of `V` the factor `U` can be replaced by its mean `B`. -/
lemma upper_mul (he : 0 < η) (f : ℝ → ℝ) : ∫ A, upperInput k d z η A*f (lowerInput k d z η A) ∂matrixLaw d (n+1) =
    ∫ A, common k d z η A*f (lowerInput k d z η A) ∂matrixLaw d (n+1) := by
  refine (split_mean k fun b x => weighted η (outWeight d z η b) x*f (weighted η (inWeight d z η b) x)).trans
    (Eq.trans (integral_congr_ae (ae_of_all _ fun A => ?_)) (split_mean k fun b x =>
      (η+edgeProb d (n+1)*∑ j, inWeight d z η b j)*f (weighted η (inWeight d z η b) x)).symm)
  have e : ∑ j, outWeight d z η (cutBits k A) j = ∑ j, inWeight d z η (cutBits k A) j := by
    have e := (reg_diag' he (shifted d z (cutBits k A))).symm.trans (reg_diag he _)
    simp [outWeight, inWeight, Fintype.sum_sum_type, ← sum_div, mul_left_cancel₀ he.ne' e]
  dsimp only
  rw [integral_const_mul, ← e]
  refine weighted_indep fun i hi x => ?_
  rcases i with i | i
  · exact absurd rfl hi
  · simp [weighted_update, inWeight]

/-- `E UV = E B²`. -/
lemma upper_lower (he : 0 < η) : ∫ A, upperInput k d z η A*lowerInput k d z η A ∂matrixLaw d (n+1) =
    ∫ A, common k d z η A^2 ∂matrixLaw d (n+1) := by
  refine (upper_mul he fun x => x).trans ((split_mean k fun b x =>
    (η+edgeProb d (n+1)*∑ j, inWeight d z η b j)*weighted η (inWeight d z η b) x).trans
      (integral_congr_ae (ae_of_all _ fun A => ?_)))
  dsimp only
  rw [integral_const_mul, (weighted_moments _ _ _).first, ← sq]
  rfl

/-- Transposition of the matrix exchanges the two inputs. -/
theorem inputs_exchange (f : ℝ → ℝ) :
    ∫ A, f (upperInput k d z η A) ∂matrixLaw d (n+1) = ∫ A, f (lowerInput k d z η A) ∂matrixLaw d (n+1) := by
  have diag (Q : Matrix (Fin n) (Fin n) ℂ) (j) :
      imagDiag η Qᵀ j = (res η Q (.inr j) (.inr j)).im := by
    have e : shift (herm Qᵀ) η = (shift (herm Q) η)ᵀ.submatrix (Equiv.sumComm _ _) (Equiv.sumComm _ _) := by
      ext (i | i) (j | j) <;> simp [shift, herm, Matrix.one_apply, eq_comm]
    rw [imagDiag, res, G, e, inv_submatrix_equiv, ← transpose_nonsing_inv]
    rfl
  let flip (A : Sample (n+1)) := fun i j => A j i
  have e (A) : upperInput k d z η A = lowerInput k d z η (flip A) := by
    have t : shifted d z (cutBits k (flip A)) = (shifted d z (cutBits k A))ᵀ := by
      ext i j
      simp only [shifted, cutBits, flip, of_apply, transpose_apply, eq_comm]
    simp only [upper_eq, lower_eq, t, diag]; rfl
  have law : (matrixLaw d (n+1)).map flip = matrixLaw d (n+1) := entries_exchange _ (Equiv.prodComm _ _)
  simp only [e]
  rw [← integral_map (f := fun A => f (lowerInput k d z η A)) (measurable_of_finite flip).aemeasurable
    (measurable_of_finite _).aestronglyMeasurable, law]

/-! ### The Schur complement in terms of the inputs -/

/-- The total error of the entries of the Schur complement at `k`, if it is replaced by `approx z U V`. -/
def loss (k : Fin (n+1)) (d : ℝ≥0) (z : ℂ) (η : ℝ) (A : Sample (n+1)) : ℝ :=
  ∑ i, ∑ j, ‖(schur k (shifted d z A) η-approx z (upperInput k d z η A) (lowerInput k d z η A)) i j‖

/-- The copy of the vertices that is linked to the first (`p = 0`) or second coordinate of `k`. -/
def side (p : Fin 2) : Copy n → ℂ := Sum.elim (fun _ => ![0, 1] p) fun _ => ![1, 0] p

/-- The coefficients of the discarded quadratic forms. -/
def offDiagonal (d : ℝ≥0) (z : ℂ) (η : ℝ) (b : Sample n) (p q : Fin 2) (i j : Copy n) : ℂ :=
  if i = j then 0 else side p i*side q j*res η (shifted d z b) i j/d

/-- The errors are the loop and four quadratic forms without diagonal. -/
lemma schur_entry (hd : 0 < (d:ℝ)) (he : 0 < η) (p q : Fin 2) :
    (schur k (shifted d z A) η-approx z (upperInput k d z η A) (lowerInput k d z η A)) p q =
      ((if p = q then 0 else (if A k k then 1 else 0)/√d : ℝ) : ℂ)-
        ∑ i, ∑ j, if edgesAt k A i then if edgesAt k A j then offDiagonal d z η (cutBits k A) p q i j else 0
          else 0 := by
  set D := res η (shifted d z (cutBits k A))
  set x := edgesAt k A
  have link (p : Fin 2) (i : Copy n) : incident k (shifted d z A) i p = (if x i then side p i/√d else 0) ∧
      (incident k (shifted d z A))ᴴ p i = if x i then side p i/√d else 0 := by
    rcases i with i | i <;> fin_cases p <;> constructor <;>
      simp [incident, herm, root, keep, shifted, side, x, edgesAt, Fin.succAbove_ne,
        (Fin.succAbove_ne _ _).symm, ite_div] <;> split_ifs <;> simp
  have sq : ((√d:ℝ):ℂ)*((√d:ℝ):ℂ) = d := by exact_mod_cast Real.mul_self_sqrt hd.le
  have term (i j : Copy n) : (if x i then side p i/√d else 0)*D i j*(if x j then side q j/√d else 0) =
      (if x i then if x j then offDiagonal d z η (cutBits k A) p q i j else 0 else 0)+
        if j = i then if x i then side p i*side q i*D i i/d else 0 else 0 := by
    by_cases h : i = j
    · subst h; by_cases hi : x i <;> simp [hi, offDiagonal, ← sq]; ring
    · by_cases hi : x i <;> by_cases hj : x j <;> simp [hi, hj, h, Ne.symm h, offDiagonal, ← sq]; ring
  have form : (schur k (shifted d z A) η) p q = shift (corner k (shifted d z A)) η p q-
      ((∑ i, ∑ j, if x i then if x j then offDiagonal d z η (cutBits k A) p q i j else 0 else 0)+
        ∑ i, if x i then side p i*side q i*D i i/d else 0) := by
    rw [← sum_add_distrib, schur, deleted_shifted]
    simp only [Matrix.sub_apply, Matrix.mul_apply, link, sum_mul]
    rw [sum_comm]
    simp only [D, term, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  have im (j : Copy n) : D j j = ((D j j).im:ℂ)*Complex.I := res_diag he _ j
  have diag : ∑ i, (if x i then side p i*side q i*D i i/d else 0) =
      if p = q then ((![upperInput k d z η A, lowerInput k d z η A] p-η : ℝ) : ℂ)*Complex.I else 0 := by
    rw [Fintype.sum_sum_type]
    fin_cases p <;> fin_cases q <;> simp [side, upper_eq, lower_eq, sum_mul, apply_ite Complex.ofReal]
    all_goals refine sum_congr rfl fun j _ => ?_
    · rw [im (.inr j)]
      by_cases h : A k (k.succAbove j) = true <;> simp [x, edgesAt, h, D, div_mul_eq_mul_div]
    · rw [im (.inl j)]
      by_cases h : A (k.succAbove j) k = true <;> simp [x, edgesAt, h, D, div_mul_eq_mul_div]
      rfl
  rw [Matrix.sub_apply, form, diag]
  generalize ∑ i, ∑ j, (if x i then if x j then offDiagonal d z η (cutBits k A) p q i j else 0 else 0) = S
  fin_cases p <;> fin_cases q <;> simp [approx, shift, corner, shifted]
  all_goals ring

/-- The mean total error of the Schur complement. The parameter `t` balances the second moments. -/
theorem loss_mean (hd : 0 < (d:ℝ)) (he : 0 < η) {t : ℝ} (ht : 0 < t) :
    ∫ A, loss k d z η A ∂matrixLaw d (n+1) ≤ 2*√d/((n:ℝ)+1)+4*(2*(3+2*(d:ℝ))^2/(((n:ℝ)+1)*η^2)/t+t) := by
  have hN : 0 < (n:ℝ)+1 := by positivity
  have p0 := (edgeProb d (n+1)).2.1
  have hp : (edgeProb d (n+1) : ℝ) ≤ d/((n:ℝ)+1) := by simp [edgeProb]
  let S (p q : Fin 2) (b : Sample n) (x : Copy n → Bool) : ℂ :=
    ∑ i, ∑ j, if x i then if x j then offDiagonal d z η b p q i j else 0 else 0
  have frob (b : Sample n) (p q) : ∑ i, ∑ j, ‖offDiagonal d z η b p q i j‖^2 ≤ 2*((n:ℝ)+1)/(d*η)^2 := by
    set H := herm (shifted d z b)
    have h := herm_isHermitian (shifted d z b)
    have entry (i j) : ‖offDiagonal d z η b p q i j‖^2 ≤ ‖G H η i j‖^2/(d:ℝ)^2 := by
      rw [← div_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      unfold offDiagonal
      split_ifs
      · simp only [norm_zero]; positivity
      · rcases i with i | i <;> rcases j with j | j <;> fin_cases p <;> fin_cases q <;>
          simp [side, H, res] <;> positivity
    have tr : (G H η).trace.im ≤ 2*(n+1)/η := by
      rw [trace, Complex.im_sum]
      refine (sum_le_card_nsmul _ _ (1/η) fun i _ => (Complex.im_le_norm _).trans (entry_bound h he i i)).trans ?_
      rw [card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc, mul_one]
      gcongr
      push_cast; linarith
    refine (sum_le_sum fun i _ => sum_le_sum fun j _ => entry i j).trans ?_
    simp only [← sum_div]
    rw [div_le_div_iff₀ (by positivity) (by positivity), sum_comm]
    rw [← frobenius h he, le_div_iff₀ he] at tr
    linear_combination (d:ℝ)^2*tr
  have form (p q) : ∫ A, ‖S p q (cutBits k A) (edgesAt k A)‖ ∂matrixLaw d (n+1) ≤
      2*(3+2*(d:ℝ))^2/(((n:ℝ)+1)*η^2)/t+t := by
    rw [split_mean k fun b x => ‖S p q b x‖]
    refine (FiniteMean.mono fun A => ?_).trans_eq (FiniteMean.const _)
    integrate fun x => (show ‖S p q (cutBits k A) x‖ ≤ ‖S p q (cutBits k A) x‖^2/t+t by
      rw [← sub_le_iff_le_add, le_div_iff₀ ht]
      nlinarith [sq_nonneg (‖S p q (cutBits k A) x‖-t), norm_nonneg (S p q (cutBits k A) x)])
    gcongr
    refine (form_bound fun i => by simp [offDiagonal]).trans ?_
    have mass : (3+Fintype.card (Copy n)*(edgeProb d (n+1) : ℝ))*edgeProb d (n+1) ≤ (3+2*d)*(d/((n:ℝ)+1)) := by
      have : (Fintype.card (Copy n) : ℝ)*(edgeProb d (n+1) : ℝ) ≤ 2*d := by
        rw [le_div_iff₀ hN] at hp
        rw [Fintype.card_sum, Fintype.card_fin]
        push_cast
        linarith
      gcongr
    grw [mass, frob]
    exact le_of_eq (by field_simp)
  have loop : (∫ A : Sample (n+1), (if A k k then 1 else 0) ∂matrixLaw d (n+1))/√d ≤ √d/((n:ℝ)+1) := by
    have e : ∫ A : Sample (n+1), (if A k k then (1:ℝ) else 0) ∂matrixLaw d (n+1) = edgeProb d (n+1) := by
      have a := integral_comp_eval (μ := fun _ : Fin (n+1) => bitLaw (Fin (n+1)) (edgeProb d (n+1))) (i := k)
        (f := fun r => if r k then (1:ℝ) else 0) (measurable_of_finite _).aestronglyMeasurable
      have b := integral_comp_eval (μ := fun _ : Fin (n+1) => bernoulliMeasure true false (edgeProb d (n+1))) (i := k)
        (f := fun b : Bool => if b then (1:ℝ) else 0) (measurable_of_finite _).aestronglyMeasurable
      exact a.trans (b.trans (by simp [integral_bernoulliMeasure]))
    rw [e, div_le_iff₀ (by positivity), div_mul_eq_mul_div, Real.mul_self_sqrt hd.le]
    exact hp
  have pt (A) : loss k d z η A ≤ 2*((if A k k then 1 else 0)/√d)+∑ p, ∑ q, ‖S p q (cutBits k A) (edgesAt k A)‖ := by
    have l : 0 ≤ (if A k k then (1:ℝ) else 0)/√d := by positivity
    refine (sum_le_sum fun p _ => sum_le_sum fun q _ =>
      (congrArg norm (schur_entry hd he p q)).trans_le (norm_sub_le _ _)).trans_eq ?_
    simp only [Complex.norm_real, Real.norm_eq_abs, Fin.sum_univ_two, apply_ite abs, abs_zero, abs_of_nonneg l]
    simp [S]
    ring
  integrate pt
  grw [loop, sum_le_sum fun p _ => sum_le_sum fun q _ => form p q]
  exact le_of_eq (by simp; ring)

end SparseEdge.Green
