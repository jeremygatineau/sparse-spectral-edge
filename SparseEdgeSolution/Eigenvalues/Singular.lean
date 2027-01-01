module

public import SparseEdgeSolution.Eigenvalues.Component
public import SparseEdge.Giant.Comparison

@[expose] public section

/-!
# Small singular values of the graph and of its giant component
-/

noncomputable section
namespace SparseEdge.EigenvalueLimits
open MeasureTheory ProbabilityTheory Filter Topology Matrix SingularValues
open scoped ComplexConjugate NNReal

/-! ### The numbering of the singular values -/

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The singular values are the roots of the sorted eigenvalues of `Mᴴ M`. -/
lemma singularValues_eq (M : Matrix ι ι ℂ) (k : ℕ) : (toEuclideanLin M).singularValues k =
    √((((Mᴴ * M).charpoly.roots.map RCLike.re).sort (· ≥ ·)).getD k 0) := by
  have h : LinearMap.adjoint (toEuclideanLin M) ∘ₗ toEuclideanLin M = toEuclideanLin (Mᴴ * M) := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint]
    exact (toLpLin_mul_same 2 Mᴴ M).symm
  have key (S T : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) (e : S = T)
      (hS : S.IsSymmetric) (hT : T.IsSymmetric) {k : ℕ}
      (hk : Module.finrank ℂ (EuclideanSpace ℂ ι) = k) (i : Fin k) :
      hS.eigenvalues hk i = hT.eigenvalues hk i := by subst e; rfl
  have hM := isHermitian_conjTranspose_mul_self M
  rw [hM.sort_roots_charpoly_eq_eigenvalues₀]
  by_cases hk : k < Fintype.card ι
  · refine ((toEuclideanLin M).singularValues_of_lt (n := Fintype.card ι) finrank_euclideanSpace hk).trans ?_
    have e : (List.ofFn hM.eigenvalues₀).getD k 0 =
        hM.eigenvalues₀ ⟨k, hk⟩ := by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hk), List.getElem_ofFn]
    rw [e, IsHermitian.eigenvalues₀]
    exact congrArg Real.sqrt (key _ _ h _ (isSymmetric_toEuclideanLin_iff.mpr hM)
      finrank_euclideanSpace ⟨k, hk⟩)
  · rw [(toEuclideanLin M).singularValues_of_finrank_le (by rw [finrank_euclideanSpace]; exact not_lt.1 hk),
      List.getD_eq_default _ _ (by simpa using hk), Real.sqrt_zero]

lemma singularValue_submatrix {κ : Type*} [Fintype κ] [DecidableEq κ] (M : Matrix ι ι ℂ) (e : κ ≃ ι) (k : ℕ) :
    singularValue (M.submatrix e e) k = singularValue M k := by
  have h : ((M.submatrix e e)ᴴ * M.submatrix e e).charpoly = (Mᴴ * M).charpoly := by
    have a : (M.submatrix e e)ᴴ * M.submatrix e e = reindex e.symm e.symm (Mᴴ * M) := by
      rw [conjTranspose_submatrix, submatrix_mul_equiv]; rfl
    rw [a, charpoly_reindex e.symm (Mᴴ * M)]
  rw [singularValue, singularValue, singularValues_eq, singularValues_eq, h, Fintype.card_congr e]
end

variable {n : ℕ}

/-- The two enumerations of the singular values differ by a permutation. -/
lemma exists_singularValues (Q : Matrix (Fin n) (Fin n) ℂ) :
    ∃ e : Fin n ≃ Fin n, ∀ i, singularValues Q i = (toEuclideanLin Q).singularValues (e i) := by
  have h : LinearMap.adjoint (toEuclideanLin Q) ∘ₗ toEuclideanLin Q = toEuclideanLin (Qᴴ * Q) := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint]
    exact (toLpLin_mul_same 2 Qᴴ Q).symm
  have key (S T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) (e : S = T)
      (hS : S.IsSymmetric) (hT : T.IsSymmetric) {k : ℕ}
      (hk : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = k) (i : Fin k) :
      hS.eigenvalues hk i = hT.eigenvalues hk i := by subst e; rfl
  refine ⟨(Fintype.equivOfCardEq (Fintype.card_fin _)).symm.trans (finCongr (Fintype.card_fin n)), fun i => ?_⟩
  rw [LinearMap.singularValues_of_lt _ (finrank_euclideanSpace (𝕜 := ℂ) (ι := Fin n))
    (i := (((Fintype.equivOfCardEq (Fintype.card_fin _)).symm.trans (finCongr (Fintype.card_fin n))) i : Fin n))
    ((Fin.is_lt _).trans_eq (Fintype.card_fin n).symm)]
  rw [singularValues, gramEigenvalues, IsHermitian.eigenvalues, IsHermitian.eigenvalues₀]
  congr 1
  exact (key _ _ h _ _ _ _).symm

/-- The increasing enumeration of the library is the one of the statement. -/
lemma increasing_eq (Q : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) : Giant.increasing Q i = singularValue Q i := by
  obtain ⟨e, he⟩ := exists_singularValues Q
  let τ : Equiv.Perm (Fin n) := Fin.revPerm.trans e.symm
  have hτ (i : Fin n) : singularValues Q (τ i) = singularValue Q i := by
    simp only [τ, he, Equiv.trans_apply, Equiv.apply_symm_apply, Fin.revPerm_apply, Fin.val_rev, singularValue,
      Fintype.card_fin]
    congr 1; omega
  have mono : Monotone (singularValues Q ∘ τ) := fun a b h => by
    simp only [Function.comp_apply, hτ, singularValue, Fintype.card_fin]
    refine (toEuclideanLin Q).singularValues_antitone ?_
    have : (a : ℕ) ≤ b := h
    omega
  have := congrFun (Tuple.unique_monotone (Tuple.monotone_sort (singularValues Q)) mono) i
  simpa only [Function.comp_apply, hτ] using! this

/-! ### The comparison -/

/-- The extinction probability is the root below one. -/
lemma extinction_eq {d : ℝ≥0} {p : ℝ} (h : Giant.Root d p) : extinction d = p := by
  refine IsLeast.csInf_eq ⟨⟨h.pos.le, h.eq⟩, fun x hx => ?_⟩
  rcases lt_or_ge x 1 with l | l
  · have := h.only (y := 1 - x) (sub_pos.2 l) (by rw [← hx.2]; ring)
    linarith
  · exact h.lt_one.le.trans l

lemma shifted_eq (d : ℝ≥0) (z : ℂ) (A : Graph n) : shifted d z A = scaled d A - z • 1 := by
  ext i j
  simp only [shifted, scaled, adjacency, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  push_cast
  split_ifs <;> simp [div_eq_mul_inv]

lemma block_congr {H K : Finset (Fin n)} (h : H = K) (M : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    singularValue (block M H) k = singularValue (block M K) k := by subst h; rfl

/-- **Small singular values of the graph and of its giant component.** -/
theorem giant_singular_values' {d : ℝ≥0} (hd : 1 < d) {z : ℕ → ℂ} {α β ε : ℝ} (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε) (C : ℝ)
    (hz : ∀ᶠ n : ℕ in atTop, |‖z n‖ - 1| ≤ (n : ℝ) ^ (-α)) :
    let g : ℝ := (1 - extinction d)⁻¹
    Tendsto (fun n : ℕ => (graphLaw d n).real {A | ∀ k < n,
      let s := singularValue (scaled d A - z n • 1) k
      let σ := singularValue (block (scaled d A - z n • 1) (giant A)) k
      s ≤ C * (n : ℝ) ^ (-β) → k < (giant A).card ∧ (g - ε) * s ≤ σ ∧ σ ≤ (g + ε) * s}) atTop (𝓝 1) := by
  intro g
  have hd' : 1 < (d : ℝ) := by exact_mod_cast hd
  obtain ⟨p, hp⟩ := Giant.exists_root hd'
  have hz' : (fun n : ℕ => ‖z n‖ - 1) =O[atTop] fun n => (n : ℝ) ^ (-α) :=
    Asymptotics.IsBigO.of_bound 1 (hz.mono fun n h => by
      rw [one_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]; exact h)
  have ev := Giant.giant_ordered_sharp hd' hp hα hz' hβ hε C
  let S (n : ℕ) : Set (Graph n) := {A | ∀ k < n,
      let s := singularValue (scaled d A - z n • 1) k
      let σ := singularValue (block (scaled d A - z n • 1) (giant A)) k
      s ≤ C * (n : ℝ) ^ (-β) → k < (giant A).card ∧ (g - ε) * s ≤ σ ∧ σ ≤ (g + ε) * s}
  have hS : ∀ᶠ x in Walks.sparse (d : ℝ), x.2 ∈ S x.1 := by
    filter_upwards [ev] with ⟨n, A⟩ o k hk
    intro s σ small
    have e : Giant.increasing (shifted d (z n) A) ⟨k, hk⟩ = s := by rw [increasing_eq, shifted_eq]
    obtain ⟨hm, b⟩ := o ⟨k, hk⟩ (by dsimp only; rw [e]; exact small)
    dsimp only at hm b
    have e' : Giant.increasing (shifted d (z n) (Giant.part A (Giant.giant A))) ⟨k, hm⟩ = σ := by
      rw [increasing_eq, block_part (M := scaled d A - z n • 1) (fun A => shifted d (z n) A) A (fun i j => by
        rw [← shifted_eq]
        simp only [shifted, Giant.part, Matrix.of_apply, EmbeddingLike.apply_eq_iff_eq]
        rfl), singularValue_submatrix]
      exact block_congr (giant_eq A).symm _ _
    rw [e, e', one_div, ← extinction_eq hp] at b
    have b := abs_le.1 b
    refine ⟨by rw [giant_eq]; exact hm, ?_, ?_⟩ <;> simp only [g] <;> linarith
  have t := (likely hS).const_sub 1
  rw [sub_zero] at t
  refine t.congr fun n => ?_
  have : IsProbabilityMeasure (graphLaw d n) := by rw [graphLaw_bernoulli]; infer_instance
  rw [← probReal_compl_eq_one_sub (Set.toFinite _).measurableSet, compl_compl]

end SparseEdge.EigenvalueLimits
