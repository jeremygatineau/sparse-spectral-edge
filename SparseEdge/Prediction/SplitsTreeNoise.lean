module

public import SparseEdge.Prediction.SplitsTreeSum
public import SparseEdge.Prediction.SplitsInterface
public import SparseEdge.Prediction.MixedLaw

@[expose] public section


/-! # The noises of copies with several split times

`rowsMean` is the mean of a test of all counts of Δ + Σ_k a_ik G_k, for independent families G in the different directions.
It depends only on the covariances a_i·a_j (`rowsMean_congr`). For two groups of copies with covariance zero between them
the mean of a product is the product of the means (`rowsMean_groups`). The means of the interpolation step are of this form,
with the covariances a_i·a_j + t (`slotMean_rows`). -/
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ContDiff NNReal ENNReal
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.Prediction
open Resolvent MicroLaw MicroLaw.Drift MicroLaw.Replace MicroLaw.Closing Assembly
open SingularValues hiding scale
open scoped Matrix
open MicroLaw.Replace.Decor (integral_pull)
open Nearby.Shared.Copies (Index)
open Bulk.EdgeMixed (space distLaw)

variable {Γ ι α β I K K' : Type} [Fintype Γ] [DecidableEq Γ] [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
  [Fintype K] [Fintype K'] {n : ℕ} (Z : Γ → Noise) (κ : I → ℝ)

lemma mat_mixed (N : Noise) (a : ι → K → ℝ) (i : ι) (g : K → space N n) :
    N.mat (mixed a i g) = ∑ k, a i k • N.mat (g k) := by
  ext x y
  simp only [Noise.mat, mixed, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Complex.real_smul, Complex.ofReal_sum, Complex.ofReal_mul, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma mat_mixed_smul (N : Noise) (s : ℝ) (a : ι → K → ℝ) (i : ι) (g : K → space N n) :
    s • N.mat (mixed a i g) = N.mat (mixed (fun i k => s*a i k) i g) := by
  simp only [mat_mixed, smul_sum, smul_smul]

/-- The counts of the matrices with the noise G_i in the direction r. -/
def rowsCounts (Δ : Γ → I → Matrix (Fin n) (Fin n) ℂ) (G : ∀ r, ι → space (Z r) n) (l : Labels Γ ι I) : ℝ :=
  reg (κ l.2) (Δ l.1.1 l.2+(Z l.1.1).mat (G l.1.1 l.1.2))

lemma measurable_rowsCounts (Δ : Γ → I → Matrix (Fin n) (Fin n) ℂ) : Measurable (rowsCounts (ι := ι) Z κ Δ) :=
  measurable_pi_iff.2 fun l => measurable_reg fun a b => (((measurable_mat (Z l.1.1)).comp
    ((measurable_pi_apply l.1.2).comp (measurable_pi_apply l.1.1))).eval_matrix (i := a) (j := b)).const_add (Δ l.1.1 l.2 a b)

/-- The copies in all directions. -/
def rowsFamily (a : ι → K → ℝ) (g : ∀ r, K → space (Z r) n) (r : Γ) (i : ι) : space (Z r) n := mixed a i (g r)

lemma measurable_rowsFamily (a : ι → K → ℝ) : Measurable (rowsFamily (n := n) Z a) :=
  measurable_pi_iff.2 fun r => measurable_pi_iff.2 fun i => (mixed_measurable a i).comp (measurable_pi_apply r)

/-- The mean of a test of all counts of Δ + Σ_k a_ik G_k. -/
def rowsMean (a : ι → K → ℝ) (F : (Labels Γ ι I → ℝ) → ℝ) (Δ : Γ → I → Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∫ g, F (rowsCounts Z κ Δ (rowsFamily Z a g)) ∂Measure.pi fun r => partsLaw (Z r) K n

lemma measurable_rows (a : ι → K → ℝ) (Δ : Γ → I → Matrix (Fin n) (Fin n) ℂ) :
    Measurable fun g => rowsCounts Z κ Δ (rowsFamily Z a g) :=
  (measurable_rowsCounts Z κ Δ).comp (measurable_rowsFamily Z a)

lemma rowsMean_bound (a : ι → K → ℝ) {F : (Labels Γ ι I → ℝ) → ℝ} {C : ℝ} (hC : ∀ x, |F x| ≤ C)
    (Δ : Γ → I → Matrix (Fin n) (Fin n) ℂ) : |rowsMean Z κ a F Δ| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := Measure.pi fun r => partsLaw (Z r) K n)
    (f := fun g => F (rowsCounts Z κ Δ (rowsFamily Z a g))) (.of_forall fun g => hC _)
  rwa [probReal_univ, mul_one] at this

/-- **The mean depends only on the covariances.** -/
theorem rowsMean_congr {a : ι → K → ℝ} {a' : ι → K' → ℝ} (h : rowCorr a = rowCorr a') {F : (Labels Γ ι I → ℝ) → ℝ}
    (hF : Measurable F) (Δ : Γ → I → Matrix (Fin n) (Fin n) ℂ) : rowsMean Z κ a F Δ = rowsMean Z κ a' F Δ := by
  have m (r : Γ) : Measurable fun (g : K → space (Z r) n) i => mixed a i g := .of_eval (mixed_measurable a)
  have m' (r : Γ) : Measurable fun (g : K' → space (Z r) n) i => mixed a' i g := .of_eval (mixed_measurable a')
  have p (r : Γ) : IsProbabilityMeasure ((partsLaw (Z r) K n).map fun g i => mixed a i g) :=
    (Measure.isProbabilityMeasure_map_iff (m r).aemeasurable).2 inferInstance
  have F' := (hF.comp (measurable_rowsCounts (ι := ι) Z κ Δ)).aestronglyMeasurable
    (μ := Measure.pi fun r => (partsLaw (Z r) K n).map fun g i => mixed a i g)
  exact (integral_pull (measurePreserving_pi _ _ fun r => ⟨m r, rfl⟩) F').trans
    (integral_pull (measurePreserving_pi _ _ fun r => ⟨m' r, (mixed_law h).symm⟩) F').symm

/-! ### Independent coordinates -/

/-- The coordinates of all noises. -/
abbrev Coords (Z : Γ → Noise) (K : Type) (n : ℕ) := Σ r, Σ _ : K, Fin n × Fin n × Fin (Z r).c

lemma std_rows : MeasurePreserving (fun (g : Coords Z K n → ℝ) r k p => g ⟨r, k, p⟩) (std _)
    (Measure.pi fun r => partsLaw (Z r) K n) :=
  (measurePreserving_pi _ _ fun r => std_groups fun _ : K => Fin n × Fin n × Fin (Z r).c).comp
    (std_groups fun r => Σ _ : K, Fin n × Fin n × Fin (Z r).c)

private def twoSets : Coords Z K n ⊕ Coords Z K' n ≃ Coords Z (K ⊕ K') n where
  toFun := Sum.elim (fun p => ⟨p.1, .inl p.2.1, p.2.2⟩) fun p => ⟨p.1, .inr p.2.1, p.2.2⟩
  invFun p := match p with
    | ⟨r, .inl k, x⟩ => .inl ⟨r, k, x⟩
    | ⟨r, .inr k, x⟩ => .inr ⟨r, k, x⟩
  left_inv := by rintro (⟨r, k, x⟩ | ⟨r, k, x⟩) <;> rfl
  right_inv := by rintro ⟨r, k | k, x⟩ <;> rfl

/-- The noises of two disjoint sets of indices are independent. -/
lemma noise_groups {φ ψ : (∀ r, K → space (Z r) n) → ℝ} (mφ : Measurable φ) (mψ : Measurable ψ) :
    ∫ y, φ (fun r k => y r (.inl k))*ψ (fun r k => y r (.inr k)) ∂Measure.pi (fun r => partsLaw (Z r) (K ⊕ K) n) =
      (∫ y, φ y ∂Measure.pi fun r => partsLaw (Z r) K n)*∫ y, ψ y ∂Measure.pi fun r => partsLaw (Z r) K n := by
  let G (p : (∀ r, K → space (Z r) n) × (∀ r, K → space (Z r) n)) : ℝ := φ p.1*ψ p.2
  have mG : Measurable G := (mφ.comp measurable_fst).mul (mψ.comp measurable_snd)
  let c (y : ∀ r, K ⊕ K → space (Z r) n) : (∀ r, K → space (Z r) n) × (∀ r, K → space (Z r) n) :=
    (fun r k => y r (.inl k), fun r k => y r (.inr k))
  have mc : Measurable c := by fun_prop
  have a := integral_pull (std_rows (K := K ⊕ K) (n := n) Z) (mG.comp mc).aestronglyMeasurable
  have s := std_rows (K := K) (n := n) Z
  have sf : SFinite (Measure.pi fun r => partsLaw (Z r) K n) := s.map_eq ▸ inferInstance
  have b := integral_pull ((s.prod s).comp (std_split (twoSets (K := K) (K' := K) (n := n) Z))) mG.aestronglyMeasurable
  exact a.symm.trans (b.trans (integral_prod_mul φ ψ))

attribute [local irreducible] reg Noise.mat in
/-- **Two groups with covariance zero.** The mean of a product is the product of the means. -/
theorem rowsMean_groups [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (a : ι → K → ℝ) (e₁ : α → ι) (e₂ : β → ι) (h : ∀ i j, rowCorr a (e₁ i) (e₂ j) = 0)
    {f : (Labels Γ α I → ℝ) → ℝ} {g : (Labels Γ β I → ℝ) → ℝ} (hf : Measurable f) (hg : Measurable g)
    (Δ : Γ → I → Matrix (Fin n) (Fin n) ℂ) :
    rowsMean Z κ a (fun x => f (fun l => x ((l.1.1, e₁ l.1.2), l.2))*g fun l => x ((l.1.1, e₂ l.1.2), l.2)) Δ =
      rowsMean Z κ (fun i => a (e₁ i)) f Δ*rowsMean Z κ (fun j => a (e₂ j)) g Δ := by
  let F (x : Labels Γ (α ⊕ β) I → ℝ) : ℝ := f (fun l => x ((l.1.1, .inl l.1.2), l.2))*g fun l => x ((l.1.1, .inr l.1.2), l.2)
  let b : α ⊕ β → K ⊕ K → ℝ := Sum.elim (fun i => Sum.elim (a (e₁ i)) 0) fun j => Sum.elim 0 (a (e₂ j))
  have corr : rowCorr (fun p => a (Sum.elim e₁ e₂ p)) = rowCorr b := by
    funext p q
    rcases p with i | i <;> rcases q with j | j <;> simp only [rowCorr, b, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, mul_zero, zero_mul, sum_const_zero, add_zero, zero_add]
    · exact h i j
    · exact (sum_congr rfl fun _ _ => mul_comm _ _).trans (h j i)
  have mF : Measurable F := (hf.comp (by fun_prop)).mul (hg.comp (by fun_prop))
  have inl r i (y : K ⊕ K → space (Z r) n) : mixed b (.inl i) y = mixed (fun i => a (e₁ i)) i fun k => y (.inl k) := by
    simp [mixed, b, Fintype.sum_sum_type]
  have inr r i (y : K ⊕ K → space (Z r) n) : mixed b (.inr i) y = mixed (fun i => a (e₂ i)) i fun k => y (.inr k) := by
    simp [mixed, b, Fintype.sum_sum_type]
  let fst (g : ∀ r, K ⊕ K → space (Z r) n) (r : Γ) (k : K) : space (Z r) n := g r (.inl k)
  let snd (g : ∀ r, K ⊕ K → space (Z r) n) (r : Γ) (k : K) : space (Z r) n := g r (.inr k)
  let φ (g : ∀ r, K → space (Z r) n) : ℝ := f (rowsCounts Z κ Δ (rowsFamily Z (fun i => a (e₁ i)) g))
  let ψ (g' : ∀ r, K → space (Z r) n) : ℝ := g (rowsCounts Z κ Δ (rowsFamily Z (fun i => a (e₂ i)) g'))
  have mφ : Measurable φ := hf.comp (measurable_rows Z κ _ Δ)
  have mψ : Measurable ψ := hg.comp (measurable_rows Z κ _ Δ)
  have split y : F (rowsCounts Z κ Δ (rowsFamily Z b y)) = φ (fst y)*ψ (snd y) := by
    simp only [F, rowsCounts, rowsFamily, inl, inr]
    rfl
  calc _ = rowsMean Z κ (fun p => a (Sum.elim e₁ e₂ p)) F Δ := rfl
    _ = rowsMean Z κ b F Δ := rowsMean_congr Z κ corr mF Δ
    _ = ∫ y, φ (fst y)*ψ (snd y) ∂Measure.pi fun r => partsLaw (Z r) (K ⊕ K) n :=
      integral_congr_ae (.of_forall split)
    _ = _ := noise_groups Z mφ mψ

/-! ### The means of the interpolation step -/

/-- The factor with the covariances a_i·a_j between the copies i and j. -/
def rowPart [Nonempty I] (a : ι → ι → ℝ) (_ : Γ) : Matrix (Labels Γ ι I) (Labels Γ ι I) ℝ :=
  fun j l => if j.1.1 = l.1.1 ∧ j.2 = Classical.arbitrary I then a l.1.2 j.1.2 else 0

lemma rowPart_sum [Nonempty I] {E : Type*} [AddCommMonoid E] (a : ι → ι → ℝ) (r : Γ) (l : Labels Γ ι I)
    (M : ℝ → Labels Γ ι I → E) (M0 : ∀ j, M 0 j = 0) :
    ∑ j, M (rowPart a r j l) j = ∑ k, M (a l.1.2 k) ((l.1.1, k), Classical.arbitrary I) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, sum_eq_single l.1.1]
  · refine sum_congr rfl fun k _ => ?_
    rw [sum_eq_single (Classical.arbitrary I)]
    · simp [rowPart]
    · intro q _ hq; simp [rowPart, hq, M0]
    · simp
  · intro r' _ hr; simp [rowPart, hr, M0]
  · simp

lemma rowPart_diag [Nonempty I] (a : ι → ι → ℝ) (r : Γ) (l : Labels Γ ι I) :
    ((rowPart a r)ᵀ*rowPart a r : Matrix (Labels Γ ι I) (Labels Γ ι I) ℝ) l l = rowCorr a l.1.2 l.1.2 := by
  rw [Matrix.mul_apply]
  exact rowPart_sum a r l (fun s _ => s*s) (by simp)

/-- The rows with a new common part of weight t. -/
def addRow (t : ℝ) (a : ι → K → ℝ) (i : ι) (o : Option K) : ℝ := o.elim √t (a i)

lemma addRow_corr {t : ℝ} (t0 : 0 ≤ t) (a : ι → K → ℝ) (i j : ι) : rowCorr (addRow t a) i j = t+rowCorr a i j := by
  simp [rowCorr, addRow, Fintype.sum_option, Real.mul_self_sqrt t0]

attribute [local irreducible] reg Noise.mat in
/-- **The noise of the interpolation step** is that of copies with the covariances a_i·a_j + t. -/
theorem slotMean_rows [Nonempty I] {F : (Labels Γ ι I → ℝ) → ℝ} (hF : Continuous F) {C : ℝ} (hC : ∀ x, |F x| ≤ C)
    (a : ι → ι → ℝ) (t : ℝ) (Δ : Γ → I → Matrix (Fin n) (Fin n) ℂ) :
    slotMean side Z (fun l => κ l.2) F (rowPart a) t (fun l => Δ l.1.1 l.2) = rowsMean Z κ (addRow t a) F Δ := by
  let H (g : ∀ r, Option ι → space (Z r) n) : ℝ := F (rowsCounts Z κ Δ (rowsFamily Z (addRow t a) g))
  have mH : Measurable H := hF.measurable.comp (measurable_rows Z κ _ Δ)
  let σ (p : Coords Z (Option ι) n) : (Labels Γ ι I × Index Z n) ⊕ Index Z n :=
    p.2.1.elim (.inr ⟨p.1, p.2.2⟩) fun i => .inl (((p.1, i), Classical.arbitrary I), ⟨p.1, p.2.2⟩)
  have inj : σ.Injective := by
    rintro ⟨r, _ | i, k⟩ ⟨r', _ | i', k'⟩ e
    · simp only [σ, Option.elim_none, Sum.inr.injEq, Sigma.mk.injEq] at e
      obtain ⟨rfl, e⟩ := e; cases e; rfl
    · simp [σ] at e
    · simp [σ] at e
    · simp only [σ, Option.elim_some, Sum.inl.injEq, Prod.mk.injEq, Sigma.mk.injEq] at e
      obtain ⟨⟨⟨rfl, rfl⟩, -⟩, -, e⟩ := e; cases e; rfl
  have pres := (std_rows (K := Option ι) (n := n) Z).comp (std_select inj)
  let Y (p : (Labels Γ ι I × Index Z n → ℝ) × (Index Z n → ℝ)) (r : Γ) (o : Option ι) (k : Fin n × Fin n × Fin (Z r).c) : ℝ :=
    o.elim (p.2 ⟨r, k⟩) fun i => p.1 (((r, i), Classical.arbitrary I), ⟨r, k⟩)
  have mY : Measurable Y := by
    refine measurable_pi_iff.2 fun r => measurable_pi_iff.2 fun o => measurable_pi_iff.2 fun k => ?_
    cases o <;> simp only [Y, Option.elim] <;> fun_prop
  have join : ∫ p, H (Y p) ∂(std (Labels Γ ι I × Index Z n)).prod (std (Index Z n)) = rowsMean Z κ (addRow t a) F Δ := by
    refine (integral_pull (std_split (Equiv.refl _)) (f := fun p => H (Y p))
      (mH.comp mY).aestronglyMeasurable).symm.trans (.trans ?_ (integral_pull pres mH.aestronglyMeasurable))
    refine integral_congr_ae (.of_forall fun g => congrArg H ?_)
    funext r o k
    cases o <;> rfl
  rw [← join, integral_prod (fun p => H (Y p))
    (.of_bound (mH.comp mY).aestronglyMeasurable C (.of_forall fun _ => hC _))]
  refine integral_congr_ae (.of_forall fun y => integral_congr_ae (.of_forall fun g => congrArg F (funext fun l => ?_)))
  simp only [rowsCounts, rowsFamily, mat_mixed, Fintype.sum_option, addRow, Option.elim, Y]
  rw [rowPart_sum a (side l) l (fun s j => (s:ℂ) • (Z (side l)).mat fun k => y (j, ⟨side l, k⟩)) (by simp), add_comm (∑ k, _)]
  rfl

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- Every family of covariances is that of rows of length |ι|. -/
lemma rows_square (a : ι → K → ℝ) : ∃ v : ι → ι → ℝ, rowCorr v = rowCorr a := by
  let A : Matrix K ι ℝ := fun k i => a i k
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 (Matrix.posSemidef_conjTranspose_mul_self A).nonneg
  refine ⟨fun i k => B k i, funext fun i => funext fun j => ?_⟩
  have := congrFun (congrFun hB i) j
  simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, A] at this
  exact this.symm

/-! ### The copies of a tree -/

/-- The rows of √S times the copies with the correlations 1 - h_ij/S. -/
def rootCoef (S : ℝ) (h : ι → ι → ℝ≥0∞) (i : ι) (X : Finset ι) : ℝ := √S*splitCoef (linearCorr S) h i X

/-- The covariances are S - h_ij. -/
theorem rootCoef_corr {S : ℝ} (S0 : 0 ≤ S) {h : ι → ι → ℝ≥0∞} (H : SplitTimes h) (hS : ∀ i j, h i j ≤ ENNReal.ofReal S)
    (i j : ι) : rowCorr (rootCoef S h) i j = S-(h i j).toReal := by
  have e : rowCorr (rootCoef S h) i j = S*rowCorr (splitCoef (linearCorr S) h) i j := by
    simp only [rowCorr, rootCoef, mul_sum]
    exact sum_congr rfl fun X _ => by
      linear_combination splitCoef (linearCorr S) h i X*splitCoef (linearCorr S) h j X*Real.mul_self_sqrt S0
  rw [e, rowCorr_linear H S0]
  rcases S0.eq_or_lt with rfl | S0
  · have : h i j = 0 := by simpa using hS i j
    simp [this]
  · rw [linearCorr_eq S0 (hS i j)]; field_simp

/-- The Gaussian mean of a tree with the root at n^θ. -/
theorem gaussSplitMean_rows (θ d : ℝ) (v : Γ → ℂ) (z : ℕ → Γ → ℂ) (w : I → ℂ) (F : (Labels Γ ι I → ℝ) → ℝ)
    (h : ι → ι → ℝ≥0∞) (A : Sample n) : gaussSplitMean θ d v z w κ F h n A =
      rowsMean (fun r => symmetry (v r)) κ (rootCoef (power θ n) h) F fun r q => nearbyAt θ d (z n r) (w q) n A := by
  simp only [gaussSplitMean, mat_mixed_smul]
  rfl

end SparseEdge.Prediction
