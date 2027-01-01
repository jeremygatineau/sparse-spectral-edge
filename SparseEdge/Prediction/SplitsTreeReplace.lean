module

public import SparseEdge.Prediction.SplitsTreeRoot
public import SparseEdge.Prediction.SplitsTreeNoise
public import SparseEdge.Prediction.RetainedLaw

@[expose] public section


/-! # Completions of a tree are Gaussian copies

Given the graph retained at S ≤ n^(1/8), the conditional mean of a test of the counts of all completions with the split
times h_ij ≤ S is close in L¹ to its mean for Gaussian copies with the covariances S - h_ij, uniformly in S and h
(`TreesClose`). The proof is by induction on the number of completions (`trees_close`). Let R be the largest split time. The
completions form two groups which separate at R. They are independent given the graph retained at R, and by induction the
two conditional means are Gaussian means. The product of these is a Gaussian mean with the covariances R - h_ij, and
`replace_step` from R to S adds S - R to all covariances (`trees_step`). SplitsTree.lean has the result for all tests. -/
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ContDiff NNReal ENNReal
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.Prediction
open Resolvent MicroLaw MicroLaw.Drift MicroLaw.Replace MicroLaw.Closing Assembly
open SingularValues hiding scale
open MicroLaw.Replace.Decor (integral_pull)

variable {Γ ι I : Type} [Fintype Γ] [DecidableEq Γ] [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
  {d : ℝ≥0} {v : Γ → ℂ} {z : ℕ → Γ → ℂ} {w : I → ℂ} {κ : I → ℝ}

/-- A product of tests of the counts of the single completions. -/
def copiesTest (f : ι → (Γ × I → ℝ) → ℝ) (x : Labels Γ ι I → ℝ) : ℝ := ∏ i, f i fun q => x ((q.1, i), q.2)

/-- The conditional mean of a product of tests, given the graph A retained at S. -/
def treeProd (d : ℝ≥0) (z : ℕ → Γ → ℂ) (w : I → ℂ) (κ : I → ℝ) (f : ι → (Γ × I → ℝ) → ℝ) (S : ℝ) (h : ι → ι → ℝ≥0∞) (n : ℕ)
    (A : Sample n) : ℝ := ∫ y, ∏ i, f i (cnt d z w κ n (fill A (splitCopy i y))) ∂splitsFrom d (ENNReal.ofReal S) h n

/-- The scaled matrices of the graph A retained at S. -/
def rootData (d : ℝ) (z : ℕ → Γ → ℂ) (w : I → ℂ) (S : ℝ) (n : ℕ) (A : Sample n) (r : Γ) (q : I) : Matrix (Fin n) (Fin n) ℂ :=
  (scale n:ℂ)⁻¹ • tiltedQ d S (z n r+w q/√n) A

/-- The mean of the same product for Gaussian copies with the covariances S - h_ij. -/
def rootProd (d : ℝ) (v : Γ → ℂ) (z : ℕ → Γ → ℂ) (w : I → ℂ) (κ : I → ℝ) (f : ι → (Γ × I → ℝ) → ℝ) (S : ℝ)
    (h : ι → ι → ℝ≥0∞) (n : ℕ) (A : Sample n) : ℝ :=
  rowsMean (fun r => symmetry (v r)) κ (rootCoef S h) (copiesTest f) (rootData d z w S n A)

/-- The two means are close in L¹, uniformly in the time S ≤ n^(1/8) and the split times h_ij ≤ S. -/
def TreesClose (d : ℝ≥0) (v : Γ → ℂ) (z : ℕ → Γ → ℂ) (w : I → ℂ) (κ : I → ℝ) (f : ι → (Γ × I → ℝ) → ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ S : ℝ, 0 ≤ S → S ≤ (n:ℝ)^(1/8:ℝ) → ∀ h : ι → ι → ℝ≥0∞, SplitTimes h →
    (∀ i j, h i j ≤ ENNReal.ofReal S) → avg (tilt d S n) (fun A : Fin n × Fin n → Bool =>
      |treeProd d z w κ f S h n (graphOf A)-rootProd d v z w κ f S h n (graphOf A)|) ≤ ε

lemma copiesTest_continuous {f : ι → (Γ × I → ℝ) → ℝ} (hf : ∀ i, Continuous (f i)) : Continuous (copiesTest f) :=
  continuous_finsetProd _ fun i _ => (hf i).comp (by fun_prop)

/-- Products of bounded tests are bounded. -/
lemma copiesTest_bound {f : ι → (Γ × I → ℝ) → ℝ} (hf : ∀ i, Continuous (f i)) (hs : ∀ i, HasCompactSupport (f i)) :
    ∃ C, 0 ≤ C ∧ ∀ x : ι → Γ × I → ℝ, |∏ i, f i (x i)| ≤ C := by
  choose C hC using fun i => (hs i).exists_bound_of_continuous (hf i)
  refine ⟨∏ i, C i, prod_nonneg fun i _ => (norm_nonneg _).trans (hC i 0), fun x => ?_⟩
  rw [abs_prod]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => hC i _

lemma treeProd_bound {f : ι → (Γ × I → ℝ) → ℝ} {C : ℝ} (hC : ∀ x : ι → Γ × I → ℝ, |∏ i, f i (x i)| ≤ C) (S : ℝ)
    (h : ι → ι → ℝ≥0∞) (n : ℕ) (A : Sample n) : |treeProd d z w κ f S h n A| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := splitsFrom d (ENNReal.ofReal S) h n)
    (f := fun y => ∏ i, f i (cnt d z w κ n (fill A (splitCopy i y)))) (.of_forall fun y => hC _)
  rwa [probReal_univ, mul_one] at this

/-! ### At most one completion -/

/-- No completion. -/
lemma trees_none [IsEmpty ι] (f : ι → (Γ × I → ℝ) → ℝ) : TreesClose d v z w κ f := by
  refine fun ε hε => .of_forall fun n S _ _ h _ _ => ?_
  have (A : Sample n) : treeProd d z w κ f S h n A-rootProd d v z w κ f S h n A = 0 := by
    simp [treeProd, rootProd, rowsMean, copiesTest]
  simp only [this, abs_zero, avg_const]; exact hε.le

/-- One completion. -/
lemma trees_one [Unique ι] (hd : 1 < (d:ℝ)) (D : Directions v z) (hκ : ∀ q, 0 < κ q) {f : ι → (Γ × I → ℝ) → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hs : ∀ i, HasCompactSupport (f i)) : TreesClose d v z w κ f := by
  intro ε hε
  filter_upwards [single_early hd D (Prod.fst : Γ × I → Γ) (fun l => w l.2) (fun l => hκ l.2) (hf default) (hs default) hε,
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (d:ℝ)] with n H hn S S0 S1 h hh hS
  have H := H S S0 S1
  rw [keep_ofReal _ S0, matrix_avg] at H
  refine H.trans' (le_of_eq (congrArg _ (funext fun A => ?_)))
  congr 2
  · simp only [treeProd, Fintype.prod_unique]
    exact integral_pull (splitCopy_from hn hh hS default)
      (f := fun C => f default (cnt d z w κ n (fill (graphOf A) C))) Measurable.of_discrete.aestronglyMeasurable
  · let Z r := symmetry (v r)
    let b (_ : ι) (_ : Unit) : ℝ := √S
    have e : rowCorr (rootCoef S h) = rowCorr b := by
      funext i j
      rw [rootCoef_corr S0 hh hS, Subsingleton.elim j i, hh.self]; simp [rowCorr, b, Real.mul_self_sqrt S0]
    refine (rowsMean_congr Z κ e (copiesTest_continuous fun i => (hf i).continuous).measurable _).trans ?_
    have p := measurePreserving_pi (fun r => partsLaw (Z r) Unit n) (fun r => Bulk.EdgeMixed.distLaw (Z r) n) fun r =>
      measurePreserving_eval (fun _ : Unit => Bulk.EdgeMixed.distLaw (Z r) n) ()
    refine Eq.trans ?_ (integral_pull p ((hf default).continuous.measurable.comp
      (measurable_counts Z κ S (rootData d z w S n (graphOf A)))).aestronglyMeasurable)
    refine integral_congr_ae (.of_forall fun g => ?_)
    simp only [copiesTest, Fintype.prod_unique, rowsCounts, rowsFamily, mat_mixed, b, Fintype.sum_unique]
    rfl

/-! ### Two groups -/

lemma prod_groups (K : Finset ι) (g : ι → ℝ) : (∏ i : {i // i ∈ K}, g i)*∏ i : {i // i ∉ K}, g i = ∏ i, g i := by
  convert Fintype.prod_subtype_mul_prod_subtype (· ∈ K) g

/-- **The step.** If the statement holds for the tests in K and for those outside K, then it holds for all trees in which
these are two groups that separate at the largest split time R. -/
theorem trees_step [Nonempty I] (hd : 1 < (d:ℝ)) (D : Directions v z) (hκ : ∀ q, 0 < κ q) {f : ι → (Γ × I → ℝ) → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hs : ∀ i, HasCompactSupport (f i)) (K : Finset ι)
    (in₁ : TreesClose d v z w κ fun i : {i // i ∈ K} => f i) (in₂ : TreesClose d v z w κ fun i : {i // i ∉ K} => f i)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ S : ℝ, 0 ≤ S → S ≤ (n:ℝ)^(1/8:ℝ) → ∀ h : ι → ι → ℝ≥0∞, SplitTimes h →
      (∀ i j, h i j ≤ ENNReal.ofReal S) → ∀ R : ℝ, 0 ≤ R → R ≤ S → (∀ i j, h i j ≤ ENNReal.ofReal R) →
      (∀ i ∈ K, ∀ j ∉ K, h i j = ENNReal.ofReal R) → avg (tilt d S n) (fun A : Fin n × Fin n → Bool =>
        |treeProd d z w κ f S h n (graphOf A)-rootProd d v z w κ f S h n (graphOf A)|) ≤ ε := by
  have d0 := zero_lt_one.trans hd
  obtain ⟨C₁, C10, hC₁⟩ := copiesTest_bound (f := fun i : {i // i ∈ K} => f i) (fun i => (hf i).continuous) fun i => hs i
  obtain ⟨C₂, C20, hC₂⟩ := copiesTest_bound (f := fun i : {i // i ∉ K} => f i) (fun i => (hf i).continuous) fun i => hs i
  let C := C₁+C₂+1
  have C0 : 0 < C := by positivity
  let ε' := ε/(4*C)
  have ε0 : 0 < ε' := by positivity
  obtain ⟨hP, sP⟩ : ContDiff ℝ ∞ (copiesTest (Γ := Γ) (I := I) f) ∧ HasCompactSupport (copiesTest (Γ := Γ) (I := I) f) :=
    copies_test hf hs
  obtain ⟨CP, hCP⟩ := sP.exists_bound_of_continuous hP.continuous
  filter_upwards [in₁ ε' ε0, in₂ ε' ε0, replace_step hd D (side (ι := ι) (I := I)) (fun l => w l.2) (fun l => hκ l.2) hP sP
    (half_pos hε), tendsto_natCast_atTop_atTop.eventually_gt_atTop (d:ℝ)] with n H1 H2 H3 hn S S0 S1 h hh hS R R0 RS hR across
  let Z r := symmetry (v r)
  let P : (Labels Γ ι I → ℝ) → ℝ := copiesTest f
  let h₁ (i j : {i // i ∈ K}) := h i j
  let h₂ (i j : {i // i ∉ K}) := h i j
  let a₁ (B : Fin n × Fin n → Bool) := treeProd d z w κ (fun i : {i // i ∈ K} => f i) R h₁ n (graphOf B)
  let a₂ (B : Fin n × Fin n → Bool) := treeProd d z w κ (fun i : {i // i ∉ K} => f i) R h₂ n (graphOf B)
  let b₁ (B : Fin n × Fin n → Bool) := rootProd d v z w κ (fun i : {i // i ∈ K} => f i) R h₁ n (graphOf B)
  let b₂ (B : Fin n × Fin n → Bool) := rootProd d v z w κ (fun i : {i // i ∉ K} => f i) R h₂ n (graphOf B)
  have p := tilt_anti d0 hn.le RS
  have r := tilt_lt_one d0 hn S
  -- the completions given the graph retained at R
  have tree (A : Fin n × Fin n → Bool) : treeProd d z w κ f S h n (graphOf A) =
      filling (tilt d S n) (tilt d R n) A fun B => a₁ B*a₂ B := by
    have t := splits_groups_mean hn hh hS (ENNReal.ofReal_le_ofReal RS) (Subtype.val : {i // i ∈ K} → ι)
      (Subtype.val : {i // i ∉ K} → ι) (fun a b => across a a.2 b b.2) (fun _ _ => hR _ _) (fun _ _ => hR _ _)
      (fun X => ∏ i : {i // i ∈ K}, f i (cnt d z w κ n (fill (graphOf A) (X i))))
      fun X => ∏ i : {i // i ∉ K}, f i (cnt d z w κ n (fill (graphOf A) (X i)))
    simp only [← fill_assoc, keep_ofReal _ S0, keep_ofReal _ R0] at t
    rw [← fill_mean p r A fun B => a₁ (fun k => B k.1 k.2)*a₂ fun k => B k.1 k.2]
    refine Eq.trans ?_ t
    exact integral_congr_ae (.of_forall fun y =>
      (prod_groups K fun i => f i (cnt d z w κ n (fill (graphOf A) (splitCopy i y)))).symm)
  -- the Gaussian means at R and at S
  obtain ⟨u, hu⟩ := rows_square (rootCoef R h)
  have cu (i j) : rowCorr u i j = R-(h i j).toReal := by rw [hu, rootCoef_corr R0 hh hR]
  have mP : Measurable P := hP.continuous.measurable
  have gauss (B : Fin n × Fin n → Bool) : slotMean side Z (fun l => κ l.2) P (rowPart u) 0
      (fun l => rootData d z w R n (graphOf B) l.1.1 l.2) = b₁ B*b₂ B := by
    rw [slotMean_rows Z κ (F := P) hP.continuous hCP]
    have e : rowCorr (addRow 0 u) = rowCorr (rootCoef R h) := by
      funext i j; rw [addRow_corr le_rfl, zero_add, hu]
    rw [rowsMean_congr Z κ e mP]
    have m₁ : Measurable (copiesTest (Γ := Γ) (I := I) fun i : {i // i ∈ K} => f i) :=
      (copiesTest_continuous (f := fun i : {i // i ∈ K} => f i) fun i => (hf i).continuous).measurable
    have m₂ : Measurable (copiesTest (Γ := Γ) (I := I) fun i : {i // i ∉ K} => f i) :=
      (copiesTest_continuous (f := fun i : {i // i ∉ K} => f i) fun i => (hf i).continuous).measurable
    have g := rowsMean_groups Z κ (rootCoef R h) (Subtype.val : {i // i ∈ K} → ι) (Subtype.val : {i // i ∉ K} → ι)
      (fun a b => by rw [rootCoef_corr R0 hh hR, across a a.2 b b.2, ENNReal.toReal_ofReal R0, sub_self]) m₁ m₂
      (rootData d z w R n (graphOf B))
    have s : P = fun x => copiesTest (fun i : {i // i ∈ K} => f i) (fun l => x ((l.1.1, l.1.2), l.2))*
        copiesTest (fun i : {i // i ∉ K} => f i) fun l => x ((l.1.1, l.1.2), l.2) :=
      funext fun x => (prod_groups K fun i => f i fun q => x ((q.1, i), q.2)).symm
    rw [s, g]
    congr 1
    · refine rowsMean_congr Z κ (funext fun i => funext fun j => ?_) m₁ _
      rw [rootCoef_corr R0 (hh.comp _) fun _ _ => hR _ _]; exact rootCoef_corr R0 hh hR i j
    · refine rowsMean_congr Z κ (funext fun i => funext fun j => ?_) m₂ _
      rw [rootCoef_corr R0 (hh.comp _) fun _ _ => hR _ _]; exact rootCoef_corr R0 hh hR i j
  have root (A : Fin n × Fin n → Bool) : slotMean side Z (fun l => κ l.2) P (rowPart u) (S-R)
      (fun l => rootData d z w S n (graphOf A) l.1.1 l.2) = rootProd d v z w κ f S h n (graphOf A) := by
    rw [slotMean_rows Z κ (F := P) hP.continuous hCP]
    refine rowsMean_congr Z κ (funext fun i => funext fun j => ?_) mP _
    rw [addRow_corr (sub_nonneg.2 RS), cu, rootCoef_corr S0 hh hS]; ring
  -- the step from R to S
  have S2 : avg (tilt d S n) (fun A : Fin n × Fin n → Bool => |filling (tilt d S n) (tilt d R n) A (fun B => b₁ B*b₂ B)-
      rootProd d v z w κ f S h n (graphOf A)|) ≤ ε/2 := by
    have := H3 R S R0 RS S1 (rowPart u) fun r l => by rw [rowPart_diag, cu, hh.self]; simp
    change avg _ (fun A : Fin n × Fin n → Bool => |filling _ _ A (fun B => slotMean side Z (fun l => κ l.2) P (rowPart u) 0
      fun l => rootData d z w R n (graphOf B) l.1.1 l.2)-slotMean side Z (fun l => κ l.2) P (rowPart u) (S-R)
        fun l => rootData d z w S n (graphOf A) l.1.1 l.2|) ≤ ε/2 at this
    simpa only [gauss, root] using this
  -- the step from 0 to R
  have S3 : avg (tilt d R n) (fun B => |a₁ B*a₂ B-b₁ B*b₂ B|) ≤ ε/2 := by
    have c₁ B : |b₁ B| ≤ C := (rowsMean_bound Z κ _ (fun x => hC₁ _) _).trans (by simp only [C]; linarith)
    have c₂ B : |a₂ B| ≤ C := (treeProd_bound hC₂ _ _ _ _).trans (by simp only [C]; linarith)
    refine (avg_mono (tilt d R n).2.1 (tilt d R n).2.2 fun B =>
      (?_ : _ ≤ C*|a₁ B-b₁ B|+C*|a₂ B-b₂ B|)).trans ?_
    · rw [show a₁ B*a₂ B-b₁ B*b₂ B = a₂ B*(a₁ B-b₁ B)+b₁ B*(a₂ B-b₂ B) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      gcongr
      · exact c₂ B
      · exact c₁ B
    · rw [avg_add, avg_mul, avg_mul]
      calc _ ≤ C*ε'+C*ε' := by
            gcongr
            · exact H1 R R0 (RS.trans S1) h₁ (hh.comp _) fun _ _ => hR _ _
            · exact H2 R R0 (RS.trans S1) h₂ (hh.comp _) fun _ _ => hR _ _
        _ = ε/2 := by simp only [ε']; field_simp; ring
  refine (avg_mono (tilt d S n).2.1 (tilt d S n).2.2 fun A : Fin n × Fin n → Bool =>
    (?_ : _ ≤ filling (tilt d S n) (tilt d R n) A (fun B => |a₁ B*a₂ B-b₁ B*b₂ B|)+
      |filling (tilt d S n) (tilt d R n) A (fun B => b₁ B*b₂ B)-rootProd d v z w κ f S h n (graphOf A)|)).trans ?_
  · rw [tree]
    refine (abs_sub_le _ (filling (tilt d S n) (tilt d R n) A fun B => b₁ B*b₂ B) _).trans (add_le_add_left ?_ _)
    rw [← filling_sub]
    exact filling_abs p r (tilt d R n).2.2 A _
  · rw [avg_add, avg_filling r]
    linarith

/-- The largest split time R divides a tree into two groups which separate at R. -/
lemma tree_top [Nontrivial ι] {h : ι → ι → ℝ≥0∞} (H : SplitTimes h) : ∃ K : Finset ι, K.Nonempty ∧ K ≠ univ ∧
    ∃ i j, (∀ a b, h a b ≤ h i j) ∧ ∀ a ∈ K, ∀ b ∉ K, h a b = h i j := by
  let T : Finset (ι × ι) := {p | p.1 ≠ p.2}
  obtain ⟨x, x', xy⟩ := exists_pair_ne ι
  obtain ⟨⟨i, j⟩, hp, top⟩ := T.exists_max_image (fun p => h p.1 p.2) ⟨(x, x'), by simpa [T] using xy⟩
  have ij : i ≠ j := by simpa [T] using hp
  have all (a b) : h a b ≤ h i j := by
    by_cases ab : a = b
    · rw [ab, H.self]; exact zero_le
    · exact top (a, b) (by simpa [T] using ab)
  refine ⟨insert i (univ.filter fun k => h i k < h i j), insert_nonempty _ _, fun e => ?_, i, j, all, fun a ha b hb => ?_⟩
  · have := mem_univ j; rw [← e] at this; simp [ij.symm] at this
  · simp only [mem_insert, mem_filter, mem_univ, true_and, not_or, not_lt] at ha hb
    refine le_antisymm (all a b) ?_
    rcases ha with rfl | ha
    · exact hb.2
    · exact (le_max_iff.1 (hb.2.trans (H.ultra i b a))).resolve_left ha.not_ge

/-- **Products of tests.** The completions of a tree are Gaussian copies, uniformly in the split times. -/
theorem trees_close [Nonempty I] (hd : 1 < (d:ℝ)) (D : Directions v z) (hκ : ∀ q, 0 < κ q) {f : ι → (Γ × I → ℝ) → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hs : ∀ i, HasCompactSupport (f i)) : TreesClose d v z w κ f := by
  induction hc : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | _ c ih =>
  subst hc
  rcases isEmpty_or_nonempty ι with _ | _
  · exact trees_none f
  rcases subsingleton_or_nontrivial ι with _ | _
  · have : Unique ι := uniqueOfSubsingleton (Classical.arbitrary ι)
    convert trees_one hd D hκ hf hs
  intro ε hε
  have small (K : Finset ι) (hK : K.Nonempty ∧ K ≠ univ) := trees_step hd D (w := w) hκ hf hs K
    (ih _ (by
      rw [Fintype.card_coe]; exact card_lt_univ_of_notMem (not_forall.1 (mt eq_univ_iff_forall.2 hK.2)).choose_spec)
      (fun i => hf i) (fun i => hs i) rfl)
    (ih _ (Fintype.card_subtype_lt (x := hK.1.choose) (by simpa using hK.1.choose_spec))
      (fun i => hf i) (fun i => hs i) rfl) hε
  filter_upwards [eventually_all.2 fun K : {K : Finset ι // K.Nonempty ∧ K ≠ univ} => small K K.2] with n H S S0 S1 h hh hS
  obtain ⟨K, K0, K1, i, j, all, across⟩ := tree_top hh
  have e : ENNReal.ofReal (h i j).toReal = h i j := ENNReal.ofReal_toReal ((hS i j).trans_lt ENNReal.ofReal_lt_top).ne
  exact H ⟨K, K0, K1⟩ S S0 S1 h hh hS (h i j).toReal ENNReal.toReal_nonneg (ENNReal.toReal_le_of_le_ofReal S0 (hS i j))
    (by rwa [e]) (by rwa [e])

end SparseEdge.Prediction
