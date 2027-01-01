module

public import SparseEdge.Prediction.MixedLaw
public import SparseEdge.Prediction.SplitsTreeRoot

@[expose] public section


/-! # Splitting off one branch

A `CopyFamily` has the counts of Δ_q + √T G_i, for Gaussian copies with the correlations C(h_ij). The mean of a test of
some of the copies depends only on the times between these (`mean_comp`).

Let all times within a set B of copies be at most s, and all times between B and the other copies at least s. For a test f
of the copies in B and a test g of the others, the mean of f·g differs from the product of the means by at most
sup|g|·√V, where V is the covariance of the values of f on two groups like B which separate at the time s
(`branch_split`). For the proof take k groups like B which separate at s, all at the distances of B from the other copies.
This is again an array of split times (`fan_split`). The mean of f·g is the same for each group, so f may be replaced by
the average over the groups. The variance of the average is V up to O(1/k). In particular V ≥ 0. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
noncomputable section
namespace SparseEdge.Prediction
open Bulk.EdgeMixed (space distLaw)
open MicroLaw Resolvent

/-! ### The average of exchangeable variables -/

/-- Bounded variables with the common mean m, with mean products at most m² + v, and with the same mean product c with Y. -/
private lemma average_split {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {k : ℕ} (hk : 0 < k)
    {X : Fin k → Ω → ℝ} {Y : Ω → ℝ} (mX : ∀ l, Measurable (X l)) (mY : Measurable Y) {B m v c : ℝ}
    (low : -B^2 ≤ m^2+v)
    (bX : ∀ l x, |X l x| ≤ B) (bY : ∀ x, |Y x| ≤ B) (mean : ∀ l, ∫ x, X l x ∂μ = m)
    (pair : ∀ l l', l ≠ l' → ∫ x, X l x*X l' x ∂μ ≤ m^2+v) (cross : ∀ l, ∫ x, X l x*Y x ∂μ = c) :
    0 ≤ v+2*B^2/k ∧ |c-m*∫ x, Y x ∂μ| ≤ B*√(v+2*B^2/k) := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have : Nonempty Ω := μ.nonempty_of_neZero
  have B0 : 0 ≤ B := (abs_nonneg _).trans (bY (Classical.arbitrary Ω))
  have int {f : Ω → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
    .of_bound hf.aestronglyMeasurable C (.of_forall hC)
  have bm {a b : ℝ} (ha : |a| ≤ B) (hb : |b| ≤ B) : |a*b| ≤ B*B := by
    rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) B0
  let S (x : Ω) := (∑ l, X l x)/k
  have mS : Measurable S := (Finset.measurable_fun_sum _ fun l _ => mX l).div_const _
  have bS (x) : |S x| ≤ B := by
    rw [abs_div, abs_of_pos k0, div_le_iff₀ k0]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun l _ => bX l x).trans_eq (by simp [mul_comm]))
  have eS : ∫ x, S x ∂μ = m := by
    simp only [S]
    rw [integral_div, integral_finsetSum _ fun l _ => int (mX l) (bX l)]
    simp only [mean, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  have eY : ∫ x, S x*Y x ∂μ = c := by
    simp only [S, div_mul_eq_mul_div, sum_mul]
    rw [integral_div, integral_finsetSum _ fun l _ => show Integrable (fun x => X l x*Y x) μ from
      int ((mX l).mul mY) fun x => bm (bX l x) (bY x)]
    simp only [cross, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  have ip (l l') : Integrable (fun x => X l x*X l' x) μ := int ((mX l).mul (mX l')) fun x => bm (bX l x) (bX l' x)
  have sq : ∫ x, S x^2 ∂μ ≤ m^2+v+2*B^2/k := by
    have e (x) : S x^2 = (∑ l, ∑ l', X l x*X l' x)/(k:ℝ)^2 := by simp only [S, div_pow, pow_two (∑ l, _), sum_mul_sum]
    simp only [e]
    rw [integral_div, integral_finsetSum _ fun l _ => integrable_finsetSum _ fun l' _ => ip l l', div_le_iff₀ (by positivity)]
    have t (l l' : Fin k) : ∫ x, X l x*X l' x ∂μ ≤ m^2+v+if l = l' then 2*B^2 else 0 := by
      split_ifs with h
      · subst h
        have := (le_abs_self _).trans (norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => X l x*X l x)
          (.of_forall fun x => bm (bX l x) (bX l x)))
        rw [probReal_univ] at this; linarith
      · simpa using pair l l' h
    refine (sum_le_sum fun l _ => (integral_finsetSum _ fun l' _ => ip l l').trans_le (sum_le_sum fun l' _ => t l l')).trans_eq ?_
    simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  -- the variance of the average
  have L : MemLp S 2 μ := .of_bound mS.aestronglyMeasurable B (.of_forall bS)
  have var : ∫ x, (S x-m)^2 ∂μ ≤ v+2*B^2/k := by
    have a := ProbabilityTheory.variance_eq_integral (μ := μ) mS.aemeasurable
    rw [ProbabilityTheory.variance_eq_sub L, eS] at a
    rw [← a]; simp only [Pi.pow_apply]; linarith
  have pos := (integral_nonneg (μ := μ) fun x => sq_nonneg (S x-m)).trans var
  refine ⟨pos, ?_⟩
  have L' : MemLp (fun x => |S x-m|) 2 μ := (L.sub (memLp_const m)).norm
  have i1 := L'.integrable one_le_two
  have abs1 : ∫ x, |S x-m| ∂μ ≤ √(v+2*B^2/k) := by
    refine Real.le_sqrt_of_sq_le (le_trans ?_ var)
    have := ProbabilityTheory.variance_nonneg (fun x => |S x-m|) μ
    rw [ProbabilityTheory.variance_eq_sub L'] at this
    simpa using this
  have e : c-m*∫ x, Y x ∂μ = ∫ x, (S x-m)*Y x ∂μ := by
    simp only [sub_mul]
    rw [integral_sub (show Integrable (fun x => S x*Y x) μ from int (mS.mul mY) fun x => bm (bS x) (bY x))
      ((int mY bY).const_mul m), eY, integral_const_mul]
  rw [e]
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (i1.const_mul B)
    (.of_forall fun x => ?_)).trans ?_)
  · dsimp only; rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (bY x) (abs_nonneg _)
  · rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left abs1 B0

/-! ### Families of copies -/

/-- The mean of a bounded test is bounded. -/
lemma mixedMean_bound {ι I K : Type} [Fintype K] {n : ℕ} (N : Noise) (κ : I → ℝ) {F : (ι × I → ℝ) → ℝ} {B : ℝ}
    (hB : ∀ x, |F x| ≤ B) (T : ℝ) (a : ι → K → ℝ) (Δ : I → Matrix (Fin n) (Fin n) ℂ) : |mixedMean N κ F T a Δ| ≤ B := by
  have := norm_integral_le_of_norm_le_const (μ := partsLaw N K n)
    (f := fun g => F fun q => reg (κ q.2) (Δ q.2+√T • N.mat (mixed a q.1 g))) (.of_forall fun _ => hB _)
  rwa [probReal_univ, mul_one] at this

/-- The counts of Δ_q + √T G_i at the widths κ_q, for Gaussian copies with the correlations C(h_ij). -/
structure CopyFamily (N : Noise) (I : Type) where
  size : ℕ
  κ : I → ℝ
  T : ℝ
  C : ℝ≥0∞ → ℝ
  anti : Antitone C
  top : C ∞ = 0
  Δ : I → Matrix (Fin size) (Fin size) ℂ

variable {N : Noise} {I ι κ : Type} [Fintype ι] [Fintype κ] {h : ι → ι → ℝ≥0∞} {s : ℝ≥0∞}

/-- The product of the values of f on two groups. -/
def twice (f : (ι × I → ℝ) → ℝ) (x : (ι ⊕ ι) × I → ℝ) : ℝ := f (fun q => x (.inl q.1, q.2))*f fun q => x (.inr q.1, q.2)

namespace CopyFamily
variable (P : CopyFamily N I)

/-- The counts as a function of the independent Gaussian matrices. -/
def counts (h : ι → ι → ℝ≥0∞) (g : Finset ι → space N P.size) (q : ι × I) : ℝ :=
  reg (P.κ q.2) (P.Δ q.2+√P.T • N.mat (mixed (splitCoef P.C h) q.1 g))

/-- The mean of a test of the counts of all copies. -/
def mean (h : ι → ι → ℝ≥0∞) (F : (ι × I → ℝ) → ℝ) : ℝ := mixedMean N P.κ F P.T (splitCoef P.C h) P.Δ

omit [Fintype ι] in
private lemma measurable_copyCount (q : ι × I) : Measurable fun G : ι → space N P.size =>
    reg (P.κ q.2) (P.Δ q.2+√P.T • N.mat (G q.1)) := measurable_reg fun i j =>
  ((((measurable_mat N).comp (measurable_pi_apply q.1)).eval_matrix (i := i) (j := j)).const_smul (√P.T)).const_add (P.Δ q.2 i j)

attribute [local irreducible] reg Noise.mat in
lemma measurable_counts (h : ι → ι → ℝ≥0∞) : Measurable (P.counts h) := measurable_pi_iff.2 fun q =>
  (P.measurable_copyCount q).comp (f := fun g i => mixed (splitCoef P.C h) i g)
    (Measurable.of_eval fun i => mixed_measurable _ i)

/-- **Subfamilies.** The mean of a test of the copies e(a) depends only on the times between them. -/
theorem mean_comp (H : SplitTimes h) (e : κ → ι) {F : (κ × I → ℝ) → ℝ} (hF : Measurable F) :
    P.mean h (fun x => F fun q => x (e q.1, q.2)) = P.mean (fun a b => h (e a) (e b)) F := by
  have c : rowCorr (fun a => splitCoef P.C h (e a)) = rowCorr (splitCoef P.C fun a b => h (e a) (e b)) := by
    funext a b
    exact (rowCorr_split H P.anti P.top (e a) (e b)).trans (rowCorr_split (H.comp e) P.anti P.top a b).symm
  exact mixed_integral c (f := fun G => F fun q => reg (P.κ q.2) (P.Δ q.2+√P.T • N.mat (G q.1)))
    (hF.comp (measurable_pi_iff.2 fun q => P.measurable_copyCount q))

lemma mean_bound {F : (ι × I → ℝ) → ℝ} {B : ℝ} (hB : ∀ x, |F x| ≤ B) : |P.mean h F| ≤ B :=
  mixedMean_bound _ _ hB _ _ _

/-- The covariance of the values of f on two groups with the times h which separate at s. -/
def gap (h : ι → ι → ℝ≥0∞) (s : ℝ≥0∞) (f : (ι × I → ℝ) → ℝ) : ℝ :=
  P.mean (groupTimes h h s) (twice f)-P.mean h f^2

end CopyFamily

open Classical in
/-- Several groups like p which separate at the time s, together with all other copies. -/
def fanTimes (p : ι → Prop) (h : ι → ι → ℝ≥0∞) (s : ℝ≥0∞) {k : ℕ} (x y : ι × Fin k) : ℝ≥0∞ :=
  if p x.1 ∧ p y.1 ∧ x.2 ≠ y.2 then s else h x.1 y.1

open Classical in
omit [Fintype ι] in
lemma fan_split (H : SplitTimes h) {p : ι → Prop} (lo : ∀ i j, p i → p j → h i j ≤ s) (hi : ∀ i j, p i → ¬p j → s ≤ h i j)
    (k : ℕ) : SplitTimes (fanTimes p h s (k := k)) where
  self x := by simp [fanTimes, H.self]
  symm x y := if_congr ⟨fun a => ⟨a.2.1, a.1, a.2.2.symm⟩, fun a => ⟨a.2.1, a.1, a.2.2.symm⟩⟩ rfl (H.symm _ _)
  ultra := by
    rintro ⟨i, a⟩ ⟨j, b⟩ ⟨l, c⟩
    have u := H.ultra i j l
    have hi' i j (pi : ¬p i) (pj : p j) := (hi j i pj pi).trans_eq (H.symm j i)
    simp only [fanTimes]
    by_cases pi : p i <;> by_cases pj : p j <;> by_cases pl : p l <;> by_cases ab : a = b <;> by_cases ac : a = c <;>
      by_cases cb : c = b <;> simp_all <;> grind

variable (P : CopyFamily N I)

attribute [local irreducible] reg Noise.mat in
/-- **Splitting off a branch.** -/
theorem branch_split (H : SplitTimes h) (p : ι → Prop) [DecidablePred p] (lo : ∀ i j, p i → p j → h i j ≤ s)
    (hi : ∀ i j, p i → ¬p j → s ≤ h i j) {f : ({i // p i} × I → ℝ) → ℝ} {g : ({i // ¬p i} × I → ℝ) → ℝ}
    (mf : Measurable f) (mg : Measurable g) {B : ℝ} (bf : ∀ x, |f x| ≤ B) (bg : ∀ x, |g x| ≤ B) :
    0 ≤ P.gap (fun i j : {i // p i} => h i j) s f ∧
    |P.mean h (fun x => f (fun q => x (q.1, q.2))*g fun q => x (q.1, q.2))-
      P.mean (fun i j : {i // p i} => h i j) f*P.mean (fun i j : {i // ¬p i} => h i j) g| ≤
        B*√(P.gap (fun i j : {i // p i} => h i j) s f) := by
  let t₁ (i j : {i // p i}) : ℝ≥0∞ := h i j
  let t₂ (i j : {i // ¬p i}) : ℝ≥0∞ := h i j
  change 0 ≤ P.gap t₁ s f ∧ |_-P.mean t₁ f*P.mean t₂ g| ≤ B*√(P.gap t₁ s f)
  have Hk (k : ℕ) := fan_split H lo hi k
  have mfg := (mf.comp (g := f) (f := fun (x : ι × I → ℝ) q => x (q.1, q.2)) (by fun_prop)).mul
    (mg.comp (g := g) (f := fun (x : ι × I → ℝ) q => x (q.1, q.2)) (by fun_prop))
  have mff := (mf.comp (g := f) (f := fun (x : ({i // p i} ⊕ {i // p i}) × I → ℝ) q => x (.inl q.1, q.2)) (by fun_prop)).mul
    (mf.comp (g := f) (f := fun (x : ({i // p i} ⊕ {i // p i}) × I → ℝ) q => x (.inr q.1, q.2)) (by fun_prop))
  have pair : P.mean (groupTimes t₁ t₁ s) (twice f) =
      P.mean t₁ f^2+P.gap t₁ s f := by rw [CopyFamily.gap]; ring
  have key (k : ℕ) := average_split (μ := partsLaw N (Finset (ι × Fin (k+1))) P.size) (Nat.succ_pos k)
    (X := fun l y => f fun q => P.counts (fanTimes p h s) y ((q.1, l), q.2))
    (Y := fun y => g fun q => P.counts (fanTimes p h s) y ((q.1, 0), q.2)) (B := B)
    (m := P.mean t₁ f) (v := P.gap t₁ s f)
    (c := P.mean h (fun x => f (fun q => x (q.1, q.2))*g fun q => x (q.1, q.2)))
    (fun l => mf.comp ((measurable_pi_iff.2 fun q => measurable_pi_apply _).comp (P.measurable_counts _)))
    (mg.comp ((measurable_pi_iff.2 fun q => measurable_pi_apply _).comp (P.measurable_counts _)))
    (by
      rw [← pair]
      refine (abs_le.1 (P.mean_bound fun x => ?_)).1
      rw [twice, abs_mul, pow_two]
      exact mul_le_mul (bf _) (bf _) (abs_nonneg _) ((abs_nonneg _).trans (bf 0)))
    (fun _ _ => bf _) (fun _ => bg _)
    (fun l => (P.mean_comp (Hk _) (fun i : {i // p i} => (i.1, l)) mf).trans (by simp [fanTimes, t₁]))
    (fun l l' ne => by
      rw [← pair]
      refine le_of_eq ((P.mean_comp (Hk _) (Sum.elim (fun i : {i // p i} => (i.1, l)) fun i : {i // p i} => (i.1, l')) mff).trans ?_)
      congr 1
      funext a b
      rcases a with a | a <;> rcases b with b | b <;> simp [fanTimes, groupTimes, t₁, a.2, b.2, ne, ne.symm])
    fun l => by
      refine Eq.trans ?_ ((P.mean_comp (Hk _) (fun i => (i, if p i then l else 0)) mfg).trans ?_)
      · refine integral_congr_ae (.of_forall fun y => ?_)
        refine congrArg₂ (· * ·) (congrArg f (funext fun q => ?_)) (congrArg g (funext fun q => ?_))
        · simp only [q.1.2, ite_true]; rfl
        · simp only [q.1.2, ite_false]; rfl
      · refine congrArg (fun t => P.mean t _) (funext fun a => funext fun b => ?_)
        simp only [fanTimes]
        split_ifs with c <;> simp_all
  have eY (k : ℕ) : ∫ y, g (fun q => P.counts (fanTimes p h s) y ((q.1, 0), q.2)) ∂partsLaw N (Finset (ι × Fin (k+1))) P.size =
      P.mean t₂ g := (P.mean_comp (Hk _) (fun i : {i // ¬p i} => (i.1, 0)) mg).trans (by simp [fanTimes, t₂])
  have lim : Tendsto (fun k : ℕ => P.gap t₁ s f+2*B^2/((k+1 : ℕ):ℝ)) atTop (𝓝 (P.gap t₁ s f)) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat (2*B^2)).comp (tendsto_add_atTop_nat 1)).const_add (P.gap t₁ s f)
  refine ⟨ge_of_tendsto' lim fun k => (key k).1, ge_of_tendsto' (lim.sqrt.const_mul B) fun k => ?_⟩
  have := (key k).2
  rwa [eY] at this

/-- The covariance of two groups is not negative. -/
lemma CopyFamily.gap_nonneg (H : SplitTimes h) (lo : ∀ i j, h i j ≤ s) {f : (ι × I → ℝ) → ℝ} (mf : Measurable f) {B : ℝ}
    (bf : ∀ x, |f x| ≤ B) : 0 ≤ P.gap h s f := by
  let e (i : ι) : {_i : ι // True} := ⟨i, trivial⟩
  let H' : SplitTimes fun i j : {_i : ι // True} => h i j := H.comp Subtype.val
  have key := (branch_split P H (fun _ => True) (fun i j _ _ => lo i j) (fun _ _ _ a => (a trivial).elim)
    (f := fun x => f fun q => x (e q.1, q.2)) (g := fun _ => 0) (B := B) (mf.comp (by fun_prop)) measurable_const
    (fun _ => bf _) fun _ => by simpa using (abs_nonneg _).trans (bf 0)).1
  have mff := (mf.comp (g := f) (f := fun (x : (ι ⊕ ι) × I → ℝ) q => x (.inl q.1, q.2)) (by fun_prop)).mul
    (mf.comp (g := f) (f := fun (x : (ι ⊕ ι) × I → ℝ) q => x (.inr q.1, q.2)) (by fun_prop))
  have a := P.mean_comp H' e mf
  have H₂ : SplitTimes (groupTimes (fun i j : {_i : ι // True} => h i j) (fun i j : {_i : ι // True} => h i j) s) :=
    groupTimes_split H' H' (fun i j => lo i j) fun i j => lo i j
  have b := P.mean_comp H₂ (Sum.map e e) mff
  have c : (fun a b : ι ⊕ ι => groupTimes (fun i j : {_i : ι // True} => h i j) (fun i j : {_i : ι // True} => h i j) s (Sum.map e e a)
      (Sum.map e e b)) = groupTimes h h s := by funext a b; rcases a with a | a <;> rcases b with b | b <;> rfl
  rw [c] at b
  unfold CopyFamily.gap at key ⊢
  exact key.trans_eq (congrArg₂ (· - ·) b (congrArg (·^2) a))

end SparseEdge.Prediction
