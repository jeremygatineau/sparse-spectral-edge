module

public import SparseEdge.Entrance.Character
public import SparseEdge.Gauss.Limit
public import SparseEdge.Gauss.MatrixWeights
public import SparseEdge.Tools.InProbability

@[expose] public section


/-! # From the law of the traces to the mixture

`gaussian_limit` gives the Gaussian expectation of one list with small weights. Here the lists come
from random matrices, and the theorem is used along the filter of convergence in probability.

* `mean_sub_limit` is `gaussian_limit` along any filter.
* `matrix_sub_limit` replaces the hypotheses on the list by hypotheses on three resolvent traces, by
  `list_of_bend`.
* `mixture_of_pair` gives the mixture when the traces and a statistic converge jointly
  to a pair. The offsets may change with the size. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace SparseEdge.MicroLaw

section list
variable {J : Type*} [Fintype J] [DecidableEq J] {η : J → ℝ} {F : (J → ℝ) → ℝ} {α : Type*} {l : Filter α}
  {T : α → ℝ} {c ε : ℝ}

/-- **`gaussian_limit` along a filter.** If the weights of the lists are at most a negative power of the
time, the excess is asymptotic to the variable p and the sum of squares tends to c, then the
Gaussian expectations are asymptotic to L(p,c). -/
theorem mean_sub_limit (he : ∀ j, 0 < η j) (hF : ContDiff ℝ ∞ F) (hs : HasCompactSupport F) (Z : Noise)
    {N : α → ℕ} {b : ∀ x, Fin (N x) → ℝ} {p : α → ℝ} (hc : 0 ≤ c) (hε : 0 < ε)
    (hT : Tendsto T l atTop) (hb : ∀ᶠ x in l, ∀ j, 0 < b x j ∧ b x j < T x^(-ε))
    (h1 : Tendsto (fun x => excess (b x) (T x)-p x) l (𝓝 0))
    (h2 : Tendsto (fun x => square (b x)) l (𝓝 c)) :
    Tendsto (fun x => mean Z η F (b x) (T x)-limitA Z η F (p x) c) l (𝓝 0) := by
  obtain ⟨E, E0, h⟩ := gaussian_limit he hF hs Z
  have hM := (tendsto_rpow_neg_atTop hε).comp hT
  have lim := (((h1.abs.add (h2.sub_const c).abs).add (h2.mul hM)).add
    (tendsto_const_nhds.div_atTop hT (a := (1:ℝ)))).const_mul E
  simp only [sub_self, abs_zero, mul_zero, add_zero] at lim
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [hT.eventually_ge_atTop 1, hb] with x t b0
  refine (h _ (b x) (T x) (p x) c hc (fun j => (b0 j).1) t).trans (mul_le_mul_of_nonneg_left ?_ E0)
  have s : ∑ i, b x i^3 ≤ square (b x)*T x^(-ε) := by
    rw [square, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (b0 i).2.le (sq_nonneg _)
  unfold excess square at *; dsimp only [Function.comp_apply]; linarith

/-- The Gaussian expectation of the list of a matrix, in terms of the traces of the matrix. -/
theorem matrix_sub_limit (he : ∀ j, 0 < η j) (hF : ContDiff ℝ ∞ F) (hs : HasCompactSupport F) (Z : Noise)
    {n : α → ℕ} {Q : ∀ x, Matrix (Fin (n x)) (Fin (n x)) ℂ} {a : α → ℝ} (ha : ∀ x, 0 < a x)
    (ht : ∀ x, 0 < T x) (hT : Tendsto T l atTop) (hc : 0 ≤ c) (hε : 0 < ε)
    (hW : Tendsto (fun x => T x^ε*min 1 (matrixBend (Q x) (a x) (T x))) l (𝓝 0))
    (hV : Tendsto (fun x => matrixTest (Q x) (a x) (T x) 2-matrixTest (Q x) (a x) (T x) 1+c) l (𝓝 0)) :
    Tendsto (fun x => mean Z η F (inverseList (Q x) (a x) (T x)) (T x)-
      limitA Z η F (matrixTest (Q x) (a x) (T x) 1+c) c) l (𝓝 0) := by
  have W0 x := matrixBend_nonneg (Q x) (ha x) (ht x)
  have small : ∀ᶠ x in l, matrixBend (Q x) (a x) (T x) < T x^(-ε)/12 ∧ T x^(-ε) ≤ 1 := by
    filter_upwards [hW.eventually_lt_const (show (0:ℝ) < 1/12 by norm_num), hT.eventually_ge_atTop 1]
      with x h t
    have p : T x^(-ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos t (by linarith)
    have q := mul_lt_mul_of_pos_left h (Real.rpow_pos_of_pos (ht x) (-ε))
    rw [← mul_assoc, ← Real.rpow_add (ht x), neg_add_cancel, Real.rpow_zero, one_mul, mul_one_div] at q
    exact ⟨(min_lt_iff.1 q).resolve_left (by linarith), p⟩
  have lW : Tendsto (fun x => matrixBend (Q x) (a x) (T x)) l (𝓝 0) :=
    squeeze_zero' (.of_forall W0) (small.mono fun x h => h.1.le)
      (by simpa using ((tendsto_rpow_neg_atTop hε).comp hT).div_const 12)
  have lr := hV.abs.add (lW.const_mul 48)
  rw [abs_zero, mul_zero, add_zero] at lr
  have list := (small.and (hT.eventually_ge_atTop 1)).mono fun x h =>
    list_of_bend (Q x) (ha x) (ht x) c (θ := T x^(-(ε/3)))
      (Real.rpow_le_one_of_one_le_of_nonpos h.2 (by linarith)) (by
        rw [← Real.rpow_mul_natCast (ht x).le, show -(ε/3)*(3:ℕ) = -ε by push_cast; ring]; linarith [h.1.1])
    (Real.rpow_nonneg (ht x).le _)
  refine mean_sub_limit he hF hs Z hc (by positivity : 0 < ε/3) hT (list.mono fun x h => h.1)
    (squeeze_zero_norm' (list.mono fun x h => h.2.1) lr) ?_
  exact tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' (list.mono fun x h => h.2.2) lr)

end list

/-- Two products of factors bounded by B ≥ 1. -/
lemma prod_diff {Γ : Type*} (S : Finset Γ) {f g : Γ → ℝ} {B : ℝ} (hB : 1 ≤ B) (hf : ∀ r, |f r| ≤ B)
    (hg : ∀ r, |g r| ≤ B) : |∏ r ∈ S, f r-∏ r ∈ S, g r| ≤ B^S.card*∑ r ∈ S, |f r-g r| := by
  classical
  have B0 : 0 ≤ B := by linarith
  induction S using Finset.induction_on with
  | empty => simp
  | insert r S hr ih =>
    rw [Finset.prod_insert hr, Finset.prod_insert hr, Finset.sum_insert hr, Finset.card_insert_of_notMem hr]
    have p : |∏ r ∈ S, f r| ≤ B^S.card := by
      rw [Finset.abs_prod]
      calc _ ≤ ∏ _r ∈ S, B := Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => hf i
        _ = _ := by simp
    have e : f r*∏ r ∈ S, f r-g r*∏ r ∈ S, g r
        = (f r-g r)*∏ r ∈ S, f r+g r*(∏ r ∈ S, f r-∏ r ∈ S, g r) := by ring
    have B1 : B^S.card ≤ B^(S.card+1) := pow_le_pow_right₀ hB (Nat.le_succ _)
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, mul_add]
    refine add_le_add ?_ ?_
    · rw [mul_comm]; gcongr; exact p.trans B1
    · calc _ ≤ B*(B^S.card*∑ r ∈ S, |f r-g r|) := by gcongr; exact hg r
        _ = _ := by ring

variable {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (P i)]
  {Γ : Type*} [Fintype Γ] {N : ℕ → ℕ} {Q : Γ → ∀ i, Ω i → Matrix (Fin (N i)) (Fin (N i)) ℂ}
  {a T : ℕ → ℝ} {s : ∀ i, Ω i → ℝ} {o : Γ → ℕ → ℝ} {c ε O : ℝ}
  {J : Γ → Type*} [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)] {η : ∀ r, J r → ℝ} {F : ∀ r, (J r → ℝ) → ℝ}

/-- The vector (U,S) of the shifted traces U = V_k+o_r+ck, k = 1, 2, 3, and the score. -/
def traceVector (Q : Γ → ∀ i, Ω i → Matrix (Fin (N i)) (Fin (N i)) ℂ) (a T : ℕ → ℝ) (o : Γ → ℕ → ℝ) (c : ℝ)
    (s : ∀ i, Ω i → ℝ) (i : ℕ) (w : Ω i) : (Γ × Fin 3 → ℝ) × ℝ :=
  (fun α => matrixTest (Q α.1 i w) (a i) (T i) (α.2+1)+o α.1 i+c*(α.2+1), s i w)

/-- **The mixture from the law of the traces**, for any limit law μ of the pair (P, S). -/
theorem mixture_of_vector [∀ i, Finite (Ω i)] [∀ i, MeasurableSingletonClass (Ω i)]
    {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    (ha : ∀ i, 0 < a i) (ht : ∀ i, 0 < T i) (hT : Tendsto T atTop atTop) (hc : 0 ≤ c) (hε : 0 < ε)
    (ho : ∀ r i, |o r i| ≤ O)
    (law : TendstoInDistribution (traceVector Q a T o c s) atTop (fun p : ℝ × ℝ => (fun _ => p.1, p.2)) P
      μ)
    (bend : ∀ r, Tendsto (fun i => T i^ε*∫ w, min 1 (matrixBend (Q r i w) (a i) (T i)) ∂P i) atTop (𝓝 0))
    (he : ∀ r j, 0 < η r j) (hF : ∀ r, ContDiff ℝ ∞ (F r)) (hs : ∀ r, HasCompactSupport (F r))
    (Z : Γ → Noise) {g : ((Γ × Fin 3 → ℝ) × ℝ) → ℝ} (hg : Continuous g) {G : ℝ} (hG : ∀ x, |g x| ≤ G) :
    Tendsto (fun i => ∫ w, g (traceVector Q a T o c s i w)*∏ r, mean (Z r) (η r) (F r) (inverseList (Q r i w) (a i) (T i))
        (T i) ∂P i-
      ∫ p, g (fun _ => p.1, p.2)*∏ r, limitA (Z r) (η r) (F r) (p.1-o r i) c ∂μ) atTop (𝓝 0) := by
  choose A hA using fun r => (hF r).continuous.bounded_above_of_compact_support (hs r)
  obtain ⟨B, hB⟩ := Finite.bddAbove_range A
  let D := max 1 B
  have D1 : 1 ≤ D := le_max_left _ _
  have hD r x : ‖F r x‖ ≤ D := (hA r x).trans ((hB ⟨r, rfl⟩).trans (le_max_right _ _))
  have G0 : 0 ≤ G := (abs_nonneg _).trans (hG 0)
  let M r (x : Σ i, Ω i) := mean (Z r) (η r) (F r) (inverseList (Q r x.1 x.2) (a x.1) (T x.1)) (T x.1)
  let L r p := limitA (Z r) (η r) (F r) p c
  have m r x : |M r x| ≤ D := mean_bound (hD r) _ _
  have ℓ r p : |L r p| ≤ D := limitA_bound (he r) (hF r) (hs r) (hD r) hc
  have cL r : Continuous (L r) := limitA_continuous (he r) (hF r) (hs r) (Z r) hc
  have pr {f : Γ → ℝ} (h : ∀ r, |f r| ≤ D) (y) : |g y*∏ r, f r| ≤ G*D^Fintype.card Γ := by
    rw [abs_mul, Finset.abs_prod]
    exact mul_le_mul (hG y)
      ((Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun r _ => h r).trans_eq (by simp))
      (by positivity) G0
  let h (y : (Γ → ℝ) × (Γ × Fin 3 → ℝ) × ℝ) := g y.2*∏ r, L r (y.2.1 (r,0)-y.1 r)
  let f (x : Σ i, Ω i) := g (traceVector Q a T o c s x.1 x.2)*∏ r, M r x
  suffices small : ∀ K, IsCompact K →
      Tendsto (fun x => f x-h (fun r => o r x.1, traceVector Q a T o c s x.1 x.2))
        (inProbability P atTop ⊓ 𝓟 {x | traceVector Q a T o c s x.1 x.2 ∈ K}) (𝓝 0) by
    have := mean_sub_law (P := P) (X := traceVector Q a T o c s) (o := fun i r => o r i) (h := h) (f := f) law
      (isCompact_univ_pi fun _ => isCompact_Icc) (fun i r _ => abs_le.1 (ho r i))
      (by clear_value L; fun_prop)
      (fun y => pr (fun r => ℓ r _) _) (fun x => pr (fun r => m r _) _) small
    exact this
  intro K hK
  set l := inProbability P atTop ⊓ 𝓟 {x | traceVector Q a T o c s x.1 x.2 ∈ K}
  have one r : Tendsto (fun x => M r x-L r ((traceVector Q a T o c s x.1 x.2).1 (r,0)-o r x.1)) l (𝓝 0) := by
    have e (x : Σ i, Ω i) : (traceVector Q a T o c s x.1 x.2).1 (r,0)-o r x.1 =
        matrixTest (Q r x.1 x.2) (a x.1) (T x.1) 1+c := by simp [traceVector]; ring
    simp only [e]
    refine matrix_sub_limit (he r) (hF r) (hs r) (Z r) (fun x => ha _) (fun x => ht _)
      ((hT.comp tendsto_index).mono_left inf_le_left) hc hε (Tendsto.mono_left ?_ inf_le_left)
      (Tendsto.mono_left ?_ inf_le_left)
    · refine tendsto_of_mean (fun x => ?_) (by simpa only [integral_const_mul] using bend r)
      exact mul_nonneg (Real.rpow_nonneg (ht _).le _) (le_min zero_le_one (matrixBend_nonneg _ (ha _) (ht _)))
    · refine (null_of_law law (φ := fun y => y.1 (r,1)-y.1 (r,0)) (by fun_prop) (by simp)).congr fun x => ?_
      simp [traceVector]; ring_nf
  have sum := (tendsto_finsetSum Finset.univ fun r _ => (one r).abs).const_mul (G*D^Fintype.card Γ)
  simp only [abs_zero, Finset.sum_const_zero, mul_zero] at sum
  refine squeeze_zero_norm (fun x => ?_) sum
  change |g (traceVector Q a T o c s x.1 x.2)*∏ r, M r x-g (traceVector Q a T o c s x.1 x.2)*∏ r, L r _| ≤ _
  rw [← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul (hG _) (prod_diff _ D1 (fun r => m r x) fun r => ℓ r _) (abs_nonneg _) G0

/-- A weight depending on the score alone. -/
theorem mixture_of_pair [∀ i, Finite (Ω i)] [∀ i, MeasurableSingletonClass (Ω i)]
    {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    (ha : ∀ i, 0 < a i) (ht : ∀ i, 0 < T i) (hT : Tendsto T atTop atTop) (hc : 0 ≤ c) (hε : 0 < ε)
    (ho : ∀ r i, |o r i| ≤ O)
    (law : TendstoInDistribution (traceVector Q a T o c s) atTop (fun p : ℝ × ℝ => (fun _ => p.1, p.2)) P
      μ)
    (bend : ∀ r, Tendsto (fun i => T i^ε*∫ w, min 1 (matrixBend (Q r i w) (a i) (T i)) ∂P i) atTop (𝓝 0))
    (he : ∀ r j, 0 < η r j) (hF : ∀ r, ContDiff ℝ ∞ (F r)) (hs : ∀ r, HasCompactSupport (F r))
    (Z : Γ → Noise) {g : ℝ → ℝ} (hg : Continuous g) {G : ℝ} (hG : ∀ x, |g x| ≤ G) :
    Tendsto (fun i => ∫ w, g (s i w)*∏ r, mean (Z r) (η r) (F r) (inverseList (Q r i w) (a i) (T i))
        (T i) ∂P i-
      ∫ p, g p.2*∏ r, limitA (Z r) (η r) (F r) (p.1-o r i) c ∂μ) atTop (𝓝 0) :=
  mixture_of_vector (Q := Q) (g := fun y => g y.2) (s := s) (F := F) (η := η) ha ht hT hc hε ho law bend he hF hs Z (hg.comp continuous_snd) fun y => hG y.2

/-- The limiting functional depends continuously on all offsets, for any law of the pair. -/
lemma Drift.weighted_offsets {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ] (hc : 0 ≤ c) (heη : ∀ r j, 0 < η r j)
    (hF : ∀ r, ContDiff ℝ ∞ (F r)) (hs : ∀ r, HasCompactSupport (F r)) (Z : Γ → Noise)
    {g : ℝ × ℝ → ℝ} (hg : Continuous g) {G : ℝ} (hG : ∀ x, |g x| ≤ G) :
    Continuous fun o : Γ → ℝ => ∫ p : ℝ × ℝ, g p*∏ r, limitA (Z r) (η r) (F r) (p.1-o r) c
      ∂μ := by
  have bd : ∀ r, ∃ A : ℝ, 0 ≤ A ∧ ∀ x, ‖F r x‖ ≤ A := fun r => by
    obtain ⟨A,h⟩ := (hF r).continuous.bounded_above_of_compact_support (hs r)
    exact ⟨A, (norm_nonneg _).trans (h 0), h⟩
  choose A A0 hA using bd
  have lc : ∀ r, Continuous fun p => limitA (Z r) (η r) (F r) p c := fun r =>
    limitA_continuous (heη r) (hF r) (hs r) (Z r) hc
  have G0 : 0 ≤ G := (abs_nonneg _).trans (hG 0)
  refine continuous_of_dominated (bound := fun _ => G*∏ r, A r) (fun o => ?_) (fun o => ?_)
    (integrable_const _) (Eventually.of_forall fun p => ?_)
  · exact (Continuous.mul (by fun_prop) (continuous_finsetProd _ fun r _ =>
      (lc r).comp (by fun_prop))).aestronglyMeasurable
  · refine Eventually.of_forall fun p => ?_
    rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
    exact mul_le_mul (hG _) (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      fun r _ => limitA_bound (heη r) (hF r) (hs r) (hA r) hc) (by positivity) G0
  · exact continuous_const.mul (continuous_finsetProd _ fun r _ => (lc r).comp (by fun_prop))

lemma Drift.pair_offsets {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ] (hc : 0 ≤ c) (heη : ∀ r j, 0 < η r j)
    (hF : ∀ r, ContDiff ℝ ∞ (F r)) (hs : ∀ r, HasCompactSupport (F r)) (Z : Γ → Noise)
    {g : ℝ → ℝ} (hg : Continuous g) {G : ℝ} (hG : ∀ x, |g x| ≤ G) :
    Continuous fun o : Γ → ℝ => ∫ p : ℝ × ℝ, g p.2*∏ r, limitA (Z r) (η r) (F r) (p.1-o r) c
      ∂μ :=
  Drift.weighted_offsets (μ := μ) (F := F) (η := η) (g := fun y => g y.2) hc heη hF hs Z
    (hg.comp continuous_snd) fun y => hG y.2

end SparseEdge.MicroLaw
