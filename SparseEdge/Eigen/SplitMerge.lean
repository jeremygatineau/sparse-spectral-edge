module

public import SparseEdge.Eigen.SplitFunctional
public import SparseEdge.Eigen.SplitTests
public import SparseEdge.Eigen.Sample
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The truncated functionals of two families have the same limits

Under the assumptions of `SplitFamily` the counts are tight (`SplitInput.tight_count`), so `SameCounts` holds for all
bounded continuous tests and all lists of shifts and widths (`SameCounts.merge`). The truncated functional is the integral
over a box of a bounded continuous function of two counts. By sampling (`sample_merge`) it is enough to know the counts at
finitely many points of the box, and the truncated functionals have the same limits, jointly with H_n
(`truncated_merge`). -/

open MeasureTheory Matrix Filter Topology Metric Set SparseEdge.Resolvent
open scoped Real ComplexConjugate BoundedContinuousFunction Laplacian
noncomputable section
namespace SparseEdge.Eigen

attribute [local irreducible] reg pencil

section one
variable {Ω N : Type*} [MeasurableSpace Ω] [Fintype N] [DecidableEq N] {Q : Ω → Matrix N N ℂ} {κ : ℝ}

lemma measurable_count (mQ : Measurable Q) (l : ℂ) {s : Ω × ℂ → ℝ} (ms : Measurable s) :
    Measurable fun p : Ω × ℂ => reg (s p) (pencil (Q p.1) l p.2) :=
  measurable_reg.comp (f := fun p : Ω × ℂ => (s p, pencil (Q p.1) l p.2)) (ms.prodMk (measurable_pencil mQ l))

lemma measurable_level (mQ : Measurable Q) (l : ℂ) : Measurable fun p : Ω × ℂ => pencilLevel κ (Q p.1) l p.2 :=
  (measurable_count mQ l (measurable_const (a := κ))).div_const κ

lemma pencilLevel_le (hκ : 0 < κ) (A : Matrix N N ℂ) (l w : ℂ) : pencilLevel κ A l w ≤ Fintype.card N/κ := by
  unfold pencilLevel; gcongr; exact reg_le_card hκ _

/-- The weighted tail of the squared count is integrable, for each n. -/
lemma integrable_tail {P : Measure Ω} [IsProbabilityMeasure P] (mQ : Measurable Q) {W : Ω → ℝ} (mW : Measurable W)
    (W0 : ∀ ω, 0 ≤ W ω) (W1 : ∀ ω, W ω ≤ 1) (hκ : 0 < κ) (l w : ℂ) (k : ℝ) :
    Integrable (fun ω => W ω*max (pencilLevel κ (Q ω) l w^2-k) 0) P := by
  have m : Measurable fun ω => pencilLevel κ (Q ω) l w := (measurable_level mQ l).comp measurable_prodMk_right
  refine Integrable.of_bound (C := (Fintype.card N/κ)^2+|k|)
    (mW.mul (((m.pow_const 2).sub_const k).max measurable_const)).aestronglyMeasurable (.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (W0 ω) (le_max_right _ _))]
  refine (mul_le_of_le_one_left (le_max_right _ _) (W1 ω)).trans (max_le ?_ (by positivity))
  have := pow_le_pow_left₀ (pencilLevel_nonneg hκ (Q ω) l w) (pencilLevel_le hκ (Q ω) l w) 2
  linarith [neg_abs_le k]
end one

variable {ι : Type*} {Ω Ω' : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ω' n)]
  {P : ∀ n, Measure (Ω n)} {P' : ∀ n, Measure (Ω' n)}
  [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (P' n)]
  {N N' : ℕ → Type*} [∀ n, Fintype (N n)] [∀ n, DecidableEq (N n)] [∀ n, Fintype (N' n)] [∀ n, DecidableEq (N' n)]
  {Q : ∀ n, ι → Ω n → Matrix (N n) (N n) ℂ} {Q' : ∀ n, ι → Ω' n → Matrix (N' n) (N' n) ℂ}
  {l l' : ℕ → ι → ℂ} {H : ∀ n, Ω n → ℝ} {H' : ∀ n, Ω' n → ℝ} {W : ∀ n, ι → Ω n → ℝ} {W' : ∀ n, ι → Ω' n → ℝ}
  {z : ι → ℂ} {a₀ a₁ : ℕ → ι → ℂ} {t t' : ℕ → ℂ}

/-- A weight close to one can be removed: P(X ≥ a) ≤ P(W ≤ 1/2) + (2/a) E W X. -/
lemma weight_markov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W X : Ω → ℝ}
    (W0 : ∀ ω, 0 ≤ W ω) (X0 : ∀ ω, 0 ≤ X ω) (i : Integrable (fun ω => W ω*X ω) P) {a : ℝ} (ha : 0 < a) :
    P.real {ω | a ≤ X ω} ≤ P.real {ω | W ω ≤ 1-1/2}+2/a*∫ ω, W ω*X ω ∂P := by
  have m := mul_meas_ge_le_integral_of_nonneg (.of_forall fun ω => mul_nonneg (W0 ω) (X0 ω)) i (a/2)
  have m' : P.real {ω | a/2 ≤ W ω*X ω} ≤ 2/a*∫ ω, W ω*X ω ∂P := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]; linarith
  suffices sub : {ω | a ≤ X ω} ⊆ {ω | W ω ≤ 1-1/2} ∪ {ω | a/2 ≤ W ω*X ω} from
    ((measureReal_mono sub).trans (measureReal_union_le _ _)).trans (add_le_add_right m' _)
  intro ω (hω : a ≤ X ω)
  rcases le_or_gt (W ω) (1-1/2) with h | h
  · exact mem_union_left _ h
  · refine mem_union_right _ (?_ : a/2 ≤ W ω*X ω)
    nlinarith [X0 ω]

/-- The counts are tight. -/
theorem SplitInput.tight_count (h : SplitInput P Q l H W z t a₀) (r : ι) (w : ℂ) {κ : ℝ} (hκ : 0 < κ) :
    BoundedInLaw P fun n ω => reg κ (pencil (Q n r ω) (l n r) w) := fun ε hε => by
  set s := max κ 1
  have s0 : 0 < s := lt_max_of_lt_left hκ
  obtain ⟨k, hk⟩ := h.tail r s (le_max_right _ _) ‖w‖ (ε/4) (by positivity)
  refine ⟨s*√(|k|+1), ?_⟩
  filter_upwards [hk, (h.weight_one r (1/2) (by norm_num)).eventually (gt_mem_nhds (half_pos hε))] with n hn hw
  have m := weight_markov (P := P n) (h.weight_nonneg n r)
    (fun ω => le_max_right (pencilLevel s (Q n r ω) (l n r) w^2-k) 0) (integrable_tail (h.measurable_pencil n r)
      (h.measurable_weight n r) (h.weight_nonneg n r) (h.weight_le_one n r) s0 (l n r) w k) one_pos
  have hn := hn w (by simp)
  refine ((measureReal_mono fun ω hω => ?_).trans m).trans (by linarith)
  have hω : s*√(|k|+1) < |reg κ (pencil (Q n r ω) (l n r) w)| := hω
  rw [abs_of_nonneg (reg_nonneg hκ _)] at hω
  have a := hω.trans_le (reg_mono hκ (le_max_left κ 1) (pencil (Q n r ω) (l n r) w))
  rw [← lt_div_iff₀' s0] at a
  have b := pow_lt_pow_left₀ a (Real.sqrt_nonneg _) two_ne_zero
  rw [Real.sq_sqrt (by positivity)] at b
  change 1 ≤ max ((reg s (pencil (Q n r ω) (l n r) w)/s)^2-k) 0
  exact le_max_of_le_left (by linarith [le_abs_self k])

omit [∀ n, IsProbabilityMeasure (P n)] in
lemma SplitInput.measurable_counts (h : SplitInput P Q l H W z t a₀) {A : Type*} (v : A → ℂ) (s : A → ℝ) (n : ℕ) :
    Measurable fun ω => fun q : ι × A => reg (s q.2) (pencil (Q n q.1 ω) (l n q.1) (v q.2)) :=
  Measurable.of_eval fun q => (measurable_count (h.measurable_pencil n q.1) (l n q.1)
    (measurable_const (a := s q.2))).comp measurable_prodMk_right

variable [Fintype ι]

/-- The counts of the two families have the same limits for all bounded continuous tests and all finite lists. -/
theorem SameCounts.merge (same : SameCounts P P' Q Q' l l' H H') (h : SplitInput P Q l H W z t a₀)
    (h' : SplitInput P' Q' l' H' W' z t' a₁) {A : Type*} [Fintype A] (w : A → ℂ) (κ : A → ℝ) (hκ : ∀ a, 0 < κ a)
    (G : ℝ × (ι × A → ℝ) →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, G (H n ω, fun q => reg (κ q.2) (pencil (Q n q.1 ω) (l n q.1) (w q.2))) ∂P n-
      ∫ ω, G (H' n ω, fun q => reg (κ q.2) (pencil (Q' n q.1 ω) (l' n q.1) (w q.2))) ∂P' n) atTop (𝓝 0) := by
  let e := Fintype.equivFin (A ⊕ A)
  let v (i) : ℂ := Sum.elim w (fun a => conj (w a)) (e.symm i)
  let s (i) : ℝ := Sum.elim κ κ (e.symm i)
  have hs (i) : 0 < s i := by
    simp only [s]; cases e.symm i; exacts [hκ _, hκ _]
  have closed (i) : ∃ j, v j = conj (v i) ∧ s j = s i := by
    simp only [v, s]
    cases c : e.symm i with
    | inl a => exact ⟨e (.inr a), by simp⟩
    | inr a => exact ⟨e (.inl a), by simp⟩
  have key := joint_tests h.measurable_score h'.measurable_score (h.measurable_counts v s) (h'.measurable_counts v s)
    h.tight_score h'.tight_score (fun q => h.tight_count q.1 (v q.2) (hs q.2))
    (fun q => h'.tight_count q.1 (v q.2) (hs q.2)) (same _ v s hs closed)
    (G.compContinuous ⟨fun x => (x.1, fun q : ι × A => x.2 (q.1, e (.inl q.2))), by fun_prop⟩)
  simpa [v, s] using key

section average
variable {Ω N : Type*} [MeasurableSpace Ω] [Fintype N] [DecidableEq N] {f : ℂ → ℝ} {z : ℂ} {ρ κ ε k V : ℝ}

/-- The integrand of the truncated functional, times V, with a width that is never smaller than ε. -/
def sampled (f : ℂ → ℝ) (z : ℂ) (κ ε k V : ℝ) (A : Matrix N N ℂ) (l : ℂ) (p : ℂ × ℝ) : ℝ :=
  V*cell f z κ ε k (p.1, max ε p.2) (reg κ (pencil A l p.1)) (reg (max ε p.2) (pencil A l p.1))

/-- The truncated functional as an average over the box. -/
lemma integral_sampled (hV : 0 < V) (A : Matrix N N ℂ) (l : ℂ) :
    ∫ p, sampled f z κ ε k V A l p ∂((ENNReal.ofReal V)⁻¹ • box ρ ε κ) = truncated f z ρ κ ε k A l := by
  unfold sampled
  rw [integral_smul_measure, integral_const_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hV.le, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hV.ne', one_mul, truncated]
  refine integral_congr_ae ((ae_box ρ ε κ).mono fun p hp => ?_)
  simp only [max_eq_right hp.1.le]

lemma sampled_bound {S : ℝ} (hS : ∀ x, ‖dbar f x‖ ≤ S ∧ |(Δ f) x| ≤ S) (hε : 0 < ε) (hκ : ε < κ) (hk : 0 ≤ k)
    (hV : 0 < V) (A : Matrix N N ℂ) (l : ℂ) (p : ℂ × ℝ) :
    |sampled f z κ ε k V A l p| ≤ V*(S*‖z⁻¹‖*k/(κ-ε)+S*(κ*√k/ε)) := by
  unfold sampled
  rw [abs_mul, abs_of_pos hV]
  gcongr
  exact cell_bound hS hε hκ hk (le_max_left _ _) (reg_nonneg (hε.trans_le (le_max_left _ _)) _)

lemma measurable_sampled {Q : Ω → Matrix N N ℂ} (mQ : Measurable Q) (tf : Test f) (l : ℂ) :
    Measurable fun q : Ω × ℂ × ℝ => sampled f z κ ε k V (Q q.1) l q.2 := by
  have c : Measurable fun q : Ω × ℂ × ℝ => pencil (Q q.1) l q.2.1 :=
    (measurable_pencil mQ l).comp (f := fun q : Ω × ℂ × ℝ => (q.1, q.2.1)) (by fun_prop)
  have s : Measurable fun q : Ω × ℂ × ℝ => max ε q.2.2 := by fun_prop
  have a : Measurable fun q : Ω × ℂ × ℝ => reg κ (pencil (Q q.1) l q.2.1) :=
    measurable_reg.comp (f := fun q : Ω × ℂ × ℝ => (κ, pencil (Q q.1) l q.2.1)) (measurable_const.prodMk c)
  have b : Measurable fun q : Ω × ℂ × ℝ => reg (max ε q.2.2) (pencil (Q q.1) l q.2.1) :=
    measurable_reg.comp (f := fun q : Ω × ℂ × ℝ => (max ε q.2.2, pencil (Q q.1) l q.2.1)) (s.prodMk c)
  have p : Measurable fun q : Ω × ℂ × ℝ => (q.2.1, max ε q.2.2) := by fun_prop
  exact ((tf.measurable_cell z κ ε k).comp (p.prodMk (a.prodMk b))).const_mul V

lemma measurable_truncated {Q : Ω → Matrix N N ℂ} (mQ : Measurable Q) (tf : Test f) (l : ℂ) :
    Measurable fun ω => truncated f z ρ κ ε k (Q ω) l := by
  simp only [← fun A : Matrix N N ℂ => integral_sampled (f := f) (z := z) (ρ := ρ) (κ := κ) (ε := ε) (k := k) one_pos A l,
    ENNReal.ofReal_one, inv_one, one_smul]
  exact (measurable_sampled mQ tf l).stronglyMeasurable.integral_prod_right'.measurable

lemma continuous_cell (f : ℂ → ℝ) (z : ℂ) (κ ε k : ℝ) (p : ℂ × ℝ) :
    Continuous fun x : ℝ × ℝ => cell f z κ ε k p x.1 x.2 := by unfold cell; fun_prop
end average

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  {X : ∀ n, Ω n → E} {X' : ∀ n, Ω' n → E}

/-- Comparison on the auxiliary data and every list of counts. No independence
between different pencils, or between the pencils and the data, is required. -/
def CompareCounts (P : ∀ n, Measure (Ω n)) (P' : ∀ n, Measure (Ω' n))
    (Q : ∀ n, ι → Ω n → Matrix (N n) (N n) ℂ) (Q' : ∀ n, ι → Ω' n → Matrix (N' n) (N' n) ℂ)
    (l l' : ℕ → ι → ℂ) (X : ∀ n, Ω n → E) (X' : ∀ n, Ω' n → E) : Prop :=
  ∀ {A : Type} [Fintype A] (w : A → ℂ) (κ : A → ℝ), (∀ a, 0 < κ a) →
    ∀ G : E × (ι × A → ℝ) →ᵇ ℝ, Tendsto (fun n =>
      ∫ ω, G (X n ω, fun q => reg (κ q.2) (pencil (Q n q.1 ω) (l n q.1) (w q.2))) ∂P n-
      ∫ ω, G (X' n ω, fun q => reg (κ q.2) (pencil (Q' n q.1 ω) (l' n q.1) (w q.2))) ∂P' n) atTop (𝓝 0)

omit [Fintype ι] in
/-- **The truncated functionals have the same limits**, jointly with H_n. -/
theorem truncated_merge_aux (mX : ∀ n, Measurable (X n)) (mX' : ∀ n, Measurable (X' n))
    (same : CompareCounts P P' Q Q' l l' X X') (h : SplitInput P Q l H W z t a₀)
    (h' : SplitInput P' Q' l' H' W' z t' a₁) {m : ℕ} (r : Fin m → ι) {f : Fin m → ℂ → ℝ} (tf : ∀ i, Test (f i))
    {ρ κ ε k : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) (hκ : ε < κ) (hk : 0 ≤ k) (F : E × (Fin m → ℝ) →ᵇ ℝ) {L : NNReal}
    (hF : LipschitzWith L F) :
    Tendsto (fun n => ∫ ω, F (X n ω, fun i => truncated (f i) (z (r i)) ρ κ ε k (Q n (r i) ω) (l n (r i))) ∂P n-
      ∫ ω, F (X' n ω, fun i => truncated (f i) (z (r i)) ρ κ ε k (Q' n (r i) ω) (l' n (r i))) ∂P' n) atTop (𝓝 0) := by
  choose S _ S0 _ hS _ using fun i => (tf i).derivatives
  have κ0 := hε.trans hκ
  have d0 : 0 < κ-ε := sub_pos.2 hκ
  -- the uniform probability measure on the box
  have b0 : box ρ ε κ univ ≠ 0 := by
    rw [box, ← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, Measure.restrict_apply_univ, Real.volume_Ioc]
    exact mul_ne_zero (measure_closedBall_pos _ _ hρ).ne' (ENNReal.ofReal_pos.2 d0).ne'
  have b1 : box ρ ε κ univ ≠ ⊤ := measure_ne_top _ _
  set V := (box ρ ε κ univ).toReal with hV
  have V0 : 0 < V := ENNReal.toReal_pos b0 b1
  have : IsProbabilityMeasure ((ENNReal.ofReal V)⁻¹ • box ρ ε κ) := ⟨by
    rw [smul_apply, smul_eq_mul, hV, ENNReal.ofReal_toReal b1, ENNReal.inv_mul_cancel b0 b1]⟩
  let C (j : Fin m) := V*(S j*‖(z (r j))⁻¹‖*k/(κ-ε)+S j*(κ*√k/ε))
  have C0 (j) : 0 ≤ C j := by have := S0 j; positivity
  have bound {N : Type _} [Fintype N] [DecidableEq N] (A : Matrix N N ℂ) (l : ℂ) (j p) :
      |sampled (f j) (z (r j)) κ ε k V A l p| ≤ ∑ j, C j :=
    (sampled_bound (hS j) hε hκ hk V0 A l p).trans (Finset.single_le_sum (fun j _ => C0 j) (Finset.mem_univ j))
  have bound' {N : Type _} [Fintype N] [DecidableEq N] (A : Matrix N N ℂ) (l : ℂ) (j p) :
      |sampled (f j) (z (r j)) κ ε k V A l p| ≤ ∑ j, C j :=
    (sampled_bound (hS j) hε hκ hk V0 A l p).trans (Finset.single_le_sum (fun j _ => C0 j) (Finset.mem_univ j))
  have main := sample_merge ((ENNReal.ofReal V)⁻¹ • box ρ ε κ) (P := P) (P' := P') mX mX'
    (Y := fun n j ω p => sampled (f j) (z (r j)) κ ε k V (Q n (r j) ω) (l n (r j)) p)
    (Y' := fun n j ω p => sampled (f j) (z (r j)) κ ε k V (Q' n (r j) ω) (l' n (r j)) p)
    (fun n j => measurable_sampled (h.measurable_pencil n _) (tf j) _)
    (fun n j => measurable_sampled (h'.measurable_pencil n _) (tf j) _)
    (C := ∑ j, C j) (fun n j ω p => bound _ _ j p) (fun n j ω p => bound' _ _ j p) F hF fun M p => ?_
  · simpa only [integral_sampled V0] using main
  · let w (a : Fin M × Bool) : ℂ := (p a.1).1
    let s (a : Fin M × Bool) : ℝ := if a.2 then κ else max ε (p a.1).2
    have hs (a) : 0 < s a := by
      simp only [s]; split_ifs; exacts [κ0, hε.trans_le (le_max_left _ _)]
    have cc (i : Fin M) (j : Fin m) : Continuous fun x : E × (ι × Fin M × Bool → ℝ) =>
        V*cell (f j) (z (r j)) κ ε k ((p i).1, max ε (p i).2) (x.2 (r j, i, true)) (x.2 (r j, i, false)) :=
      continuous_const.mul ((continuous_cell (f j) (z (r j)) κ ε k ((p i).1, max ε (p i).2)).comp
        (f := fun x : E × (ι × Fin M × Bool → ℝ) => (x.2 (r j, i, true), x.2 (r j, i, false))) (by fun_prop))
    let Φ : C(E × (ι × Fin M × Bool → ℝ), E × (Fin m → ℝ)) := ⟨fun x => (x.1, fun j => (∑ i,
      V*cell (f j) (z (r j)) κ ε k ((p i).1, max ε (p i).2) (x.2 (r j, i, true)) (x.2 (r j, i, false)))/M),
      continuous_fst.prodMk (continuous_pi fun j => (continuous_finsetSum _ fun i _ => cc i j).div_const _)⟩
    have := same w s hs (F.compContinuous Φ)
    simpa [Φ, w, s, sampled] using this

end SparseEdge.Eigen
