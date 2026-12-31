module

public import SparseEdge.Limit.Probes

@[expose] public section


/-! # Joint reconstruction on high-probability sets

A test is readable if, outside a set of arbitrarily small probability on
both sides, close probe data force close test values. This property is
closed under bounded Lipschitz functions of any finite family of tests.
-/
open MeasureTheory Filter Topology Set
open scoped NNReal BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Limit
open Eigen

variable {Γ J I : Type*} {Ω Ω' : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ω' n)]
  {P : ∀ n, Measure (Ω n)} {P' : ∀ n, Measure (Ω' n)}
  [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (P' n)]
  {U : ∀ n, Ω n → Record Γ J} {V : ∀ n, Ω' n → Record Γ J}

def Readable (P : ∀ n, Measure (Ω n)) (P' : ∀ n, Measure (Ω' n))
    (U : ∀ n, Ω n → Record Γ J) (V : ∀ n, Ω' n → Record Γ J) (f : Record Γ J → ℝ) :=
  ∀ ε > 0, ∃ (p : ℕ → Probe Γ J) (s : Set (Record Γ J)), Reads (fun x i => (p i).read x) f s ∧
    ∀ᶠ n in atTop, (P n).real {ω | U n ω ∉ s} ≤ ε ∧ (P' n).real {ω | V n ω ∉ s} ≤ ε

omit [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (P' n)] in
lemma Probe.readable (p : Probe Γ J) : Readable P P' U V p.read := by
  intro ε he
  exact ⟨fun _ => p, univ, fun _ _ _ _ h => h 0, by simp [he.le]⟩

variable [Fintype I]

private lemma failure {s : I → Set (Record Γ J)} {ε : ℝ} (he : 0 < ε) {n : ℕ}
    (h : ∀ i, (P n).real {ω | U n ω ∉ s i} ≤ ε/(Fintype.card I+1)) :
    (P n).real {ω | U n ω ∉ ⋂ i, s i} ≤ ε := by
  simp only [mem_iInter, not_forall]
  refine (measureReal_mono (s₂ := ⋃ i, {ω | U n ω ∉ s i}) fun _ hx => mem_iUnion.mpr hx).trans
    ((measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun i _ => h i).trans ?_))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)).trans_eq
    (mul_div_cancel₀ _ (by positivity))

theorem Readable.combine [Nonempty I] {f : I → Record Γ J → ℝ}
    (read : ∀ i, Readable P P' U V (f i)) {F : (I → ℝ) → ℝ} {L : ℝ≥0} (lip : LipschitzWith L F) :
    Readable P P' U V (fun x => F fun i => f i x) := by
  intro ε he
  obtain ⟨e, onto⟩ := exists_surjective_nat (I × ℕ)
  choose p s good sm using fun i => read i _ (show 0 < ε/(Fintype.card I+1) by positivity)
  refine ⟨fun n => p (e n).1 (e n).2, ⋂ i, s i, ?_, ?_⟩
  · intro x y gx gy h
    have diff : Tendsto (fun n i => f i (x n)-f i (y n)) atTop (𝓝 0) := by
      refine tendsto_pi_nhds.2 fun i => good i x y (fun n => mem_iInter.mp (gx n) i)
        (fun n => mem_iInter.mp (gy n) i) fun j => ?_
      obtain ⟨k,hk⟩ := onto (i,j)
      simpa only [hk] using h k
    refine squeeze_zero_norm' (Eventually.of_forall fun n => ?_) (by simpa using diff.norm.const_mul (L:ℝ) :
      Tendsto (fun n => L*‖fun i => f i (x n)-f i (y n)‖) atTop (𝓝 0))
    rw [← dist_eq_norm]
    exact (lip.dist_le_mul _ _).trans_eq (by rw [dist_eq_norm]; rfl)
  · filter_upwards [eventually_all.2 sm] with n hn
    exact ⟨failure he fun i => (hn i).1, failure he fun i => (hn i).2⟩

variable [Fintype Γ] [Fintype J]
  {d d' : ℕ → ℕ} {Q : ∀ n, Γ → Ω n → Matrix (Fin (d n)) (Fin (d n)) ℂ}
  {Q' : ∀ n, Γ → Ω' n → Matrix (Fin (d' n)) (Fin (d' n)) ℂ}
  {l l' : ℕ → Γ → ℂ} {H : ∀ n, Ω n → ℝ} {H' : ∀ n, Ω' n → ℝ} {W : ∀ n, Γ → Ω n → ℝ}
  {W' : ∀ n, Γ → Ω' n → ℝ} {z : Γ → ℂ} {t t' : ℕ → ℂ} {a a' : ℕ → Γ → ℂ}
  {X : ∀ n, Ω n → J → ℝ} {X' : ∀ n, Ω' n → J → ℝ}

/-- Simultaneous comparison for all readable coordinates. -/
theorem transfer_tests [Nonempty Γ] [Nonempty I] (h : SplitInput P Q l H W z t a)
    (h' : SplitInput P' Q' l' H' W' z t' a')
    (mX : ∀ n, Measurable (X n)) (mX' : ∀ n, Measurable (X' n))
    (same : CompareCounts P P' Q Q' l l' X X')
    (f : I → Record Γ J → ℝ)
    (m : ∀ n i, Measurable (f i ∘ Probe.record Q l X n))
    (m' : ∀ n i, Measurable (f i ∘ Probe.record Q' l' X' n))
    (read : ∀ i, Readable P P' (Probe.record Q l X) (Probe.record Q' l' X') (f i))
    (F : (I → ℝ) →ᵇ ℝ) {L : ℝ≥0} (hF : LipschitzWith L F) :
    Tendsto (fun n => ∫ ω, F (fun i => f i (Probe.record Q l X n ω)) ∂P n-
      ∫ ω, F (fun i => f i (Probe.record Q' l' X' n ω)) ∂P' n) atTop (𝓝 0) := by
  let T (x : Record Γ J) := F (fun i => f i x)
  have readT : Readable P P' (Probe.record Q l X) (Probe.record Q' l' X') T :=
    Readable.combine read hF
  refine Metric.tendsto_nhds.2 fun ε he => ?_
  let δ := ε/(16*(‖F‖+1))
  have d0 : 0 < δ := by unfold δ; positivity
  have ed : 16*(‖F‖+1)*δ = ε := by unfold δ; field_simp
  obtain ⟨p,s,rs,small⟩ := readT δ d0
  obtain ⟨k,G,⟨M,hG⟩,b,close⟩ := rs.approx (norm_nonneg F)
    (fun x => F.norm_coe_le_norm _) (show 0 < ε/8 by positivity)
  have agree := Probe.agreement h h' mX mX' same (fun i : Fin k => p i) G hG
  filter_upwards [small,Metric.tendsto_nhds.1 agree (ε/4) (by positivity)] with n hn c
  have x := mean_close (P := P n) (F.continuous.measurable.comp (Measurable.of_eval (m n)))
    (G.continuous.measurable.comp (Measurable.of_eval fun i : Fin k => Probe.measurable h mX (p i) n))
    (δ := ε/8) (B := ‖F‖) (by positivity) (fun _ => F.norm_coe_le_norm _) (fun _ => b _)
    (s := {ω | Probe.record Q l X n ω ∉ s}) fun ω hw => close _ (not_not.mp hw)
  have y := mean_close (P := P' n) (F.continuous.measurable.comp (Measurable.of_eval (m' n)))
    (G.continuous.measurable.comp (Measurable.of_eval fun i : Fin k => Probe.measurable h' mX' (p i) n))
    (δ := ε/8) (B := ‖F‖) (by positivity) (fun _ => F.norm_coe_le_norm _) (fun _ => b _)
    (s := {ω | Probe.record Q' l' X' n ω ∉ s}) fun ω hw => close _ (not_not.mp hw)
  simp only [Function.comp_def, Real.dist_eq, sub_zero] at x y c ⊢
  rw [abs_lt] at c ⊢
  rw [abs_le] at x y
  constructor <;> linarith [x.1,x.2,y.1,y.2,c.1,c.2,
    mul_le_mul_of_nonneg_left hn.1 (norm_nonneg F),mul_le_mul_of_nonneg_left hn.2 (norm_nonneg F)]

end SparseEdge.Limit
