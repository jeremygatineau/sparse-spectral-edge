module

public import SparseEdge.Prediction.SplitsAgree

@[expose] public section


/-! # Copies of two matrices with the data of the same Ginibre pencil

Let two sequences of matrices have the data of a Ginibre pencil at the same times T_k → ∞ and with the same p_k → p, up to
errors which tend to zero. Add √T_k times Gaussian copies with the correlations 1 - h_ij/T_k. Then the means of all products
of tests over the copies have the same limits, for all split times with a common limit in [0,∞] (`data_agree`). The matrices
are compared through the pencils of size ⌈T²/c⌉ (`data_similar`). -/
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section
namespace SparseEdge.Prediction
open MicroLaw

variable {N : Noise} {I : Type} [Fintype I] {κ : I → ℝ}

omit [Fintype I] in
/-- The copies Δ_q + √T G_i with the correlations 1 - t/T. -/
def dataFamily (N : Noise) (κ : I → ℝ) {T : ℝ} (hT : 0 < T) {n : ℕ} (Δ : I → Matrix (Fin n) (Fin n) ℂ) : CopyFamily N I where
  size := n
  κ := κ
  T := T
  C := linearCorr T
  anti := linearCorr_anti hT.le
  top := linearCorr_top _
  Δ := Δ

omit [Fintype I] in
/-- The matrices D_k have the data of a Ginibre pencil with the parameters p_k, up to errors which tend to zero. -/
def FitsLimit (N : Noise) (c r : ℝ) {n : ℕ → ℕ} (D : ∀ k, ℂ → Matrix (Fin (n k)) (Fin (n k)) ℂ) (w : I → ℂ) (z : ℂ)
    (T p : ℕ → ℝ) : Prop :=
  ∃ A : Set ℂ, ∀ S, ∀ η > 0, ∀ᶠ k in atTop, Fits N c (1/4) r S η A (D k) w z (T k) (p k)

lemma PencilData.weaken {n : ℕ} {A : Set ℂ} {T ε ε' c p η η' : ℝ} {z : ℂ} {D : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (h : PencilData A T ε c p η z D) (hT : 1 ≤ T) (hε : ε' ≤ ε) (hη : η ≤ η') : PencilData A T ε' c p η' z D :=
  ⟨h.unit, fun w hw => (h.small w hw).trans (Real.rpow_le_rpow_of_exponent_le hT (neg_le_neg hε)),
    fun w hw w' hw' => (h.gram w hw w' hw').trans hη,
    fun a ha b hb c hc e he => (h.quart a ha b hb c hc e he).trans hη⟩

variable (hN : N = complexNoise ∨ N = realNoise) (hκ : ∀ q, 0 < κ q) {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r) {T p : ℕ → ℝ}
  (pos : ∀ k, 0 < T k) (hT : Tendsto T atTop atTop) {p₀ : ℝ} (hp : Tendsto p atTop (𝓝 p₀)) {w : I → ℂ} {z : ℂ}
include hN hκ hc hr hT hp

omit [Fintype I] hN hκ hr in
lemma fit_points : Canonical (fun k => fitFamily N (fun q => κ q/√√c) c (pos k) fun q => recenter c z (p k) (w q))
    (fun q => κ q/√√c) (fun q => recenter c z p₀ (w q)) (1/√c) := by
  refine fitFamily_canonical _ hc pos hT (tendsto_pi_nhds.2 fun q => ?_)
  have : Continuous fun p : ℝ => recenter c z p (w q) := by unfold recenter; fun_prop
  exact (this.tendsto p₀).comp hp

/-- **Matrices with the data of a Ginibre pencil** have the counts of this pencil. -/
theorem data_similar {n : ℕ → ℕ} {D : ∀ k, ℂ → Matrix (Fin (n k)) (Fin (n k)) ℂ} (fits : FitsLimit N c r D w z T p) :
    Similar (fun k => dataFamily N κ (pos k) fun q => D k (w q))
      fun k => fitFamily N (fun q => κ q/√√c) c (pos k) fun q => recenter c z (p k) (w q) := by
  intro ι _ h h' τ H H' t t' fin F hF
  have s0 := Real.sqrt_pos.2 hc
  have L := fit_points (N := N) (κ := κ) hc pos hT hp (w := w) (z := z)
  have second := canonical_similar hN (fun q => div_pos (hκ q) (Real.sqrt_pos.2 s0)) L L ι h h' τ H H' t t' fin F hF
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨A, fits⟩ := fits
  obtain ⟨S, η, η0, main⟩ := data_near (ι := ι) hN hκ hF hc (by norm_num : (0:ℝ) < 1/4) hr (half_pos hε)
  obtain ⟨R, hR⟩ := times_bound t (p := fun _ _ => True) fun i j _ => fin i j
  let s := max R 0
  have far := (Real.tendsto_sqrt_atTop.comp (hT.atTop_div_const s0)).atTop_div_const (by norm_num : (0:ℝ) < 16)
  filter_upwards [fits S η η0, H, hR s (le_max_left _ _), far.eventually_ge_atTop (s/√c), hT.eventually_ge_atTop s,
    (fit_large hc hT).eventually_gt_atTop 0, Metric.tendsto_nhds.1 second _ (half_pos hε)] with k f H early far big size near
  have T0 := pos k
  have corr (i j) := rowCorr_linear H T0.le i j
  have one := main _ (n k) A (D k) w z (T k) (p k) (splitCoef (linearCorr (T k)) (h k)) f
    (fun i => by rw [corr, H.self, linearCorr_zero]) fun i j => by
      rw [corr]
      have a := linearCorr_anti T0.le (early i j trivial)
      refine (mul_le_mul_of_nonneg_left (sub_le_sub_left a 1) (by positivity)).trans ?_
      rw [linear_gap T0 (ENNReal.ofReal_le_ofReal big), ENNReal.toReal_ofReal (le_max_right _ _)]
      exact (show T k/√c/T k*s = s/√c by rw [div_right_comm, div_self T0.ne', one_div_mul_eq_div]).trans_le far
  have e := (fitFamily_ginibre (N := N) (fun q => κ q/√√c) c T0 fun q => recenter c z (p k) (w q)).mean_eq (h k) F size
  replace one := (congrArg (fun x => |(dataFamily N κ T0 fun q => D k (w q)).mean (h k) F-x|) e).trans_le one
  rw [dist_zero_right, Real.norm_eq_abs] at near ⊢
  refine (abs_sub_le _ _ _).trans_lt ((add_lt_add_of_le_of_lt one near).trans_eq (add_halves ε))

/-- **Two matrices with the same data** have the same counts of all copies, for all split times with a common limit in
[0,∞]. -/
theorem data_agree {n n' : ℕ → ℕ} {D : ∀ k, ℂ → Matrix (Fin (n k)) (Fin (n k)) ℂ}
    {D' : ∀ k, ℂ → Matrix (Fin (n' k)) (Fin (n' k)) ℂ} (fits : FitsLimit N c r D w z T p) (fits' : FitsLimit N c r D' w z T p)
    {ι : Type} [Fintype ι] {h : ℕ → ι → ι → ℝ≥0∞} {τ : ι → ι → ℝ≥0∞} (H : ∀ k, SplitTimes (h k)) (t : Tendsto h atTop (𝓝 τ))
    {G : ι → (I → ℝ) → ℝ} (hG : ∀ i, ContDiff ℝ ∞ (G i) ∧ HasCompactSupport (G i)) :
    Tendsto (fun k => (dataFamily N κ (pos k) fun q => D k (w q)).mean (h k) (prodTest G)-
      (dataFamily N κ (pos k) fun q => D' k (w q)).mean (h k) (prodTest G)) atTop (𝓝 0) := by
  have s0 := Real.sqrt_pos.2 hc
  have S := data_similar hN hκ hc hr pos hT hp fits
  have S' := data_similar hN hκ hc hr pos hT hp fits'
  have L := fit_points (N := N) (κ := κ) hc pos hT hp (w := w) (z := z)
  exact families_agree (S.trans S'.symm) ((canonical_decays hN (fun q => div_pos (hκ q) (Real.sqrt_pos.2 s0))
    (one_div_pos.2 s0) L).transfer S') ι h h τ (.of_forall H) (.of_forall H) t t G hG

end SparseEdge.Prediction
