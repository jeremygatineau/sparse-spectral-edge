module

public import SparseEdge.Rate.Limit
public import SparseEdge.Rate.Weighted

@[expose] public section


/-! # Convergence of the microscopic tests from the rate

First fix the widths and let the offsets converge. The rate controls the
difference at the actual offsets. Dominated convergence handles the Gaussian
mixture without a rate of convergence for the offsets. Weighted Lévy convergence
then gives `sparse_tests` for bounded smooth functions of the score. -/

open MeasureTheory Filter Topology Finset
open scoped ContDiff NNReal ComplexConjugate
noncomputable section
namespace SparseEdge.MicroLaw.Rate
open Drift Replace Closing
variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] [Nonempty Γ]
  {J : Γ → Type*} [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)]
  {η : ∀ r, J r → ℝ} {F : ∀ r, (J r → ℝ) → ℝ}

/-- Convergence of every product of compact trace tests with a Fourier factor in the score. -/
theorem micro_test_limit {d : ℝ≥0} (hd : 1 < (d:ℝ))
    (z : Γ → ℕ → ℂ) (v : Γ → ℂ) (hv : ∀ r, ‖v r‖ = 1)
    (converges : ∀ r, Tendsto (z r) atTop (𝓝 (v r)))
    (distinct : ∀ r l, r ≠ l → v r ≠ v l ∧ v r ≠ conj (v l))
    (real : ∀ r, (v r).im = 0 → ∀ n, (z r n).im = 0)
    {p : Γ → ℝ} (lim : ∀ r, Tendsto (offset z r) atTop (𝓝 (p r)))
    (he : ∀ r j, 0 < η r j) (hF : ∀ r, ContDiff ℝ ∞ (F r)) (hs : ∀ r, HasCompactSupport (F r)) (τ : ℝ) :
    Tendsto (fun n => edgeMean d η F τ 1 n (fun r => z r n)) atTop
      (𝓝 (limitMean d (fun r => symmetry (v r)) η F τ 1 p)) := by
  obtain ⟨O,ho⟩ := offset_bound lim
  obtain ⟨C,_,rate⟩ := micro_rate hd z v hv converges distinct real ho he hF hs τ
    (by norm_num : (1/16:ℝ) < 1/8)
  let N := fun r => symmetry (v r)
  have hc := (Process.ratio_pos hd).le
  obtain ⟨L,_,bound⟩ := product_regular he hF hs N hc
  have lc r := limitA_continuous (fun j => mul_pos one_pos (he r j)) (hF r) (hs r) (N r) hc
  have continuous : Continuous (limitMean d N η F τ 1) := by
    refine continuous_of_dominated (bound := fun _ => L) (fun o => ?_) (fun o => ?_)
      (integrable_const _) (.of_forall fun x => ?_)
    · exact (Continuous.mul (by fun_prop) (Complex.continuous_ofReal.comp
        (continuous_finsetProd _ fun r _ => (lc r).comp (by fun_prop)))).aestronglyMeasurable
    · refine .of_forall fun p => ?_
      rw [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_real]
      exact bound one_pos o _
    · exact continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_finsetProd _ fun r _ => (lc r).comp (by fun_prop)))
  have moving := (continuous.tendsto p).comp (tendsto_pi_nhds.2 lim)
  have zero : Tendsto (fun n => edgeMean d η F τ 1 n (fun r => z r n) -
      limitMean d N η F τ 1 (fun r => offset z r n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ((eventually_gt_atTop 0).mono fun n hn => rate n hn 1 one_pos le_rfl) ?_
    simpa using (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/16)).comp
      tendsto_natCast_atTop_atTop).const_mul C)
  simpa only [Function.comp_def, sub_add_cancel, zero_add] using zero.add moving

open SingularValues hiding scale
open Resolvent Process

private lemma score_limit {d : ℝ≥0} (hd : 1 < (d:ℝ)) (t : ℝ) :
    Tendsto (fun n : ℕ => ∫ w, Complex.exp ((t*score d (d/n) w : ℝ)*Complex.I)
      ∂bernoulliMatrix n (edgeProb d n)) atTop
      (𝓝 (∫ x, Complex.exp ((t*x.2 : ℝ)*Complex.I) ∂gaussPair (1/((d:ℝ)-1)) (1/√d))) := by
  have hr : (1/√d)^2 ≤ 1/((d:ℝ)-1) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have e : ∀ᶠ n : ℕ in atTop, (edgeProb d n : ℝ) = d/n ∧ 0 < (n:ℝ) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (d:ℝ)] with n hn
    have hn' : 0 < (n:ℝ) := by linarith
    exact ⟨min_eq_left ((div_le_one hn').mpr hn), hn'⟩
  have hp : Tendsto (fun n : ℕ => (n:ℝ)*(edgeProb d n : ℝ)) atTop (𝓝 (d:ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [e] with n h
    rw [h.1, mul_div_cancel₀ _ h.2.ne']
  have eq := gaussPair_char hr 0 t
  simp only [zero_mul, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add, neg_div] at eq
  rw [eq]
  refine (matrix_score_limit (by linarith : 0 < (d:ℝ)) (p := edgeProb d) hp t).congr' ?_
  filter_upwards [e] with n h
  simp only [h.1]

/-- The rate gives the trace tests with any smooth bounded score factor. -/
theorem sparse_tests {d : ℝ≥0} (hd : 1 < (d:ℝ))
    (z : Γ → ℕ → ℂ) (v : Γ → ℂ) (hv : ∀ r, ‖v r‖ = 1)
    (converges : ∀ r, Tendsto (z r) atTop (𝓝 (v r)))
    (distinct : ∀ r l, r ≠ l → v r ≠ v l ∧ v r ≠ conj (v l))
    (real : ∀ r, (v r).im = 0 → ∀ n, (z r n).im = 0)
    {p : Γ → ℝ} (lim : ∀ r, Tendsto (offset z r) atTop (𝓝 (p r))) :
    SparseTests d scale z p (fun r => symmetry (v r)) := by
  intro K _ _ κ f g hg
  obtain ⟨G,hG⟩ := hg.flat.2 0
  obtain ⟨B,_,hB⟩ := common_bound (J := fun _ : Γ => K) (η := fun _ => κ) (fun _ => hg.pos) hg.smooth hg.supp
  let Z := fun r => symmetry (v r)
  have hc := (ratio_pos hd).le
  let ψ := fun (n : ℕ) (w : Fin n → Fin n → Bool) =>
    ∏ r, f r fun j => reg (κ j) (((scale n : ℂ)⁻¹) • shifted d (z r n) w)
  let φ := fun x : ℝ × ℝ => ∏ r, limitA (Z r) κ (f r) (x.1-p r) ((d:ℝ)/(d-1))
  suffices Tendsto (fun n => ∫ w, g (score d ((d:ℝ)/n) w) * ψ n w ∂bernoulliMatrix n (edgeProb d n))
      atTop (𝓝 (∫ x, g x.2 * φ x ∂gaussPair (1/((d:ℝ)-1)) (1/√d))) by
    refine this.congr fun n => ?_
    simp only [sparseTest, Real.toNNReal_coe]
    rfl
  refine Weighted.tendsto (X := fun n => Fin n → Fin n → Bool) (Q := fun n => bernoulliMatrix n (edgeProb d n))
    (Y := fun n w => score d ((d:ℝ)/n) w) (S := Prod.snd) (P := gaussPair (1/((d:ℝ)-1)) (1/√d))
    (ψ := ψ) (φ := φ) (L := B^Fintype.card Γ)
    (fun n => ⟨.of_discrete, .of_discrete, ?_⟩) ⟨measurable_snd, ?_, ?_⟩ (score_limit hd) ?_
    (BoundedContinuousFunction.ofNormedAddCommGroup g hg.flat.1.continuous G fun x => by simpa using hG x)
  · intro w
    unfold ψ
    rw [abs_prod]
    exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun r _ => hB r _).trans_eq (by simp)
  · exact (continuous_finsetProd _ fun r _ =>
      (limitA_continuous hg.pos (hg.smooth r) (hg.supp r) (Z r) hc).comp
        (continuous_fst.sub continuous_const)).measurable
  · intro x
    unfold φ
    rw [abs_prod]
    exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun r _ =>
      limitA_bound hg.pos (hg.smooth r) (hg.supp r) (hB r) hc).trans_eq (by simp)
  · intro t
    simpa only [edgeMean, limitMean, product, one_mul, Real.toNNReal_coe] using!
      micro_test_limit hd z v hv converges distinct real lim (J := fun _ : Γ => K) (η := fun _ => κ)
        (fun _ => hg.pos) hg.smooth hg.supp t

end SparseEdge.MicroLaw.Rate
