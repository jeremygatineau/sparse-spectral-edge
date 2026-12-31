module

public import SparseEdge.Noise.Generator

@[expose] public section


/-! # Several copies with a fixed Gaussian component

The initial noise is the image of a standard Gaussian under arbitrary directions
`a`; it can be singular. Only the independent increment in directions `e` is
differentiated. Both Gaussian means are inside the absolute value. -/

open MeasureTheory ProbabilityTheory Finset Function Filter Topology
noncomputable section
namespace SparseEdge.MicroLaw.Replace

variable {ι I J : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [Fintype J]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (a : J → E) (e : I → E) (u : ι → E) (m : E) {f : E → ℝ}
  {q : E → E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {C : ℝ}

/-- Integrate a family of derivatives on a half-line, including its endpoint. -/
private lemma average_deriv {H D : ℝ → (J → ℝ) → ℝ} {b B s : ℝ}
    (hc : ∀ t, Continuous (H t)) (hi : ∀ t, Integrable (H t) (std J))
    (hd : ∀ t ≥ b, ∀ y, HasDerivWithinAt (fun r => H r y) (D t y) (Set.Ici b) t)
    (hb : ∀ t ≥ b, ∀ y, |D t y| ≤ B) (hs : b ≤ s) :
    Integrable (D s) (std J) ∧ HasDerivWithinAt (fun t => ∫ y, H t y ∂std J)
      (∫ y, D s y ∂std J) (Set.Ici b) s := by
  let F t y := _root_.slope (fun r => H r y) s t
  have meas (t) : StronglyMeasurable (F t) := by
    simp only [F, slope_def_field]
    exact (((hc t).sub (hc s)).div_const _).stronglyMeasurable
  have lim (y) := hasDerivWithinAt_iff_tendsto_slope.mp (hd s hs y)
  have bound (x z : ℝ) (hx : b ≤ x) (hz : x < z) (y) :
      ‖_root_.slope (fun r => H r y) x z‖ ≤ B := by
    obtain ⟨t, ht, eq⟩ := exists_hasDerivAt_eq_slope (fun r => H r y) (fun r => D r y) hz
      (fun r hr => (hd r (hx.trans hr.1) y).continuousWithinAt.mono
        (fun _ h => hx.trans h.1))
      (fun r hr => (hd r (hx.trans hr.1.le) y).hasDerivAt (Ici_mem_nhds (hx.trans_lt hr.1)))
    rw [slope_def_field, ← eq, Real.norm_eq_abs]
    exact hb t (hx.trans ht.1.le) y
  have : NeBot (𝓝[Set.Ici b \ {s}] s) :=
    Filter.NeBot.mono (show NeBot (𝓝[>] s) from inferInstance)
      (nhdsWithin_mono _ fun _ hx => ⟨hs.trans hx.le, ne_of_gt hx⟩)
  have dm : StronglyMeasurable (D s) := stronglyMeasurable_of_tendsto
    (𝓝[Set.Ici b \ {s}] s) meas (tendsto_pi_nhds.2 lim)
  refine ⟨.of_bound dm.aestronglyMeasurable B (.of_forall fun y => by
    rw [Real.norm_eq_abs]; exact hb s hs y), ?_⟩
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have step : ∀ᶠ t in 𝓝[Set.Ici b \ {s}] s, ∀ᵐ y ∂std J, ‖F t y‖ ≤ B := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine .of_forall fun y => ?_
    rcases lt_or_gt_of_ne (show t ≠ s from ht.2) with h|h
    · unfold F
      rw [slope_comm]
      exact bound t s ht.1 h y
    · exact bound s t hs h y
  refine (tendsto_integral_filter_of_dominated_convergence (fun _ => B)
    (.of_forall fun t => (meas t).aestronglyMeasurable) step (integrable_const _)
    (.of_forall lim)).congr' (.of_forall fun t => ?_)
  simp only [F, slope_def_field, integral_div, integral_sub (hi t) (hi s)]

/-- Fixed bits, common increment of variance s-b, and independent initial noise. -/
def copyMean (f : E → ℝ) (P : ℝ → ℝ) (b s : ℝ) (A : ι → Bool) : ℝ :=
  ∫ y, heat e f (coins u (m + noise a y) (P s) A, √(s-b)) ∂std J

/-- The defect averaged over both Gaussian components. -/
def copyDefect (f : E → ℝ) (q : E → E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (p γ t : ℝ) (A : ι → Bool) : ℝ :=
  ∫ y, ∫ g, defect e u f q γ A (point e u (m + noise a y) p t A g) ∂std I ∂std J

private lemma first_deriv (hf : Expansion f q C) {P : ℝ → ℝ} {γ b s : ℝ} (hs : b ≤ s)
    (hP : HasDerivAt P (-γ) s) (A : ι → Bool) :
    HasDerivWithinAt (fun t => heat e f (coins u m (P t) A, √(t-b)))
      ((∫ g, defect e u f q γ A (point e u m (P s) (s-b) A g) ∂std I) +
        γ * ∑ k, across (fun B => heat e f (coins u m (P s) B, √(s-b))) k A) (Set.Ici b) s := by
  have ph : HasDerivAt (fun t => P (t+b)) (-γ) (s-b) := by
    have h : HasDerivAt P (-γ) ((s-b)+b) := by simpa using hP
    simpa [Function.comp_def] using h.comp (h := fun t => t+b) (s-b) ((hasDerivAt_id' (s-b)).add_const b)
  have d := point_generator_closed e u m hf (sub_nonneg.mpr hs) ph A
  have z := d.comp (h := fun r => r-b) s ((hasDerivAt_id' s).sub_const b).hasDerivWithinAt
    (s := Set.Ici b) (fun t ht => show 0 ≤ t-b from sub_nonneg.mpr ht)
  simpa [Function.comp_def] using z

private lemma heat_le {L : ℝ} (h : ∀ Q, |f Q| ≤ L) (Q : E) (t : ℝ) :
    |heat e f (Q,t)| ≤ L := by
  have z := norm_integral_le_of_norm_le (integrable_const (μ := std I) L)
    (f := fun g => f (Q+t • noise e g)) (.of_forall fun g => h _)
  simpa [heat] using z

private lemma jump_sum {L : ℝ} {v : (ι → Bool) → ℝ} (h : ∀ A, |v A| ≤ L) (A : ι → Bool) :
    |∑ k, across v k A| ≤ ∑ _ : ι, 2*L := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  exact (abs_sub _ _).trans ((add_le_add (h _) (h _)).trans_eq (two_mul L).symm)

omit [DecidableEq ι] in
private lemma defect_uniform (hf : Expansion f q C) {γ G : ℝ} (hg : |γ| ≤ G)
    (A : ι → Bool) (Q : E) :
    |defect e u f q γ A Q| ≤ (∑ i, C*‖e i‖^2) + G*((∑ _ : ι, 2*C)+C*‖∑ k, u k‖) := by
  refine (abs_sub _ _).trans (add_le_add
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hf.curve Q _)) ?_)
  rw [abs_mul]
  refine mul_le_mul hg ((abs_sub _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _) ((abs_nonneg _).trans hg)
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
    unfold jump
    split <;> exact (abs_sub _ _).trans ((add_le_add (hf.bound _) (hf.bound _)).trans_eq (two_mul C).symm)
  · exact ((fderiv ℝ f Q).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hf.slope Q) (norm_nonneg _))

/-- Differentiation at fixed bits. No nondegeneracy of the initial noise is needed.
The uniform bound on the speed is used only to justify differentiation under
the initial Gaussian integral. -/
theorem copy_generator (hf : Expansion f q C) {P γ : ℝ → ℝ} {G b s : ℝ}
    (hp : ∀ t ≥ b, HasDerivAt P (-γ t) t) (hg : ∀ t ≥ b, |γ t| ≤ G)
    (hs : b ≤ s) (A : ι → Bool) :
    HasDerivWithinAt (fun t => copyMean a e u m f P b t A)
      (copyDefect a e u m f q (P s) (γ s) (s-b) A +
        γ s * ∑ k, across (copyMean a e u m f P b s) k A) (Set.Ici b) s := by
  let V t y B := heat e f (coins u (m + noise a y) (P t) B, √(t-b))
  let W t y := ∫ g, defect e u f q (γ t) A (point e u (m+noise a y) (P t) (t-b) A g) ∂std I
  let R t y := γ t * ∑ k, across (V t y) k A
  have hc : Continuous (heat e f) := continuous_iff_continuousAt.2 fun p =>
    (heat_deriv e hf.smooth hf.slope hf.bound p).choose_spec.1.continuousAt
  have vc (t B) : Continuous fun y => V t y B := by
    have := noise_continuous a
    exact hc.comp (show Continuous (fun y => (coins u (m + noise a y) (P t) B, √(t-b))) by
      unfold coins; fun_prop)
  have vi t B : Integrable (fun y => V t y B) (std J) :=
    integrable_bounded (vc t B) (fun y => heat_le e hf.bound _ _)
  let M := (∑ i, C*‖e i‖^2) + G*((∑ _ : ι, 2*C)+C*‖∑ k, u k‖)
  have hd t ht y : HasDerivWithinAt (fun r => V r y A) (W t y+R t y) (Set.Ici b) t :=
    first_deriv e u (m + noise a y) hf ht (hp t ht) A
  have hb (t) (ht : b ≤ t) (y) : |W t y+R t y| ≤ M + G*∑ _ : ι, 2*C := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · have h := norm_integral_le_of_norm_le (integrable_const (μ := std I) M)
        (f := fun g => defect e u f q (γ t) A (point e u (m+noise a y) (P t) (t-b) A g))
        (.of_forall fun _ => defect_uniform e u hf (hg t ht) _ _)
      simpa [W] using h
    · unfold R
      rw [abs_mul]
      exact mul_le_mul (hg t ht) (jump_sum (v := V t y) (fun _ => heat_le e hf.bound _ _) A)
        (abs_nonneg _) ((abs_nonneg _).trans (hg t ht))
  obtain ⟨int,d⟩ := average_deriv (H := fun t y => V t y A) (D := fun t y => W t y+R t y)
    (fun t => vc t A) (fun t => vi t A) hd hb hs
  have ji (k) : Integrable (fun y => across (V s y) k A) (std J) := (vi s _).sub (vi s _)
  have ir : Integrable (R s) (std J) := (integrable_finsetSum univ fun k _ => ji k).const_mul _
  have iw : Integrable (W s) (std J) := by
    simpa only [Pi.sub_def, add_sub_cancel_right] using int.sub ir
  refine d.congr_deriv ?_
  rw [integral_add iw ir]
  unfold R
  rw [integral_const_mul, integral_finsetSum _ (fun k _ => ji k)]
  have h (k) : ∫ y, across (V s y) k A ∂std J =
      across (copyMean a e u m f P b s) k A := integral_sub (vi s _) (vi s _)
  simp only [h]
  rfl

/-- Conditional comparison over the interval from b to S, given the graph at S.
The generator estimate involves the two Gaussian means before taking the modulus. -/
theorem copies_total (hf : Expansion f q C) {P γ : ℝ → ℝ} {G b S L K D : ℝ}
    (hp : ∀ t ≥ b, HasDerivAt P (-γ t) t) (hg : ∀ t ≥ b, |γ t| ≤ G)
    (hS : b ≤ S) (r0 : 0 ≤ P S) (r1 : P S < 1)
    (range : ∀ s ∈ Set.Ioo b S, P S ≤ P s ∧ P s ≤ 1 ∧ 0 ≤ γ s)
    (hL : ∀ Q, |f Q| ≤ L)
    (mean : ∀ s ∈ Set.Ioo b S, avg (P s) (fun A =>
      |copyDefect a e u m f q (P s) (γ s) (s-b) A|) ≤ K)
    (err : ∀ s ∈ Set.Ioo b S, 4*L*Fintype.card ι*γ s*P s ≤ D) :
    avg (P S) (fun A => |filling (P S) (P b) A (copyMean a e u m f P b b) -
      copyMean a e u m f P b S A|) ≤ (S-b)*(K+D) := by
  rcases hS.eq_or_lt with rfl|h
  · simp [filling_self, avg_const]
  have shift (t) (ht : t ∈ Set.Ioo 0 (S-b)) : t+b ∈ Set.Ioo b S :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have der (t) (ht : 0 ≤ t) : HasDerivAt (fun r => P (r+b)) (-γ (t+b)) t := by
    simpa [Function.comp_def] using (hp (t+b) (by linarith)).comp
      (h := fun r => r+b) t ((hasDerivAt_id' t).add_const b)
  have lim (t) (ht : t ∈ Set.Ioo 0 (S-b)) (A : ι → Bool) :=
    (copy_generator a e u m hf hp hg (shift t ht).1.le A).hasDerivAt (Ici_mem_nhds (shift t ht).1)
  have vbound (t A) : |copyMean a e u m f P b t A| ≤ L := by
    have z := norm_integral_le_of_norm_le (integrable_const (μ := std J) L)
      (f := fun y => heat e f (coins u (m + noise a y) (P t) A, √(t-b)))
      (.of_forall fun y => heat_le e hL _ _)
    simpa [copyMean] using z
  have main := filling_total (P := fun t => P (t+b)) (γ := fun t => γ (t+b))
    (v := fun t => copyMean a e u m f P b (t+b))
    (d := fun t => copyDefect a e u m f q (P (t+b)) (γ (t+b)) (t+b-b))
    (sub_pos.mpr h) (fun t ht => (der t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => der t ht.1.le) (by simpa using r0) (by simpa using r1)
    (fun t ht => by simpa using range (t+b) (shift t ht))
    (fun A t ht => (copy_generator a e u m hf hp hg (show b ≤ t+b by linarith [ht.1]) A).continuousWithinAt.comp
      (f := fun r => r+b) (s := Set.Icc 0 (S-b)) (continuous_id.continuousWithinAt.add continuousWithinAt_const)
      (fun r hr => show b ≤ r+b by linarith [hr.1]))
    (fun t ht A => by
      simpa [Function.comp_def] using (lim t ht A).comp
        (h := fun r => r+b) t ((hasDerivAt_id' t).add_const b))
    (fun t => vbound (t+b)) (fun t ht => mean _ (shift t ht)) (fun t ht => err _ (shift t ht))
  simpa using main

/-- A pointwise bound for the shared directions suffices. Its mean is taken
under the full two-component noise, with the usual charge for occupied bits. -/
theorem copy_defect_mean {p γ t c K : ℝ} {φ : E → ℝ}
    (p0 : 0 ≤ p) (p1 : p ≤ 1) (γ0 : 0 ≤ γ)
    (fine : ∀ y, Fine e u (m+noise a y) p t φ)
    (outer : ∀ A, Integrable (fun y =>
      ∫ g, φ (point e u (m+noise a y) p t A g) ∂std I) (std J))
    (pt : ∀ (A : ι → Bool) Q, |∑ i, q Q (e i) (e i)-γ*∑ k, q Q (u k) (u k)|
      +γ*∑ k, cost f q (u k) (A k) Q ≤ φ Q+c*∑ k, if A k then 1 else 0)
    (mean : avg p (fun A => ∫ y, ∫ g, φ (point e u (m+noise a y) p t A g) ∂std I ∂std J)
      + c*(Fintype.card ι*p) ≤ K) :
    avg p (fun A => |copyDefect a e u m f q p γ t A|) ≤ K := by
  refine (avg_mono p0 p1 (g := fun A =>
    (∫ y, ∫ g, φ (point e u (m+noise a y) p t A g) ∂std I ∂std J) +
      c*∑ k, if A k then 1 else 0) fun A => ?_).trans ?_
  · let W y g := defect e u f q γ A (point e u (m+noise a y) p t A g)
    let R := c*∑ k, if A k then (1:ℝ) else 0
    have inner y : ‖∫ g, W y g ∂std I‖ ≤
        (∫ g, φ (point e u (m+noise a y) p t A g) ∂std I)+R := by
      have h := norm_integral_le_of_norm_le ((fine y A).add (integrable_const R)) (f := W y)
        (.of_forall fun g => (defect_le e u γ0 A _).trans (pt A _))
      rw [integral_add' (fine y A) (integrable_const _)] at h
      simpa using h
    have h := norm_integral_le_of_norm_le ((outer A).add (integrable_const R))
      (f := fun y => ∫ g, W y g ∂std I) (.of_forall inner)
    rw [integral_add' (outer A) (integrable_const _)] at h
    simpa [copyDefect, W, R] using h
  · rw [avg_add, avg_mul, avg_occupied]
    exact mean

end SparseEdge.MicroLaw.Replace
