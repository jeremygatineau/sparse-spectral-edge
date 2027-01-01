module

public import SparseEdge.LeastSingular
public import SparseEdge.Giant.Dim
public import SparseEdge.Giant.Inverse
public import SparseEdge.Giant.Likely
public import SparseEdge.Rate.Ginibre
public import SparseEdge.Rows.DirectionRate

@[expose] public section


/-! # The size of the inverse

Let zₙ converge to a point v of the unit circle, with √n(|zₙ|²-1) → w, and M = A/√d-zₙ. By the limit law of the small singular values
(`microscopic_process`) the regularized
count at the width n^(-3/4) is at most n^ε and the least singular value is at least n^(-3/4-ε), with high probability
(`count_power`, `least_power`). -/
open Finset Matrix MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace SparseEdge.Giant
open SingularValues Walks Resolvent MicroLaw MicroLaw.Closing MicroLaw.Process Green
variable {d : ℝ} {z : ℕ → ℂ} {v : ℂ} {w : ℝ}

/-- The shifts of the edge limit: they converge to a point v of the unit circle with √n(|zₙ|²-1) → w, along the real line if v
is real. -/
structure Shift (z : ℕ → ℂ) (v : ℂ) (w : ℝ) : Prop where
  unit : ‖v‖ = 1
  lim : Tendsto z atTop (𝓝 v)
  real : v.im = 0 → ∀ n, (z n).im = 0
  offset : Tendsto (fun n : ℕ => √n*(‖z n‖^2-1)) atTop (𝓝 w)

/-- A continuous function of a sequence that converges in law is at most n^ε. -/
lemma law_power {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [HasOuterApproxClosed E]
    (hd : 0 < d) {X : ∀ n, Sample n → E} {ν : ProbabilityMeasure E} (h : Tendsto (fun n => sparseLaw d n (X n)) atTop (𝓝 ν))
    {f : E → ℝ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ x in sparse d, f (X x.1 x.2) ≤ (x.1:ℝ)^ε := by
  obtain ⟨Ω, m, P, hP, ⟨M⟩⟩ := exists_bernoulliModel d.toNNReal
  have dd : ((d.toNNReal : ℝ≥0) : ℝ) = d := Real.coe_toNNReal d hd.le
  have big : Tendsto (fun n : ℕ => (n:ℝ)^ε) atTop atTop := (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  refine eventually_of_prob fun η hη => ?_
  obtain ⟨K, -, hK⟩ := near_infinity M (X := X) (ν := ν) (by simpa only [dd] using h) hf hη
  refine ⟨fun x => f (X x.1 x.2) ≤ K, hK.mono fun n hn => ?_, ?_⟩
  · have := M.law n
    rw [← this, map_measureReal_apply (M.measurable n) (Set.toFinite _).measurableSet]
    simpa only [Set.preimage_ofPred_eq, not_le] using hn
  · filter_upwards [tendsto_index.eventually (big.eventually_ge_atTop K)] with x hx h using h.trans hx

/-- A continuous function which is positive in the limit is at least n^(-ε). -/
lemma law_power_low {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [HasOuterApproxClosed E]
    (hd : 0 < d) {X : ∀ n, Sample n → E} {ν : ProbabilityMeasure E} (h : Tendsto (fun n => sparseLaw d n (X n)) atTop (𝓝 ν))
    {f : E → ℝ} (hf : Continuous f) (pos : ∀ᵐ x ∂(ν : Measure E), 0 < f x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in sparse d, (x.1:ℝ)^(-ε) ≤ f (X x.1 x.2) := by
  obtain ⟨Ω, m, P, hP, ⟨M⟩⟩ := exists_bernoulliModel d.toNNReal
  have dd : ((d.toNNReal : ℝ≥0) : ℝ) = d := Real.coe_toNNReal d hd.le
  have small : Tendsto (fun n : ℕ => (n:ℝ)^(-ε)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hε).comp tendsto_natCast_atTop_atTop
  refine eventually_of_prob fun η hη => ?_
  obtain ⟨c, hc, hK⟩ := near_zero M (X := X) (ν := ν) (by simpa only [dd] using h) hf hη pos
  refine ⟨fun x => ¬f (X x.1 x.2) ≤ c, hK.mono fun n hn => ?_, ?_⟩
  · have := M.law n
    rw [← this, map_measureReal_apply (M.measurable n) (Set.toFinite _).measurableSet]
    simpa only [Set.preimage_ofPred_eq, not_not] using hn
  · filter_upwards [tendsto_index.eventually (small.eventually_le_const hc)] with x hx h using hx.trans (not_le.1 h).le

lemma scale_pos' (n : ℕ) : 0 < Closing.scale n := by
  unfold Closing.scale; split_ifs with h
  · exact one_pos
  · have : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero h
    positivity

/-- The singular values in units of n^(-3/4). -/
lemma scaled_singular {Γ : Type*} (z : Γ → ℕ → ℂ) {n : ℕ} (r : Γ) (A : Sample n) (j : Fin n) :
    singularValues (scaled d Closing.scale z n r A) j = (Closing.scale n)⁻¹*singularValues (shifted d (z r n) A) j := by
  rw [scaled, ← Complex.ofReal_inv, singularValues_smul (inv_pos.2 (scale_pos' n))]

/-- The mass of the configuration is the regularized count. -/
lemma scaled_mass {Γ : Type*} (z : Γ → ℕ → ℂ) {n : ℕ} (r : Γ) (A : Sample n) :
    (cloud (scaled d Closing.scale z n r A)).mass = reg (Closing.scale n) (shifted d (z r n) A) := by
  have η := scale_pos' n
  rw [cloud, config_mass, reg_eigen η]
  refine sum_congr rfl fun j _ => ?_
  have e : (isHermitian_conjTranspose_mul_self (shifted d (z r n) A)).eigenvalues j =
      singularValues (shifted d (z r n) A) j^2 := (singularValues_sq _ j).symm
  rw [e, scaled_singular, Process.comp]
  field_simp; ring

variable (hd : 1 < d) (hz : Shift z v w)
include hd hz

private lemma process_one : let D : ℝ≥0 := d.toNNReal
    ∃ (l : ProbabilityMeasure (State Unit)) (l' : ProbabilityMeasure ((Unit → ℝ) × ℝ)),
      Tendsto (fun n => sparseLaw D n (sparseState D Closing.scale (fun _ : Unit => z) n)) atTop (𝓝 l) ∧
      Tendsto (fun n => sparseLaw D n fun A => ((fun _ => ⨅ j, singularValues
        (scaled D Closing.scale (fun _ : Unit => z) n () A) j, score D (D/n) A) : (Unit → ℝ) × ℝ)) atTop (𝓝 l') ∧
      ∀ᵐ y ∂(l' : Measure ((Unit → ℝ) × ℝ)), 0 < y.1 () := by
  intro D
  have hD : 1 < (D:ℝ) := by rwa [Real.coe_toNNReal d (by linarith)]
  have h := microscopic_process hD (fun _ : Unit => z) (fun _ => v) (fun _ => hz.unit) (fun _ => hz.lim)
    (fun _ _ ne => (ne rfl).elim) (fun _ => hz.real) (p := fun _ => w) fun _ => hz.offset
  refine ⟨_, _, h.1, h.2, ?_⟩
  have first : Measurable Cloud.first := ((Cloud.continuous_pt 0).measurable.inv.sub_const 1).sqrt
  have cont : Continuous fun x : (Unit → ℝ) × ℝ => x.1 () := (continuous_apply ()).comp continuous_fst
  exact (ae_map_iff (by fun_prop) (measurableSet_lt measurable_const cont.measurable)).2
    ((sparseLimit_ae (fun _ : Unit => symmetry_kind v) hD (o := fun _ => w)).mono fun y hy => (hy ()).2.2.1)

/-- **The regularized count.** -/
theorem count_power {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in sparse d, reg (Closing.scale x.1) (shifted d (z x.1) x.2) ≤ (x.1:ℝ)^ε := by
  obtain ⟨l, l', h, -, -⟩ := process_one hd hz
  have d0 : 0 < d := by linarith
  simp only [Real.coe_toNNReal d d0.le] at h
  have := law_power d0 h (f := fun y => (y.1 ()).mass)
    (Cloud.continuous_mass.comp ((continuous_apply ()).comp continuous_fst)) hε
  simpa only [sparseState, scaled_mass] using this

/-- **The least singular value.** -/
theorem least_power {ε : ℝ} (hε : 0 < ε) : ∀ᶠ x in sparse d, ∀ v,
    (x.1:ℝ)^(-ε)*Closing.scale x.1*‖v‖ ≤ ‖lift (shifted d (z x.1) x.2) v‖ := by
  obtain ⟨l, l', -, h, pos⟩ := process_one hd hz
  have d0 : 0 < d := by linarith
  simp only [Real.coe_toNNReal d d0.le] at h
  have := law_power_low d0 h (f := fun y => y.1 ()) ((continuous_apply ()).comp continuous_fst) pos hε
  filter_upwards [this] with ⟨n, A⟩ h v
  dsimp only at h ⊢
  have η := scale_pos' n
  have low (j) : (n:ℝ)^(-ε)*Closing.scale n ≤ singularValues (shifted d (z n) A) j := by
    have := h.trans (ciInf_le (Set.finite_range _).bddBelow j)
    rw [scaled_singular, inv_mul_eq_div, le_div_iff₀ η] at this
    exact this
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have par := (isHermitian_conjTranspose_mul_self (shifted d (z n) A)).eigenvectorBasis.sum_sq_norm_inner_right v
  rw [lift, norm_sq_eq, mul_pow, ← par, mul_sum]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (low j) 2) (sq_nonneg _)

end SparseEdge.Giant
