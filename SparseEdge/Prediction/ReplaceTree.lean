module

public import SparseEdge.Prediction.ReplaceStep

@[expose] public section


/-! # One completion, and tools for several completions

The conditional mean of a test of finitely many counts given the graph retained at h ≤ n^(1/8) is close in L¹ to the mean
over one Gaussian matrix √h N added to the scaled matrix of this graph, uniformly in h (`single_early`). This is
`replace_step` from the time 0 to h. The other lemmas are used for the completions of a tree in SplitsTreeReplace.lean:
independent groups of Gaussian coordinates, conditional means as averages over new edges, and products of smooth tests, which determine the means of all continuous
tests with compact support (`dense_means`). -/
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ContDiff NNReal ENNReal Matrix.Norms.Frobenius
noncomputable section
namespace SparseEdge.Prediction
open Resolvent MicroLaw MicroLaw.Drift MicroLaw.Replace MicroLaw.Closing Assembly
open SingularValues hiding scale
open Bulk.EdgeMixed (space distLaw)
open MicroLaw.Replace.Decor (integral_pull)

/-! ### Independent coordinates -/

/-- Distinct coordinates of a standard Gaussian vector form a standard Gaussian vector. -/
lemma std_select {A B : Type*} [Fintype A] [Fintype B] {σ : A → B} (h : σ.Injective) :
    MeasurePreserving (fun (g : B → ℝ) a => g (σ a)) (std B) (std A) := by
  refine ⟨by fun_prop, ?_⟩
  have i := (iIndepFun_pi (μ := fun _ : B => gaussianReal 0 1) (X := fun _ x => x)
    fun _ => aemeasurable_id).precomp h
  refine ((iIndepFun_iff_map_fun_eq_pi_map fun a => (measurable_pi_apply _).aemeasurable).1 i).trans ?_
  congr 1; funext a
  exact (measurePreserving_eval (fun _ : B => gaussianReal 0 1) (σ a)).map_eq

/-- Groups of coordinates are independent. -/
lemma std_groups {A : Type*} [Fintype A] (K : A → Type*) [∀ a, Fintype (K a)] :
    MeasurePreserving (fun (g : (Σ a, K a) → ℝ) a k => g ⟨a, k⟩) (std (Σ a, K a)) (Measure.pi fun a => std (K a)) := by
  refine ⟨by fun_prop, ?_⟩
  have := Measure.infinitePi_map_piCurry (ι := A) (κ := K) (X := fun _ _ => ℝ) fun _ _ => gaussianReal 0 1
  simp only [Measure.infinitePi_eq_pi] at this
  exact this

/-! ### Filling -/

lemma tilt_anti {d : ℝ} (hd : 0 < d) {n : ℕ} (hn : d ≤ n) {s t : ℝ} (h : s ≤ t) : (tilt d t n : ℝ) ≤ tilt d s n := by
  have m := sub_nonneg.2 hn
  have e : Real.exp (-(t/√n)) ≤ Real.exp (-(s/√n)) := Real.exp_le_exp.2 (by gcongr)
  have p := Real.exp_pos (-(t/√n))
  rw [tilt_formula hd hn, tilt_formula hd hn, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg hd.le m) (sub_nonneg.2 e)]

lemma tilt_lt_one {d : ℝ} (hd : 0 < d) {n : ℕ} (hn : d < n) (s : ℝ) : (tilt d s n : ℝ) < 1 := by
  have m := sub_pos.2 hn
  rw [tilt_formula hd hn.le, div_lt_one (by positivity)]; linarith

/-- The conditional mean of a function of the graph with independent new edges. -/
lemma fill_mean {n : ℕ} {r p : unitInterval} (h : r ≤ p) (h1 : (r:ℝ) < 1) (A : Fin n × Fin n → Bool)
    (f : Sample n → ℝ) :
    ∫ C, f (fill (graphOf A) C) ∂bernoulliMatrix n (fresh r p) = filling r p A fun B => f (graphOf B) := by
  rw [matrix_avg, filling]
  have : (fresh r p : ℝ) = ((p:ℝ)-r)/(1-r) := by
    rw [fresh, dite_eq_left ⟨h, by exact_mod_cast h1⟩]
  rw [this]; rfl

lemma filling_sub (r p : ℝ) {K : Type*} [Fintype K] [DecidableEq K] (A : K → Bool) (f g : (K → Bool) → ℝ) :
    filling r p A (fun B => f B-g B) = filling r p A f-filling r p A g := avg_sub _ _

lemma filling_abs {r p : ℝ} (h : r ≤ p) (h1 : r < 1) (p1 : p ≤ 1) {K : Type*} [Fintype K] [DecidableEq K]
    (A : K → Bool) (f : (K → Bool) → ℝ) : |filling r p A f| ≤ filling r p A fun B => |f B| :=
  avg_abs (div_nonneg (sub_nonneg.2 h) (sub_pos.2 h1).le) ((div_le_one (sub_pos.2 h1)).2 (by linarith)) _

/-! ### From products of smooth tests to all tests -/

/-- If the means of all products of smooth tests under two random laws are close in L¹, then so are the means of all
continuous tests with compact support. -/
lemma dense_means {K₁ K₂ X : Type*} [Fintype K₁] [Fintype K₂] {L : Filter X} {m : X → ℕ} (P : ∀ x, Measure (Sample (m x)))
    [∀ x, IsProbabilityMeasure (P x)] (μ ν : ∀ x, Sample (m x) → Measure (K₁ × K₂ → ℝ))
    [∀ x A, IsProbabilityMeasure (μ x A)] [∀ x A, IsProbabilityMeasure (ν x A)]
    (h : ∀ G : K₁ → (K₂ → ℝ) → ℝ, (∀ r, ContDiff ℝ ∞ (G r) ∧ HasCompactSupport (G r)) →
      Tendsto (fun x => ∫ A, |∫ y, ∏ r, G r (fun q => y (r, q)) ∂μ x A-∫ y, ∏ r, G r (fun q => y (r, q)) ∂ν x A| ∂P x)
        L (𝓝 0))
    {F : (K₁ × K₂ → ℝ) → ℝ} (hF : Continuous F) (hs : HasCompactSupport F) :
    Tendsto (fun x => ∫ A, |∫ y, F y ∂μ x A-∫ y, F y ∂ν x A| ∂P x) L (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨J, _, a, G, hG, close⟩ := product_dense hF hs (by positivity : 0 < ε/4)
  choose C hC using fun j r => (hG j r).2.exists_bound_of_continuous (hG j r).1.continuous
  obtain ⟨C', hC'⟩ := hs.exists_bound_of_continuous hF
  let Q (j : J) (x : K₁ × K₂ → ℝ) : ℝ := ∏ r, G j r fun q => x (r, q)
  have mQ (j) : Measurable (Q j) := Finset.measurable_prod _ fun r _ =>
    (hG j r).1.continuous.measurable.comp (Measurable.of_eval fun i => measurable_pi_apply (r, i))
  have bQ (j) (x : K₁ × K₂ → ℝ) : |Q j x| ≤ ∏ r, C j r := by
    simp only [Q]; rw [Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun r _ => hC j r _
  have near (ρ : Measure (K₁ × K₂ → ℝ)) [IsProbabilityMeasure ρ] : |∫ y, F y ∂ρ-∑ j, a j*∫ y, Q j y ∂ρ| ≤ ε/4 :=
    mean_near_sum hF.measurable mQ hC' bQ a close
  have lim := tendsto_finsetSum univ fun j _ => (h (G j) (hG j)).const_mul |a j|
  simp only [mul_zero, sum_const_zero] at lim
  filter_upwards [Metric.tendsto_nhds.1 lim (ε/4) (by positivity)] with x hx
  rw [dist_zero_right, Real.norm_eq_abs] at hx ⊢
  rw [abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  have le (A : Sample (m x)) : |∫ y, F y ∂μ x A-∫ y, F y ∂ν x A| ≤
      ε/2+∑ j, |a j| * |∫ y, Q j y ∂μ x A-∫ y, Q j y ∂ν x A| := by
    have s : |∑ j, a j*∫ y, Q j y ∂μ x A-∑ j, a j*∫ y, Q j y ∂ν x A| ≤
        ∑ j, |a j| * |∫ y, Q j y ∂μ x A-∫ y, Q j y ∂ν x A| := by
      rw [← sum_sub_distrib]
      exact (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun j _ => by rw [← mul_sub, abs_mul])
    have p := abs_le.1 (near (μ x A))
    have q := abs_le.1 (near (ν x A))
    have r := abs_le.1 s
    rw [abs_le]
    constructor <;> linarith [p.1, p.2, q.1, q.2, r.1, r.2]
  refine (integral_mono .of_finite .of_finite le).trans_lt ?_
  rw [integral_add .of_finite .of_finite, integral_finsetSum _ fun _ _ => .of_finite]
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul]
  linarith [(le_abs_self _).trans_lt hx]

/-- Compact support does not depend on the names of the variables. -/
lemma support_reindex {A B : Type*} (e : A ≃ B) {F : (A → ℝ) → ℝ} (h : HasCompactSupport F) :
    HasCompactSupport fun y : B → ℝ => F fun a => y (e a) :=
  let φ : (B → ℝ) ≃ₜ (A → ℝ) := ⟨⟨fun y a => y (e a), fun x b => x (e.symm b), fun y => by simp, fun x => by simp⟩,
    by fun_prop, by fun_prop⟩
  h.comp_homeomorph φ

/-! ### The labels of a family of completions -/

variable {Γ ι I : Type*}

/-- The labels of a family of copies. -/
abbrev Labels (Γ ι I : Type*) := (Γ × ι) × I

/-- The direction of a label. -/
abbrev side (l : Labels Γ ι I) : Γ := l.1.1

/-- The counts of a graph at the shifts z_r + w_q/√n. -/
def cnt (d : ℝ) (z : ℕ → Γ → ℂ) (w : I → ℂ) (κ : I → ℝ) (n : ℕ) (X : Sample n) (q : Γ × I) : ℝ :=
  reg (κ q.2) ((scale n:ℂ)⁻¹ • shifted d (z n q.1+w q.2/√n) X)

variable [Fintype Γ] [Fintype ι] [Fintype I]

/-- A product over the copies of smooth functions with compact support is smooth with compact support. -/
lemma copies_test [Nonempty I] {f : ι → (Γ × I → ℝ) → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hs : ∀ i, HasCompactSupport (f i)) :
    ContDiff ℝ ∞ (fun x : Labels Γ ι I → ℝ => ∏ i, f i fun q => x ((q.1, i), q.2)) ∧
      HasCompactSupport fun x : Labels Γ ι I → ℝ => ∏ i, f i fun q => x ((q.1, i), q.2) := by
  refine ⟨contDiff_prod fun i _ => (hf i).comp (contDiff_pi.2 fun q =>
    contDiff_apply ℝ (fun _ : Labels Γ ι I => ℝ) ((q.1, i), q.2)), ?_⟩
  choose ρ hρ using fun i => (hs i).isCompact.isBounded.exists_norm_le
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Labels Γ ι I → ℝ) (∑ i, |ρ i|))
    fun x hx => mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => ?_)
  exact (norm_le_pi_norm (fun q : Γ × I => x ((q.1, l.1.2), q.2)) (l.1.1, l.2)).trans ((hρ _ _ (subset_tsupport _
    (prod_ne_zero_iff.1 hx l.1.2 (mem_univ _)))).trans ((le_abs_self _).trans
      (single_le_sum (f := fun i => |ρ i|) (fun i _ => abs_nonneg _) (mem_univ l.1.2))))

/-! ### One completion -/

variable {Λ : Type*} [DecidableEq Γ] [Fintype Λ] [DecidableEq Λ] {d : ℝ≥0} {v : Γ → ℂ} {z : ℕ → Γ → ℂ}

/-- The mean of a test of the counts of Δ_l + √t N, with one Gaussian matrix N for each direction. -/
def noiseMean {n : ℕ} (o : Λ → Γ) (Z : Γ → Noise) (κ : Λ → ℝ) (F : (Λ → ℝ) → ℝ) (t : ℝ) (Δ : Λ → Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∫ g, F (fun l => reg (κ l) (Δ l+√t • (Z (o l)).mat (g (o l)))) ∂Measure.pi fun r => distLaw (Z r) n

omit [DecidableEq Γ] [DecidableEq Λ] in
/-- Without a fixed part of the noise there is one matrix for each direction. -/
lemma slotMean_noise {n : ℕ} (o : Λ → Γ) (Z : Γ → Noise) (κ : Λ → ℝ) {F : (Λ → ℝ) → ℝ} (hF : Continuous F) (t : ℝ)
    (Δ : Λ → Matrix (Fin n) (Fin n) ℂ) : slotMean o Z κ F (fun _ => 0) t Δ = noiseMean o Z κ F t Δ := by
  simp only [slotMean, Matrix.zero_apply, Complex.ofReal_zero, zero_smul, sum_const_zero, zero_add]
  rw [integral_const, probReal_univ, one_smul]
  refine integral_pull (std_groups fun r => Fin n × Fin n × Fin (Z r).c)
    (f := fun N => F fun l => reg (κ l) (Δ l+√t • (Z (o l)).mat (N (o l)))) (hF.measurable.comp ?_).aestronglyMeasurable
  exact measurable_pi_iff.2 fun l => measurable_reg fun a b => ((((measurable_mat (Z (o l))).comp
    (measurable_pi_apply (o l))).eval_matrix (i := a) (j := b)).const_smul (√t)).const_add (Δ l a b)

/-- **The conditional mean given the graph retained at h ≤ n^(1/8)** is a Gaussian mean, up to a small error in L¹. -/
theorem single_early (hd : 1 < (d:ℝ)) (D : Directions v z) (o : Λ → Γ) (w : Λ → ℂ) {κ : Λ → ℝ} (hκ : ∀ l, 0 < κ l)
    {F : (Λ → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) (hs : HasCompactSupport F) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℝ, 0 ≤ h → h ≤ (n:ℝ)^(1/8:ℝ) →
      ∫ B, |condMean d (ENNReal.ofReal h) n (fun A => F fun l => reg (κ l) ((scale n:ℂ)⁻¹ • shifted d (shiftAt z o w l n) A)) B-
        noiseMean o (fun r => symmetry (v r)) κ F h (slotData d (fun l => shiftAt z o w l n) h B)|
          ∂bernoulliMatrix n (keep d (ENNReal.ofReal h) n) ≤ ε := by
  filter_upwards [replace_step hd D o w hκ hF hs hε, tendsto_natCast_atTop_atTop.eventually_gt_atTop (d:ℝ)]
    with n H hn h h0 hS
  have d0 := zero_lt_one.trans hd
  have := H 0 h le_rfl h0 hS (fun _ => 0) (fun _ _ => by simp)
  simp only [slotMean_noise _ _ _ hF.continuous, sub_zero] at this
  have k : keep d (ENNReal.ofReal h) n = tilt d h n := by simp [keep, ENNReal.toReal_ofReal h0]
  rw [k, matrix_avg]
  refine (le_of_eq ?_).trans this
  congr 1
  funext B
  rw [condMean, k, (TraceLaw.tilt_zero d0 hn.le 0).1]
  refine congrArg (|· - _|) ((fill_mean (tilt_anti d0 hn.le h0) (tilt_lt_one d0 hn _) B fun A =>
    F fun l => reg (κ l) ((scale n:ℂ)⁻¹ • shifted d (shiftAt z o w l n) A)).trans ?_)
  simp only [noiseMean, slotData, Real.sqrt_zero, zero_smul, add_zero, integral_const, probReal_univ, one_smul,
    (TraceLaw.tilt_zero (n := n) d0 hn.le _).2]

end SparseEdge.Prediction
