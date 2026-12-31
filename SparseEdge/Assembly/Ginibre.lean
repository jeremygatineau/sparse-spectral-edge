module

public import SparseEdge.Assembly.Replace
public import SparseEdge.Assembly.Rigid
public import SparseEdge.Ginibre.Input
public import SparseEdge.Ginibre.Data
public import SparseEdge.Eigen.SplitLimit

@[expose] public section


/-! # The Ginibre model as second sequence

Let c = d/(d-1), T = n^(1/16), and let the size m = m_n be within distance one of T²/c. The model of `Assembly/Model` with
the scalar matrices B_r(p) = T √(m/(T+p)) I and the slopes l_r = -v̄_r √(m/T) satisfies `Levels` (`ginibre_levels`) and is
an instance of `Ginibre.Model` (`ginibre_model`). So Step 1 applies, and its singular values at real points are regular
because those of the graph are. This gives all the assumptions of the comparison for both sequences (`model_input`,
`graph_input`), and the sums over the zeros have the same limits (`zeros_merge`). No hypothesis is left. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology Metric
open scoped NNReal ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Frobenius
noncomputable section
namespace SparseEdge.Assembly
open MicroLaw MicroLaw.Drift MicroLaw.Closing Eigen Nearby Pencil

variable {Γ : Type*} {d : ℝ≥0} {v : Γ → ℂ} {m : ℕ → ℕ}

/-- The deterministic part of the model at w = 0, a multiple of the identity. -/
def level (m : ℕ → ℕ) (n : ℕ) (_ : Γ) (p : ℝ) : Matrix (Fin (m n)) (Fin (m n)) ℂ :=
  (Ginibre.scalar (time n) p (m n) : ℂ) • 1

/-- The slopes -v̄_r √(m/T). -/
abbrev levelSlope (v : Γ → ℂ) (m : ℕ → ℕ) : ℕ → Γ → ℂ := Ginibre.slopes time m v

/-- The deterministic part of the pencil in the notation of `Ginibre.Data`. -/
lemma level_pencil {n : ℕ} {p : ℝ} (hp : 0 < time n+p) (r : Γ) {ι : Type} (w : ι → ℂ) (q : ι) :
    pencil (level m n r p) (levelSlope v m n r) (w q) = Ginibre.slopeLevels (v r) (time n) p (m n) w q := by
  rw [levelSlope, Ginibre.slopes, Ginibre.pencil_slope (time_pos n) hp, Ginibre.slopeLevels, Ginibre.levels,
    ← Ginibre.level_tilt, level, pencil, sub_smul]

/-- The size m is within distance one of T²/c. -/
def Sized (d : ℝ) (m : ℕ → ℕ) : Prop := ∀ n, |(m n:ℝ)-time n^2/(d/(d-1))| ≤ 1

lemma root_time {n : ℕ} (h : 16 ≤ time n) {p : ℝ} (hp : |p| ≤ time n^(1/4:ℝ)) :
    |p| ≤ √(time n)/2 ∧ |p| ≤ time n/2 ∧ 0 < time n+p := by
  have T0 := time_pos n
  have a : time n^(1/4:ℝ)*time n^(1/4:ℝ) = √(time n) := by rw [← Real.rpow_add T0, Real.sqrt_eq_rpow]; norm_num
  have b : 2 ≤ time n^(1/4:ℝ) := by
    have : (16:ℝ)^(1/4:ℝ) = 2 := by rw [show (16:ℝ) = 2^(4:ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [← this]; gcongr
  have s := Real.sq_sqrt T0.le
  have c : |p| ≤ √(time n)/2 := hp.trans (by nlinarith)
  have r : 1 ≤ √(time n) := Real.one_le_sqrt.2 (by linarith)
  have e : |p| ≤ time n/2 := c.trans (by nlinarith)
  exact ⟨c, e, by linarith [(abs_le.1 e).1]⟩

/-- **The scalar matrices satisfy the assumptions of Step 1.** -/
theorem ginibre_levels (hd : 1 < (d:ℝ)) (hv : ∀ r, ‖v r‖ = 1) (size : Sized d m) :
    Levels d v m (level m) (levelSlope v m) := by
  have c0 : 0 < (d:ℝ)/(d-1) := div_pos (by linarith) (by linarith)
  have param (n : ℕ) (h : 16 ≤ time n) (r : Γ) {p : ℝ} (hp : |p| ≤ time n^(1/4:ℝ)) :
      Ginibre.Param ((d:ℝ)/(d-1)) (time n) p (m n) (v r) := ⟨size n, (root_time h hp).2.1, hv r⟩
  have small (C : ℝ) (hC : 0 ≤ C) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ p : ℝ, |p| ≤ time n^(1/4:ℝ) →
      C*(1+|p|)/time n ≤ ε := by
    have l : Tendsto (fun x : ℝ => C*(x⁻¹+x^(-(3/4):ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.add (tendsto_rpow_neg_atTop (show (0:ℝ) < 3/4 by norm_num))).const_mul C
    filter_upwards [(l.comp time_large).eventually_le_const hε] with n hn p hp
    refine le_trans ?_ hn
    have T0 := time_pos n
    have e : time n^(-(3/4):ℝ) = time n^(1/4:ℝ)*(time n)⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add T0]; norm_num
    simp only [Function.comp_apply]
    rw [e, div_eq_mul_inv]
    have : C*(1+|p|)*(time n)⁻¹ ≤ C*(1+time n^(1/4:ℝ))*(time n)⁻¹ := by gcongr
    exact this.trans (le_of_eq (by ring))
  refine ⟨fun n r => ?_, ?_, fun n r real p w => ?_, fun r ι _ _ w => ?_, fun r w w' ε hε => ?_,
    fun r w₁ w₂ w₃ w₄ ε hε => ?_⟩
  · have : Measurable fun p => (Ginibre.scalar (time n) p (m n) : ℂ) := by unfold Ginibre.scalar; fun_prop
    refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
    simp only [level, Matrix.smul_apply, smul_eq_mul]
    exact this.mul_const _
  · have T := time_large
    filter_upwards [T.eventually_ge_atTop (1+2*((d:ℝ)/(d-1)))] with n hn r
    have T0 := time_pos n
    have m0 : (0:ℝ) < m n := by
      have := (abs_le.1 (size n)).1
      have : 1 < time n^2/((d:ℝ)/(d-1)) := by rw [lt_div_iff₀ c0]; nlinarith
      linarith
    have : 0 < Ginibre.scalar (time n) 0 (m n)/time n := by unfold Ginibre.scalar; positivity
    exact neg_ne_zero.2 (mul_ne_zero ((map_ne_zero _).2 (norm_ne_zero_iff.1 (by rw [hv]; exact one_ne_zero)))
      (by exact_mod_cast this.ne'))
  · have e : conj (levelSlope v m n r) = levelSlope v m n r := by
      have : conj (v r) = v r := Complex.conj_eq_iff_im.2 real
      simp only [levelSlope, Ginibre.slopes, Ginibre.slope, Ginibre.rate, map_neg, map_mul, Complex.conj_ofReal, this]
    ext i j
    by_cases h : i = j <;> simp [pencil, level, h, e]
  · obtain ⟨ρ, hρ⟩ := (Set.finite_range fun q => ‖w q‖).bddAbove
    obtain ⟨T₀, -, H⟩ := Ginibre.slope_admissible (ι := ι) (ρ := max ρ 0) c0 (le_max_right _ _)
      (show (1/48:ℝ) < 1 by norm_num)
    filter_upwards [time_large.eventually_ge_atTop (max T₀ 16)] with n hn p hp
    have h16 := (le_max_right _ _).trans hn
    simp only [level_pencil (root_time h16 hp).2.2 r w]
    exact H (m n) (time n) p (v r) w ((le_max_left _ _).trans hn) (param n h16 r hp) (root_time h16 hp).1
      fun q => (hρ ⟨q, rfl⟩).trans (le_max_left _ _)
  · obtain ⟨C, T₀, C1, -, H⟩ := Ginibre.slope_data (ι := Fin 2) (ρ := ‖w‖+‖w'‖) c0 (by positivity)
    filter_upwards [time_large.eventually_ge_atTop (max T₀ 16), small C (by linarith) ε hε] with n hn hs p hp
    have h16 := (le_max_right _ _).trans hn
    have := (H (m n) (time n) p (v r) ![w, w'] ((le_max_left _ _).trans hn) (param n h16 r hp) (fun q => by
      fin_cases q <;> simp)).1 0 1
    have e : Pencil.gramT (time n) (Ginibre.slopeLevels (v r) (time n) p (m n) ![w, w']) 0 1 =
        Pencil.gramT (time n) (pencil (level m n r p) (levelSlope v m n r)) w w' := by
      simp only [Pencil.gramT, ← level_pencil (v := v) (root_time h16 hp).2.2 r]; rfl
    rw [e] at this
    exact this.trans (hs p hp)
  · obtain ⟨C, T₀, C1, -, H⟩ := Ginibre.slope_data (ι := Fin 4) (ρ := ‖w₁‖+‖w₂‖+‖w₃‖+‖w₄‖) c0 (by positivity)
    filter_upwards [time_large.eventually_ge_atTop (max T₀ 16), small C (by linarith) ε hε] with n hn hs p hp
    have h16 := (le_max_right _ _).trans hn
    have := (H (m n) (time n) p (v r) ![w₁, w₂, w₃, w₄] ((le_max_left _ _).trans hn) (param n h16 r hp) (fun q => by
      have := norm_nonneg w₁; have := norm_nonneg w₂; have := norm_nonneg w₃; have := norm_nonneg w₄
      fin_cases q <;> simp <;> linarith)).2 0 1 2 3
    have e : quartT (time n) (Ginibre.slopeLevels (v r) (time n) p (m n) ![w₁, w₂, w₃, w₄]) 0 1 2 3 =
        quartT (time n) (pencil (level m n r p) (levelSlope v m n r)) w₁ w₂ w₃ w₄ := by
      simp only [quartT, ← level_pencil (v := v) (root_time h16 hp).2.2 r]; rfl
    rw [e] at this
    exact this.trans (hs p hp)

variable [Fintype Γ] {u : ℂ}

/-- **The model is a sequence of Ginibre pencils with random p.** -/
theorem ginibre_model (hd : 1 < (d:ℝ)) (hv : ∀ r, ‖v r‖ = 1) (size : Sized d m) (u : ℂ) :
    Ginibre.Model (fun r => symmetry (v r)) ((d:ℝ)/(d-1)) (modelLaw d v m) time m v (fun n _ ω => radial d u n ω.1)
      (fun _ r ω => ω.2 r) where
  kind r := ⟨_, symmetry_kind (v r)⟩
  c_pos := div_pos (by linarith) (by linarith)
  T_lim := time_large
  size := size
  unit := hv
  measurable_p n r := (Measurable.of_discrete (f := radial d u n)).comp measurable_fst
  measurable_G n r := (measurable_pi_apply r).comp measurable_snd
  small n r ω := radial_le d u n ω.1
  gauss n r := ((measurePreserving_eval (fun r => std (Fin (m n) × Fin (m n) × Fin (symmetry (v r)).c)) r).comp
    (measurePreserving_snd (μ := tiltedLaw d time n))).map_eq
  indep n r := indepFun_prod (Measurable.of_discrete (f := radial d u n)) (measurable_pi_apply r)
  moment r := ⟨2*(1/((d:ℝ)-1)+2), .of_forall fun n => by
    have a := (measurePreserving_fst (μ := tiltedLaw d time n) (ν := Measure.pi fun r =>
      std (Fin (m n) × Fin (m n) × Fin (symmetry (v r)).c))).lintegral_comp
        (f := fun A => ENNReal.ofReal ((1+|radial d u n A|)^(3/2:ℝ))) .of_discrete
    refine a.trans_le ?_
    rw [← ofReal_integral_eq_lintegral_ofReal .of_finite (.of_forall fun A => by positivity)]
    exact ENNReal.ofReal_le_ofReal (radial_moment hd n)⟩

section main
variable [DecidableEq Γ] (hd : 1 < (d:ℝ)) (hv : ∀ r, ‖v r‖ = 1)
  (distinct : ∀ r s, r ≠ s → v r ≠ v s ∧ v r ≠ conj (v s)) (size : Sized d m) (hu : ‖u‖ = 1) (K : ℕ) (s t : ℝ)
include hd hv distinct size hu

/-- Step 1 for the graph and the Ginibre model. -/
theorem ginibre_counts : SameCounts (graphLaw d) (modelLaw d v m) (graphPencil d v) (modelPencil d u v (level m))
    graphSlope (levelSlope v m) (graphStat d K s t) (fun n y => thinnedStat d K s t n y.1) :=
  same_counts K s t hd hv hu distinct (fun _ => v) (fun _ => hv)
    (fun _ => tendsto_const_nhds) (fun _ h _ => h) (ginibre_levels hd hv size)

/-- **Step 2 for the model**: the regularized logarithm is tight at each real point. -/
theorem model_log (r : Γ) {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    TightLog (modelLaw d v m) κ (fun n => modelPencil d u v (level m) n r) (fun n => levelSlope v m n r) t :=
  ((ginibre_counts hd hv distinct size hu 0 0 0).regular (fun _ _ => .of_discrete)
    (ginibre_model hd hv size u).measurable_matrices t (fun r => graph_regular hd hv r fun _ => Complex.ofReal_im t)
    r).tightLog hκ

/-- **All the assumptions of the comparison for the model.** -/
theorem model_input : SplitInput (modelLaw d v m) (modelPencil d u v (level m)) (levelSlope v m)
    (fun n y => thinnedStat d K s t n y.1) (fun _ _ _ => 1) v fun n => (1/time n : ℝ) :=
  (ginibre_model hd hv size u).input (fun n => (Measurable.of_discrete (f := thinnedStat d K s t n)).comp measurable_fst)
    (thinned_stat K s t (by linarith)) le_rfl fun r t => model_log hd hv distinct size hu r one_pos t

/-- **The comparison of the zeros.** The sums of test functions over the zeros of the pencils of the graph and of the
model have the same limits, jointly with the combinations of the walk statistic and the number of edges. -/
theorem zeros_merge (z : ℕ → Γ → ℂ) (hz : ∀ n r, ‖z n r‖ = 1)
    (lim : ∀ r, Tendsto (fun n => z n r) atTop (𝓝 (v r))) (real : ∀ r, (v r).im = 0 → ∀ n, (z n r).im = 0)
    {k : ℕ} (r : Fin k → Γ) (f : Fin k → ℂ → ℝ) (tf : ∀ i, Test (f i)) (F : ℝ × (Fin k → ℝ) →ᵇ ℝ)
    {L : ℝ≥0} (hF : LipschitzWith L F) :
    Tendsto (fun n =>
      ∫ A, F (graphStat d K s t n A, fun i => ((pencilZeros (graphPencil d (z n) n (r i) A) (graphSlope n (r i))).map
        (f i)).sum) ∂graphLaw d n-
      ∫ ω, F (thinnedStat d K s t n ω.1, fun i => ((pencilZeros (modelPencil d u v (level m) n (r i) ω)
        (levelSlope v m n (r i))).map (f i)).sum) ∂modelLaw d v m n) atTop (𝓝 0) := by
  have h' := model_input hd hv distinct size hu K s t
  have same := same_counts K s t hd hv hu distinct z hz lim real (ginibre_levels hd hv size)
  obtain ⟨W, h, _⟩ := graph_rate hd hv z hz lim real h' (graph_stat K s t (by linarith)) same fun r ρ hρ => by
    obtain ⟨A, A1, h⟩ := (ginibre_model hd hv size u).third r hρ
    exact ⟨A, by linarith, h⟩
  exact zeros_same_functional h h' same r f tf F hF
end main

end SparseEdge.Assembly
