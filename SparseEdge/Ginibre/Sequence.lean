module

public import SparseEdge.Ginibre.Slope

@[expose] public section


/-! # A sequence of Ginibre pencils with random parameters

`Model` collects the assumptions on the random pencils K_w = L(p) + √T N_r - l₀ w for finitely many or more directions
z_r, |z_r| = 1: the parameters p_n are random with |p_n| ≤ T^(1/4) and bounded moment of order 3/2, and for each
direction p_n is independent of the noise, which is real or circular. Nothing is assumed about the joint law for
different directions. A bound at fixed p that grows at most like (1+|p|)^(3/2) gives a bound for the sequence
(`Model.bound`). -/

open MeasureTheory ProbabilityTheory Matrix Finset Metric Filter Topology
open scoped Real Matrix.Norms.Frobenius ENNReal ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.Ginibre
open Resolvent MicroLaw MicroLaw.Process Eigen

/-- The matrix L(p) + √T N depends measurably on p and the noise. -/
lemma measurable_base (N : Noise) (T : ℝ) (m : ℕ) :
    Measurable fun x : ℝ × (Coord N (Fin m) → ℝ) => (base N T x.1 x.2 : Matrix (Fin m) (Fin m) ℂ) := by
  have a : Continuous fun x : ℂ × (Coord N (Fin m) → ℝ) => (shifted N x.1 T x.2 : Matrix (Fin m) (Fin m) ℂ) := by
    simp only [shifted, mat_sum]; fun_prop
  have s : Measurable fun p => scalar T p m := by unfold scalar; fun_prop
  have b : Measurable fun x : ℝ × (Coord N (Fin m) → ℝ) => ((scalar T x.1 m : ℂ), x.2) :=
    (Complex.measurable_ofReal.comp (s.comp measurable_fst)).prodMk measurable_snd
  have := a.measurable.comp b
  simp only [Function.comp_def] at this
  exact this

variable {ι : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {N : ι → Noise} {c : ℝ} {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {T : ℕ → ℝ} {m : ℕ → ℕ} {z : ι → ℂ} {p : ∀ n, ι → Ω n → ℝ}
  {G : ∀ n r, Ω n → Coord (N r) (Fin (m n)) → ℝ}

/-- The assumptions on a sequence of Ginibre pencils with random p. -/
structure Model (N : ι → Noise) (c : ℝ) (P : ∀ n, Measure (Ω n)) (T : ℕ → ℝ) (m : ℕ → ℕ) (z : ι → ℂ)
    (p : ∀ n, ι → Ω n → ℝ) (G : ∀ n r, Ω n → Coord (N r) (Fin (m n)) → ℝ) : Prop where
  /-- The noise of each direction is real or circular. -/
  kind : ∀ r, ∃ ϑ, Kind (N r) ϑ
  c_pos : 0 < c
  T_lim : Tendsto T atTop atTop
  /-- The dimension m is within distance one of T²/c, for instance the nearest even integer. -/
  size : ∀ n, |(m n:ℝ)-T n^2/c| ≤ 1
  unit : ∀ r, ‖z r‖ = 1
  measurable_p : ∀ n r, Measurable (p n r)
  measurable_G : ∀ n r, Measurable (G n r)
  small : ∀ n r ω, |p n r ω| ≤ T n^(1/4:ℝ)
  /-- The noise is standard Gaussian and independent of p. -/
  gauss : ∀ n r, (P n).map (G n r) = std _
  indep : ∀ n r, IndepFun (p n r) (G n r) (P n)
  /-- The moment of p of order 3/2 is bounded. -/
  moment : ∀ r, ∃ B, ∀ᶠ n in atTop, ∫⁻ ω, ENNReal.ofReal ((1+|p n r ω|)^(3/2:ℝ)) ∂P n ≤ ENNReal.ofReal B

/-- The random matrices L(p) + √T N_r. -/
def matrices (N : ι → Noise) (T : ℕ → ℝ) (m : ℕ → ℕ) (p : ∀ n, ι → Ω n → ℝ) (G : ∀ n r, Ω n → Coord (N r) (Fin (m n)) → ℝ)
    (n : ℕ) (r : ι) (ω : Ω n) : Matrix (Fin (m n)) (Fin (m n)) ℂ := base (N r) (T n) (p n r ω) (G n r ω)

/-- The slopes l₀ = -z̄_r √(m/T). -/
def slopes (T : ℕ → ℝ) (m : ℕ → ℕ) (z : ι → ℂ) (n : ℕ) (r : ι) : ℂ := slope (z r) (T n) (m n)

/-- The bound |p| ≤ T^(1/4) for large T. -/
lemma root_small {T q : ℝ} (hT : 4 ≤ T) (hq : |q| ≤ T^(1/4:ℝ)) : |q| ≤ T/2 ∧ |q|/T ≤ 1/√T := by
  have T0 : 0 < T := by linarith
  have a : |q| ≤ √T := hq.trans (by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  have s := Real.sq_sqrt T0.le
  have s2 : 2 ≤ √T := Real.le_sqrt_of_sq_le (by linarith)
  refine ⟨a.trans (by nlinarith), ?_⟩
  rw [div_le_div_iff₀ T0 (by linarith)]; nlinarith

namespace Model
variable (h : Model N c P T m z p G)
include h

lemma measurable_matrices (n : ℕ) (r : ι) : Measurable (matrices N T m p G n r) := by
  have := (measurable_base (N r) (T n) (m n)).comp ((h.measurable_p n r).prodMk (h.measurable_G n r))
  simp only [Function.comp_def] at this
  exact this

/-- For large n the slope is not zero. -/
lemma slopes_ne : ∀ᶠ n in atTop, ∀ r, slopes T m z n r ≠ 0 := by
  filter_upwards [h.T_lim.eventually_ge_atTop (1+2*c)] with n hn r
  have c0 := h.c_pos
  have T0 : 0 < T n := by linarith
  have m0 : (0:ℝ) < m n := by
    have := (abs_le.1 (h.size n)).1
    have : 1 < T n^2/c := by rw [lt_div_iff₀ c0]; nlinarith
    linarith
  have z0 : z r ≠ 0 := norm_ne_zero_iff.1 (by rw [h.unit]; exact one_ne_zero)
  have : 0 < scalar (T n) 0 (m n)/T n := by unfold scalar; positivity
  exact neg_ne_zero.2 (mul_ne_zero ((map_ne_zero _).2 z0) (by exact_mod_cast this.ne'))

/-- The noise can be integrated first. -/
lemma mean (n : ℕ) (r : ι) {F : ℝ × (Coord (N r) (Fin (m n)) → ℝ) → ℝ≥0∞} (mF : Measurable F) :
    ∫⁻ ω, F (p n r ω, G n r ω) ∂P n = ∫⁻ ω, (∫⁻ g, F (p n r ω, g) ∂(std _)) ∂P n := by
  have mp := h.measurable_p n r
  have mG := h.measurable_G n r
  have law := (indepFun_iff_map_prod_eq_prod_map_map mp.aemeasurable mG.aemeasurable).1 (h.indep n r)
  rw [h.gauss] at law
  rw [← lintegral_map mF (mp.prodMk mG), law, lintegral_prod _ mF.aemeasurable, lintegral_map mF.lintegral_prod_right' mp]

/-- **From fixed to random p.** Let Ψ ≥ 0 be a function of the matrix which for each |q| ≤ T^(1/4) is bounded by a
function whose mean at p = q is at most D (1+|q|)^(3/2). Then the mean of Ψ for the sequence is at most D B, where B
depends only on the law of the parameters. -/
theorem bound (r : ι) : ∃ B, 1 ≤ B ∧ ∀ T₀ : ℝ, ∀ᶠ n in atTop, T₀ ≤ T n ∧ (∀ q, |q| ≤ T n^(1/4:ℝ) →
    Param c (T n) q (m n) (z r)) ∧ ∀ (D : ℝ) (Ψ : Matrix (Fin (m n)) (Fin (m n)) ℂ → ℝ), 0 ≤ D → Measurable Ψ →
      (∀ Q, 0 ≤ Ψ Q) → (∀ q, |q| ≤ T n^(1/4:ℝ) → ∃ F : Matrix (Fin (m n)) (Fin (m n)) ℂ → ℝ, Nice F ∧ (∀ Q, Ψ Q ≤ F Q) ∧
        expect (N r) (scalar (T n) q (m n)) (T n) F ≤ D*(1+|q|)^(3/2:ℝ)) →
      Integrable (fun ω => Ψ (matrices N T m p G n r ω)) (P n) ∧ ∫ ω, Ψ (matrices N T m p G n r ω) ∂P n ≤ D*B := by
  obtain ⟨B, hB⟩ := h.moment r
  refine ⟨max B 1, le_max_right _ _, fun T₀ => ?_⟩
  filter_upwards [hB, h.T_lim.eventually_ge_atTop (max T₀ 4)] with n hn hT
  refine ⟨(le_max_left _ _).trans hT, fun q hq => ⟨h.size n, (root_small ((le_max_right _ _).trans hT) hq).1, h.unit r⟩,
    fun D Ψ D0 mΨ Ψ0 hΨ => ?_⟩
  have mω : Measurable fun ω => Ψ (matrices N T m p G n r ω) := mΨ.comp (h.measurable_matrices n r)
  have key : ∫⁻ ω, ENNReal.ofReal (Ψ (matrices N T m p G n r ω)) ∂P n ≤ ENNReal.ofReal (D*max B 1) := by
    have e := h.mean n r (F := fun x => ENNReal.ofReal (Ψ (base (N r) (T n) x.1 x.2)))
      (mΨ.comp (measurable_base (N r) (T n) (m n))).ennreal_ofReal
    refine e.trans_le ?_
    calc _ ≤ ∫⁻ ω, ENNReal.ofReal D*ENNReal.ofReal ((1+|p n r ω|)^(3/2:ℝ)) ∂P n := lintegral_mono fun ω => by
          obtain ⟨F, nF, le, hF⟩ := hΨ _ (h.small n r ω)
          rw [← ENNReal.ofReal_mul D0]
          refine (lintegral_mono fun g => ENNReal.ofReal_le_ofReal (le _)).trans ?_
          dsimp only
          rw [← ofReal_integral_eq_lintegral_ofReal (nice_integrable nF _ _ _)
            (.of_forall fun g => (Ψ0 _).trans (le _))]
          exact ENNReal.ofReal_le_ofReal hF
      _ ≤ ENNReal.ofReal D*ENNReal.ofReal B := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; exact mul_le_mul_right hn _
      _ ≤ _ := by rw [← ENNReal.ofReal_mul D0]; exact ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _)
  have B1 : (1:ℝ) ≤ max B 1 := le_max_right _ _
  refine ⟨⟨mω.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ => Ψ0 _)]
    exact key.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => Ψ0 _) mω.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) key

end Model
end SparseEdge.Ginibre
