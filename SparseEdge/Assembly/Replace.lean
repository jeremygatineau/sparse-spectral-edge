module

public import SparseEdge.Assembly.Counts
public import SparseEdge.Walks.Limit
public import SparseEdge.Walks.Replace

@[expose] public section


/-! # Step 1 for walks and edges together

The counts of the graph are compared with those of the model jointly with every combination

    s S^(K) + t H_n                                                                                     (`graphStat`)

of the walk statistic S^(K) and the number of edges H_n. On the side of the model the thinned matrix takes the place of
the graph (`thinnedStat`). All pairs s, t together give the joint law of the two numbers, so this is the vector of walk
statistics, with the two directions which are needed.

A function of the walk statistic is a function of the coins. So it is a weight in the interpolation, as in the
folder `Walks` (`walk_weight`), and `Nearby.nearby_replacement_weight` applies, where the number of edges is a coordinate
of the test. At the end of the interpolation the coefficients of the statistic are changed to those of the thinned
matrix (`walk_end`). This is `nearby_walks`. `same_counts` is Step 1, and `graph_stat` and `thinned_stat` say that the
combinations are tight. -/
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ContDiff NNReal ComplexConjugate
noncomputable section
namespace SparseEdge.Assembly
open Resolvent MicroLaw MicroLaw.Drift MicroLaw.Replace MicroLaw.Closing Walks Nearby Eigen
open SingularValues hiding scale

/-- The combination s S^(K) + t H_n of the walk statistic and the number of edges. -/
def graphStat (d : ℝ) (K : ℕ) (s t : ℝ) (n : ℕ) (A : Sample n) : ℝ := s*walkStat d (d/n) K A+t*graphScore d n A

/-- The same combination for the thinned matrix. -/
def thinnedStat (d : ℝ) (K : ℕ) (s t : ℝ) (n : ℕ) (A : Sample n) : ℝ := s*thinStat d time K n A+t*S d time n A

/-! ### Tightness -/

/-- The combinations are tight if n·p → d. -/
lemma stat_bounded {d : ℝ} (hd : 0 < d) {p : ℕ → unitInterval} (hp : Tendsto (fun n : ℕ => (n:ℝ)*p n) atTop (𝓝 d))
    (K : ℕ) (s t : ℝ) : BoundedInLaw (fun n => bernoulliMatrix n (p n)) fun n A =>
      s*walkStat d (p n) K A+t*score d (p n) A := fun ε hε => by
  set M := 2*s^2*(walkVar d K+1)+2*(t*√d)^2*(walkVar d 1+1)+1
  have v (k) : 0 ≤ walkVar d k := sum_nonneg fun j _ => by positivity
  have M0 : 0 < M := by have := v K; have := v 1; positivity
  refine ⟨√(M/ε), ?_⟩
  filter_upwards [(walkStat_second_moment hd hp K).eventually_le_const (lt_add_one _),
    (walkStat_second_moment hd hp 1).eventually_le_const (lt_add_one _)] with n h1 h2
  set X := fun A : Sample n => s*walkStat d (p n) K A+t*score d (p n) A
  have b : ∫ A, X A^2 ∂bernoulliMatrix n (p n) ≤ M := by
    refine (integral_mono (g := fun A => 2*s^2*walkStat d (p n) K A^2+2*(t*√d)^2*walkStat d (p n) 1 A^2)
      .of_finite .of_finite fun A => ?_).trans ?_
    · have e : score d (p n) A = √d*walkStat d (p n) 1 A := by
        rw [walkStat_one hd, mul_div_cancel₀ _ (Real.sqrt_pos.2 hd).ne']
      simp only [X, e]
      nlinarith [sq_nonneg (s*walkStat d (p n) K A-t*√d*walkStat d (p n) 1 A)]
    · rw [integral_add .of_finite .of_finite, integral_const_mul, integral_const_mul]
      refine le_add_of_le_of_nonneg (by gcongr) zero_le_one
  have m := (mul_meas_ge_le_integral_of_nonneg (μ := bernoulliMatrix n (p n)) (.of_forall fun A => sq_nonneg (X A))
    .of_finite (M/ε)).trans b
  refine (measureReal_mono (s₂ := {A | M/ε ≤ X A^2}) fun A hA => ?_).trans ?_
  · have hA : √(M/ε) < |X A| := hA
    exact ((Real.sqrt_lt' ((Real.sqrt_nonneg _).trans_lt hA)).1 hA).le.trans_eq (sq_abs _)
  · exact le_of_mul_le_mul_left (m.trans_eq (by field_simp)) (by positivity : 0 < M/ε)

variable {Γ : Type*} [Fintype Γ] {d : ℝ≥0} (K : ℕ) (s t : ℝ)

/-- **The combinations are tight** for the graph. -/
lemma graph_stat (hd : 0 < (d:ℝ)) : BoundedInLaw (graphLaw d) (graphStat d K s t) := fun ε hε => by
  have deg := edgeProb_degree hd
  rw [Real.toNNReal_coe] at deg
  obtain ⟨C, hC⟩ := stat_bounded hd deg K s t ε hε
  refine ⟨C, ?_⟩
  filter_upwards [hC, tendsto_natCast_atTop_atTop.eventually_ge_atTop (d:ℝ)] with n h hn
  have e := edgeProb_eq hd hn
  rw [Real.toNNReal_coe] at e
  simpa only [e, graphStat, graphScore] using h

/-- **The combinations are tight** for the model. -/
lemma thinned_stat (hd : 0 < (d:ℝ)) {v : Γ → ℂ} {m : ℕ → ℕ} :
    BoundedInLaw (modelLaw d v m) fun n y => thinnedStat d K s t n y.1 := fun ε hε => by
  obtain ⟨C, hC⟩ := stat_bounded hd (tilt_degree hd time_slow) K s t ε hε
  exact ⟨C, hC.mono fun n h => ((measurePreserving_fst (μ := tiltedLaw d time n) (ν := Measure.pi fun r =>
    std (Fin (m n) × Fin (m n) × Fin (symmetry (v r)).c))).measureReal_preimage
      (s := {A | C < |thinnedStat d K s t n A|}) (Set.toFinite _).measurableSet.nullMeasurableSet).trans_le h⟩

variable [DecidableEq Γ]

/-! ### The replacement -/

/-- **Replacement at nearby shifts with the walk statistic and the number of edges**, with one noise of the symmetry
`Z r` for all shifts near v r. The noise is real, or circular at a nonreal direction. -/
theorem nearby_walks {I : Type*} [Fintype I] [DecidableEq I] (hd : 1 < (d:ℝ)) {v : Γ → ℂ} (hv : ∀ r, ‖v r‖ = 1)
    (distinct : ∀ r s, r ≠ s → v r ≠ v s ∧ v r ≠ conj (v s)) {Z : Γ → Noise}
    (kind : ∀ r, Z r = realNoise ∨ Z r = complexNoise ∧ v r ≠ conj (v r))
    (c : ℕ → Γ → ℂ) (hc : ∀ n r, ‖c n r‖ = 1) (lim : ∀ r, Tendsto (fun n => c n r) atTop (𝓝 (v r)))
    {z : Γ → I → ℕ → ℂ} {C : ℝ} (near : ∀ᶠ n : ℕ in atTop, ∀ r i, ‖z r i n-c n r‖ ≤ C/√n)
    {κ : Γ → I → ℝ} (hκ : ∀ r i, 0 < κ r i) {F : (Γ × I → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) (hs : HasCompactSupport F)
    {g h : ℝ → ℝ} (hg : Flat g) (hh : Flat h) :
    Tendsto (fun n =>
      (∫ w, g (walkStat d (d/n) K w)*(h (graphScore d n w)*
          F (fun l => reg (κ l.1 l.2) ((scale n:ℂ)⁻¹ • shifted d (z l.1 l.2 n) w))) ∂graphLaw d n)
      -∫ w, g (thinStat d time K n w)*(h (S d time n w)*∫ N, F (fun l => reg (κ l.1 l.2)
          ((scale n:ℂ)⁻¹ • tiltedQ d (time n) (z l.1 l.2 n) w+√(time n) • (Z l.1).mat (N l.1)))
          ∂(Measure.pi fun r => std (Fin n × Fin n × Fin (Z r).c))) ∂tiltedLaw d time n) atTop (𝓝 0) := by
  have d0 : 0 < (d:ℝ) := by linarith
  obtain ⟨G, hG⟩ := smooth_of_flat hg
  obtain ⟨H, hH⟩ := hh.2 0
  simp only [norm_iteratedFDeriv_zero] at hH
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuous hF.continuous
  obtain ⟨δ, W', weight, e1, e2⟩ := walk_weight d0 time_pos slow K hG
  have main := nearby_replacement_weight hd hv distinct kind c hc lim near hκ hF hs hh weight e1 e2
  have last := walk_end d0 time_pos slow K hG (B := H*B) (J := fun n w => h (S d time n w)*∫ N, F (fun l =>
    reg (κ l.1 l.2) ((scale n:ℂ)⁻¹ • tiltedQ d (time n) (z l.1 l.2 n) w+√(time n) • (Z l.1).mat (N l.1)))
    ∂(Measure.pi fun r => std (Fin n × Fin n × Fin (Z r).c))) fun n w => by
      rw [abs_mul]
      exact mul_le_mul (hH _) ((norm_integral_le_of_norm_le_const (.of_forall fun N => hB _)).trans_eq (by simp))
        (abs_nonneg _) ((norm_nonneg _).trans (hH 0))
  refine (add_zero (0:ℝ) ▸ main.add last).congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (d:ℝ)] with n hn
  simp only [tilt_zero d0 hn, walkStat_poly, graphScore]
  ring

/-- **Step 1.** The graph and the model have asymptotically the same counts, jointly with the combinations of the walk
statistic and the number of edges. -/
theorem same_counts {v : Γ → ℂ} {u : ℂ} {m : ℕ → ℕ} {B : ∀ n, Γ → ℝ → Matrix (Fin (m n)) (Fin (m n)) ℂ}
    {l : ℕ → Γ → ℂ} (hd : 1 < (d:ℝ)) (hv : ∀ r, ‖v r‖ = 1) (hu : ‖u‖ = 1)
    (distinct : ∀ r s, r ≠ s → v r ≠ v s ∧ v r ≠ conj (v s))
    (z : ℕ → Γ → ℂ) (hz : ∀ n r, ‖z n r‖ = 1)
    (lim : ∀ r, Tendsto (fun n => z n r) atTop (𝓝 (v r))) (real : ∀ r, (v r).im = 0 → ∀ n, (z n r).im = 0) (lev : Levels d v m B l) :
    SameCounts (graphLaw d) (modelLaw d v m) (fun n => graphPencil d (z n) n) (modelPencil d u v B) graphSlope l
      (graphStat d K s t) fun n y => thinnedStat d K s t n y.1 := by
  refine same_counts_of_replacement z hz lim real (H := graphStat d K s t) (H' := thinnedStat d K s t)
    (fun w κ hκ F hF hs τ g hg => ?_) hd hu lev
  have rep {g h : ℝ → ℝ} (hg : Flat g) (hh : Flat h) := nearby_walks K (Z := fun r => symmetry (v r)) hd hv distinct
    (fun r => symmetry_noise) z hz lim (z := fun r i n => z n r+w i/√n) (C := ∑ i, ‖w i‖) (.of_forall fun n r i => by
      rw [add_sub_cancel_left, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      gcongr
      exact single_le_sum (f := fun i => ‖w i‖) (fun _ _ => norm_nonneg _) (mem_univ i))
    (κ := fun _ i => κ i) (fun _ i => hκ i) hF hs hg hh
  have split (x y : ℝ) : τ*(s*x+t*y) = τ*s*x+τ*t*y := by ring
  rcases hg with rfl | rfl
  · have r := (rep (flat_cos (τ*s)) (flat_cos (τ*t))).sub (rep (flat_sin (τ*s)) (flat_sin (τ*t)))
    rw [sub_zero] at r
    refine r.congr fun n => ?_
    simp only [graphStat, thinnedStat, split, Real.cos_add, sub_mul, FiniteMean.sub, mul_assoc]
    ring
  · have r := (rep (flat_sin (τ*s)) (flat_cos (τ*t))).add (rep (flat_cos (τ*s)) (flat_sin (τ*t)))
    rw [add_zero] at r
    refine r.congr fun n => ?_
    simp only [graphStat, thinnedStat, split, Real.sin_add, add_mul, FiniteMean.add, mul_assoc]
    ring

end SparseEdge.Assembly
