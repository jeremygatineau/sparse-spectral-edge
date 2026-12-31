module

public import SparseEdge.Noise.FlowWeight

@[expose] public section


/-! # The comparison of the two ends of the interpolation

`Weight` collects the properties of a weight along the interpolation of `Noise/FlowWeight`: it is bounded, its drift is
small, and the squares of its jumps are summable. The main result `flow_total_weight` compares the weighted means at
time 0 and `T` if at each sample the second-order terms of coins and noise nearly agree and the costs are small. The
products of the jumps are estimated by Cauchy–Schwarz. -/
open MeasureTheory ProbabilityTheory Finset Function Filter Topology
open scoped ContDiff
noncomputable section
namespace SparseEdge.MicroLaw.Replace

variable {ι I : Type*} [Fintype ι] [Fintype I]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : I → E) (u : ι → E) (m : E) {f : E → ℝ} {q : E → E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {C s : ℝ}

/-- A weight `W` along the interpolation with time derivative `W'`. It is bounded by `G`. In the mean it is nearly
constant along the coins (`drift`), and its jumps are small (`jumps`), with the error `δ` per unit time. -/
structure Weight [DecidableEq ι] (P γ : ℝ → ℝ) (T G δ : ℝ) (W W' : ℝ → (ι → Bool) → ℝ) : Prop where
  bound : ∀ s A, |W s A| ≤ G
  cont : ∀ A, ContinuousOn (fun s => W s A) (Set.Icc 0 T)
  deriv : ∀ s ∈ Set.Ioo 0 T, ∀ A, HasDerivAt (fun s => W s A) (W' s A) s
  drift : ∀ s ∈ Set.Ioo 0 T, avg (P s) (fun A => |W' s A-γ s*∑ k, across (W s) k A|) ≤ δ
  jumps : ∀ s ∈ Set.Ioo 0 T, γ s*avg (P s) (fun A => ∑ k, across (W s) k A^2) ≤ δ

/-- The weight one. -/
lemma Weight.one [DecidableEq ι] (P γ : ℝ → ℝ) (T : ℝ) :
    Weight (ι := ι) P γ T 1 0 (fun _ _ => 1) fun _ _ => 0 := by
  exact ⟨by simp, fun _ => continuousOn_const, fun s _ _ => hasDerivAt_const s 1, by simp [across, avg_const],
    by simp [across, avg_const]⟩

/-- **The derivative at one time.** At each sample the second-order terms of coins and noise agree and the costs are
small, up to `φ` and a contribution of the occupied coins. The jumps of `f` are square summable. -/
theorem wdefect_mean [DecidableEq ι] {p γ c K L M G δ : ℝ} {φ : E → ℝ} {W W' : (ι → Bool) → ℝ}
    (p0 : 0 ≤ p) (p1 : p ≤ 1) (γ0 : 0 ≤ γ) (fine : Fine e u m p s φ)
    (point : ∀ (A : ι → Bool) Q, |∑ i, q Q (e i) (e i)-γ*∑ k, q Q (u k) (u k)|
      +γ*∑ k, cost f q (u k) (A k) Q ≤ φ Q+c*∑ k, if A k then 1 else 0)
    (mean : ev e u m p s φ+c*(Fintype.card ι*p) ≤ K) (hL : ∀ Q, |f Q| ≤ L) (bound : ∀ A, |W A| ≤ G)
    (drift : avg p (fun A => |W' A-γ*∑ k, across W k A|) ≤ δ) (jumps : γ*avg p (fun A => ∑ k, across W k A^2) ≤ δ)
    (square : ∀ (A : ι → Bool) Q, γ*∑ k, jump f (u k) (A k) Q^2 ≤ M) :
    |avg p fun A => ∫ g, wdefect e u f q γ W W' A (Replace.point e u m p s A g) ∂std I| ≤
      G*K+L*δ+√δ*((M+1)/2) := by
  have G0 : 0 ≤ G := (abs_nonneg _).trans (bound fun _ => false)
  have L0 : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  have δ0 : 0 ≤ δ := le_trans (mul_nonneg γ0 (avg_nonneg p0 p1 fun A => sum_nonneg fun k _ => sq_nonneg _))
    jumps
  -- the bound with a free parameter
  have main {θ : ℝ} (hθ : 0 < θ) : |avg p fun A => ∫ g, wdefect e u f q (γ) W W' A
      (Replace.point e u m p s A g) ∂std I| ≤ G*K+L*δ+(θ/2*M+1/(2*θ)*δ) := by
    refine (avg_abs p0 p1 _).trans ((avg_mono p0 p1 (g := fun A =>
      (G*((∫ g, φ (Replace.point e u m p s A g) ∂std I)+c*∑ k, if A k then 1 else 0)
        +L*|W' A-γ*∑ k, across W k A|)+(θ/2*M+1/(2*θ)*(γ*∑ k, across W k A^2))) fun A => ?_).trans ?_)
    · have pt (Q : E) : ‖wdefect e u f q (γ) W W' A Q‖ ≤ G*(φ Q+c*∑ k, if A k then 1 else 0)
          +(L*|W' A-γ*∑ k, across W k A|+(θ/2*M+1/(2*θ)*(γ*∑ k, across W k A^2))) := by
        rw [Real.norm_eq_abs, wdefect, sub_eq_add_neg]
        refine (abs_add_three _ _ _).trans ?_
        rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_nonneg γ0, add_assoc]
        refine add_le_add (mul_le_mul (bound A) ((defect_le e u γ0 A Q).trans (point A Q)) (abs_nonneg _) G0)
          (add_le_add (mul_le_mul_of_nonneg_right (hL Q) (abs_nonneg _)) ?_)
        have := mul_le_mul_of_nonneg_left (square A Q) (show 0 ≤ θ/2 by positivity)
        refine le_trans ?_ (add_le_add this le_rfl)
        calc _ ≤ γ*∑ k, (θ/2*jump f (u k) (A k) Q^2+1/(2*θ)*across W k A^2) := by
              gcongr
              refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
              have sg : |(if A k then (-1:ℝ) else 1)| = 1 := by split_ifs <;> simp
              rw [abs_mul, abs_mul, sg, one_mul, ← sq_abs (jump _ _ _ _), ← sq_abs (across _ _ _)]
              set a := |across W k A|
              set b := |jump f (u k) (A k) Q|
              have : θ/2*b^2+1/(2*θ)*a^2-a*b = (θ*b-a)^2/(2*θ) := by field_simp; ring
              linarith [show 0 ≤ (θ*b-a)^2/(2*θ) by positivity]
          _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]; ring
      have i1 : Integrable (fun g => φ (Replace.point e u m p s A g)+c*∑ k, if A k then (1:ℝ) else 0) (std I) :=
        (fine A).add (integrable_const _)
      have h := norm_integral_le_of_norm_le ((i1.const_mul G).add (integrable_const _))
        (.of_forall fun g => pt (Replace.point e u m p s A g))
      refine h.trans_eq ?_
      rw [integral_add' (i1.const_mul G) (integrable_const _), integral_const_mul, integral_add (fine A)
        (integrable_const _)]
      simp [add_assoc]
    · rw [avg_add, avg_add, avg_mul, avg_add, avg_mul, avg_mul, avg_occupied, avg_add, avg_const, avg_mul, avg_mul]
      gcongr
      exact mean
  rcases δ0.eq_or_lt with h0 | h0
  · have M0 : 0 ≤ M := (mul_nonneg γ0 (sum_nonneg fun k _ => sq_nonneg _)).trans (square (fun _ => false) 0)
    subst h0
    refine le_of_forall_pos_le_add fun ε hε => (main (θ := 2*ε/(M+1)) (by positivity)).trans ?_
    have : 2*ε/(M+1)/2*M ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ two_pos, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    simpa using this
  · have r := Real.sqrt_pos.2 h0
    refine (main r).trans_eq ?_
    have : 1/(2*√δ)*δ = √δ/2 := by field_simp; rw [Real.sq_sqrt h0.le]
    rw [this]; ring

/-- The mean value theorem for the interpolation. -/
lemma wev_total [DecidableEq ι] (hf : Expansion f q C) {P γ : ℝ → ℝ} {T G δ B : ℝ} {W W' : ℝ → (ι → Bool) → ℝ}
    (hT : 0 < T) (cont : ContinuousOn P (Set.Icc 0 T)) (deriv : ∀ s ∈ Set.Ioo 0 T, HasDerivAt P (-γ s) s)
    (hW : Weight P γ T G δ W W')
    (h : ∀ s ∈ Set.Ioo 0 T, |avg (P s) fun A => ∫ g, wdefect e u f q (γ s) (W s) (W' s) A
      (Replace.point e u m (P s) s A g) ∂std I| ≤ B) :
    |wev e u m (P 0) 0 (W 0) f-wev e u m (P T) T (W T) f| ≤ T*B := by
  have smooth : ContinuousOn (fun s => wev e u m (P s) s (W s) f) (Set.Icc 0 T) := by
    refine avg_continuousOn (h := fun r A => W r A*heat e f (coins u m (P r) A, √r)) cont fun A => (hW.cont A).mul ?_
    have h : Continuous (heat e f) := continuous_iff_continuousAt.2 fun p =>
      (heat_deriv e hf.smooth hf.slope hf.bound p).choose_spec.1.continuousAt
    have path : ContinuousOn (fun r => coins u m (P r) A) (Set.Icc 0 T) := by unfold coins; fun_prop
    exact h.comp_continuousOn (path.prodMk Real.continuous_sqrt.continuousOn)
  obtain ⟨s, hs, e'⟩ := exists_hasDerivAt_eq_slope _ _ hT smooth
    fun s hs => flow_deriv_weight e u m hf hs.1 (deriv s hs) (hW.deriv s hs)
  rw [sub_zero, eq_div_iff hT.ne'] at e'
  rw [abs_sub_comm, ← e', abs_mul, abs_of_pos hT, mul_comm]
  gcongr
  exact h s hs

/-- **The comparison of the two ends with a weight.** The hypotheses are those of `wdefect_mean` at all times. -/
theorem flow_total_weight [DecidableEq ι] (hf : Expansion f q C) {P γ : ℝ → ℝ} {φ : ℝ → E → ℝ} {T c K L M G δ : ℝ}
    {W W' : ℝ → (ι → Bool) → ℝ} (hT : 0 < T)
    (cont : ContinuousOn P (Set.Icc 0 T)) (deriv : ∀ s ∈ Set.Ioo 0 T, HasDerivAt P (-γ s) s)
    (range : ∀ s ∈ Set.Ioo 0 T, 0 ≤ P s ∧ P s ≤ 1 ∧ 0 ≤ γ s) (fine : ∀ s, Fine e u m (P s) s (φ s))
    (point : ∀ s ∈ Set.Ioo 0 T, ∀ (A : ι → Bool) Q, |∑ i, q Q (e i) (e i)-γ s*∑ k, q Q (u k) (u k)|
      +γ s*∑ k, cost f q (u k) (A k) Q ≤ φ s Q+c*∑ k, if A k then 1 else 0)
    (mean : ∀ s ∈ Set.Ioo 0 T, ev e u m (P s) s (φ s)+c*(Fintype.card ι*P s) ≤ K)
    (hL : ∀ Q, |f Q| ≤ L) (hW : Weight P γ T G δ W W')
    (square : ∀ s ∈ Set.Ioo 0 T, ∀ (A : ι → Bool) Q, γ s*∑ k, jump f (u k) (A k) Q^2 ≤ M) :
    |wev e u m (P 0) 0 (W 0) f-wev e u m (P T) T (W T) f| ≤ T*(G*K+L*δ+√δ*((M+1)/2)) :=
  wev_total e u m hf hT cont deriv hW fun s hs => wdefect_mean e u m (range s hs).1 (range s hs).2.1 (range s hs).2.2
    (fine s) (point s hs) (mean s hs) hL (hW.bound s) (hW.drift s hs) (hW.jumps s hs) (square s hs)

end SparseEdge.MicroLaw.Replace
