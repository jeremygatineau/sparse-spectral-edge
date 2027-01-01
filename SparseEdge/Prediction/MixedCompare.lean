module

public import SparseEdge.Prediction.MixedData

@[expose] public section


/-! # Comparison of copies with given correlations

Two families Δ, Δ' of any sizes with nearly the same traces of degree two and with traces of degree four near c give
nearly the same joint counts for all copies, if the correlations satisfy T C_ij ≈ T C'_ij (`mixed_close`). The same holds
at two times T ≤ T' ≤ T² with c = 1, if T(1-C_ij) ≈ T'(1-C'_ij) and the differences of the Gram traces and the times are
close (`mixed_times`). The means are limits of means with one noise (`rowTurned_mean`), to which `Pencil.pencil_data_sym`
and `Limit.two_times_exact` apply. The constants do not depend on the number of independent parts of the copies. -/
open Filter Topology Matrix
open scoped ContDiff
noncomputable section
namespace SparseEdge.Prediction
open Pencil
open MicroLaw (Noise)

variable {ι I : Type} [Fintype ι] [Fintype I]

omit [Fintype ι] [Fintype I] in
private lemma symmetry_mixed {N : Noise} {t : ℝ} {σ : I → I} {κ : I → ℝ} (h : Symmetry N t σ κ) :
    Symmetry N t (fun q : ι × I => (q.1, σ q.2)) fun q => κ q.2 := ⟨h.square, h.entries, fun t q => h.width t q.2⟩

/-- The traces of degree four for large R. -/
lemma RowRoom.quart {K n : Type} [DecidableEq K] [Fintype K] [DecidableEq n] [Fintype n] {T ε c b : ℝ} {a : ι → K → ℝ}
    {Δ : I → Matrix n n ℂ} (hT : 1 ≤ T) (h : RowRoom T ε a Δ) (c0 : 0 ≤ c)
    (hc : ∀ q₁ q₂ q₃ q₄, ‖quartT T Δ q₁ q₂ q₃ q₄-c‖ ≤ b) :
    ∀ᶠ R in atTop, ∀ q₁ q₂ q₃ q₄ : ι × I, ‖quartT T (rowTurned a R Δ) q₁ q₂ q₃ q₄-c‖ ≤ b+(c+1)*(1/√T) := by
  have x0 : 0 < 1/√T := by have := Real.sqrt_pos.2 (by linarith : 0 < T); positivity
  refine eventually_all.2 fun q₁ => eventually_all.2 fun q₂ => eventually_all.2 fun q₃ => eventually_all.2 fun q₄ => ?_
  refine ((rowTurned_quart h.row h.room.unit T q₁ q₂ q₃ q₄).sub_const _).norm.eventually_le_const ?_
  obtain ⟨a0, a1, a2⟩ := h.mem hT q₁.1 q₂.1
  obtain ⟨b0, b1, b2⟩ := h.mem hT q₃.1 q₄.1
  generalize rowCorr a q₁.1 q₂.1 = x at *
  generalize rowCorr a q₃.1 q₄.1 = y at *
  have xy : 1-x*y ≤ 1/√T/2 := by nlinarith
  have xy1 : x*y ≤ 1 := (mul_le_mul a1 b1 b0 zero_le_one).trans_eq (one_mul 1)
  have e : (x:ℂ)*y*quartT T Δ q₁.2 q₂.2 q₃.2 q₄.2-c = ((x*y : ℝ):ℂ)*(quartT T Δ q₁.2 q₂.2 q₃.2 q₄.2-c)
      -(((1-x*y)*c : ℝ):ℂ) := by push_cast; ring
  rw [e]
  refine (norm_sub_le _ _).trans_lt ?_
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (mul_nonneg (by linarith) c0)]
  have p := mul_le_mul xy1 (hc q₁.2 q₂.2 q₃.2 q₄.2) (norm_nonneg _) zero_le_one
  have q := mul_le_mul_of_nonneg_right xy c0
  nlinarith [mul_nonneg c0 x0.le]

variable [DecidableEq ι] [DecidableEq I] {N : Noise} {t : ℝ} {σ : I → I} {κ : I → ℝ}

/-- **Copies with matching data at one time.** -/
theorem mixed_close (hN : Symmetry N t σ κ) (hκ : ∀ q, 0 < κ q) {F : (ι × I → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F)
    (hs : HasCompactSupport F) {ε : ℝ} (hε : 0 < ε) (c₀ : ℝ) : ∃ E δ : ℝ, 0 ≤ E ∧ 0 < δ ∧
      ∀ (K K' : Type) [Fintype K] [Fintype K'] (m k : ℕ) (Δ : I → Matrix (Fin m) (Fin m) ℂ)
      (Δ' : I → Matrix (Fin k) (Fin k) ℂ) (a : ι → K → ℝ) (a' : ι → K' → ℝ) (T c b : ℝ),
      Closed t σ Δ → Closed t σ Δ' → 1 ≤ T → 0 ≤ c → c ≤ c₀ → 0 ≤ b → RowRoom T ε a Δ → RowRoom T ε a' Δ' →
      (∀ i j, T*|rowCorr a i j-rowCorr a' i j| ≤ b) → (∀ q q', ‖gramT T Δ q q'-gramT T Δ' q q'‖ ≤ b) →
      (∀ q₁ q₂ q₃ q₄, ‖quartT T Δ q₁ q₂ q₃ q₄-c‖ ≤ b) → (∀ q₁ q₂ q₃ q₄, ‖quartT T Δ' q₁ q₂ q₃ q₄-c‖ ≤ b) →
      |mixedMean N κ F T a Δ-mixedMean N κ F T a' Δ'| ≤ E*(b+T^(-δ)) := by
  classical
  obtain ⟨E, δ, E0, d0, main⟩ := pencil_data_sym (symmetry_mixed (ι := ι) hN) (fun q => hκ q.2) hF hs hε c₀
  refine ⟨E*(|c₀|+5), min δ (1/2), by positivity, by positivity,
    fun K K' _ _ m k Δ Δ' a a' T c b l l' hT c0 hc b0 A A' r g u u' => ?_⟩
  have T0 : 0 < T := by linarith
  have s0 : 0 < √T := Real.sqrt_pos.2 T0
  have x0 : 0 < 1/√T := by positivity
  have gr : ∀ᶠ R in atTop, ∀ q q' : ι × I,
      ‖gramT T (rowTurned a R Δ) q q'-gramT T (rowTurned a' R Δ') q q'‖ ≤ 3*b+(c+1)*(1/√T) := by
    refine eventually_all.2 fun q => eventually_all.2 fun q' => ?_
    refine ((rowTurned_gram A.row A.room.unit T q q').sub
      (rowTurned_gram A'.row A'.room.unit T q q')).norm.eventually_le_const ?_
    obtain ⟨b0, b1, -⟩ := A.mem hT q.1 q'.1
    have d := r q.1 q'.1
    generalize rowCorr a q.1 q'.1 = x at *
    generalize rowCorr a' q.1 q'.1 = y at *
    have big : ‖gramT T Δ' q.2 q'.2‖ ≤ 2*T := by
      have := norm_le_norm_sub_add (gramT T Δ' q.2 q'.2) (T:ℂ)
      rw [Complex.norm_real, Real.norm_of_nonneg T0.le] at this
      have s : √T ≤ T := Real.sqrt_le_iff.2 ⟨T0.le, by nlinarith⟩
      linarith [A'.room.gram q.2 q'.2]
    rw [show (x:ℂ)*gramT T Δ q.2 q'.2-y*gramT T Δ' q.2 q'.2 = x*(gramT T Δ q.2 q'.2-gramT T Δ' q.2 q'.2)
      +((x-y : ℝ):ℂ)*gramT T Δ' q.2 q'.2 by push_cast; ring]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg b0, Real.norm_eq_abs]
    have p := mul_le_mul b1 (g q.2 q'.2) (norm_nonneg _) zero_le_one
    have p' := mul_le_mul_of_nonneg_left big (abs_nonneg (x-y))
    have : 0 < (c+1)*(1/√T) := by positivity
    linarith
  have lim := ((rowTurned_mean A.row N hκ hF.continuous hs T Δ).sub
    (rowTurned_mean A'.row N hκ hF.continuous hs T Δ')).abs
  refine le_of_tendsto lim ?_
  filter_upwards [gr, A.admissible hT, A'.admissible hT, A.quart hT c0 u, A'.quart hT c0 u'] with R g B B' v v'
  refine (main _ _ _ _ T c (3*b+(c+1)*(1/√T)) (rowTurned_closed l a R) (rowTurned_closed l' a' R) hT c0 hc
    (by positivity) B B' g (fun _ _ _ _ => (v _ _ _ _).trans (by linarith))
    fun _ _ _ _ => (v' _ _ _ _).trans (by linarith)).trans ?_
  have p₁ : T^(-δ) ≤ T^(-min δ (1/2)) := Real.rpow_le_rpow_of_exponent_le hT (neg_le_neg (min_le_left _ _))
  have p₂ : 1/√T ≤ T^(-min δ (1/2)) := by
    rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg T0.le]
    exact Real.rpow_le_rpow_of_exponent_le hT (neg_le_neg (min_le_right _ _))
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ E0
  have cc : c+1 ≤ |c₀|+1 := by linarith [le_abs_self c₀]
  have := mul_le_mul cc p₂ x0.le (by positivity)
  nlinarith [mul_nonneg (abs_nonneg c₀) b0, show 0 < T^(-min δ (1/2)) by positivity]

/-- **Copies at two times.** Here b bounds the differences of the Gram traces and the times, and s the differences of
the two families. -/
theorem mixed_times (hN : Symmetry N t σ κ) (hκ : ∀ q, 0 < κ q) {F : (ι × I → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F)
    (hs : HasCompactSupport F) : ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧
      ∀ (K K' : Type) [Fintype K] [Fintype K'] (m k : ℕ) (Δ : I → Matrix (Fin m) (Fin m) ℂ)
      (Δ' : I → Matrix (Fin k) (Fin k) ℂ) (a : ι → K → ℝ) (a' : ι → K' → ℝ) (T T' s b : ℝ),
      Closed t σ Δ → Closed t σ Δ' → 1 ≤ T → T ≤ T' → T' ≤ T^2 → 0 ≤ s → 0 ≤ b → RowRoom T (3/4) a Δ →
      RowRoom T' (1/4) a' Δ' → (∀ i j, |T*(1-rowCorr a i j)-T'*(1-rowCorr a' i j)| ≤ s) →
      (∀ q q', ‖gramT T Δ q q'-T‖ ≤ b) → (∀ q q', ‖gramT T' Δ' q q'-T'‖ ≤ b) →
      (∀ q q', ‖(gramT T Δ q q'-T)-(gramT T' Δ' q q'-T')‖ ≤ s) →
      (∀ q₁ q₂ q₃ q₄, ‖quartT T Δ q₁ q₂ q₃ q₄-1‖ ≤ s) → (∀ q₁ q₂ q₃ q₄, ‖quartT T' Δ' q₁ q₂ q₃ q₄-1‖ ≤ s) →
      |mixedMean N κ F T a Δ-mixedMean N κ F T' a' Δ'| ≤ C*(s+(1+b)*T^(-δ)) := by
  classical
  obtain ⟨C, δ, C0, d0, -, main⟩ := Limit.two_times_exact (symmetry_mixed (ι := ι) hN) (fun q => hκ q.2) hF hs
  refine ⟨C*3, min δ (1/2), by positivity, by positivity,
    fun K K' _ _ m k Δ Δ' a a' T T' s b l l' hT le le' a0 b0 A A' r gb gb' g u u' => ?_⟩
  have T0 : 0 < T := by linarith
  have T1' : 1 ≤ T' := hT.trans le
  have s0 : 0 < √T := Real.sqrt_pos.2 T0
  have x0 : 0 < 1/√T := by positivity
  have xx : 1/√T' ≤ 1/√T := one_div_le_one_div_of_le s0 (Real.sqrt_le_sqrt le)
  have gr : ∀ᶠ R in atTop, ∀ q q' : ι × I,
      ‖(gramT T (rowTurned a R Δ) q q'-T)-(gramT T' (rowTurned a' R Δ') q q'-T')‖ ≤ 2*s+(b+2)*(1/√T) := by
    refine eventually_all.2 fun q => eventually_all.2 fun q' => ?_
    refine (((rowTurned_gram A.row A.room.unit T q q').sub_const _).sub
      ((rowTurned_gram A'.row A'.room.unit T' q q').sub_const _)).norm.eventually_le_const ?_
    obtain ⟨-, x1, x2⟩ := A.mem hT q.1 q'.1
    obtain ⟨-, y1, y2⟩ := A'.mem T1' q.1 q'.1
    have d := r q.1 q'.1
    generalize rowCorr a q.1 q'.1 = x at *
    generalize rowCorr a' q.1 q'.1 = y at *
    rw [show ((x:ℂ)*gramT T Δ q.2 q'.2-T)-(y*gramT T' Δ' q.2 q'.2-T')
      = ((gramT T Δ q.2 q'.2-T)-(gramT T' Δ' q.2 q'.2-T'))-((T*(1-x)-T'*(1-y) : ℝ):ℂ)
        -((1-x : ℝ):ℂ)*(gramT T Δ q.2 q'.2-T)+((1-y : ℝ):ℂ)*(gramT T' Δ' q.2 q'.2-T') by push_cast; ring]
    refine ((norm_add_le _ _).trans (add_le_add_left ((norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _))
      _)).trans_lt ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by linarith : 0 ≤ 1-x), Real.norm_of_nonneg (by linarith : 0 ≤ 1-y), Real.norm_eq_abs]
    have p := mul_le_mul x2 (gb q.2 q'.2) (norm_nonneg _) (by positivity)
    have p' := mul_le_mul (y2.trans (div_le_div_of_nonneg_right xx (by norm_num)))
      (gb' q.2 q'.2) (norm_nonneg _) (by positivity)
    nlinarith [g q.2 q'.2, mul_nonneg b0 x0.le]
  have lim := ((rowTurned_mean A.row N hκ hF.continuous hs T Δ).sub
    (rowTurned_mean A'.row N hκ hF.continuous hs T' Δ')).abs
  refine le_of_tendsto lim ?_
  have bx := mul_nonneg b0 x0.le
  filter_upwards [gr, A.admissible hT, A'.admissible T1', A.quart hT zero_le_one (by simpa using u),
    A'.quart T1' zero_le_one (by simpa using u')] with R g B B' v v'
  simp only [Complex.ofReal_one] at v v'
  refine (main _ _ _ _ T T' (2*s+(b+2)*(1/√T)) (rowTurned_closed l a R) (rowTurned_closed l' a' R) hT le le'
    (by positivity) B B' g (fun _ _ _ _ => (v _ _ _ _).trans (by linarith))
    fun _ _ _ _ => (v' _ _ _ _).trans (by linarith)).trans ?_
  have p₁ : T^(-δ) ≤ T^(-min δ (1/2)) := Real.rpow_le_rpow_of_exponent_le hT (neg_le_neg (min_le_left _ _))
  have p₂ : 1/√T ≤ T^(-min δ (1/2)) := by
    rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg T0.le]
    exact Real.rpow_le_rpow_of_exponent_le hT (neg_le_neg (min_le_right _ _))
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ C0
  have := mul_le_mul_of_nonneg_left p₂ (by linarith : 0 ≤ b+2)
  nlinarith [mul_nonneg b0 (show 0 ≤ T^(-min δ (1/2)) by positivity)]

end SparseEdge.Prediction
