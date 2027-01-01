module

public import SparseEdge.Coarse.Slope
public import SparseEdge.Coarse.Widths
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # the coarse local law

The paired trace is the radial derivative of the regularized logarithmic potential. At the regularizer
`η = n^{-1/24}` and at `x = log ‖z‖²` it is `1 + (1 - 1/d) min(x,0)` in mean, up to `R h^{3/2}`, uniformly
in the band `|x| ≤ 4h` around the edge with `h = (log n)^{-α}` (`coarse_band`). The deterministic estimate
`Response.logarithmic` gives the expected slope at each vertex, and the variance bound for independent rows
turns the average over the vertices into an estimate in `L¹`. -/
noncomputable section
namespace SparseEdge.Green
open SingularValues MeasureTheory ProbabilityTheory Real Finset Filter Topology Resolvent
open scoped NNReal ComplexConjugate
variable {n : ℕ} {η α b h C : ℝ} {d : ℝ≥0} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]
  (M : BernoulliModel P d) (z : ℂ)

/-- The average of a function of the resolvent entries along two lists of coordinates. -/
def observe (η : ℝ) (s : Finset (Fin n)) (u v : Fin n → Copy n) (f : ℂ → ℝ) (Q : Matrix (Fin n) (Fin n) ℂ) :=
  (∑ j ∈ s, f (res η Q (u j) (v j)))/n

/-- `-(1/n) Re (z̄ tr G₁₂)` for the off-diagonal block `G₁₂` of the resolvent of the Hermitization. -/
def pairedTrace (d : ℝ≥0) (z : ℂ) (η : ℝ) {n : ℕ} (A : Sample n) :=
  observe η univ Sum.inl Sum.inr (fun x => -(conj z*x).re) (shifted d z A)

/-- A change of one row moves the paired trace by at most `2|z|/(nη)`. -/
private lemma paired_change (he : 0 < η) {A B : Sample n} {k : Fin n} (h : ∀ i, i ≠ k → A i = B i) :
    |pairedTrace d z η A-pairedTrace d z η B| ≤ ‖z‖*(2/η)/n := by
  rw [pairedTrace, pairedTrace, observe, observe, ← sub_div, abs_div, Nat.abs_cast, ← sum_sub_distrib]
  refine div_le_div_of_nonneg_right ?_ n.cast_nonneg
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun j _ => ?_) ((mul_sum _ _ _).symm.trans_le
    (mul_le_mul_of_nonneg_left (change_bound univ (herm_isHermitian (shifted d z A)) (herm_isHermitian (shifted d z B))
      he (.inl k) ?_ Sum.inl_injective Sum.inr_injective) (norm_nonneg z))))
  · rw [show ∀ x y : ℂ, -(conj z*x).re- -(conj z*y).re = -(conj z*(x-y)).re by intros; simp [mul_sub]; ring, abs_neg]
    exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj]; rfl)
  · rintro (i | i) hi (j | j) hj <;> simp [herm, shifted] at *
    · rw [h i hi]
    · rw [h j hj]

omit [IsProbabilityMeasure P] in
/-- The paired trace is close in mean to every number that approximates the expected slope at each vertex. Its
fluctuation is estimated by the variance bound for independent rows. -/
theorem Coarse.trace_abs (q : Coarse d n η) (hz : ‖z‖^2 ≤ 2)
    (s : ∀ k : Fin (n+1), |expectedSlope M z k η-b| ≤ C) :
    (∫ ω, |pairedTrace d z η (M.A (n+1) ω)-b| ∂P) ≤ 4*η^11+C := by
  let F := @pairedTrace d z η (n+1)
  have ep := q.pos
  have np : (0:ℝ) < ↑(n+1) := by positivity
  rw [model_mean M fun A => |F A-b|]
  set y := ∫ A, F A ∂matrixLaw d (n+1) with hy
  have near : |y-b| ≤ C := by
    have e : y-b = (∑ k : Fin (n+1), (expectedSlope M z k η-b))/↑(n+1) := by
      have h (k) : expectedSlope M z k η = ∫ A, pairedRoot k d z η A ∂matrixLaw d (n+1) := model_mean M _
      change ∫ A, (∑ k : Fin (n+1), pairedRoot k d z η A)/(↑(n+1):ℝ) ∂matrixLaw d (n+1)-b = _
      mean_simp [h, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [e, abs_div, abs_of_pos np, div_le_iff₀' np]
    simpa using (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) fun i _ => s i)
  have var : ∫ A, (F A-y)^2 ∂matrixLaw d (n+1) ≤ 16*η^22 := by
    rw [hy, ← variance_eq_integral (measurable_of_finite F).aemeasurable]
    refine (ProductVariance.variance_pi_le _ _ fun k A B h => paired_change z ep h).trans ?_
    grw [← show 1/η^2/((n:ℝ)+1) ≤ η^22 from q.rate 2 (by decide)]
    push_cast
    field_simp
    linarith
  integrate fun A => (show |F A-b| ≤ (F A-y)^2/(8*η^11)+(2*η^11+|y-b|) by
    have e : (F A-y)^2/(8*η^11)+2*η^11-|F A-y| = (|F A-y|-4*η^11)^2/(8*η^11) := by
      rw [← sq_abs (F A-y)]; field_simp; ring
    have : 0 ≤ (|F A-y|-4*η^11)^2/(8*η^11) := by positivity
    linarith [abs_sub_le (F A) y b])
  grw [var, near, show 16*η^22/(8*η^11) = 2*η^11 by field_simp; norm_num]
  linarith

/-- The regularizer `n^(-1/24)` of the coarse local law. -/
def coarseWidth (n : ℕ) := polyWidth (1/24) n

/-- Powers of `n` are smaller than powers of `log n`. -/
lemma poly_small {s : ℝ} (hs : 0 < s) (β : ℝ) : ∀ᶠ n in atTop, polyWidth s n ≤ width β n := by
  filter_upwards [((isLittleO_log_rpow_rpow_atTop β hs).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_le_const zero_lt_one,
    eventually_gt_atTop (1:ℕ)] with n h hn
  have np : 0 < (n:ℝ)^s := by positivity
  have lp : 0 < (log (n:ℝ))^β := rpow_pos_of_pos (log_pos (by exact_mod_cast hn)) _
  unfold polyWidth width
  rw [rpow_neg n.cast_nonneg,rpow_neg (log_natCast_nonneg n),inv_le_inv₀ np lp]
  exact (div_le_one np).mp h

/-- Powers of the bandwidth. -/
lemma width_pow (α : ℝ) (n k : ℕ) : width α n^k = width (k*α) n := by
  unfold width
  rw [← rpow_mul_natCast (log_natCast_nonneg n)]; congr 1; ring

/-- The regularizer satisfies the hypotheses of the coarse estimates for large `n`. -/
lemma coarse_eventually (hd : 1 < (d:ℝ)) : ∀ᶠ n in atTop, Coarse d n (coarseWidth (n+1)) := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (d:ℝ)] with n hn
  have l : (1:ℝ) ≤ ↑(n+1) := by push_cast; linarith
  have p := zero_lt_one.trans_le l
  refine ⟨hd,by linarith,Real.rpow_pos_of_pos p _,Real.rpow_le_one_of_one_le_of_nonpos l
    (by norm_num : -(1/24:ℝ) ≤ 0),?_⟩
  unfold coarseWidth polyWidth
  rw [← Real.rpow_mul_natCast p.le,show -(1/24:ℝ)*(↑(24:ℕ):ℝ) = -1 by norm_num,Real.rpow_neg_one]
  simp

/-- Inverse powers of `log n` vanish. -/
lemma log_small (ha : 0 < α) : Tendsto (width α) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop ha).comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- **Coarse local law.** Uniform trace and derivative bounds on a shrinking band on both sides of the edge.
Here `z` is normalized and `x = log ‖z‖²`. -/
theorem coarse_band (hd : 1 < (d:ℝ)) (ha : 0 < α) : ∃ R : ℝ, 0 < R ∧ ∀ᶠ n in atTop,
    ∀ x : ℝ, |x| ≤ 4*width α n → ∀ z : ℂ, ‖z‖^2 = exp x →
      sizeMean M z n (coarseWidth n) ≤ 1 ∧
      (∫ ω, |pairedTrace d z (coarseWidth n) (M.A n ω) -
        (1+(1-1/(d:ℝ))*min x 0)| ∂P) ≤ R*√(width α n)*width α n := by
  obtain ⟨e,C,ep,eu,cp,all⟩ := Coarse.fourth_uniform M hd
  let K := 100*(1000*(1+C+perturb d))
  have kp : 1 ≤ K := by unfold K; linarith [show 0 ≤ perturb d by unfold perturb; positivity]
  have au : 1/(d:ℝ) < 1 := (div_lt_one (zero_lt_one.trans hd)).mpr hd
  have lim (c : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, c*width α n ≤ ε :=
    ((mul_zero c) ▸ (log_small ha).const_mul c).eventually_le_const hε
  refine ⟨4+4*(K*slopeSize K^2+150), by positivity, ?_⟩
  rw [← map_add_atTop_eq_nat 1, eventually_map]
  have shift {p : ℕ → Prop} (h : ∀ᶠ n in atTop, p n) : ∀ᶠ n in atTop, p (n+1) := (tendsto_add_atTop_nat 1).eventually h
  filter_upwards [coarse_eventually hd, shift (eventually_gt_atTop 1), shift (lim 8 one_pos),
    shift (lim (slopeSize K) one_pos), shift (lim 24 (sub_pos.mpr au)), shift (lim 8 ep),
    shift (poly_small (show (0:ℝ) < 1/24 by norm_num) ((3:ℕ)*α))] with n q n1 u v w t m x hx z hz
  rw [← width_pow] at m
  have p : 0 < width α (n+1) := width_pos α n1
  set h := width α (n+1)
  obtain ⟨l, r, y, _⟩ := exp_band p (by linarith) hx
  have zn : 1-e ≤ ‖z‖ := by
    by_contra! a
    nlinarith only [(abs_le.mp y).1, t, hz, a, ep, eu, norm_nonneg z]
  have es : coarseWidth (n+1) ≤ 1/4 := m.trans
    ((pow_le_of_le_one p.le (by linarith) (by decide)).trans (by linarith))
  have b (k : Fin (n+1)) := (hz ▸ q.response M z k es cp.le (hz ▸ l) (hz ▸ r) (all q z zn k)).logarithmic
    kp (by positivity) p (by linarith) m v w hx
  refine ⟨(b 0).1, (q.trace_abs M z (hz.trans_le r) fun k => (b k).2).trans ?_⟩
  have f := (pow_le_of_le_one q.pos.le q.unit (show 11 ≠ 0 by decide)).trans m
  have s : h^3 ≤ √h*h := by nlinarith [Real.le_sqrt_of_sq_le (show h^2 ≤ h by nlinarith)]
  linarith

end SparseEdge.Green
