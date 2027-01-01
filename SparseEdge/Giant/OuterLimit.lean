module

public import SparseEdge.Giant.OuterBlock
public import SparseEdge.Giant.OuterSum
public import SparseEdge.Giant.Outside

@[expose] public section


/-! # The sums of the entries of the outer block, for all shifts at once

Let S be the inverse of M[O,O] for M = A/√d - ζ. It exists for all ζ in the annulus d^(-1/4) ≤ |ζ| ≤ 2 at once and has
the norm at most C log n (`outer_ready`). The law of large numbers for the walks is uniform in the coefficients, so with
high probability, uniformly in the annulus,

    |ζ|²‖S‖² = pn/(1-p/|ζ|²)+o(n),    ζ∑S = -pn/(1-p√d/ζ)+o(n)      (`outer_law`). -/
open Finset Matrix Real MeasureTheory Filter Topology
noncomputable section
namespace SparseEdge.Giant
open SingularValues Walks
variable {d p : ℝ} {ζ : ℂ}

/-- The coefficients of the walks decay geometrically, uniformly in the annulus. -/
lemma Annulus.decay (hd : 1 < d) (hz : Annulus d ζ) : 1 ≤ ‖ζ‖^2*d ∧ ∀ k, ‖coef d ζ k‖ ≤ rad d^k := by
  have d0 : 0 < d := by linarith
  have r0 := rad_pos d0
  have g : (rad d)⁻¹ ≤ ‖ζ‖*√d := by
    calc _ = rad d*√d := by rw [rad, inv_inv, inv_mul_eq_div, div_sqrt]
      _ ≤ _ := by gcongr; exact hz.1
  constructor
  · have := one_le_pow₀ (n := 2) (((one_le_inv₀ r0).2 (rad_lt_one hd).le).trans g)
    rwa [mul_pow, sq_sqrt d0.le] at this
  · intro k
    rw [coef, norm_inv, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sqrt_nonneg _), ← inv_pow]
    gcongr; exact inv_le_of_inv_le₀ r0 g

/-- The ratio of the geometric series for the sum of the entries. -/
lemma Annulus.ratio (hd : 1 < d) (h : Root d p) (hz : Annulus d ζ) :
    √d*p/ζ = coef d ζ 1*((d*p : ℝ) : ℂ) ∧ ‖√d*p/ζ‖ < 1 := by
  have d0 : 0 < d := by linarith
  have p0 := h.pos
  have ss : (d:ℂ) = √d*√d := by exact_mod_cast (mul_self_sqrt d0.le).symm
  have e : √d*p/ζ = coef d ζ 1*((d*p : ℝ) : ℂ) := by rw [coef, pow_one]; push_cast; rw [ss]; field_simp
  refine ⟨e, ?_⟩
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_left (by positivity) (coef_le d0.le (hz.decay hd).1 1)).trans_lt h.sub

variable (hd : 1 < d) (h : Root d p)
include hd h

/-- **The a priori bound for every outer set.** -/
theorem outer_ready : ∃ C, 0 < C ∧ ∀ᶠ x in sparse d, ∀ O w, Split x.2 O w → Tame C O x.2 ∧ ∀ ζ, Annulus d ζ →
    ∀ u, lift (ind O) u = u → ‖u‖ ≤ C*log x.1*‖lift (ind O*shifted d ζ x.2) u‖ := by
  obtain ⟨C, C0, hC⟩ := outside_likely hd h
  refine ⟨C+|logConst (rate d p)|, by positivity, ?_⟩
  filter_upwards [hC, outer_graph hd h] with ⟨n, A⟩ ⟨O', I, w', _, s', _, o⟩ g O w s
  obtain rfl := s.unique s' (g O w s).simple (g O' _ s').simple
  have le : logConst (rate d p)*log n ≤ (C+|logConst (rate d p)|)*log n := by
    gcongr; linarith [le_abs_self (logConst (rate d p))]
  refine ⟨⟨(g O w s).simple, fun v hv => ((g O w s).above v hv).trans le, fun v hv => ((g O w s).below v hv).trans le⟩,
    fun ζ hz u hu => (o.bound.apriori (by linarith) (by positivity) hz u hu).trans ?_⟩
  gcongr; linarith [abs_nonneg (logConst (rate d p))]

/-- **The sums of the entries and of their squares**, uniformly in the shift. -/
theorem outer_law {ϑ : ℝ} (hϑ : 0 < ϑ) : ∀ᶠ x in sparse d, ∀ O w, Split x.2 O w → ∀ ζ, Annulus d ζ →
    |‖ζ‖^2*frob (outer O d ζ x.2)-p*x.1*(1-p/‖ζ‖^2)⁻¹| ≤ ϑ*x.1 ∧
    ‖ζ*∑ i, ∑ j, outer O d ζ x.2 i j+p*x.1*(1-√d*p/ζ)⁻¹‖ ≤ ϑ*x.1 := by
  have d0 : 0 < d := by linarith
  have r0 := rad_pos d0
  have r1 := rad_lt_one hd
  have p0 := h.pos
  obtain ⟨C, C0, hC⟩ := outer_ready hd h
  filter_upwards [hC, outer_sum hd h r0.le r1 (half_pos hϑ), few_bad hd h,
    tendsto_index.eventually (log_small C 2 (show 0 < ϑ/8 by positivity))] with ⟨n, A⟩ hC law fb small O w s ζ hz
  dsimp only at *
  obtain ⟨t, low⟩ := hC O w s
  have low := low ζ hz
  obtain ⟨h1, co⟩ := hz.decay hd
  have s0 : 0 ≤ C*log n := by positivity
  constructor
  · have F := outer_square low s0 h1 d0.le
    have G := law O w s (fun k => (((‖ζ‖^2*d)^k)⁻¹ : ℝ)) fun k => by
      rw [← coef_sq d0.le, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), sq]
      exact (mul_le_of_le_one_right (norm_nonneg _) (coef_le d0.le h1 k)).trans (co k)
    have T : ∑' k : ℕ, ((((‖ζ‖^2*d)^k)⁻¹ : ℝ) : ℂ)*((d*p : ℝ) : ℂ)^k = (((1-p/‖ζ‖^2)⁻¹ : ℝ) : ℂ) := by
      have e : p/‖ζ‖^2 = (‖ζ‖^2*d)⁻¹*(d*p) := by field_simp
      rw [← tsum_geometric_of_lt_one (by positivity) (by
        rw [e]; exact (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ h1)).trans_lt h.sub),
        Complex.ofReal_tsum]
      exact tsum_congr fun k => by rw [e, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← inv_pow, ← mul_pow]
    rw [T] at G
    have G : |∑ i ∈ O \ bad O A, ∑ k ∈ range n, ((‖ζ‖^2*d)^k)⁻¹*steps O A k i-p*n*(1-p/‖ζ‖^2)⁻¹| ≤ ϑ/2*n := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real]
      refine le_trans (le_of_eq ?_) G
      congr 1; push_cast; rfl
    refine (abs_sub_le _ _ _).trans ((add_le_add (F.trans ?_) G).trans_eq (by ring : ϑ/2*n+ϑ/2*n = ϑ*n))
    calc _ ≤ log n*(2^2*(C*log n)^2) := by gcongr; exacts [fb O w s, hz.2]
      _ ≤ _ := by linarith
  · have F := outer_plain low s0 h1 t.below
    have G := law O w s (coef d ζ) co
    have T : ∑' k : ℕ, coef d ζ k*((d*p : ℝ) : ℂ)^k = (1-√d*p/ζ)⁻¹ := by
      obtain ⟨e, t1⟩ := hz.ratio hd h
      rw [← tsum_geometric_of_norm_lt_one t1]
      exact tsum_congr fun k => by rw [e, mul_pow, coef, coef, pow_one, inv_pow]
    rw [T] at G
    set W := ∑ i ∈ O \ bad O A, ∑ k ∈ range n, coef d ζ k*(steps O A k i : ℂ)
    calc _ = ‖(ζ*∑ i, ∑ j, outer O d ζ A i j+W)-(W-p*n*(1-√d*p/ζ)⁻¹)‖ := by congr 1; ring
      _ ≤ ϑ/2*n+ϑ/2*n := (norm_sub_le _ _).trans (add_le_add (F.trans ?_) G)
      _ = _ := by ring
    calc _ ≤ log n*(2*(C*log n*(C*log n))) := by gcongr; exacts [fb O w s, hz.2]
      _ ≤ _ := by nlinarith [show 0 ≤ log n*(C*log n)^2 by positivity]

end SparseEdge.Giant
