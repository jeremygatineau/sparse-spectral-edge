module

public import SparseEdge.Rows.Direction
public import SparseEdge.Rows.Sizes

@[expose] public section


/-! # The weighted constant rows and constant quadratic forms of the tilted matrices

The samples are the full tilted matrix and its minors without one row and one column. In units of ν³ a minor is a
matrix with independent rows, and the lower constant row is the vector of `Slot.direction_mass` (`rowTest_le`). The
upper row is the lower row of the adjoint, which has the same law with the conjugate shift. The quadratic forms
follow from the Ward identity. `tilted_rate` is uniform over all widths between a constant and 1/ν. -/
noncomputable section
open Matrix Finset Function MeasureTheory ProbabilityTheory Filter
open scoped ComplexConjugate Matrix.Norms.Frobenius
namespace SparseEdge.MicroLaw.Replace.Direction
open Green Green.Micro Drift SingularValues Resolvent Decor

variable {n k : ℕ} {η κ r ν t : ℝ}
local notation "Mat" => Matrix (Fin k) (Fin k) ℂ
local notation "Ix" => Fin k ⊕ Fin k

/-- The weighted square of the constant row t of the resolvent on one of the two copies, in units of 1/a. -/
def rowTest (η κ a t : ℝ) (u : Fin k → Ix) (Q : Mat) :=
  (1+reg η Q/κ)⁻¹^2 * ∑ j, ‖(a:ℂ)*(∑ i, (t:ℂ)*res η Q (u i) j)‖^2

/-- The weighted constant quadratic forms of the two diagonal blocks. -/
def gammaTest (η κ t : ℝ) (Q : Mat) :=
  (1+reg η Q/κ)⁻¹^2 * (t^2 *
      ((∑ i : Fin k, ∑ j : Fin k, (res η Q (.inl i) (.inl j)).im) +
       (∑ i : Fin k, ∑ j : Fin k, (res η Q (.inr i) (.inr j)).im)))

/-! ### The two tests in terms of the lower constant row -/

lemma res_adj (he : 0 < η) (Q : Mat) : res η Qᴴ = (res η Q).submatrix Sum.swap Sum.swap := Resolvent.res_star he Q
lemma reg_adj (he : 0 < η) (Q : Mat) : reg η Qᴴ = reg η Q := Resolvent.reg_star he Q

lemma rowTest_adj (he : 0 < η) (a t : ℝ) (Q : Mat) : rowTest η κ a t Sum.inl Q = rowTest η κ a t Sum.inr Qᴴ := by
  unfold rowTest
  rw [reg_adj he, res_adj he]
  exact congrArg _ ((Equiv.sumComm (Fin k) (Fin k)).sum_comp fun j => ‖(a:ℂ)*(∑ i, (t:ℂ)*res η Q (.inl i) j)‖^2).symm

lemma rowTest_eq (a t : ℝ) (Q : Mat) :
    rowTest η κ a t Sum.inr Q = (1+reg η Q/κ)⁻¹^2*((a*t)^2*‖flatRow (Fin k)*res η Q‖^2) := by
  have h : ‖flatRow (Fin k)*res η Q‖^2 = ∑ j, ‖∑ i, res η Q (.inr i) j‖^2 := by
    rw [frobenius_sq, Fintype.sum_unique]
    exact sum_congr rfl fun j _ => by simp [flatRow, low, Matrix.mul_apply]
  unfold rowTest
  rw [h]; congr 1; rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum, ← mul_assoc, norm_mul, mul_pow, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma gammaTest_eq (he : 0 < η) {a : ℝ} (ha : 0 < a) (t : ℝ) (Q : Mat) :
    gammaTest η κ t Q = η/a^2*(rowTest η κ a t Sum.inl Q+rowTest η κ a t Sum.inr Q) := by
  have one (Q : Mat) : ∑ i, ∑ j, (res η Q (.inr i) (.inr j)).im = η*‖flatRow (Fin k)*res η Q‖^2 := by
    rw [flatRow, ← low_col he, low_energy he]
    simp only [low, Matrix.mul_apply, conjTranspose_apply, of_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, zero_mul, sum_const_zero, zero_add, one_mul, star_zero, star_one, mul_zero, mul_one,
        Complex.im_sum]
    exact sum_comm
  have two : ∑ i, ∑ j, (res η Q (.inl i) (.inl j)).im = η*‖flatRow (Fin k)*res η Qᴴ‖^2 := by
    rw [← one, res_adj he]; rfl
  unfold gammaTest
  rw [rowTest_adj he, rowTest_eq, rowTest_eq, reg_adj he, two, one]
  field_simp

variable {X : Type*} [MeasurableSpace X]

/-- The two weighted squared row norms and the weighted Γ bound.
The normalization t is shared by the two blocks. -/
structure Bounds (μ : Measure X) (Q : X → Mat) (ν κ t C : ℝ) : Prop where
  lower : (∫ x, rowTest (κ*ν^3) κ (ν^3) t Sum.inr (Q x) ∂μ) ≤ C*ν^2/κ^2
  upper : (∫ x, rowTest (κ*ν^3) κ (ν^3) t Sum.inl (Q x) ∂μ) ≤ C*ν^2/κ^2
  constant : ν*(∫ x, gammaTest (κ*ν^3) κ t (Q x) ∂μ) ≤ C/κ

/-! ### The minors -/

/-- A tilted matrix of size k with the intensity and the compensation at n. -/
def minorQ (d s : ℝ) (z : ℂ) (n : ℕ) (B : Sample k) : Mat :=
  shifted d z B+of fun _ _ => (((d/n-(tilt d s n : ℝ))/√d : ℝ) : ℂ)

lemma minorQ_eq (d s : ℝ) (z : ℂ) (e : Fin k ↪ Fin n) (A : Sample n) :
    (tiltedQ d s z A).submatrix e e = minorQ d s z n fun i j => A (e i) (e j) := by
  ext i j; simp [tiltedQ, minorQ, shifted, e.injective.eq_iff]

lemma minorQ_adj (d s : ℝ) (z : ℂ) (B : Sample k) : (minorQ d s z n B)ᴴ = minorQ d s (conj z) n fun i j => B j i := by
  ext i j
  by_cases h : i = j
  · subst h; simp [minorQ, shifted]
  · simp [minorQ, shifted, h, Ne.symm h]

/-- **The diagonal estimate for the minors.** A minor is an exploration matrix with a constant shift. -/
theorem minor_diagonals {d α : ℝ} (hd : 1 < d) (ha : 0 < α) : ∃ c : ℕ → ℝ, Subpower c ∧ ∀ᶠ n : ℕ in atTop, 0 ≤ c n ∧
    ∀ k ≤ n, ∀ s : ℝ, 0 ≤ s → ∀ z v : ℂ, ‖v‖ = 1 → ‖z-v‖ ≤ 1/(n:ℝ)^α → ∀ η : ℝ, 0 < η →
      (bernoulliMatrix k (tilt d s n)).real {B | HighDiag (minorQ d s z n B) η k (c n)} ≤ 2*c n/n := by
  have dp : 0 < d := by linarith
  obtain ⟨c, hc, h⟩ := adaptive_diagonals (d := ⟨d, dp.le⟩) hd (√d) ha
  refine ⟨c, hc, ?_⟩
  filter_upwards [h, tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop d)] with n hn (nd : d ≤ n)
  have np := dp.trans_le nd
  refine ⟨hn.1, fun k kn s hs z v hv hz η he => ?_⟩
  have q : (n:ℝ)*tilt d s n ≤ d := by rw [mul_comm]; exact (le_div_iff₀ np).1 (tilt_le dp nd hs)
  let τ := (d-n*tilt d s n)/√d
  have hτ : ‖(τ:ℂ)‖ ≤ √d := by
    rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (sub_nonneg.2 q) (Real.sqrt_nonneg _)),
      div_le_iff₀ (Real.sqrt_pos.2 dp), ← sq, Real.sq_sqrt dp.le]
    exact sub_le_self _ (mul_nonneg np.le (tilt d s n).2.1)
  refine (measureReal_mono fun B hB => ?_).trans (hn.2 k kn (tilt d s n) q z v τ hv hz hτ η he)
  have eq : exploreShift d n z τ B = minorQ d s z n B := by
    ext i j
    have : (n:ℂ) ≠ 0 := by exact_mod_cast np.ne'
    simp only [exploreShift, minorQ, of_apply, Matrix.add_apply, τ]; push_cast; field_simp
  obtain ⟨i, hi⟩ := hB
  have k0 : (0:ℝ) < k := by exact_mod_cast i.elim Fin.pos Fin.pos
  have : 0 ≤ reg η (minorQ d s z n B) := Resolvent.reg_nonneg he _
  have := hn.1
  refine ⟨i, lt_of_le_of_lt ?_ (eq ▸ hi)⟩
  change c n*((1+reg η (exploreShift d n z τ B))/(n*η)+η) ≤ _
  rw [eq]
  gcongr

/-- The coins of a minor as rows without noise. -/
lemma minor_law (e : Fin k ↪ Fin n) (p : unitInterval) :
    MeasurePreserving (fun (A : Sample n) i => ((fun j => A (e i) (e j)), (PEmpty.elim : PEmpty.{1} → ℝ)))
    (bernoulliMatrix n p)
      (rowsLaw (Fin k) (entryLaw (Fin k) PEmpty.{1} p)) := by
  have one : MeasurePreserving (fun y : Fin k → Bool => (y, (PEmpty.elim : PEmpty.{1} → ℝ))) (rowLaw (Fin k) p)
    (entryLaw (Fin k) PEmpty.{1} p) :=
    ⟨measurable_prodMk_right, by rw [entryLaw, std, Measure.pi_of_empty _ PEmpty.elim, Measure.prod_dirac]⟩
  exact (measurePreserving_pi _ _ fun _ => one.comp (restrict_law (bernoulliMeasure true false p) e)).comp
    (restrict_law (rowLaw (Fin n) p) e)

/-- A minor in units of ν³ is a slot without noise. -/
lemma minor_slot {d s : ℝ} (hd : 0 < d) (hν : 0 < ν) (nν : (n:ℝ) = 1/ν^4) (z : ℂ) (B : Sample k) :
    ((ν^3 : ℝ) : ℂ) • (coinSlot d s ν n κ z (0 : Matrix PEmpty.{1} (Fin k) ℂ)).P (fun i => (B i, PEmpty.elim)) =
      minorQ d s z n B := by
  ext i j
  have sd : (√d:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hd).ne'
  have v0 : (ν:ℂ) ≠ 0 := by exact_mod_cast hν.ne'
  have dd : (d:ℂ) = (√d:ℂ)*√d := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt hd.le]
  simp only [coinSlot, Decor.Slot.P, centred, Decor.coin, minorQ, shifted, Matrix.add_apply, Matrix.smul_apply,
    of_apply, smul_eq_mul, nν]
  generalize (tilt d s n : ℝ) = p
  by_cases b : B i j <;> by_cases h : i = j <;> simp [b, h] <;> field_simp <;> rw [dd] <;> ring

/-- The test of a matrix in terms of the weighted column sums in `Slot.direction_mass`. -/
lemma rowTest_le {Ω : Type*} (a : Decor.Slot (Fin k) Ω) (hν : 0 < ν) (hr : 0 < r) (rκ : r ≤ a.κ) (t : ℝ)
    (ω : Fin k → Ω) :
    rowTest (a.κ*ν^3) a.κ (ν^3) t Sum.inr (((ν^3 : ℝ) : ℂ) • a.P ω) ≤
      ((1+r⁻¹)*a.κ*t)^2*(a.root ω^2*‖a.sums ω‖)^2 := by
  have κ0 := hr.trans_le rκ
  obtain ⟨e, f⟩ := scale_res κ0 (a.P ω) (pow_pos hν 3)
  have r0 : 0 ≤ a.count ω := Resolvent.reg_nonneg κ0 _
  have h : ‖flatRow (Fin k)*res (a.κ*ν^3) (((ν^3 : ℝ) : ℂ) • a.P ω)‖ = (ν^3)⁻¹*‖a.sums ω‖ := by
    rw [mul_comm a.κ, e, Matrix.mul_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Decor.Slot.sums, flatRow, Decor.Slot.G, low_col κ0]
  have w : (1+a.count ω/a.κ)⁻¹ ≤ (1+r⁻¹)*a.κ*a.root ω^2 := by
    rw [a.root_sq ω r0, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
      inv_mul_le_iff₀ (by positivity)]
    have q : 1 ≤ r⁻¹*a.κ := by rw [← div_eq_inv_mul]; exact (one_le_div hr).2 rκ
    have q' : 0 ≤ r⁻¹*a.count ω := by positivity
    calc 1+a.count ω ≤ (1+r⁻¹)*(a.κ+a.count ω) := by linarith
      _ = _ := by field_simp
  rw [rowTest_eq, h, mul_comm a.κ, f]
  change (1+a.count ω/a.κ)⁻¹^2*_ ≤ _
  calc _ = ((1+a.count ω/a.κ)⁻¹)^2*(t^2*‖a.sums ω‖^2) := by field_simp
    _ ≤ ((1+r⁻¹)*a.κ*a.root ω^2)^2*(t^2*‖a.sums ω‖^2) := by gcongr
    _ = _ := by ring

/-- **The lower constant row of a minor** at one n. -/
theorem minor_row {d g c D s : ℝ} (L : Large d g c D ν n) (kn : k ≤ n) (nk : n ≤ k+1) (n2 : 2 ≤ n) (s0 : 0 ≤ s)
    (hr : 0 < r) (rκ : r ≤ κ) (inv : 1 ≤ D*r) (top : κ*ν ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ (1+√d)/2)
    (h : (bernoulliMatrix k (tilt d s n)).real {B | HighDiag (minorQ d s z n B) (κ*ν^3) k c} ≤ 2*c/n) :
    ∫ B : Sample k, rowTest (κ*ν^3) κ (ν^3) (√k)⁻¹ Sum.inr (minorQ d s z n B) ∂bernoulliMatrix k (tilt d s n) ≤
      2*(1+r⁻¹)^2*D^38*ν^2/κ^2 := by
  have hν := L.hν; have hd := L.hd; have dD := L.dD
  have D0 : 0 < D := by linarith
  have κ0 := hr.trans_le rκ
  have k0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have T := minor_law (Embedding.refl (Fin k)) (tilt d s n)
  have eq := fun B : Sample k => minor_slot (s := s) (κ := κ) (by linarith : 0 < d) hν L.nν z B
  have A := coin_ok (I := PEmpty.{1}) (V := 0) L kn nk (inv.trans (mul_le_mul_of_nonneg_left rκ D0.le)) top s0 (t := 0)
    le_rfl (by simp) (fun _ _ X => by simp) hz (by
      have m := diag_meas
        (Q := fun ω => ((ν^3 : ℝ) : ℂ) • (coinSlot d s ν n κ z (0 : Matrix PEmpty.{1} (Fin k) ℂ)).P ω)
        (fun i j => ((((centred_meas (p := tilt d s n) j).comp (measurable_pi_apply i)).add_const
          _).sub_const _).const_mul _) (ν^3*κ) c
      rw [← T.measureReal_preimage m.nullMeasurableSet]
      refine (measureReal_mono fun B hB => ?_).trans (h.trans ?_)
      · change HighDiag (minorQ d s z n B) (κ*ν^3) k c
        rw [← eq B, mul_comm κ]; exact hB
      · have := L.cD; have := L.c0; have := momC_nonneg 8
        rw [show 2*c/n = 2*c*ν^4 by rw [L.nν]; field_simp]; gcongr; linarith)
  have a := ((Decor.Slot.direction_mass A).comp T).const_mul (sq_nonneg ((1+r⁻¹)*κ*(√k)⁻¹))
  have t2 : ((√k)⁻¹)^2 ≤ 2*ν^4 := by
    have : (n:ℝ) ≤ k+1 := by exact_mod_cast nk
    have : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    rw [inv_pow, Real.sq_sqrt k0.le, inv_le_iff_one_le_mul₀ k0]
    calc (1:ℝ) = n*ν^4 := by rw [L.nν]; field_simp
      _ ≤ (2*k)*ν^4 := by gcongr; linarith
      _ = _ := by ring
  refine (le_abs_self _).trans ((a.mono (fun B => ?_) ?_).integral_le
    (f := fun B : Sample k => rowTest (κ*ν^3) κ (ν^3) (√k)⁻¹ Sum.inr (minorQ d s z n B)))
  · rw [Real.norm_of_nonneg (by unfold rowTest; positivity), ← eq B]
    exact rowTest_le (coinSlot d s ν n κ z 0) hν hr rκ _ _
  · change ((1+r⁻¹)*κ*(√k)⁻¹)^2*(D^19/(ν*κ^2))^2 ≤ _
    calc _ = ((1+r⁻¹)*κ)^2*(√k)⁻¹^2*(D^19/(ν*κ^2))^2 := by ring
      _ ≤ ((1+r⁻¹)*κ)^2*(2*ν^4)*(D^19/(ν*κ^2))^2 := by gcongr
      _ = _ := by field_simp

/-- The bounds without noise, at all entrance widths r ≤ κ ≤ ν⁻¹, on the full tilted matrix
and every prescribed single-pair minor with its normalized constant vector. -/
theorem tilted_rate {d α : ℝ} (hd : 1 < d) (ha : 0 < α) (hr : 0 < r) :
    ∃ C : ℕ → ℝ, Subpower C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ k : ℕ, n ≤ k+1 → ∀ e : Fin k ↪ Fin n,
    ∀ T : ℕ → ℝ, 0 ≤ T n → ∀ z v : ℂ, ‖v‖ = 1 → ‖z-v‖ ≤ 1/(n:ℝ)^α →
    let ν := (n:ℝ)^(-(1/4):ℝ)
    ∀ κ : ℝ, r ≤ κ → κ*ν ≤ 1 →
    Bounds (tiltedLaw d T n) (fun A => (tiltedQ d (T n) z A).submatrix e e)
      ν κ (√k)⁻¹ (C n) := by
  have sd : 0 < √d-1 := sub_pos.2 (Real.lt_sqrt_of_sq_lt (by linarith))
  obtain ⟨c, hc, hb⟩ := minor_diagonals hd ha
  obtain ⟨D, sD, D1, hD⟩ := exists_large (g := 1) hd one_pos hc (hb.mono fun n h => h.1)
    (H := fun _ : Unit => r) fun _ => hr
  refine ⟨fun n => 4*(1+r⁻¹)^2*D n^38, (sp_const _).mul (sD.pow 38), ?_⟩
  filter_upwards [hb, hD, (sp_const 1 α ha).eventually_le_const (half_pos sd),
    eventually_ge_atTop 2] with n hb ⟨L, W⟩ near n2
  intro k nk e T s0 z v hv hz ν κ rκ top
  have kn : k ≤ n := by simpa using Fintype.card_le_of_injective e e.injective
  have hν : 0 < ν := L.hν
  have κ0 := hr.trans_le rκ
  have κ1 : 0 < κ*ν^3 := by positivity
  set C := 2*(1+r⁻¹)^2*D n^38*ν^2/κ^2 with hC
  have C0 : 0 ≤ C := by have := D1 n; positivity
  have half : 4*(1+r⁻¹)^2*D n^38*ν^2/κ^2 = 2*C := by rw [hC]; ring
  -- the law of a minor
  have law : ∀ f : Matrix (Fin k) (Fin k) ℂ → ℝ, ∫ A, f ((tiltedQ d (T n) z A).submatrix e e) ∂tiltedLaw d T n =
      ∫ B : Sample k, f (minorQ d (T n) z n B) ∂bernoulliMatrix k (tilt d (T n) n) := fun f => by
    have mp : MeasurePreserving (fun (A : Sample n) i j => A (e i) (e j)) (bernoulliMatrix n (tilt d (T n) n))
      (bernoulliMatrix k (tilt d (T n) n)) :=
      (measurePreserving_pi _ _ fun _ => restrict_law (bernoulliMeasure true false (tilt d (T n) n)) e).comp
        (restrict_law (rowLaw (Fin n) _) e)
    simp only [minorQ_eq]
    exact integral_pull mp (f := fun B => f (minorQ d (T n) z n B)) (measurable_of_finite _).aestronglyMeasurable
  have one : ∀ z v : ℂ, ‖v‖ = 1 → ‖z-v‖ ≤ 1/(n:ℝ)^α →
      ∫ B : Sample k, rowTest (κ*ν^3) κ (ν^3) (√k)⁻¹ Sum.inr (minorQ d (T n) z n B)
        ∂bernoulliMatrix k (tilt d (T n) n) ≤ C := fun z v hv hz => by
    refine minor_row L kn nk n2 s0 hr rκ (W ()).2 top ?_ (hb.2 k kn (T n) s0 z v hv hz _ κ1)
    have := norm_le_insert' z v
    rw [hv] at this; linarith
  have lo := one z v hv hz
  have up : ∫ B : Sample k, rowTest (κ*ν^3) κ (ν^3) (√k)⁻¹ Sum.inl (minorQ d (T n) z n B)
      ∂bernoulliMatrix k (tilt d (T n) n) ≤ C := by
    refine le_of_eq_of_le ?_ (one (conj z) (conj v) (by simpa using hv) (by rw [← map_sub, RCLike.norm_conj]; exact hz))
    simp only [rowTest_adj κ1, minorQ_adj]
    exact integral_pull (transpose_law (n := k) (tilt d (T n) n))
      (f := fun B => rowTest (κ*ν^3) κ (ν^3) (√k)⁻¹ Sum.inr (minorQ d (T n) (conj z) n B))
        (measurable_of_finite _).aestronglyMeasurable
  refine ⟨?_, ?_, ?_⟩
  · rw [law, half]; linarith
  · rw [law, half]; linarith
  · rw [law]
    simp only [gammaTest_eq κ1 (pow_pos hν 3)]
    rw [integral_const_mul, integral_add Integrable.of_finite Integrable.of_finite]
    calc _ ≤ ν*(κ*ν^3/(ν^3)^2*(C+C)) := by gcongr
      _ = _ := by rw [hC]; field_simp; ring

end SparseEdge.MicroLaw.Replace.Direction
