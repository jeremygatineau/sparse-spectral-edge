module

public import SparseEdge.Noise.Typical
public import SparseEdge.Rows.Law

@[expose] public section


/-! # The hypotheses of the row estimates for tilted coins

At n the scale is ν = n^{-1/4}. A row of a matrix in units of ν³ has coins of size 1/(√d ν³), the mean entry √d ν
and the shift z/ν³. `Large` lists the constants which the size D must dominate, and `exists_large` chooses D of
subpower growth. For every retained dimension k with k ≤ n ≤ k+1 the matrix is the slot `coinSlot`. By `coin_ok` it
satisfies the hypotheses `Slot.Ok`: `coin_row` is the row law, `coin_gap` the gap in the constant direction and
`fine_of_diag` bounds the exceptional samples by the diagonal estimate. -/
open MeasureTheory ProbabilityTheory Matrix Finset Function Filter Topology
open scoped Matrix.Norms.Frobenius ComplexConjugate
noncomputable section
namespace SparseEdge.MicroLaw.Replace.Decor
open Green Green.Micro SingularValues Resolvent Drift

/-- The size D dominates all constants at n. -/
structure Large (d g c D ν : ℝ) (n : ℕ) : Prop where
  hν : 0 < ν
  ν1 : ν ≤ 1
  nν : (n:ℝ) = 1/ν^4
  hd : 1 < d
  dn : d ≤ n
  dD : 4*d ≤ D
  gD : 2 ≤ D*g
  rD : 4 ≤ D*(√d-1)
  c0 : 0 ≤ c
  cD : 3*c+2*momC 8 ≤ D
  mD : 16*momC 4 ≤ D
  cap : 128*Real.exp d ≤ Real.exp (D/4)*ν^4
  small : D^9*ν ≤ 1

variable {d g c D ν s κ : ℝ} {n k : ℕ}

/-- A bounded width is at most 1/ν. -/
lemma Large.width (L : Large d g c D ν n) (top : κ ≤ D) : κ*ν ≤ 1 := by
  have := L.dD; have := L.hd
  exact (mul_le_mul_of_nonneg_right (top.trans (le_self_pow₀ (by linarith) (by norm_num))) L.hν.le).trans L.small

/-- The scale is small against the constants. -/
lemma Large.sq_small (L : Large d g c D ν n) : D*(D*ν) ≤ 1 := by
  have := L.dD; have := L.hd
  refine le_trans ?_ L.small
  rw [← mul_assoc, ← pow_two]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) L.hν.le

/-- The matrix of tilted coins at the shift z in units of ν³, with noise. -/
def coinSlot (d s ν : ℝ) (n : ℕ) (κ : ℝ) (z : ℂ) {I : Type*} [Fintype I] (V : Matrix I (Fin k) ℂ) :
    Slot (Fin k) (Entry (Fin k) I) :=
  ⟨centred (tilt d s n) (1/(√d*ν^3)) V, ((√d*ν : ℝ) : ℂ), ((ν^3 : ℝ) : ℂ)⁻¹*z, κ⟩

/-- **The gap in the constant direction** for a shift near the unit circle: the mean of the matrix is √d. -/
lemma coin_gap (L : Large d g c D ν n) (nk : n ≤ k+1) {z : ℂ} (hz : ‖z‖ ≤ (1+√d)/2) :
    1 ≤ D*(ν^3*‖((ν^3 : ℝ) : ℂ)⁻¹*z-Fintype.card (Fin k)*((√d*ν : ℝ) : ℂ)‖) := by
  have hν := L.hν; have hd := L.hd; have dD := L.dD
  have sdd : √d ≤ d := by nlinarith [Real.sq_sqrt (show 0 ≤ d by linarith), Real.one_le_sqrt.2 hd.le]
  have v0 : (ν:ℂ) ≠ 0 := by exact_mod_cast hν.ne'
  have D0 : 0 < D := by linarith
  have nk' : (n:ℝ) ≤ k+1 := by exact_mod_cast nk
  have nν' : (n:ℝ)*ν^4 = 1 := by rw [L.nν]; field_simp
  rw [Fintype.card_fin]
  have e : ν^3*‖((ν^3 : ℝ) : ℂ)⁻¹*z-k*((√d*ν : ℝ) : ℂ)‖ = ‖z-((√d*(k*ν^4) : ℝ) : ℂ)‖ := by
    rw [show z-((√d*(k*ν^4) : ℝ) : ℂ) = ((ν^3 : ℝ) : ℂ)*(((ν^3 : ℝ) : ℂ)⁻¹*z-k*((√d*ν : ℝ) : ℂ)) by
      push_cast; field_simp, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have t := norm_sub_norm_le ((√d*(k*ν^4) : ℝ) : ℂ) z
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_sub_rev] at t
  have q : √d-√d*ν^4 ≤ √d*(k*ν^4) := by
    have := mul_le_mul_of_nonneg_right nk' (show 0 ≤ √d*ν^4 by positivity)
    linarith [show (n:ℝ)*(√d*ν^4) = √d by rw [mul_left_comm, nν', mul_one]]
  have v4 : √d*ν^4 ≤ D*ν := mul_le_mul (by linarith) (pow_le_of_le_one hν.le L.ν1 (by norm_num)) (by positivity) D0.le
  have := mul_le_mul_of_nonneg_left v4 D0.le
  have : D*(D*ν) ≤ 1 := L.sq_small
  have := L.rD
  rw [e]
  have := mul_le_mul_of_nonneg_left (show (√d-1)/2-√d*ν^4 ≤ ‖z-((√d*(k*ν^4) : ℝ) : ℂ)‖ by linarith) D0.le
  linarith

/-- **The row law for tilted coins** with noise of variance at most t. -/
lemma coin_row (L : Large d g c D ν n) (s0 : 0 ≤ s) {I : Type*} [Fintype I] [DecidableEq I]
    {V : Matrix I (Fin k) ℂ} {t : ℝ} (t0 : 0 ≤ t) (ht : t*ν ≤ 1)
    (hV : ∀ (τ : Type) [Fintype τ] (X : Matrix (Fin k) τ ℂ), ‖V*X‖^2 ≤ t*‖X‖^2) :
    RowLaw (entryLaw (Fin k) I (tilt d s n)) (centred (tilt d s n) (1/(√d*ν^3)) V) D ν := by
  have hν := L.hν; have hd := L.hd; have dD := L.dD
  have sd : 1 ≤ √d := Real.one_le_sqrt.2 hd.le
  have hp : (tilt d s n : ℝ) ≤ d*ν^4 := (tilt_le (by linarith) L.dn s0).trans_eq (by rw [L.nν]; field_simp)
  refine row_law (E := d) hν (by linarith) (by positivity) ?_ hp t0 ht L.ν1 hd.le dD L.cap L.mD hV
  rw [show 1/(√d*ν^3)*ν^3 = 1/√d by field_simp]; exact (div_le_one (by linarith)).2 sd

/-- The rows of the resolvent are small unless the diagonal estimate fails. -/
lemma fine_of_diag (L : Large d g c D ν n) (nk : n ≤ k+1) {Ω : Type*} {a : Slot (Fin k) Ω} (κ0 : 0 < a.κ)
    (top : a.κ*ν ≤ 1) {ω : Fin k → Ω} (b : ¬HighDiag (((ν^3 : ℝ) : ℂ) • a.P ω) (ν^3*a.κ) k c) :
    a.Fine D ν ω := fun e => by
  have hν := L.hν; have c0 := L.c0; have hd := L.hd; have dD := L.dD; have D0 : 0 ≤ D := by linarith
  have r0 : 0 ≤ a.count ω := Resolvent.reg_nonneg κ0 _
  have k0 : (0:ℝ) < k := by exact_mod_cast (by cases e with | inl e => exact e.pos | inr e => exact e.pos : 0 < k)
  have k2 : (k:ℝ)⁻¹ ≤ 2*ν^4 := by
    have k1 : (1:ℝ) ≤ k := by exact_mod_cast (by exact_mod_cast k0 : 0 < k)
    have : (n:ℝ) ≤ k+1 := by exact_mod_cast nk
    rw [inv_le_iff_one_le_mul₀ k0]
    calc (1:ℝ) = n*ν^4 := by rw [L.nν]; field_simp
      _ ≤ (2*k)*ν^4 := by gcongr; linarith
      _ = _ := by ring
  have h : (res a.κ (a.P ω) e e).im ≤ D^2*(1+a.count ω)/a.κ*ν^4 := by
    refine (scale_diag _ (by positivity) κ0 c0 b le_rfl e).trans ?_
    have kv := pow_le_one₀ (by positivity) top (n := 2)
    have cD : 3*c ≤ D^2 := by have := L.cD; have := momC_nonneg 8; nlinarith
    change diagLimit k (ν^3) a.κ c (a.count ω) ≤ _
    calc diagLimit k (ν^3) a.κ c (a.count ω) = c*((1+a.count ω)*(k:ℝ)⁻¹+(a.κ*ν)^2*ν^4)/a.κ := by
          unfold diagLimit; field_simp
      _ ≤ c*((1+a.count ω)*(2*ν^4)+1*ν^4)/a.κ := by gcongr
      _ = (2*c*(1+a.count ω)+c*1)/a.κ*ν^4 := by ring
      _ ≤ (2*c*(1+a.count ω)+c*(1+a.count ω))/a.κ*ν^4 := by gcongr; linarith
      _ = 3*c*(1+a.count ω)/a.κ*ν^4 := by ring
      _ ≤ _ := by gcongr
  refine le_of_sq_le_sq (le_of_mul_le_mul_left ?_ κ0) (by unfold Slot.len; positivity)
  rw [Slot.G, rowAt_diag κ0]
  refine h.trans_eq ?_
  rw [Slot.len, mul_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity)]; field_simp

/-- **Tilted coins with noise satisfy the hypotheses** of the row estimates, by the diagonal estimate. -/
theorem coin_ok_at (L : Large d g c D ν n) (kn : k ≤ n) (nk : n ≤ k+1) {U : ℝ} (one : 1 ≤ U) (narrow : D^9*ν*U ≤ 1)
    (inv : 1 ≤ D*U*κ) (top : κ*ν ≤ 1) (s0 : 0 ≤ s)
    {I : Type*} [Fintype I] [DecidableEq I] {V : Matrix I (Fin k) ℂ} {t : ℝ} (t0 : 0 ≤ t) (ht : t*ν ≤ 1)
    (hV : ∀ (τ : Type) [Fintype τ] (X : Matrix (Fin k) τ ℂ), ‖V*X‖^2 ≤ t*‖X‖^2) {z : ℂ} (hz : ‖z‖ ≤ (1+√d)/2)
    (h : (rowsLaw (Fin k) (entryLaw (Fin k) I (tilt d s n))).real
      {ω | HighDiag (((ν^3 : ℝ) : ℂ) • (coinSlot d s ν n κ z V).P ω) (ν^3*κ) k c} ≤ D*ν^4) :
    (coinSlot d s ν n κ z V).Ok (entryLaw (Fin k) I (tilt d s n)) D ν U := by
  have hν := L.hν; have hd := L.hd; have dD := L.dD
  have sdd : √d ≤ d := by nlinarith [Real.sq_sqrt (show 0 ≤ d by linarith), Real.one_le_sqrt.2 hd.le]
  have κ0 : 0 < κ := pos_of_mul_pos_right (by linarith : 0 < D*U*κ) (mul_nonneg (by linarith) (by linarith))
  have R := coin_row L s0 t0 ht hV
  refine { law := R, hν := hν, D2 := by linarith, small := L.small, hN := ?_, hk := κ0, top := top, one := one, narrow := narrow, inv := inv,
           hζ := ?_, hm := ?_, gap := coin_gap L nk hz, rare := ?_ }
  · have kn' : (k:ℝ) ≤ n := by exact_mod_cast kn
    rw [Fintype.card_fin]
    calc (k:ℝ)*ν^4 ≤ n*ν^4 := by gcongr
      _ = 1 := by rw [L.nν]; field_simp
  · rw [coinSlot, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      show (ν^3)⁻¹*‖z‖*ν^3 = ‖z‖ by field_simp]; linarith
  · rw [coinSlot, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; gcongr; linarith
  let B := {ω | HighDiag (((ν^3 : ℝ) : ℂ) • (coinSlot d s ν n κ z V).P ω) (ν^3*κ) k c}
  have mP : ∀ i j, Measurable fun ω => (coinSlot d s ν n κ z V).P ω i j := fun i j =>
    (((R.meas j).comp (measurable_pi_apply i)).add_const _).sub_const _
  have mB : MeasurableSet B := diag_meas (fun i j => (mP i j).const_mul _) _ _
  refine (avg_of ((integrable_const (1:ℝ)).indicator mB) (X := D*ν^4) ?_).mono (fun ω => ?_) le_rfl
  · rw [integral_indicator_const _ mB, smul_eq_mul, mul_one]; exact h
  by_cases b : ω ∈ B
  · rw [Set.indicator_of_mem b]; split_ifs <;> norm_num
  · rw [Set.indicator_of_notMem b]
    exact le_of_eq (ite_eq_left (fine_of_diag L nk (a := coinSlot d s ν n κ z V) κ0 top b))

theorem coin_ok (L : Large d g c D ν n) (kn : k ≤ n) (nk : n ≤ k+1) (inv : 1 ≤ D*κ) (top : κ*ν ≤ 1) (s0 : 0 ≤ s)
    {I : Type*} [Fintype I] [DecidableEq I] {V : Matrix I (Fin k) ℂ} {t : ℝ} (t0 : 0 ≤ t) (ht : t*ν ≤ 1)
    (hV : ∀ (τ : Type) [Fintype τ] (X : Matrix (Fin k) τ ℂ), ‖V*X‖^2 ≤ t*‖X‖^2) {z : ℂ} (hz : ‖z‖ ≤ (1+√d)/2)
    (h : (rowsLaw (Fin k) (entryLaw (Fin k) I (tilt d s n))).real
      {ω | HighDiag (((ν^3 : ℝ) : ℂ) • (coinSlot d s ν n κ z V).P ω) (ν^3*κ) k c} ≤ D*ν^4) :
    (coinSlot d s ν n κ z V).Ok (entryLaw (Fin k) I (tilt d s n)) D ν := by
  exact coin_ok_at L kn nk (U := 1) le_rfl (by simpa using L.small) (by simpa using inv) top s0 t0 ht hV hz h

/-! ### The choice of the size -/

/-- The exponential moment of the coins at a size D ≥ 8 log n. -/
lemma cap_large {d D : ℝ} {n : ℕ} (hn : 0 < n) (big : 128*Real.exp d ≤ n) (hD : 8*(steps n:ℝ) ≤ D) {ν : ℝ} (hν : 0 < ν)
    (nν : (n:ℝ) = 1/ν^4) : 128*Real.exp d ≤ Real.exp (D/4)*ν^4 := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have l : (n:ℝ)^2 ≤ Real.exp (D/4) := by
    rw [← Real.exp_log n0, ← Real.exp_nat_mul]
    have := Nat.le_ceil (Real.log n)
    exact Real.exp_le_exp.2 (by push_cast; linarith [show (steps n:ℝ) = ⌈Real.log n⌉₊ from rfl])
  calc _ ≤ (n:ℝ) := big
    _ = (n:ℝ)^2*ν^4 := by rw [nν]; field_simp
    _ ≤ _ := by gcongr

lemma sp_abs {f : ℕ → ℝ} (h : Subpower f) : Subpower fun n => |f n| := fun b hb => by
  have := (h b hb).abs
  rw [abs_zero] at this
  refine this.congr fun n => ?_
  rw [abs_div, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) b)]

/-- One subpower size dominates all constants and finitely many widths. -/
lemma exists_large {ι : Type*} [Fintype ι] (hd : 1 < d) (g0 : 0 < g) {c : ℕ → ℝ} (hc : Subpower c)
    (c0 : ∀ᶠ n in atTop, 0 ≤ c n) {H : ι → ℝ} (H0 : ∀ l, 0 < H l) : ∃ D : ℕ → ℝ, Subpower D ∧ (∀ n, 1 ≤ D n) ∧
      ∀ᶠ n : ℕ in atTop, Large d g (c n) (D n) ((n:ℝ)^(-(1/4):ℝ)) n ∧ ∀ l, H l ≤ D n ∧ 1 ≤ D n*H l := by
  have sd : 0 < √d-1 := sub_pos.2 (Real.lt_sqrt_of_sq_lt (by linarith))
  have m8 := momC_nonneg 8
  have m4 := momC_nonneg 4
  have g2 : 0 < 2/g := by positivity
  have d2 : 0 < 4/(√d-1) := by positivity
  have f0 : ∀ l, 0 < H l+(H l)⁻¹ := fun l => by have := H0 l; positivity
  have F0 : 0 ≤ ∑ l, (H l+(H l)⁻¹) := sum_nonneg fun l _ => (f0 l).le
  let D := fun n : ℕ => 2+4*d+2/g+4/(√d-1)+2*momC 8+16*momC 4+∑ l, (H l+(H l)⁻¹)+8*(steps n:ℝ)+3*|c n|
  have D1 : ∀ n, 2+4*d+2/g+4/(√d-1)+2*momC 8+16*momC 4+∑ l, (H l+(H l)⁻¹)+8*(steps n:ℝ)+3*|c n| ≤ D n ∧
    0 ≤ (steps n:ℝ) ∧ 0 ≤ |c n| ∧ c n ≤ |c n| :=
    fun n => ⟨le_rfl, Nat.cast_nonneg _, abs_nonneg _, le_abs_self _⟩
  have sD : Subpower D := ((sp_const _).add ((sp_const 8).mul sp_steps)).add ((sp_const 3).mul (sp_abs hc))
  clear_value D
  refine ⟨D, sD, fun n => by obtain ⟨h, k, a, -⟩ := D1 n; linarith, ?_⟩
  filter_upwards [c0, ((sD.pow 9) (1/4) (by norm_num)).eventually_le_const zero_lt_one,
    eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop d),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (128*Real.exp d))] with n c0 e1 hn dn big
  obtain ⟨ν0, ν1, nν⟩ := scale_power hn
  rw [div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg n)] at e1
  obtain ⟨h, k0, ca, cl⟩ := D1 n
  refine ⟨{ hν := ν0, ν1 := ν1, nν := nν, hd := hd, dn := dn, c0 := c0, small := e1,
            cap := cap_large hn big (by linarith) ν0 nν
            dD := by linarith, cD := by linarith, mD := by linarith
            gD := by rw [← div_le_iff₀ g0]; linarith
            rD := by rw [← div_le_iff₀ sd]; linarith }, fun l => ?_⟩
  have := single_le_sum (f := fun l => H l+(H l)⁻¹) (fun l _ => (f0 l).le) (mem_univ l)
  have p := inv_pos.2 (H0 l)
  have p' := H0 l
  exact ⟨by linarith, by rw [← inv_le_iff_one_le_mul₀ p']; linarith⟩

end SparseEdge.MicroLaw.Replace.Decor
