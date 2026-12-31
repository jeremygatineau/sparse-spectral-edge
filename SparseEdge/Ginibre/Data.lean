module

public import SparseEdge.Pencil.Data
public import SparseEdge.Ginibre.Model

@[expose] public section


/-! # The data of the Ginibre pencil

The deterministic part of the Ginibre pencil at the points w_q is the family Δ_q = L(1+z̄w_q/T) I_m (`levels`). Here z
is any number with |z| = 1, real or not, and (w_q) any finite family of complex numbers. For |p| ≤ T/2 and w_q in a
fixed disc

    T² Tr J_q J_{q'}* = T+p-z̄w_q-z w̄_{q'} + O((1+|p|)/T),   T⁴ Tr J J* J J* = c + O((1+|p|)/T)   (`model_data`),

with J_q = Δ_q⁻¹. If also |p| ≤ √T/2 and T is large, the family satisfies `Pencil.Admissible` (`model_admissible`).
At z = ±1 the family is closed under complex conjugation if the points w_q are (`levels_conj`).

For random p the comparison uses the slope l₀ of p = 0. Its family `slopeLevels` has the same data and is admissible
as well (`slope_data`, `slope_admissible`, `slope_conj`). -/

open Matrix Finset
open scoped ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.Ginibre
open Pencil MicroLaw MicroLaw.Process Eigen Resolvent

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The deterministic part of the Ginibre pencil at the points w_q. -/
def levels (z : ℂ) (T p : ℝ) (m : ℕ) (w : ι → ℂ) (q : ι) : Matrix (Fin m) (Fin m) ℂ :=
  (scalar T p m*tilt z T (w q) : ℂ) • 1

/-- The pencil at the points w_q is this family with the noise √T N. -/
lemma levels_pencil (N : Noise) (z : ℂ) (T p : ℝ) (m : ℕ) (w : ι → ℂ) (q : ι) (g : Coord N (Fin m) → ℝ) :
    pencil (base N T p g) (rate z T p m) (w q) = levels z T p m w q+√T • N.mat g := model_pencil N z T p (w q) g

/-- For real z, that is z = ±1, the family is closed under complex conjugation if the points are: conjugation of the
entries moves the matrix at w_q to the matrix at the conjugate point. -/
lemma levels_conj {z : ℂ} (hz : conj z = z) (T p : ℝ) (m : ℕ) {w : ι → ℂ} {q q' : ι} (h : w q' = conj (w q)) :
    levels z T p m w q' = (levels z T p m w q).map conj := by
  ext i j
  by_cases e : i = j <;> simp [levels, tilt, h, hz, e]

section
variable {z : ℂ} {T p : ℝ} {m : ℕ} {w : ι → ℂ} (L0 : scalar T p m ≠ 0) (t : ∀ q, tilt z T (w q) ≠ 0)
include L0 t

lemma levels_ne (q : ι) : (scalar T p m*tilt z T (w q) : ℂ) ≠ 0 := mul_ne_zero (by exact_mod_cast L0) (t q)

lemma levels_inv (q : ι) : (levels z T p m w q)⁻¹ = ((scalar T p m*tilt z T (w q) : ℂ)⁻¹) • 1 := by
  refine inv_eq_right_inv ?_
  rw [levels, smul_mul_smul_comm, mul_inv_cancel₀ (levels_ne L0 t q), one_smul, one_mul]

lemma levels_unit (q : ι) : IsUnit (levels z T p m w q).det := by
  refine isUnit_det_of_right_inverse (B := ((scalar T p m*tilt z T (w q) : ℂ)⁻¹) • 1) ?_
  rw [levels, smul_mul_smul_comm, mul_inv_cancel₀ (levels_ne L0 t q), one_smul, one_mul]

lemma levels_gram (hm : 0 < m) (s : 0 < T+p) (T0 : 0 < T) (q q' : ι) :
    Pencil.gramT T (levels z T p m w) q q' = (T+p)*((tilt z T (w q))⁻¹*conj (tilt z T (w q'))⁻¹) := by
  have e : (scalar T p m : ℂ)^2 = T^2*m/(T+p) := by exact_mod_cast scalar_sq (T := T) (p := p) (m := m) (by positivity) s
  have L : (scalar T p m : ℂ) ≠ 0 := by exact_mod_cast L0
  have s' : (T:ℂ)+p ≠ 0 := by exact_mod_cast s.ne'
  have T' : (T:ℂ) ≠ 0 := by exact_mod_cast T0.ne'
  have m' : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have e' : (T:ℂ)^2*m = (T+p)*(scalar T p m : ℂ)^2 := by rw [e]; field_simp
  simp only [Pencil.gramT, levels_inv L0 t, conjTranspose_smul, conjTranspose_one, smul_mul_smul_comm, mul_one,
    trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, Complex.star_def, mul_inv, map_mul, map_inv₀,
    Complex.conj_ofReal]
  calc _ = (T:ℂ)^2*m*((scalar T p m : ℂ)^2)⁻¹*((tilt z T (w q))⁻¹*(conj (tilt z T (w q')))⁻¹) := by ring
    _ = _ := by rw [e', mul_inv_cancel_right₀ (pow_ne_zero 2 L)]

lemma levels_quart (hm : 0 < m) (s : 0 < T+p) (T0 : 0 < T) (q₁ q₂ q₃ q₄ : ι) :
    quartT T (levels z T p m w) q₁ q₂ q₃ q₄ = ((T+p)^2/m : ℝ)*(((tilt z T (w q₁))⁻¹*conj (tilt z T (w q₂))⁻¹)
      *((tilt z T (w q₃))⁻¹*conj (tilt z T (w q₄))⁻¹)) := by
  have e : (scalar T p m : ℂ)^2 = T^2*m/(T+p) := by exact_mod_cast scalar_sq (T := T) (p := p) (m := m) (by positivity) s
  have L : (scalar T p m : ℂ) ≠ 0 := by exact_mod_cast L0
  have s' : (T:ℂ)+p ≠ 0 := by exact_mod_cast s.ne'
  have T' : (T:ℂ) ≠ 0 := by exact_mod_cast T0.ne'
  have m' : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have e' : (T:ℂ)^4*m = ((T+p)^2/m)*(scalar T p m : ℂ)^4 := by
    rw [show (scalar T p m : ℂ)^4 = ((scalar T p m : ℂ)^2)^2 by ring, e]; field_simp
  simp only [quartT, levels_inv L0 t, conjTranspose_smul, conjTranspose_one, smul_mul_smul_comm, mul_one,
    trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, Complex.star_def, mul_inv, map_mul, map_inv₀,
    Complex.conj_ofReal]
  push_cast
  calc _ = (T:ℂ)^4*m*((scalar T p m : ℂ)^4)⁻¹*((tilt z T (w q₁))⁻¹*(conj (tilt z T (w q₂)))⁻¹
        *((tilt z T (w q₃))⁻¹*(conj (tilt z T (w q₄)))⁻¹)) := by ring
    _ = _ := by rw [e', mul_inv_cancel_right₀ (pow_ne_zero 4 L)]

open scoped Matrix.Norms.L2Operator in
lemma levels_op (q : ι) : opNorm (levels z T p m w q)⁻¹ ≤ ‖(scalar T p m*tilt z T (w q) : ℂ)⁻¹‖ := by
  rw [levels_inv L0 t, opNorm, smul_one_eq_diagonal, l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => le_rfl

end

/-! ### Expansions -/

/-- The reciprocal of a number near one. -/
lemma inv_near {a : ℂ} {δ : ℝ} (ha : ‖a‖ ≤ δ) (hδ : δ ≤ 1/2) : ‖(1+a)⁻¹‖ ≤ 2 ∧ ‖(1+a)⁻¹-1‖ ≤ 2*δ := by
  have n : 1/2 ≤ ‖1+a‖ := by
    have := norm_sub_norm_le (1:ℂ) (-a)
    rw [norm_one, norm_neg, sub_neg_eq_add] at this; linarith
  have z0 : 1+a ≠ 0 := norm_pos_iff.1 (by linarith)
  have b : ‖(1+a)⁻¹‖ ≤ 2 := by
    rw [norm_inv]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  refine ⟨b, ?_⟩
  rw [show (1+a)⁻¹-1 = -(a*(1+a)⁻¹) by field_simp; ring, norm_neg, norm_mul, mul_comm 2]
  exact mul_le_mul ha b (norm_nonneg _) ((norm_nonneg _).trans ha)

/-- The second order expansion of a product of two reciprocals. -/
lemma inv_two {a b : ℂ} {δ : ℝ} (ha : ‖a‖ ≤ δ) (hb : ‖b‖ ≤ δ) (hδ : δ ≤ 1/2) :
    ‖(1+a)⁻¹*(1+b)⁻¹-(1-a-b)‖ ≤ 24*δ^2 := by
  have d0 := (norm_nonneg _).trans ha
  have a1 := (inv_near ha hδ).1
  have b1 := (inv_near hb hδ).1
  have az : 1+a ≠ 0 := by
    rintro e; have : a = -1 := by linear_combination e
    rw [this, norm_neg, norm_one] at ha; linarith
  have bz : 1+b ≠ 0 := by
    rintro e; have : b = -1 := by linear_combination e
    rw [this, norm_neg, norm_one] at hb; linarith
  have e : (1+a)⁻¹*(1+b)⁻¹-(1-a-b) = ((a+b)*(a+b)-a*b+(a+b)*(a*b))*((1+a)⁻¹*(1+b)⁻¹) := by field_simp; ring
  have s : ‖a+b‖ ≤ 2*δ := (norm_add_le _ _).trans (by linarith)
  have ab : ‖a*b‖ ≤ δ^2 := by rw [norm_mul, pow_two]; gcongr
  have n : ‖(a+b)*(a+b)-a*b+(a+b)*(a*b)‖ ≤ 6*δ^2 := by
    refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ab)) ?_).trans
      (?_ : (2*δ)*(2*δ)+δ^2+(2*δ)*δ^2 ≤ _))
    · rw [norm_mul]; gcongr
    · rw [norm_mul]; gcongr
    · nlinarith [sq_nonneg δ]
  rw [e, norm_mul, norm_mul]
  calc _ ≤ 6*δ^2*(2*2) := by gcongr
    _ = _ := by ring

/-- The product of four reciprocals. -/
lemma inv_four {a : Fin 4 → ℂ} {δ : ℝ} (ha : ∀ i, ‖a i‖ ≤ δ) (hδ : δ ≤ 1/2) :
    ‖((1+a 0)⁻¹*(1+a 1)⁻¹)*((1+a 2)⁻¹*(1+a 3)⁻¹)-1‖ ≤ 30*δ := by
  have h i := inv_near (ha i) hδ
  obtain ⟨-, x⟩ := h 0; obtain ⟨y0, y⟩ := h 1; obtain ⟨u0, u⟩ := h 2; obtain ⟨v0, v⟩ := h 3
  generalize (1+a 0)⁻¹ = x', (1+a 1)⁻¹ = y', (1+a 2)⁻¹ = u', (1+a 3)⁻¹ = v' at *
  have δ0 := (norm_nonneg _).trans (ha 0)
  rw [show x'*y'*(u'*v')-1 = (x'-1)*(y'*(u'*v'))+(y'-1)*(u'*v')+(u'-1)*v'+(v'-1) by ring]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ?_ ?_)) ?_)) v).trans (?_ : 2*δ*(2*(2*2))+2*δ*(2*2)+2*δ*2+2*δ ≤ _))
  · simp only [norm_mul]; gcongr
  · simp only [norm_mul]; gcongr
  · simp only [norm_mul]; gcongr
  · linarith

/-- **The data of the model.** -/
theorem model_data {c ρ : ℝ} (hc : 0 < c) (hρ : 0 ≤ ρ) : ∃ C T₀, 1 ≤ C ∧ 1 ≤ T₀ ∧ ∀ (m : ℕ) (T p : ℝ) (z : ℂ) (w : ι → ℂ),
    T₀ ≤ T → Param c T p m z → (∀ q, ‖w q‖ ≤ ρ) →
      (∀ q q', ‖Pencil.gramT T (levels z T p m w) q q'-(T+p-conj z*w q-z*conj (w q'))‖ ≤ C*(1+|p|)/T) ∧
      ∀ q₁ q₂ q₃ q₄, ‖quartT T (levels z T p m w) q₁ q₂ q₃ q₄-c‖ ≤ C*(1+|p|)/T := by
  refine ⟨1+36*ρ^2+2*ρ+5*c+2*c^2+135*c*ρ, 1+2*c+2*ρ, by linarith [show 0 ≤ 36*ρ^2+2*ρ+5*c+2*c^2+135*c*ρ by positivity],
    by linarith, fun m T p z w hT h hw => ?_⟩
  have T1 : 1 ≤ T := by linarith
  have T0 : 0 < T := by linarith
  obtain ⟨m0, -, s1, -, -⟩ := scalar_bounds hc h T1 (by linarith)
  have s : 0 < T+p := by linarith
  have L0 : scalar T p m ≠ 0 := (mul_pos T0 (Real.sqrt_pos.2 (div_pos m0 s))).ne'
  have mN : 0 < m := by exact_mod_cast m0
  have δ : ρ/T ≤ 1/2 := by rw [div_le_iff₀ T0]; linarith
  have small (q) : ‖conj z*w q/T‖ ≤ ρ/T := by
    have := tilt_sub h.unit (hw q) T0
    rwa [tilt, add_sub_cancel_left] at this
  have small' (q) : ‖conj (conj z*w q/T)‖ ≤ ρ/T := (RCLike.norm_conj _).trans_le (small q)
  have t (q) : tilt z T (w q) ≠ 0 := by
    intro e
    have := tilt_sub h.unit (hw q) T0
    rw [e, zero_sub, norm_neg, norm_one] at this; linarith
  have ct (q) : conj (tilt z T (w q))⁻¹ = (1+conj (conj z*w q/T))⁻¹ := by rw [map_inv₀, tilt, map_add, map_one]
  obtain ⟨b1, b2⟩ := abs_le.1 h.small
  have T' : (T:ℂ) ≠ 0 := by exact_mod_cast T0.ne'
  have p0 := abs_nonneg p
  constructor
  · intro q q'
    rw [levels_gram L0 t mN s T0, ct, tilt]
    have e2 := inv_two (small q) (small' q') δ
    set a := conj z*w q/T
    set b := conj (conj z*w q'/T)
    have ea : conj z*w q = T*a := by simp only [a]; field_simp
    have eb : z*conj (w q') = T*b := by
      simp only [b, map_div₀, map_mul, Complex.conj_conj, Complex.conj_ofReal]; field_simp
    have : ((T:ℂ)+p)*((1+a)⁻¹*(1+b)⁻¹)-(T+p-conj z*w q-z*conj (w q'))
        = ((T+p : ℝ):ℂ)*((1+a)⁻¹*(1+b)⁻¹-(1-a-b))-(p:ℂ)*(a+b) := by rw [ea, eb]; push_cast; ring
    rw [this]
    have ab : ‖a+b‖ ≤ 2*(ρ/T) := (norm_add_le _ _).trans (by linarith [small q, small' q'])
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg s.le, Real.norm_eq_abs]
    calc _ ≤ (3/2*T)*(24*(ρ/T)^2)+(|p|)*(2*(ρ/T)) := by gcongr; linarith
      _ = (36*ρ^2+2*ρ*|p|)/T := by field_simp; ring
      _ ≤ _ := by
        gcongr
        have : 0 ≤ 1+2*ρ+5*c+2*c^2+135*c*ρ+(1+36*ρ^2+5*c+2*c^2+135*c*ρ)*|p| := by positivity
        linarith
  · intro q₁ q₂ q₃ q₄
    rw [levels_quart L0 t mN s T0, ct, ct, tilt, tilt]
    have e4 := inv_four (a := ![conj z*w q₁/T, conj (conj z*w q₂/T), conj z*w q₃/T, conj (conj z*w q₄/T)]) (δ := ρ/T)
      (by intro i; fin_cases i; exacts [small _, small' _, small _, small' _]) δ
    simp only [Matrix.cons_val] at e4
    generalize ((1+conj z*w q₁/T)⁻¹*(1+conj (conj z*w q₂/T))⁻¹)*((1+conj z*w q₃/T)⁻¹*(1+conj (conj z*w q₄/T))⁻¹) = u at *
    obtain ⟨c1, c2⟩ := abs_le.1 h.size
    have m1 : T^2/(2*c) ≤ m := by
      have : 1 ≤ T^2/(2*c) := by rw [le_div_iff₀ (by positivity)]; nlinarith
      have e : T^2/c = T^2/(2*c)+T^2/(2*c) := by field_simp; ring
      linarith
    have cm : |T^2-c*(m:ℝ)| ≤ c := by
      have : T^2-c*m = -(c*(m-T^2/c)) := by field_simp; ring
      rw [this, abs_neg, abs_mul, abs_of_pos hc]; nlinarith [h.size]
    have d : |(T+p)^2/(m:ℝ)-c| ≤ (5*c*|p|+2*c^2)/T := by
      have e : (T+p)^2/m-c = (p*(2*T+p)+(T^2-c*m))/m := by field_simp; ring
      rw [e, abs_div, abs_of_pos m0]
      calc _ ≤ ((|p|)*(5/2*T)+c)/m := by
            gcongr
            refine (abs_add_le _ _).trans (add_le_add ?_ cm)
            rw [abs_mul]; gcongr; rw [abs_le]; constructor <;> linarith
        _ ≤ ((|p|)*(5/2*T)+c)/(T^2/(2*c)) := by gcongr
        _ = (5*c*|p|+2*c^2/T)/T := by field_simp
        _ ≤ _ := by gcongr; exact div_le_self (by positivity) T1
    have k : (T+p)^2/m ≤ 9/2*c := by
      calc _ ≤ (3/2*T)^2/(T^2/(2*c)) := by gcongr; linarith
        _ = _ := by field_simp; ring
    have : (((T+p)^2/m : ℝ):ℂ)*u-c = (((T+p)^2/m : ℝ):ℂ)*(u-1)+(((T+p)^2/m-c : ℝ):ℂ) := by push_cast; ring
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
    calc _ ≤ 9/2*c*(30*(ρ/T))+(5*c*|p|+2*c^2)/T := by gcongr
      _ = (135*c*ρ+5*c*|p|+2*c^2)/T := by field_simp; ring
      _ ≤ _ := by
        gcongr
        have : 0 ≤ 1+36*ρ^2+2*ρ+5*c+(1+36*ρ^2+2*ρ+2*c^2+135*c*ρ)*|p| := by positivity
        linarith

/-- **The family of the model is admissible**, if |p| ≤ √T/2 and T is large. -/
theorem model_admissible {c ρ ε : ℝ} (hc : 0 < c) (hρ : 0 ≤ ρ) (hε : ε < 1) : ∃ T₀, 1 ≤ T₀ ∧
    ∀ (m : ℕ) (T p : ℝ) (z : ℂ) (w : ι → ℂ), T₀ ≤ T → Param c T p m z → |p| ≤ √T/2 → (∀ q, ‖w q‖ ≤ ρ) →
      Admissible T ε (levels z T p m w) := by
  obtain ⟨C, T₁, C1, T11, hC⟩ := model_data (ι := ι) hc hρ
  have e0 : 0 < 1-ε := by linarith
  set X := (12*c+1)^(1/(1-ε))
  refine ⟨T₁+2*c+2*ρ+(4*C+4*ρ)^2+X, ?_, fun m T p z w hT h hp hw => ?_⟩
  · have : 0 ≤ X := by positivity
    linarith [show 0 ≤ 2*c+2*ρ+(4*C+4*ρ)^2 by positivity]
  have X0 : 0 ≤ X := by positivity
  have S0 : 0 ≤ (4*C+4*ρ)^2 := by positivity
  have T1 : 1 ≤ T := by linarith
  have T0 : 0 < T := by linarith
  obtain ⟨m0, -, s1, low, -⟩ := scalar_bounds hc h T1 (by linarith)
  have L1 : 0 < scalar T p m := mul_pos T0 (Real.sqrt_pos.2 (div_pos m0 (by linarith)))
  have near (q) : ‖conj z*w q/T‖ ≤ ρ/T := by
    have := tilt_sub h.unit (hw q) T0
    rwa [tilt, add_sub_cancel_left] at this
  have δ : ρ/T ≤ 1/2 := by rw [div_le_iff₀ T0]; linarith
  have t (q) : tilt z T (w q) ≠ 0 := by
    intro e
    have := tilt_sub h.unit (hw q) T0
    rw [e, zero_sub, norm_neg, norm_one] at this; linarith
  refine ⟨levels_unit L1.ne' t, fun q => ?_, fun q q' => ?_⟩
  · have o : opNorm (levels z T p m w q)⁻¹ ≤ (scalar T p m)⁻¹*2 := by
      refine (levels_op L1.ne' t q).trans ?_
      rw [mul_inv, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg L1.le]
      exact mul_le_mul_of_nonneg_left (inv_near (near q) δ).1 (inv_nonneg.2 L1.le)
    have T3 : 12*c ≤ T^(1-ε) := by
      have : X ≤ T := by linarith
      have := Real.rpow_le_rpow X0 this e0.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel e0.ne', Real.rpow_one] at this
      linarith
    calc (T*opNorm (levels z T p m w q)⁻¹)^2 ≤ (T*((scalar T p m)⁻¹*2))^2 := by
          have := opNorm_nonneg (levels z T p m w q)⁻¹
          gcongr
      _ = 4*T^2/scalar T p m^2 := by field_simp; ring
      _ ≤ 12*c/T := by rw [div_le_div_iff₀ (by positivity) T0]; linarith
      _ ≤ T^(1-ε)/T := by gcongr
      _ = T^(-ε) := by rw [← Real.rpow_sub_one T0.ne']; congr 1; ring
  · have g := (hC m T p z w (by linarith) h hw).1 q q'
    have r1 : √T ≤ T := Real.sqrt_le_iff.2 ⟨T0.le, by nlinarith⟩
    have r2 : 4*C+4*ρ ≤ √T := Real.le_sqrt_of_sq_le (by linarith)
    have b1 : C*(1+|p|)/T ≤ C*2 := by
      rw [mul_div_assoc]; gcongr; rw [div_le_iff₀ T0]; linarith
    have b2 (q) : ‖conj z*w q‖ ≤ ρ := by rw [norm_mul, RCLike.norm_conj, h.unit, one_mul]; exact hw q
    have b3 : ‖z*conj (w q')‖ ≤ ρ := by rw [norm_mul, RCLike.norm_conj, h.unit, one_mul]; exact hw q'
    have e : Pencil.gramT T (levels z T p m w) q q'-T
        = (Pencil.gramT T (levels z T p m w) q q'-(T+p-conj z*w q-z*conj (w q')))
          +((p:ℂ)-conj z*w q-z*conj (w q')) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add g ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (Complex.norm_real p).le (b2 q))) b3))).trans ?_)
    rw [Real.norm_eq_abs]; linarith

/-! ### The slope that does not depend on p -/

/-- The deterministic part of the pencil with the slope l₀ at the points w_q. It is the family `levels` at the points
θw_q with θ = √(1+p/T). -/
def slopeLevels (z : ℂ) (T p : ℝ) (m : ℕ) (w : ι → ℂ) : ι → Matrix (Fin m) (Fin m) ℂ :=
  levels z T p m fun q => stretch T p*w q

/-- The pencil with the slope l₀ at the points w_q is this family with the noise √T N. -/
lemma slope_pencil (N : Noise) (z : ℂ) {T p : ℝ} (hT : 0 < T) (hp : 0 < T+p) (m : ℕ) (w : ι → ℂ) (q : ι)
    (g : Coord N (Fin m) → ℝ) :
    pencil (base N T p g) (slope z T m) (w q) = slopeLevels z T p m w q+√T • N.mat g := by
  rw [pencil_slope hT hp]; exact levels_pencil N z T p m (fun q => stretch T p*w q) q g

/-- The family is closed under conjugation at z = ±1. -/
lemma slope_conj {z : ℂ} (hz : conj z = z) (T p : ℝ) (m : ℕ) {w : ι → ℂ} {q q' : ι} (h : w q' = conj (w q)) :
    slopeLevels z T p m w q' = (slopeLevels z T p m w q).map conj := by
  have : stretch T p*w q' = conj (stretch T p*w q) := by rw [h, map_mul, Complex.conj_ofReal]
  exact levels_conj hz T p m (w := fun q => stretch T p*w q) this

/-- **The data for the slope l₀** have the same expansions as in `model_data`. -/
theorem slope_data {c ρ : ℝ} (hc : 0 < c) (hρ : 0 ≤ ρ) : ∃ C T₀, 1 ≤ C ∧ 1 ≤ T₀ ∧ ∀ (m : ℕ) (T p : ℝ) (z : ℂ) (w : ι → ℂ),
    T₀ ≤ T → Param c T p m z → (∀ q, ‖w q‖ ≤ ρ) →
      (∀ q q', ‖Pencil.gramT T (slopeLevels z T p m w) q q'-(T+p-conj z*w q-z*conj (w q'))‖ ≤ C*(1+|p|)/T) ∧
      ∀ q₁ q₂ q₃ q₄, ‖quartT T (slopeLevels z T p m w) q₁ q₂ q₃ q₄-c‖ ≤ C*(1+|p|)/T := by
  obtain ⟨C, T₀, C1, T1, H⟩ := model_data (ι := ι) hc (show 0 ≤ 2*ρ by linarith)
  refine ⟨C+2*ρ, T₀, by linarith, T1, fun m T p z w hT h hw => ?_⟩
  have T0 : 0 < T := by linarith
  obtain ⟨a, b⟩ := H m T p z _ hT h fun q => stretch_ball T0 h.small (hw q)
  have grow : C*(1+|p|)/T ≤ (C+2*ρ)*(1+|p|)/T := by gcongr; linarith
  refine ⟨fun q q' => ?_, fun q₁ q₂ q₃ q₄ => (b q₁ q₂ q₃ q₄).trans grow⟩
  have near := (stretch_near T0 h.small).2.2
  have n (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ ≤ ρ) : ‖u*v‖ ≤ ρ := by rw [norm_mul, hu, one_mul]; exact hv
  have n1 := n (conj z) (w q) ((RCLike.norm_conj z).trans h.unit) (hw q)
  have n2 := n z (conj (w q')) h.unit ((RCLike.norm_conj _).trans_le (hw q'))
  have e : Pencil.gramT T (slopeLevels z T p m w) q q'-(T+p-conj z*w q-z*conj (w q'))
      = (Pencil.gramT T (slopeLevels z T p m w) q q'-(T+p-conj z*(stretch T p*w q)-z*conj (stretch T p*w q')))
        -((stretch T p-1 : ℝ):ℂ)*(conj z*w q+z*conj (w q')) := by
    rw [map_mul, Complex.conj_ofReal]; push_cast; ring
  rw [e]
  have last : ‖((stretch T p-1 : ℝ):ℂ)*(conj z*w q+z*conj (w q'))‖ ≤ |p|/T*(ρ+ρ) :=
    (norm_mul_le _ _).trans (mul_le_mul ((Complex.norm_real _).trans_le near)
      ((norm_add_le _ _).trans (add_le_add n1 n2)) (norm_nonneg _) (by positivity))
  refine (norm_sub_le _ _).trans ((add_le_add (a q q') last).trans ?_)
  have : 0 ≤ 2*ρ/T := by positivity
  rw [← sub_nonneg]
  exact this.trans_eq (by ring)

/-- **The family for the slope l₀ is admissible**, if |p| ≤ √T/2 and T is large. -/
theorem slope_admissible {c ρ ε : ℝ} (hc : 0 < c) (hρ : 0 ≤ ρ) (hε : ε < 1) : ∃ T₀, 1 ≤ T₀ ∧
    ∀ (m : ℕ) (T p : ℝ) (z : ℂ) (w : ι → ℂ), T₀ ≤ T → Param c T p m z → |p| ≤ √T/2 → (∀ q, ‖w q‖ ≤ ρ) →
      Admissible T ε (slopeLevels z T p m w) := by
  obtain ⟨T₀, T1, H⟩ := model_admissible (ι := ι) hc (show 0 ≤ 2*ρ by linarith) hε
  exact ⟨T₀, T1, fun m T p z w hT h hp hw => H m T p z _ hT h hp fun q => stretch_ball (by linarith) h.small (hw q)⟩

end SparseEdge.Ginibre
