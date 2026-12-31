module

public import SparseEdge.Pencil.Ends
public import SparseEdge.Pencil.Profile

@[expose] public section


/-! # The traces along the path

The inverse matrices on the path are pY J_q, rY J'_q and v J^e_q, with p, r, v from `Profile` and Y² = 1-h v², where the
third block has gram traces h T. Then p²Y²T + r²Y²T + v²hT = T, so the traces of degree two change only through the
differences g-T and g'-g. The traces of degree four of the three blocks are C, C' and c, all close to c. So their
change is small by p⁴ + r⁴ + v⁴ = 1 (`gram_path`, `quart_path`). Together with `blocks_flow_sym` this bounds the
derivative of the mean along the path (`path_flow_sym`). -/

open Matrix Finset
open scoped ContDiff
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.Pencil
open Resolvent MicroLaw MicroLaw.Process

/-! ### Two identities -/

lemma prod_le_one {x y : ℝ} (hx : x ≤ 1) (h0 : 0 ≤ y) (hy : y ≤ 1) : x*y ≤ 1 :=
  (mul_le_mul_of_nonneg_right hx h0).trans (by linarith)

section scalar
variable {p r v p' r' v' Y h S : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (hr : 0 ≤ r ∧ r ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
  (hp' : |p'| ≤ S) (hr' : |r'| ≤ S) (hv' : |v'| ≤ S) (h0 : 0 ≤ h) (h1 : h ≤ 1/2) (Y0 : 0 < Y) (hY : Y^2 = 1-h*v^2)

include hv h0 h1 Y0 hY in
lemma Y_bounds : 1/2 ≤ Y^2 ∧ Y ≤ 1 ∧ 1/2 ≤ Y := by
  have v2 : v^2 ≤ 1 := pow_le_one₀ hv.1 hv.2
  have a : h*v^2 ≤ 1/2 := by nlinarith [sq_nonneg v]
  have b : 0 ≤ h*v^2 := by positivity
  refine ⟨by linarith, by nlinarith, by nlinarith⟩

include hv hv' h0 h1 Y0 hY in
/-- The derivative of Y. -/
lemma Y_deriv_bound : |-(h*v*v')/Y| ≤ S := by
  have b := (Y_bounds hv h0 h1 Y0 hY).2.2
  have S0 : 0 ≤ S := (abs_nonneg _).trans hv'
  rw [abs_div, abs_neg, abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg hv.1, abs_of_pos Y0, div_le_iff₀ Y0]
  calc h*v*|v'| ≤ (1/2)*1*S := mul_le_mul (mul_le_mul h1 hv.2 hv.1 (by norm_num)) hv' (abs_nonneg _) (by norm_num)
    _ ≤ S*Y := by nlinarith

include hp hr hv hp' hr' hv' h0 h1 Y0 hY in
/-- The derivatives of the factors. -/
lemma factor_bounds : |p'*Y+p*(-(h*v*v')/Y)| ≤ 2*S ∧ |r'*Y+r*(-(h*v*v')/Y)| ≤ 2*S := by
  have y := Y_deriv_bound hv hv' h0 h1 Y0 hY
  have b := (Y_bounds hv h0 h1 Y0 hY).2.1
  have S0 : 0 ≤ S := (abs_nonneg _).trans hv'
  have one {q q' : ℝ} (hq : 0 ≤ q ∧ q ≤ 1) (hq' : |q'| ≤ S) : |q'*Y+q*(-(h*v*v')/Y)| ≤ 2*S := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos Y0, abs_of_nonneg hq.1]
    have m1 : (|q'|)*Y ≤ S*1 := mul_le_mul hq' b Y0.le S0
    have m2 : q*|-(h*v*v')/Y| ≤ 1*S := mul_le_mul hq.2 y (abs_nonneg _) zero_le_one
    linarith
  exact ⟨one hp hp', one hr hr'⟩

lemma norm_scale {x M D : ℝ} {z : ℂ} (hx : |x| ≤ M) (hz : ‖z‖ ≤ D) : ‖(x:ℂ)*z‖ ≤ M*D := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul hx hz (norm_nonneg _) ((abs_nonneg _).trans hx)

include hp hr hv hp' hr' hv' h0 h1 Y0 hY in
/-- The change of the traces of degree two. -/
lemma gram_path (two : p^2+r^2 = 1) (two' : p*p'+r*r' = 0) {T a s : ℝ} {g g' : ℂ} (hg : ‖g-T‖ ≤ s)
    (hg' : ‖g-g'‖ ≤ a) :
    ‖(((p'*Y+p*(-(h*v*v')/Y))*(p*Y) : ℝ) : ℂ)*g+(((r'*Y+r*(-(h*v*v')/Y))*(r*Y) : ℝ) : ℂ)*g'
      +((v'*v : ℝ) : ℂ)*((h*T : ℝ) : ℂ)‖ ≤ 2*S*a+S*h*s := by
  have b := (Y_bounds hv h0 h1 Y0 hY).2.1
  have S0 : 0 ≤ S := (abs_nonneg _).trans hv'
  have a0 : 0 ≤ a := (norm_nonneg _).trans hg'
  have e (q q' : ℝ) : (q'*Y+q*(-(h*v*v')/Y))*(q*Y) = q*q'*Y^2-q^2*(h*v*v') := by field_simp; ring
  have z : (((p'*Y+p*(-(h*v*v')/Y))*(p*Y) : ℝ) : ℂ)*g+(((r'*Y+r*(-(h*v*v')/Y))*(r*Y) : ℝ) : ℂ)*g'
      +((v'*v : ℝ) : ℂ)*((h*T : ℝ) : ℂ) = ((-(h*v*v') : ℝ) : ℂ)*(g-T)+((-(r*r'*Y^2-r^2*(h*v*v')) : ℝ) : ℂ)*(g-g') := by
    rw [e, e]
    have t : (p:ℂ)^2+(r:ℂ)^2 = 1 := by exact_mod_cast two
    have t' : (p:ℂ)*p'+(r:ℂ)*r' = 0 := by exact_mod_cast two'
    push_cast
    linear_combination (Y:ℂ)^2*g*t'-(h:ℂ)*v*v'*g*t
  rw [z]
  have n1 : |-(h*v*v')| ≤ S*h := by
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg hv.1]
    calc h*v*|v'| ≤ h*1*S :=
          mul_le_mul (mul_le_mul_of_nonneg_left hv.2 h0) hv' (abs_nonneg _) (by linarith)
      _ = S*h := by ring
  have n2 : |-(r*r'*Y^2-r^2*(h*v*v'))| ≤ 2*S := by
    rw [← e, abs_neg, abs_mul, abs_of_nonneg (mul_nonneg hr.1 Y0.le)]
    calc _ ≤ 2*S*1 := mul_le_mul (factor_bounds hp hr hv hp' hr' hv' h0 h1 Y0 hY).2 (prod_le_one hr.2 Y0.le b)
          (mul_nonneg hr.1 Y0.le) (by linarith)
      _ = _ := by ring
  have := (norm_add_le _ _).trans (add_le_add (norm_scale n1 hg) (norm_scale n2 hg'))
  linarith

include hp hr hv hp' hr' hv' h0 h1 Y0 hY in
/-- The change of the traces of degree four. -/
lemma quart_path (four : p^4+r^4+v^4 = 1) (four' : p^3*p'+r^3*r'+v^3*v' = 0) {a c : ℝ} (hc : 0 ≤ c) {C C' : ℂ}
    (hC : ‖C-c‖ ≤ a) (hC' : ‖C'-c‖ ≤ a) :
    ‖(((p'*Y+p*(-(h*v*v')/Y))*(p*Y)^3 : ℝ) : ℂ)*C+(((r'*Y+r*(-(h*v*v')/Y))*(r*Y)^3 : ℝ) : ℂ)*C'
      +((v'*v^3 : ℝ) : ℂ)*(c:ℂ)‖ ≤ 4*S*a+3*S*h*c := by
  have b := Y_bounds hv h0 h1 Y0 hY
  have f := factor_bounds hp hr hv hp' hr' hv' h0 h1 Y0 hY
  have S0 : 0 ≤ S := (abs_nonneg _).trans hv'
  have a0 : 0 ≤ a := (norm_nonneg _).trans hC
  have e (q q' : ℝ) : (q'*Y+q*(-(h*v*v')/Y))*(q*Y)^3 = q^3*q'*(Y^2)^2-q^4*(h*v*v')*Y^2 := by field_simp; ring
  have main : (p'*Y+p*(-(h*v*v')/Y))*(p*Y)^3+(r'*Y+r*(-(h*v*v')/Y))*(r*Y)^3+v'*v^3
      = v^3*v'*(1-(Y^2)^2)-(1-v^4)*(h*v*v')*Y^2 := by
    rw [e, e]; linear_combination (Y^2)^2*four'-(h*v*v')*Y^2*four
  have z : (((p'*Y+p*(-(h*v*v')/Y))*(p*Y)^3 : ℝ) : ℂ)*C+(((r'*Y+r*(-(h*v*v')/Y))*(r*Y)^3 : ℝ) : ℂ)*C'
      +((v'*v^3 : ℝ) : ℂ)*(c:ℂ) = (((p'*Y+p*(-(h*v*v')/Y))*(p*Y)^3 : ℝ) : ℂ)*(C-c)
      +(((r'*Y+r*(-(h*v*v')/Y))*(r*Y)^3 : ℝ) : ℂ)*(C'-c)+((v^3*v'*(1-(Y^2)^2)-(1-v^4)*(h*v*v')*Y^2 : ℝ) : ℂ)*(c:ℂ) := by
    rw [← main]; push_cast; ring
  have n {q q' : ℝ} (hq : 0 ≤ q ∧ q ≤ 1) (hq' : |q'*Y+q*(-(h*v*v')/Y)| ≤ 2*S) :
      |(q'*Y+q*(-(h*v*v')/Y))*(q*Y)^3| ≤ 2*S := by
    have m : 0 ≤ q*Y := mul_nonneg hq.1 Y0.le
    rw [abs_mul, abs_of_nonneg (pow_nonneg m 3)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ m (prod_le_one hq.2 Y0.le b.2.1))).trans hq'
  have v3 : v^3 ≤ 1 := pow_le_one₀ hv.1 hv.2
  have v2 : v^2 ≤ 1 := pow_le_one₀ hv.1 hv.2
  have v4 : v^4 ≤ 1 := pow_le_one₀ hv.1 hv.2
  have v4' : 0 ≤ v^4 := by positivity
  have hv2 : 0 ≤ h*v^2 := by positivity
  have hv3 : h*v^2 ≤ h := mul_le_of_le_one_right h0 v2
  have y1 : 0 ≤ 1-(Y^2)^2 ∧ 1-(Y^2)^2 ≤ 2*h := by rw [hY]; constructor <;> nlinarith
  have y2 : Y^2 ≤ 1 := by rw [hY]; linarith
  have last : |v^3*v'*(1-(Y^2)^2)-(1-v^4)*(h*v*v')*Y^2| ≤ 3*S*h := by
    refine (abs_sub _ _).trans ?_
    have a1 : |v^3*v'*(1-(Y^2)^2)| ≤ 1*S*(2*h) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hv.1 3), abs_of_nonneg y1.1]
      exact mul_le_mul (mul_le_mul v3 hv' (abs_nonneg _) zero_le_one) y1.2 y1.1 (by linarith)
    have a2 : |(1-v^4)*(h*v*v')*Y^2| ≤ 1*(h*1*S)*1 := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg hv.1, abs_of_nonneg (sq_nonneg Y),
        abs_of_nonneg (by linarith : 0 ≤ 1-v^4)]
      have w : h*v*|v'| ≤ h*1*S := mul_le_mul (mul_le_mul_of_nonneg_left hv.2 h0) hv' (abs_nonneg _) (by linarith)
      have w0 : 0 ≤ h*v*|v'| := mul_nonneg (mul_nonneg h0 hv.1) (abs_nonneg _)
      have S1 : 0 ≤ h*1*S := w0.trans w
      exact mul_le_mul (mul_le_mul (by linarith) w w0 zero_le_one) y2 (sq_nonneg Y) (by linarith)
    linarith
  rw [z]
  have c' : ‖(c:ℂ)‖ ≤ c := by rw [Complex.norm_real, Real.norm_of_nonneg hc]
  have := (norm_add₃_le).trans (add_le_add (add_le_add (norm_scale (n hp f.1) hC) (norm_scale (n hr f.2) hC'))
    (norm_scale last c'))
  linarith

end scalar

/-! ### The derivative of the mean -/

/-- The factor of the two pencils that makes room for the third block. -/
def room (h : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ := √(1-h*v x^2)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The derivative of the mean along the path.** The number e bounds all changes of traces. -/
theorem path_flow_sym {N : Noise} {t₀ : ℝ} {σ : ι → ι} {κ : ι → ℝ} (hN : Symmetry N t₀ σ κ) (hκ : ∀ q, 0 < κ q)
    {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) (hs : HasCompactSupport F) (K : ℕ) {p r v p' r' v' : ℝ → ℝ} {S : ℝ}
    (P : Profile p r v p' r' v' S) : ∃ E : ℝ, 0 ≤ E ∧ ∀ (k m : Type) [Fintype k] [DecidableEq k] [Fintype m]
      [DecidableEq m] (M : ℕ) (A : ι → Matrix m m ℂ) (B : ι → Matrix k k ℂ) (T β g Q a b c h s e : ℝ),
      Closed t₀ σ A → Closed t₀ σ B → (∀ q, IsUnit (A q).det) → (∀ q, IsUnit (B q).det) → 1 ≤ T → 0 < b → 0 ≤ β →
      β ≤ 1 → 0 ≤ Q → 0 ≤ c →
      Small T β g Q A → Small T β g Q B → Small T β g Q (third ι M T b) → M*b^2 = h*T → M*b^4 = c → 0 ≤ h → h ≤ 1/2 →
      (∀ q q', ‖gramT T A q q'-T‖ ≤ s) → (∀ q q', ‖gramT T A q q'-gramT T B q q'‖ ≤ a) →
      (∀ q₁ q₂ q₃ q₄, ‖quartT T A q₁ q₂ q₃ q₄-c‖ ≤ a) → (∀ q₁ q₂ q₃ q₄, ‖quartT T B q₁ q₂ q₃ q₄-c‖ ≤ a) →
      2*S*a+S*h*s ≤ e/2 → 4*S*a+3*S*h*c ≤ e/2 → 3*(2*S)*(2*Q*β) ≤ e → 3*(2*S)*(T*(β^(K-1)*√(2*g))) ≤ e → 0 < K →
      |pencilMean N κ F T A-pencilMean N κ F T B| ≤ E*e := by
  obtain ⟨E, E0, hE⟩ := blocks_flow_sym hN hκ hF hs K
  refine ⟨E, E0, fun k m _ _ _ _ M A B T β g Q a b c h s e kA kB uA uB hT b0 β0 β1 Q0 c0 sA sB sC two four h0 h1 hg hg'
    hC hC' e2 e4 el er hK => ?_⟩
  have T0 : 0 < T := one_pos.trans_le hT
  have le1 (x) : p x^2 ≤ 1 ∧ r x^2 ≤ 1 := ⟨by nlinarith [P.two x, sq_nonneg (r x)], by
    nlinarith [P.two x, sq_nonneg (p x)]⟩
  have v1 (x) : v x^2 ≤ 1 := by
    nlinarith [P.four x, sq_nonneg (p x^2), sq_nonneg (r x^2), sq_nonneg (v x^2-1)]
  have inner (x) : 0 < 1-h*v x^2 := by nlinarith [v1 x, sq_nonneg (v x)]
  have Y0 (x) : 0 < room h v x := Real.sqrt_pos.2 (inner x)
  have hY (x) : room h v x^2 = 1-h*v x^2 := Real.sq_sqrt (inner x).le
  have dY (x) : HasDerivAt (room h v) (-(h*v x*v' x)/room h v x) x := by
    have d := ((((P.dv x).fun_pow 2).const_mul h).const_sub 1).sqrt (inner x).ne'
    refine d.congr_deriv ?_
    have := (Y0 x).ne'
    unfold room at this ⊢
    field_simp; simp; ring
  have cont (x) : ContinuousAt (room h v) x := (dY x).continuousAt
  have Ye {x} (hx : v x = 0) : room h v x = 1 := by simp [room, hx]
  have ev0 : ∀ᶠ x in nhdsWithin (0:ℝ) (Set.Ioi 0), x ∈ Set.Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have ev1 : ∀ᶠ x in nhdsWithin (1:ℝ) (Set.Iio 1), x ∈ Set.Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT one_pos
  have lim {f : ℝ → ℝ} {x y : ℝ} {s : Set ℝ} (hf : ContinuousAt f x) (e : f x = y) :
      Filter.Tendsto f (nhdsWithin x s) (nhds y) := e ▸ hf.tendsto.mono_left nhdsWithin_le_nhds
  have cp (x) : ContinuousAt (fun y => p y*room h v y) x := (P.dp x).continuousAt.mul (cont x)
  have cr (x) : ContinuousAt (fun y => r y*room h v y) x := (P.dr x).continuousAt.mul (cont x)
  have uC := third_unit (ι := ι) (M := M) T0 b0
  refine ends_close
    (first_end A B (third ι M T b) hκ hF.continuous hs T uB uC (lim (cp 0) (by simp [P.start.1, Ye P.start.2.2]))
      (lim (cr 0) (by simp [P.start.2.1])) (lim (P.dv 0).continuousAt P.start.2.2)
      (ev0.mono fun x hx => mul_pos (P.pos x hx).2.1 (Y0 x)) (ev0.mono fun x hx => (P.pos x hx).2.2))
    (second_end A B (third ι M T b) hκ hF.continuous hs T uA uC (lim (cr 1) (by simp [P.stop.2.1, Ye P.stop.2.2]))
      (lim (cp 1) (by simp [P.stop.1])) (lim (P.dv 1).continuousAt P.stop.2.2)
      (ev1.mono fun x hx => mul_pos (P.pos x hx).1 (Y0 x)) (ev1.mono fun x hx => (P.pos x hx).2.2))
    fun x hx => ?_
  obtain ⟨p0, r0, v0⟩ := P.pos x hx
  obtain ⟨bp, br, bv⟩ := P.bound x hx
  have p1 : p x ≤ 1 := (sq_le_one_iff₀ p0.le).1 (le1 x).1
  have r1 : r x ≤ 1 := (sq_le_one_iff₀ r0.le).1 (le1 x).2
  have w1 : v x ≤ 1 := (sq_le_one_iff₀ v0.le).1 (v1 x)
  have S0 : 0 ≤ S := (abs_nonneg _).trans bv
  have y := (Y_bounds ⟨v0.le, w1⟩ h0 h1 (Y0 x) (hY x)).2.1
  have f := factor_bounds ⟨p0.le, p1⟩ ⟨r0.le, r1⟩ ⟨v0.le, w1⟩ bp br bv h0 h1 (Y0 x) (hY x)
  refine hE k m (Fin M) A B (third ι M T b) T β g Q (2*S) e x (fun y => p y*room h v y) (fun y => r y*room h v y) v
    _ _ _ kA kB (third_closed t₀ σ M T b) uA uB uC hT sA sB sC β0 β1 Q0
    ((P.dp x).mul (dY x)) ((P.dr x).mul (dY x)) (P.dv x)
    ⟨mul_pos p0 (Y0 x), prod_le_one p1 (Y0 x).le y⟩ ⟨mul_pos r0 (Y0 x), prod_le_one r1 (Y0 x).le y⟩ ⟨v0, w1⟩ f.1 f.2
    (by linarith) (fun q q' => ?_) (fun q₁ q₂ q₃ q₄ => ?_) el er hK
  · rw [third_gram T0 b0, two]
    exact (gram_path ⟨p0.le, p1⟩ ⟨r0.le, r1⟩ ⟨v0.le, w1⟩ bp br bv h0 h1 (Y0 x) (hY x) (P.two x) (P.two' x) (hg q q')
      (hg' q q')).trans e2
  · rw [third_quart T0 b0, four]
    exact (quart_path ⟨p0.le, p1⟩ ⟨r0.le, r1⟩ ⟨v0.le, w1⟩ bp br bv h0 h1 (Y0 x) (hY x) (P.four x) (P.four' x) c0
      (hC q₁ q₂ q₃ q₄) (hC' q₁ q₂ q₃ q₄)).trans e4

/-- The derivative of the mean along the path, for circular noise. -/
theorem path_flow {N : Noise} (hN : ∑ a, N.e a^2 = 0) {κ : ι → ℝ} (hκ : ∀ q, 0 < κ q) {F : (ι → ℝ) → ℝ}
    (hF : ContDiff ℝ ∞ F) (hs : HasCompactSupport F) (K : ℕ) {p r v p' r' v' : ℝ → ℝ} {S : ℝ}
    (P : Profile p r v p' r' v' S) : ∃ E : ℝ, 0 ≤ E ∧ ∀ (k m : Type) [Fintype k] [DecidableEq k] [Fintype m]
      [DecidableEq m] (M : ℕ) (A : ι → Matrix m m ℂ) (B : ι → Matrix k k ℂ) (T β g Q a b c h s e : ℝ),
      (∀ q, IsUnit (A q).det) → (∀ q, IsUnit (B q).det) → 1 ≤ T → 0 < b → 0 ≤ β → β ≤ 1 → 0 ≤ Q → 0 ≤ c →
      Small T β g Q A → Small T β g Q B → Small T β g Q (third ι M T b) → M*b^2 = h*T → M*b^4 = c → 0 ≤ h → h ≤ 1/2 →
      (∀ q q', ‖gramT T A q q'-T‖ ≤ s) → (∀ q q', ‖gramT T A q q'-gramT T B q q'‖ ≤ a) →
      (∀ q₁ q₂ q₃ q₄, ‖quartT T A q₁ q₂ q₃ q₄-c‖ ≤ a) → (∀ q₁ q₂ q₃ q₄, ‖quartT T B q₁ q₂ q₃ q₄-c‖ ≤ a) →
      2*S*a+S*h*s ≤ e/2 → 4*S*a+3*S*h*c ≤ e/2 → 3*(2*S)*(2*Q*β) ≤ e → 3*(2*S)*(T*(β^(K-1)*√(2*g))) ≤ e → 0 < K →
      |pencilMean N κ F T A-pencilMean N κ F T B| ≤ E*e :=
  (path_flow_sym (.circular hN κ) hκ hF hs K P).imp fun _ h => ⟨h.1, fun k m _ _ _ _ M A B T β g Q a b c h' s e =>
    h.2 k m M A B T β g Q a b c h' s e (closed_zero _ _) (closed_zero _ _)⟩

end SparseEdge.Pencil
