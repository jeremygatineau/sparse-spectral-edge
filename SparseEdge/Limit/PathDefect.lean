module

public import SparseEdge.Limit.PathCapped

@[expose] public section


/-! # The cubic defect at the observed trace

We retain the exact Bernoulli variance and shift in the linear term.
Both the additive correction and the correction to the linear coefficient
are compared to the full retained polynomial. -/
open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section
namespace SparseEdge.Limit.PathPolynomial
open MicroLaw MicroLaw.Drift MicroLaw.Closing MicroLaw.Rate Walks Walks.PathPolynomial
open Green.Micro (Subpower sp_const sp_log bitVar)

variable {Γ : Type} {d : ℝ≥0} {z : Γ → ℕ → ℂ} {o : Γ → ℕ → ℝ} {O θ ε : ℝ}

def V (d θ : ℝ) (z : Γ → ℕ → ℂ) (n : ℕ) (α : Γ × Fin 3) (w : Sample n) :=
  matrixTest (tiltedQ d (power θ n) (z α.1 n) w) (scale n) (power θ n) (α.2+1)

def m (d θ : ℝ) (z : Γ → ℕ → ℂ) (n : ℕ) (α : Γ × Fin 3) (w : Sample n) :=
  ratio (power θ n) (V d θ z n α w)

def omega (d : ℝ≥0) (θ : ℝ) (z : Γ → ℕ → ℂ) (n : ℕ) (α : Γ × Fin 3) :=
  1-n*bitVar d (tilt d (power θ n) n)/‖z α.1 n‖^2

def scaledN (d : ℝ≥0) (θ : ℝ) (z : Γ → ℕ → ℂ) (n : ℕ) (α : Γ × Fin 3) (w : Sample n) :=
  power θ n - √n*omega d θ z n α*m d θ z n α w -
    (d/((d:ℝ)-1)*(α.2+1))*m d θ z n α w^3

/-- The expression really is the physical cubic divided by ν³√k, with
the mean per vertex evaluated on the tilted matrix. -/
theorem physical_units {n : ℕ} (hn : 0 < n) (α : Γ × Fin 3) (w : Sample n) (Z : ℝ) :
    let k := (α.2:ℝ)+1
    let ν := (n:ℝ)^(-(1/4):ℝ)
    let η := √k*power θ n*ν^3
    let b := Resolvent.reg η (tiltedQ d (power θ n) (z α.1 n) w)/(n*η)
    b = ν*√k*m d θ z n α w ∧
    (η-(omega d θ z n α-ν^2*Z)*b-(d/((d:ℝ)-1))*b^3)/(ν^3*√k) =
      scaledN d θ z n α w + m d θ z n α w*Z := by
  intro k ν η b
  have np : 0 < (n:ℝ) := by positivity
  have p : 0 < ν := by unfold ν; positivity
  have t := power_pos θ n
  have kp : 0 < k := by unfold k; positivity
  have r := Real.sqrt_pos.mpr kp
  have s : (n:ℝ) = 1/ν^4 := by unfold ν; scale
  have e : √n = 1/ν^2 := by unfold ν; scale
  have y : m d θ z n α w = Resolvent.reg η (tiltedQ d (power θ n) (z α.1 n) w)/(k*power θ n) := by
    unfold m V
    rw [show scale n = ν^3 from ite_eq_right hn.ne']
    exact ratio_reg _ (by positivity) t kp
  have eq : b = ν*√k*m d θ z n α w := by
    rw [y]
    unfold b η
    rw [s]
    field_simp
    rw [Real.sq_sqrt kp.le]; ring
  refine ⟨eq, ?_⟩
  rw [eq,scaledN,e]
  change (√k*power θ n*ν^3-_-_)/_ = _ - _ - (d/((d:ℝ)-1)*k)*_ + _
  field_simp
  ring_nf
  rw [Real.sq_sqrt kp.le]; ring

lemma power_four (θ8 : θ ≤ 1/8) : ∀ᶠ n : ℕ in atTop, (power θ n)^4 ≤ √n := by
  filter_upwards [power_slow θ8,eventually_gt_atTop 0] with n h hn
  exact (pow_le_pow_left₀ (power_pos _ _).le h 4).trans_eq (by scale)

private lemma drift_err {R T v a : ℝ} (t : 2 ≤ T) (r : T^4 ≤ R)
    (ha : |a| ≤ T) (hv : |v-(1-T/R)| ≤ (T^2+2*T)/R^2) :
    |R*(1-v/(1+a/R))-(T+a)| ≤ 8/T := by
  have tp : 0 < T := by linarith
  have rp : 0 < R := by linarith [pow_pos tp 4]
  have r2 : 2*T ≤ R := by scale
  have q : 1/2 ≤ 1+a/R := by
    have : -1/2 ≤ a/R := (le_div_iff₀ rp).mpr (by linarith [(abs_le.mp ha).1])
    linarith
  have qp : 0 < 1+a/R := by linarith
  have e : R*(1-v/(1+a/R))-(T+a) = (-(R*(v-(1-T/R)))-(T+a)*(a/R))/(1+a/R) := by
    rw [eq_div_iff qp.ne', sub_mul, mul_assoc, sub_mul, div_mul_cancel₀ _ qp.ne']
    field_simp; ring
  rw [e,abs_div,abs_of_pos qp,div_le_iff₀ qp]
  have a1 : |T+a| ≤ 2*T := (abs_add_le _ _).trans (by rw [abs_of_pos tp]; linarith)
  have a2 : |a/R| ≤ T/R := by rw [abs_div,abs_of_pos rp]; gcongr
  refine (abs_sub _ _).trans ((add_le_add ((abs_neg _).trans_le (Size.mul (abs_of_pos rp).le hv))
    (Size.mul a1 a2)).trans ?_)
  have h : R*((T^2+2*T)/R^2) + 2*T*(T/R) ≤ 8/T*(1/2) := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right t (show 0 ≤ T^3 by positivity),
      mul_le_mul_of_nonneg_right t (show 0 ≤ T^2 by positivity)]
  exact h.trans (by gcongr)

lemma omega_error (hd : 1 < (d:ℝ)) (ho : ∀ i n, |o i n| ≤ O)
    (rad : ∀ᶠ n : ℕ in atTop, ∀ i, ‖z i n‖^2 = 1+o i n/√n)
    (θ0 : 0 < θ) (θ8 : θ ≤ 1/8) :
    ∀ᶠ n : ℕ in atTop, ∀ α : Γ × Fin 3,
      |√n*omega d θ z n α-(power θ n+o α.1 n)| ≤ 8/power θ n := by
  apply Signed.ev_succ
  have sub := tendsto_add_atTop_nat 1
  filter_upwards [sub.eventually rad,sub.eventually (power_four θ8),
    sub.eventually ((power_large θ0).eventually_ge_atTop (2+d+|O|)),
    sub.eventually (tendsto_natCast_atTop_atTop.eventually_ge_atTop (d:ℝ))]
    with n r e t hn α
  have p := power_pos θ (n+1)
  have h : (d:ℝ) ≤ size n := hn
  obtain ⟨_,_,a,_⟩ := TraceLaw.coeffs hd h p.le
  unfold omega
  rw [r]
  refine drift_err (by linarith [d.2, abs_nonneg O]) e ((ho _ _).trans (by linarith [le_abs_self O,d.2])) ?_
  rw [Real.sq_sqrt (by positivity)]
  refine a.trans (div_le_div_of_nonneg_right ?_ (size_pos n).le)
  linarith [abs_nonneg O]

private lemma near_defect {T L U V a b W : ℝ} (hL : 1 ≤ L) (hT : 3*L ≤ T)
    (u : U = V+a+b) (hu : |U| ≤ L) (ha : |a| ≤ L) (hb : |b| ≤ L) (hw : |W-(T+a)| ≤ 8/T) :
    |(T-W*ratio T V-b*ratio T V^3)+U| ≤ 100*L^2/T ∧
    |ratio T V-1| ≤ 3*L/T := by
  have t : 0 < T := by linarith
  have vv : |V| ≤ 3*L := by rw [abs_le]; constructor <;> linarith [abs_le.mp hu,abs_le.mp ha,abs_le.mp hb]
  have q : |ratio T V-1| ≤ 3*L/T := by
    rw [ratio,add_sub_cancel_left,abs_div,abs_of_pos t]; gcongr
  have m1 : |ratio T V| ≤ 4 := by
    have : 3*L/T ≤ 1 := (div_le_one t).mpr hT
    rw [abs_le]; constructor <;> linarith [abs_le.mp q]
  refine ⟨?_,q⟩
  rw [u,show T-W*ratio T V-b*ratio T V^3+(V+a+b) =
    (cubic T a b V+(V+a+b))-(W-(T+a))*ratio T V by unfold cubic; ring]
  refine (abs_sub _ _).trans ((add_le_add (cubic_error_bound t a b m1) (Size.mul hw m1)).trans ?_)
  calc _ ≤ (L+21*L)*(3*L/T)+8/T*4 := by gcongr
    _ ≤ _ := by field_simp; nlinarith

lemma capped_nonneg (u : ℝ) : 0 ≤ capped u := le_min zero_le_one (sq_nonneg _)

private lemma defect_point {U N Z c L e f : ℝ}
    (good : |U| ≤ L → |N+U| ≤ e ∧ |c-1| ≤ f) :
    capped (N+c*Z) ≤ outside L U + 3*capped (U-Z) + 3*e^2 + 3*f^2*Z^2 := by
  have p := capped_nonneg (U-Z)
  unfold outside
  split
  · exact (min_le_left _ _).trans (by linarith [sq_nonneg e, mul_nonneg (sq_nonneg f) (sq_nonneg Z)])
  · rename_i h
    obtain ⟨q,r⟩ := good (not_lt.mp h)
    rcases le_total ((U-Z)^2) 1 with a|a
    · rw [show capped (U-Z) = _ from min_eq_right a]
      refine (min_le_right _ _).trans ?_
      have u : (N+U)^2 ≤ e^2 := (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) q 2)
      have v : ((c-1)*Z)^2 ≤ f^2*Z^2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right ((sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) r 2)) (sq_nonneg _)
      linarith only [u,v,sq_nonneg ((N+U)+(U-Z)),sq_nonneg ((N+U)-(c-1)*Z),sq_nonneg ((U-Z)+(c-1)*Z)]
    · rw [show capped (U-Z) = _ from min_eq_left a]
      exact (min_le_left _ _).trans (by linarith [sq_nonneg e, mul_nonneg (sq_nonneg f) (sq_nonneg Z)])

variable [Fintype Γ] [DecidableEq Γ]
  (hd : 1 < (d:ℝ)) (ho : ∀ i n, |o i n| ≤ O)
  (rad : ∀ᶠ n : ℕ in atTop, ∀ i, ‖z i n‖^2 = 1+o i n/√n)
  (θ8 : θ ≤ 1/8) (e0 : 0 < ε) (eθ : ε ≤ θ)
include hd ho rad θ8 e0 eθ

/-- First moments of the trace displacements on the cutoff, including
the auxiliary widths used by the Schur calculation. -/
theorem polynomial_first :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ α : Idx Γ,
      (∫ w, cutoff d (power θ) scale z n w*|(sampleAt d (power θ) scale z n w).1 α|
        ∂tiltedLaw d (power θ) n) ≤ C*(n:ℝ)^ε := by
  obtain ⟨K,k1,hK⟩ := cut_tame (Idx Γ)
  let B := (d:ℝ)/(d-1)*3
  let I : ℝ := Fintype.card (Idx Γ)
  refine ⟨1+4*|O|+64*|B|+12*K*(1+I),?_⟩
  filter_upwards [sparse_power hd ho rad θ8 e0 eθ] with n s α
  obtain ⟨Om,i⟩ := s.identity
  let x := sampleAt d (power θ) scale z n
  have box (w) (hw : cut (power θ n) (x w) ≠ 0) : |ratio (power θ n) ((x w).1 α)| ≤ 4 := by
    have := cut_box hw α
    rw [abs_of_nonneg (by linarith)]; exact this.2
  have a := first_moment _ (fun w => cut_mem _ _) box (power_pos _ _) (i.sign (hK _ (power_one _ _)).1 α)
  have u : |(d:ℝ)/(d-1)*wd α| ≤ |B| := by
    unfold B
    rw [abs_mul,abs_mul,abs_of_pos (wd_bound α).1,abs_of_pos (by norm_num : (0:ℝ)<3)]
    exact mul_le_mul_of_nonneg_left (wd_bound α).2 (abs_nonneg _)
  have v : |o α.1 n| ≤ |O| := (ho _ _).trans (le_abs_self _)
  have b : (1+4*|O|+64*|B|)*1 ≤ (1+4*|O|+64*|B|)*(n:ℝ)^ε :=
    mul_le_mul_of_nonneg_left s.crude (by positivity)
  have e : 12*K*((n:ℝ)^ε/power θ n+I*(n:ℝ)^ε) ≤ 12*K*((n:ℝ)^ε+I*(n:ℝ)^ε) := by
    gcongr; exact s.small.2.trans s.crude
  refine a.trans ?_
  unfold I at *
  linarith

/-- Both defect comparisons, at the exact linear coefficient ω. The
second is the defect with ω replaced by ω - ν²Z. -/
theorem polynomial_defect :
    ∀ᶠ n : ℕ in atTop, ∀ α : Γ × Fin 3,
    (∫ w, capped (scaledN d θ z n α w + retainedZ d θ n w) ∂tiltedLaw d (power θ) n) ≤
      (n:ℝ)^ε/power θ n ∧
    (∫ w, capped (scaledN d θ z n α w + m d θ z n α w*retainedZ d θ n w) ∂tiltedLaw d (power θ) n) ≤
      (n:ℝ)^ε/power θ n := by
  cases isEmpty_or_nonempty Γ with
  | inl h => exact .of_forall fun _ α => (h.false α.1).elim
  | inr h =>
    have a0 : 0 < ε/2 := by positivity
    have aθ : ε/2 ≤ θ := by linarith
    have t0 := e0.trans_le eθ
    let v := 1/((d:ℝ)-1)
    let c := (d:ℝ)/(d-1)
    have v0 : 0 < v := div_pos one_pos (by linarith)
    have c0 : 0 < c := div_pos (by linarith) (by linarith)
    let D (n : ℕ) := 4+3*(100*(log n)^2)^2+3*(3*log n)^2*v
    have sp : Subpower D := ((sp_const 4).add ((sp_const 3).mul (((sp_const 100).mul (sp_log.pow 2)).pow 2))).add
      (((sp_const 3).mul (((sp_const 3).mul sp_log).pow 2)).mul (sp_const v))
    filter_upwards [polynomial_capped hd ho rad θ8 a0 aθ, outside_bound hd ho rad θ8 a0 aθ,
      omega_error hd ho rad t0 θ8, loss_rate sp e0 θ, ((sp_const 3).mul sp_log).eventually_le t0,
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1+|O|+3*c),
      eventually_gt_atTop 0] with n cap tail drift rate slow l hn α
    let L := log n
    let T := power θ n
    let P := tiltedLaw d (power θ) n
    let R := (n:ℝ)^(ε/2)/T
    let Z := retainedZ d θ n
    let U := coordU d θ z o n α
    let N := scaledN d θ z n α
    change 1+|O|+3*c ≤ L at l
    have p : 0 < T := power_pos _ _
    have l1 : 1 ≤ L := by linarith [abs_nonneg O]
    have t : 3*L ≤ T := slow.trans (le_max_right _ _)
    have a : |o α.1 n| ≤ L := by linarith [ho α.1 n,le_abs_self O]
    have b : |c*((α.2:ℝ)+1)| ≤ L := by
      have e : (α.2:ℝ)+1 ≤ 3 := by have := α.2.isLt; exact_mod_cast (show α.2.val+1 ≤ 3 by omega)
      rw [abs_of_pos (by positivity)]
      linarith [mul_le_mul_of_nonneg_left e c0.le,abs_nonneg O]
    have near (w) (u : |U w| ≤ L) : |N w+U w| ≤ 100*L^2/T ∧ |m d θ z n α w-1| ≤ 3*L/T :=
      near_defect l1 t (V := V d θ z n α w) rfl u a b (drift α)
    have y : (∫ w, Z w^2 ∂P) ≤ v := PathCoupling.tilted_second hd p.le n
    have q : 1/T^2 ≤ R := by
      have t1 : 1 ≤ T := power_one _ _
      refine (one_div_le_one_div_of_le p (by nlinarith : T ≤ T^2)).trans ?_
      exact div_le_div_of_nonneg_right (Real.one_le_rpow (by exact_mod_cast hn) a0.le) p.le
    have e (f : Sample n → ℝ) (hf : ∀ w, |U w| ≤ L → |f w-1| ≤ 3*L/T) :
        (∫ w, capped (N w+f w*Z w) ∂P) ≤ (n:ℝ)^ε/T := by
      refine le_trans ?_ rate
      have r (w) := defect_point (N := N w) (U := U w) (Z := Z w) (c := f w) fun h => ⟨(near w h).1,hf w h⟩
      integrate r
      have i : ∫ w, outside L (U w) ∂P ≤ R := tail α
      have j : ∫ w, capped (U w-Z w) ∂P ≤ R := cap α
      grw [i,j,y]
      change _ ≤ (4+3*(100*L^2)^2+3*(3*L)^2*v)*R
      rw [div_pow, div_pow]
      simp only [div_eq_mul_inv] at q ⊢
      linarith only [mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ 3*(100*L^2)^2+3*(3*L)^2*v)]
    exact ⟨by simpa only [one_mul] using e (fun _ => 1) (fun _ _ => by rw [sub_self,abs_zero]; positivity),
      e _ (fun w h => (near w h).2)⟩

end SparseEdge.Limit.PathPolynomial
