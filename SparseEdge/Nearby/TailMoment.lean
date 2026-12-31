module

public import SparseEdge.Balance.Budgets
public import SparseEdge.Nearby.TailStage
public import SparseEdge.Nearby.TailSum
public import SparseEdge.Rows.DirectionRate
public import SparseEdge.TraceLaw.Count

@[expose] public section


/-! # From the trace of the minor to the normalized count

`TailStage` bounds the probability of a large trace of the centered minor. Here this becomes a bound for the second moment
of the normalized count `Y = R(κ)/κ` (`level`) of the matrices themselves (`both`).

* Centering and one vertex change the count by at most two, so they change `Y` by at most two (`trace_near`).
* A matrix is *tame* (`Tame`) if its trace at the width `u = n^(-9/16-α)` is at most `K₂ u^(1/3)`. Since `v b(v)` increases
  with the width `v`, its trace at the width `κ n^(-3/4)` is then at most `n^(-α)` (`tame_small`).
* The sum of `4^k y² P(Y ≥ 2^k y)` over `k` gives the second moment (`transfer`). -/
noncomputable section
open MeasureTheory Matrix Finset Filter Topology Real
open scoped NNReal
namespace SparseEdge.Nearby.Tail
open MicroLaw Resolvent TraceLaw
open MicroLaw.Replace.Direction (minorQ)
open MicroLaw.Signed MicroLaw.Signed.NoisyClose MicroLaw.Drift Green Green.Micro SingularValues
variable {d : ℝ≥0}

/-- The normalized count `Y = R(κ)/κ` of the matrix `Q/a`, `a = n^(-3/4)`. -/
def level (n : ℕ) (κ : ℝ) {k : ℕ} (Q : Matrix (Fin k) (Fin k) ℂ) : ℝ := reg κ (((Closing.scale n : ℝ) : ℂ)⁻¹ • Q)/κ

/-- The trace per vertex at the width `u = n^(-9/16-α)` is at most `K₂ u^(1/3)`. -/
def Tame (α K₂ : ℝ) (n : ℕ) {k : ℕ} (Q : Matrix (Fin k) (Fin k) ℂ) : Prop :=
  normTrace n ((n:ℝ)^(-(9/16)-α)) Q ≤ K₂*((n:ℝ)^(-(9/16)-α))^(1/3:ℝ)

/-- The shift `z_w = z+w/√n`. -/
def shiftAt (z w : ℂ) (n : ℕ) : ℂ := z+w/((√n : ℝ) : ℂ)

/-- The normalized count in terms of the trace per vertex, `b(κa) = n^(-1/4) Y`. -/
lemma level_eq (n : ℕ) {κ : ℝ} (hκ : 0 < κ) {k : ℕ} (Q : Matrix (Fin k) (Fin k) ℂ) :
    normTrace (size n) (κ*(size n^(-(1/4):ℝ))^3) Q = size n^(-(1/4):ℝ)*level (n+1) κ Q := by
  have np := size_pos n
  obtain ⟨ν,hν⟩ : ∃ ν, ν = size n^(-(1/4):ℝ) := ⟨_,rfl⟩
  have νp : 0 < ν := by rw [hν]; positivity
  have a : Closing.scale (n+1) = ν^3 := by rw [Closing.scale,ite_eq_right n.succ_ne_zero,hν]; rfl
  have e := (scale_res hκ (((ν^3 : ℝ) : ℂ)⁻¹ • Q) (pow_pos νp 3)).2
  rw [smul_smul,mul_inv_cancel₀ (by exact_mod_cast (pow_pos νp 3).ne'),one_smul,mul_comm] at e
  rw [normTrace,level,a,← hν,e,show size n = 1/ν^4 by rw [hν]; scale []]
  field_simp

/-- The nearby shifts lie in the critical window. -/
lemma shift_window {z w : ℂ} (hz : ‖z‖ = 1) {ρ s : ℝ} (hw : ‖w‖ ≤ ρ) {n : ℕ} (hs : s ∈ Set.Icc 0 (size n^(1/8:ℝ))) :
    Window n ((2+ρ)*ρ) s (shiftAt z w (n+1)) := by
  refine ⟨hs,?_⟩
  have n1 : 1 ≤ √(size n) := one_le_sqrt.2 (one_le_size n)
  have ρ0 := (norm_nonneg w).trans hw
  have x : ‖w/((√(size n) : ℝ) : ℂ)‖ ≤ ρ/√(size n) := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (by positivity)]; gcongr
  have x' : ρ/√(size n) ≤ ρ := div_le_self ρ0 n1
  have t := abs_norm_sub_norm_le (shiftAt z w (n+1)) z
  rw [shiftAt,add_sub_cancel_left,hz] at t
  change |‖z+w/((√(size n) : ℝ) : ℂ)‖-1| ≤ ‖w/((√(size n) : ℝ) : ℂ)‖ at t
  have top := norm_add_le z (w/((√(size n) : ℝ) : ℂ))
  change |‖z+w/((√(size n) : ℝ) : ℂ)‖^2-1| ≤ _
  set v := ‖z+w/((√(size n) : ℝ) : ℂ)‖
  have v0 : 0 ≤ v := norm_nonneg _
  rw [show v^2-1 = (v+1)*(v-1) by ring,mul_div_assoc]
  exact Size.mul (by rw [abs_of_nonneg (by linarith)]; linarith) (t.trans x)

/-- The trace of a tame matrix at the width `κ a` is small, since `v b(v)` increases with `v`. -/
lemma tame_small {α K₂ : ℝ} (α0 : 0 < α) (α1 : α ≤ 1/20) : ∀ᶠ n : ℕ in atTop, ∀ κ, 1 ≤ κ → κ ≤ size n^(1/8:ℝ) →
    ∀ (k : ℕ) (Q : Matrix (Fin k) (Fin k) ℂ), Tame α K₂ (n+1) Q →
      size n^(-(1/4):ℝ)*level (n+1) κ Q+2*size n^(-(1/4):ℝ) ≤ size n^(-α) := by
  filter_upwards [size_large (by positivity : 0 < α/3) (2*|K₂|),size_large (by norm_num : (0:ℝ) < 1/5) 4]
    with n big b4 κ κ1 κ2 k Q tame
  have np := size_pos n
  have n1 := one_le_size n
  have κ0 : 0 < κ := by linarith
  have tame : normTrace (size n) (size n^(-(9/16)-α)) Q ≤ K₂*(size n^(-(9/16)-α))^(1/3:ℝ) := tame
  obtain ⟨ν,hν⟩ : ∃ ν, ν = size n^(-(1/4):ℝ) := ⟨_,rfl⟩
  have νp : 0 < ν := by rw [hν]; positivity
  obtain ⟨u,hu⟩ : ∃ u, u = size n^(-(9/16)-α) := ⟨_,rfl⟩
  have up : 0 < u := by rw [hu]; positivity
  have ηp : 0 < κ*ν^3 := by positivity
  have small : 2*ν ≤ size n^(-α)/2 := by
    have : size n^(-(1/20):ℝ) ≤ size n^(-α) := rpow_le_rpow_of_exponent_le n1 (by linarith)
    refine le_trans ?_ (div_le_div_of_nonneg_right this two_pos.le)
    rw [hν]; scale [b4,n1]
  have η1 : κ*ν^3 ≤ u := by
    have : size n^(-(5/8):ℝ) ≤ u := by rw [hu]; exact rpow_le_rpow_of_exponent_le n1 (by linarith)
    refine le_trans ?_ this
    rw [hν]; scale [κ1,κ2,n1]
  have mono := reg_mono ηp η1 Q
  rw [reg_normTrace ηp _ np,reg_normTrace up _ np] at mono
  have mono := le_of_mul_le_mul_left mono np
  rw [hu] at mono
  rw [← level_eq n κ0]
  rw [← hν]
  have key : normTrace (size n) (κ*ν^3) Q ≤ size n^(-α)/2 := by
    refine le_of_mul_le_mul_left (mono.trans ?_) ηp
    have e : size n^(-(9/16)-α)*(size n^(-(9/16)-α))^(1/3:ℝ) = size n^(-(3/4):ℝ)*size n^(-(α+α/3)) := by
      rw [← rpow_mul np.le,← rpow_add np,← rpow_add np]; congr 1; ring
    have e' : size n^(-(α+α/3)) = size n^(-α)/size n^(α/3) := by rw [← rpow_sub np]; congr 1; ring
    calc _ ≤ size n^(-(9/16)-α)*(|K₂| *(size n^(-(9/16)-α))^(1/3:ℝ)) := by
          gcongr; exact tame.trans (by gcongr; exact le_abs_self _)
      _ = size n^(-(3/4):ℝ)*size n^(-α)*(|K₂|/size n^(α/3)) := by
          rw [mul_left_comm,e,e']; ring
      _ ≤ size n^(-(3/4):ℝ)*size n^(-α)*(1/2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
      _ = 1*size n^(-(3/4):ℝ)*(size n^(-α)/2) := by ring
      _ ≤ κ*size n^(-(3/4):ℝ)*(size n^(-α)/2) := by gcongr
      _ = _ := by rw [hν,show (size n^(-(1/4):ℝ))^3 = size n^(-(3/4):ℝ) by scale []]
  linarith

section finite
variable {Ω : Type*} [MeasurableSpace Ω] [Finite Ω] [MeasurableSingletonClass Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- From the tail of the trace `B` of the minor to the second moment of the count `Y`. -/
lemma transfer {Y B : Ω → ℝ} {V : Set Ω} {ν τ C y₀ ε N : ℝ} (hν : 0 < ν) (C0 : 0 ≤ C)
    (near : ∀ x, |ν*Y x-B x| ≤ 2*ν) (small : ∀ x ∈ V, ν*Y x+2*ν ≤ τ) (τN : τ ≤ ν*N) (m : ℕ) (hm : N ≤ 2^m)
    (tail : ∀ y, y₀ ≤ y → P.real {x | y*ν ≤ B x ∧ B x ≤ τ} ≤ C/y^3+ε/y^2) {y : ℝ} (hy : 4+2*|y₀| ≤ y) :
    ∫ x in {x | y < Y x ∧ x ∈ V}, 1+Y x^2 ∂P ≤ 128*C/y+32*(m+1)*ε := by
  have y4 : 4 ≤ y := by linarith [abs_nonneg y₀]
  refine (second_moment (P := P) (Y := Y) (V := V) (A := 8*C) (ε := 4*ε) (by linarith) (by positivity) m (fun x hx => ?_)
    fun k => ?_).trans_eq (by ring)
  · have : ν*Y x ≤ ν*N := by linarith [small x hx]
    exact (le_of_mul_le_mul_left this hν).trans (hm.trans (le_mul_of_one_le_right (by positivity) (by linarith)))
  · set v := 2^k*y with hv
    have v1 : y ≤ v := le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num))
    have v0 : 0 < v := by linarith
    refine (measureReal_mono fun x hx => ?_).trans ((tail (v/2) (by linarith [le_abs_self y₀])).trans_eq ?_)
    · have n := abs_le.1 (near x)
      have := mul_le_mul_of_nonneg_left hx.1 hν.le
      have : 4*ν ≤ v*ν := by gcongr; linarith
      exact ⟨by linarith,by linarith [small x hx.2]⟩
    · field_simp; ring

/-- A bound for the tail bounds the second moment. -/
lemma moment {Y : Ω → ℝ} {V : Set Ω} {A y : ℝ} (hy : 0 ≤ y) (Y0 : ∀ x, 0 ≤ Y x)
    (h : ∫ x in {x | y < Y x ∧ x ∈ V}, 1+Y x^2 ∂P ≤ A) : ∫ x in {x | x ∈ V}, (1+Y x)^2 ∂P ≤ (1+y)^2+2*A := by
  have fin {W : Set Ω} : MeasurableSet W := (Set.toFinite W).measurableSet
  rw [← integral_indicator fin] at h ⊢
  have point (x : Ω) : {x | x ∈ V}.indicator (fun x => (1+Y x)^2) x ≤
      (1+y)^2+2*{x | y < Y x ∧ x ∈ V}.indicator (fun x => 1+Y x^2) x := by
    have pos : 0 ≤ {x | y < Y x ∧ x ∈ V}.indicator (fun x => 1+Y x^2) x := Set.indicator_nonneg (fun _ _ => by positivity) _
    refine Set.indicator_apply_le' (fun hx => ?_) fun _ => by positivity
    rcases le_or_gt (Y x) y with l | l
    · have := Y0 x
      have : (1+Y x)^2 ≤ (1+y)^2 := by gcongr
      linarith
    · rw [Set.indicator_of_mem (show x ∈ {x | y < Y x ∧ x ∈ V} from ⟨l,hx⟩)]
      nlinarith [sq_nonneg (1-Y x),sq_nonneg (1+y)]
  integrate point
  linarith

/-- The two forms of the tail bound, with one constant. -/
lemma finish {Y : Ω → ℝ} {V : Set Ω} {C y₀ e : ℝ} {n : ℕ} (C0 : 0 ≤ C) (hy : 1 ≤ y₀) (e0 : 0 ≤ e) (Y0 : ∀ x, 0 ≤ Y x)
    (h : ∀ y, y₀ ≤ y → ∫ x in {x | y < Y x ∧ x ∈ V}, 1+Y x^2 ∂P ≤ C/y+size n^(-e)) :
    (∀ y, y₀ ≤ y → ∫ x in {x | y < Y x ∧ x ∈ V}, 1+Y x^2 ∂P ≤ ((1+y₀)^2+2*(C+1))/y+((n+1:ℕ):ℝ)^(-e)) ∧
      ∫ x in {x | x ∈ V}, (1+Y x)^2 ∂P ≤ (1+y₀)^2+2*(C+1) := by
  refine ⟨fun y hy' => (h y hy').trans (add_le_add ?_ le_rfl),moment (by linarith) Y0 ((h y₀ le_rfl).trans
    (add_le_add (div_le_self C0 hy) (rpow_le_one_of_one_le_of_nonpos (one_le_size n) (by linarith))))⟩
  exact div_le_div_of_nonneg_right (by linarith [sq_nonneg (1+y₀)]) (by linarith)
end finite

lemma level_nonneg (n : ℕ) {κ : ℝ} (hκ : 0 < κ) {k : ℕ} (Q : Matrix (Fin k) (Fin k) ℂ) : 0 ≤ level n κ Q :=
  div_nonneg (reg_nonneg hκ _) hκ.le

/-- The time `n^(1/16)` in terms of the size. -/
lemma time_le (n : ℕ) : Closing.time (n+1) ≤ size n^(1/16:ℝ) :=
  max_le (one_le_rpow (one_le_size n) (by norm_num)) le_rfl

/-- The number of dyadic steps up to `n` is smaller than every power of `n`. -/
lemma dyadic_steps {e : ℝ} (he : 0 < e) : ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, size n ≤ 2^m ∧ 32*(m+1:ℝ) ≤ size n^e := by
  have sub := tendsto_add_atTop_nat 1
  filter_upwards [sub.eventually ((((sp_const 64).mul sp_steps).add (sp_const 32)).eventually_le he)] with n h
  refine ⟨2*steps (n+1),?_,?_⟩
  · have np := size_pos n
    calc size n = exp (log (size n)) := (exp_log np).symm
      _ ≤ exp (steps (n+1)) := exp_le_exp.2 (Nat.le_ceil _)
      _ = exp 1^steps (n+1) := by rw [← exp_nat_mul,mul_one]
      _ ≤ 4^steps (n+1) := by gcongr; linarith [exp_one_lt_d9]
      _ = _ := by rw [pow_mul]; norm_num
  · push_cast
    change _ ≤ size n^e at h
    linarith

/-- The centered minor with `k` vertices at the normalization of `n+1` vertices moves the count by at most one. -/
lemma rank_minor (d s : ℝ) (z : ℂ) {n k : ℕ} (M : Sample k) {η : ℝ} (hη : 0 < η) :
    |reg η (minorQ d s z (n+1) M)-reg η (core d (tilt d s (n+1)) z M)| ≤ 1 := by
  have eq : minorQ d s z (n+1) M = shiftRows (core d (tilt d s (n+1)) z M) fun _ => (((d/(n+1:ℕ))/√d : ℝ) : ℂ) := by
    ext i j : 1
    simp only [shiftRows,minorQ,core,shifted,of_apply,Matrix.add_apply,sub_div,Complex.ofReal_sub]
    ring
  exact eq ▸ reg_shiftRows hη _ _

/-- The traces of two matrices whose counts differ by at most `j`, at the width `κ ν³`. -/
lemma trace_near {n k l : ℕ} {κ j : ℝ} (κ1 : 1 ≤ κ) (j0 : 0 ≤ j) {Q : Matrix (Fin k) (Fin k) ℂ}
    {Q' : Matrix (Fin l) (Fin l) ℂ} (h : |reg (κ*(size n^(-(1/4):ℝ))^3) Q-reg (κ*(size n^(-(1/4):ℝ))^3) Q'| ≤ j) :
    |size n^(-(1/4):ℝ)*level (n+1) κ Q-normTrace (size n) (κ*(size n^(-(1/4):ℝ))^3) Q'| ≤ j*size n^(-(1/4):ℝ) := by
  have np := size_pos n
  rw [← level_eq n (by linarith),normTrace,normTrace,← sub_div,abs_div,
    abs_of_pos (by positivity : 0 < size n*(κ*(size n^(-(1/4):ℝ))^3)),div_le_iff₀ (by positivity)]
  have e : size n^(-(1/4):ℝ)*(size n*(κ*(size n^(-(1/4):ℝ))^3)) = κ := by scale []
  rw [mul_assoc,e]
  exact h.trans (le_mul_of_one_le_right j0 κ1)

/-- **Both tails**, for matrices with `n+1` vertices and for their minors with `n` vertices. -/
theorem both (hd : 1 < (d:ℝ)) {z : ℕ → ℂ} (hz : ∀ n, ‖z n‖ = 1) (ρ K₂ K : ℝ) {α : ℝ} (α0 : 0 < α) (α1 : α ≤ 1/20) :
    ∃ C y₀ α' : ℝ, 0 ≤ C ∧ 1 ≤ y₀ ∧ 0 < α' ∧ ∀ᶠ n : ℕ in atTop, ∀ s ∈ Set.Icc 0 (size n^(1/16:ℝ)),
      ∀ κ ∈ Set.Icc 1 (K*(1+s)), ∀ w : ℂ, ‖w‖ ≤ ρ → ∀ y, y₀ ≤ y →
        (∫ A in {A | y < level (n+1) κ (tiltedQ d s (shiftAt (z (n+1)) w (n+1)) A) ∧
            Tame α K₂ (n+1) (tiltedQ d s (shiftAt (z (n+1)) w (n+1)) A)},
          1+level (n+1) κ (tiltedQ d s (shiftAt (z (n+1)) w (n+1)) A)^2 ∂bernoulliMatrix (n+1) (tilt d s (n+1)) ≤
            C/y+size n^(-α')) ∧
        ∫ M in {M | y < level (n+1) κ (minorQ d s (shiftAt (z (n+1)) w (n+1)) (n+1) M) ∧
            Tame α K₂ (n+1) (minorQ d s (shiftAt (z (n+1)) w (n+1)) (n+1) M)},
          1+level (n+1) κ (minorQ d s (shiftAt (z (n+1)) w (n+1)) (n+1) M)^2 ∂bernoulliMatrix n (tilt d s (n+1)) ≤
            C/y+size n^(-α') := by
  obtain ⟨C,y₀,C0,y1,law⟩ := minor_tail hd ((2+ρ)*ρ) K α0 α1
  refine ⟨128*C,4+2*|y₀|,α/8,by positivity,by linarith [abs_nonneg y₀],by positivity,?_⟩
  filter_upwards [law,tame_small (K₂ := K₂) α0 α1,dyadic_steps (by positivity : 0 < α/8),
    size_large (by norm_num : (0:ℝ) < 1/16) (2*|K|)] with n law small ⟨m,hm,steps⟩ bK s hs κ hκ w hw y hy
  have np := size_pos n
  have n1 := one_le_size n
  have κ1 := hκ.1
  have κ0 : 0 < κ := by linarith
  have ηp : 0 < κ*(size n^(-(1/4):ℝ))^3 := by positivity
  have t1 : 1 ≤ size n^(1/16:ℝ) := one_le_rpow n1 (by norm_num)
  have κ2 : κ ≤ size n^(1/8:ℝ) := by
    have s0 := hs.1
    calc κ ≤ |K| *(size n^(1/16:ℝ)+size n^(1/16:ℝ)) := hκ.2.trans (by gcongr; exacts [le_abs_self K,hs.2])
      _ = 2*|K| *size n^(1/16:ℝ) := by ring
      _ ≤ size n^(1/16:ℝ)*size n^(1/16:ℝ) := by gcongr
      _ = _ := by scale []
  have W := shift_window (hz (n+1)) hw (n := n) (s := s) ⟨hs.1,hs.2.trans (rpow_le_rpow_of_exponent_le n1 (by norm_num))⟩
  have law := law s _ W hs.2 κ hκ
  have τN : size n^(-α) ≤ size n^(-(1/4):ℝ)*size n := by
    calc _ ≤ size n^(0:ℝ) := rpow_le_rpow_of_exponent_le n1 (by linarith)
      _ ≤ _ := by scale [n1]
  have cost : 32*(m+1:ℝ)*size n^(-(α/4)) ≤ size n^(-(α/8)) := by
    calc _ ≤ size n^(α/8)*size n^(-(α/4)) := by gcongr
      _ = _ := by rw [← rpow_add np]; congr 1; ring
  constructor
  · have main := transfer (P := bernoulliMatrix (n+1) (tilt d s (n+1)))
      (Y := fun A => level (n+1) κ (tiltedQ d s (shiftAt (z (n+1)) w (n+1)) A))
      (B := fun A => normTrace (size n) (κ*(size n^(-(1/4):ℝ))^3) (core d (tilt d s (n+1)) (shiftAt (z (n+1)) w (n+1)) (cutBits 0 A)))
      (V := {A | Tame α K₂ (n+1) (tiltedQ d s (shiftAt (z (n+1)) w (n+1)) A)}) (by positivity) C0
      (fun A => trace_near κ1 two_pos.le (by
        have a := rank_core d s (shiftAt (z (n+1)) w (n+1)) A ηp
        have b := reg_deleted ηp 0 (core d (tilt d s (n+1)) (shiftAt (z (n+1)) w (n+1)) A)
        rw [core_delete] at b
        rw [abs_sub_comm] at a
        exact (abs_sub_le _ _ _).trans ((add_le_add a b).trans_eq one_add_one_eq_two)))
      (fun A hA => small κ κ1 κ2 _ _ hA) τN m hm
      (fun y hy => (Stage.minor_real (d := d) s 0 {M | y*size n^(-(1/4):ℝ) ≤ normTrace (size n) (κ*(size n^(-(1/4):ℝ))^3)
        (core d (tilt d s (n+1)) (shiftAt (z (n+1)) w (n+1)) M) ∧ normTrace (size n) (κ*(size n^(-(1/4):ℝ))^3)
          (core d (tilt d s (n+1)) (shiftAt (z (n+1)) w (n+1)) M) ≤ size n^(-α)}).trans_le (law y hy)) hy
    exact main.trans (add_le_add le_rfl cost)
  · have main := transfer (P := bernoulliMatrix n (tilt d s (n+1)))
      (Y := fun M => level (n+1) κ (minorQ d s (shiftAt (z (n+1)) w (n+1)) (n+1) M))
      (B := fun M => normTrace (size n) (κ*(size n^(-(1/4):ℝ))^3) (core d (tilt d s (n+1)) (shiftAt (z (n+1)) w (n+1)) M))
      (V := {M | Tame α K₂ (n+1) (minorQ d s (shiftAt (z (n+1)) w (n+1)) (n+1) M)}) (by positivity) C0
      (fun M => trace_near κ1 two_pos.le ((rank_minor d s _ M ηp).trans one_le_two))
      (fun M hM => small κ κ1 κ2 _ _ hM) τN m hm law hy
    exact main.trans (add_le_add le_rfl cost)

end SparseEdge.Nearby.Tail
