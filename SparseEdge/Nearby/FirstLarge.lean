module

public import SparseEdge.Nearby.FirstFrames

@[expose] public section


/-! # The conditions of the first moment for large n

`frames` gives the structure `Frame` and the rate for the constant vectors for all large n and all shifts |w| ≤ ρ, with
the weight `gridWeight`. The hypothesis is the tail bound for Y_w on the tame samples, with the constants C, y₀ and α'.
The exponent β of the small power x = n^β has to satisfy 100 β ≤ min(α, α'). -/
open MeasureTheory ProbabilityTheory Matrix Finset Function Filter Topology
open scoped Matrix.Norms.Frobenius
noncomputable section
namespace SparseEdge.Nearby.First
open Resolvent SingularValues MicroLaw MicroLaw.Drift Green Green.Micro
open MicroLaw.Replace.Direction (minorQ minor_diagonals)

/-! ### The weight -/
section weight
variable {n : ℕ} {d : ℝ} {s : ℕ → ℝ} {α β B x g ρ : ℝ} {z : ℂ}
variable (U : Units α β B n x g) (x9 : 1000 ≤ x) (hρ : 0 < ρ) (cB : 2*(16*ρ+2)^2 ≤ x)
include U

lemma Units.limit_ge (i : Places ρ α n) :
    5*((n:ℝ)^(1/4:ℝ)/g^2) ≤ 5*(n*placeWidth ρ α β n i^(4/3:ℝ)) := by
  have np := U.np; have gp := U.gp; have h1 := U.x1; have h2 := U.xg
  have l := (U.width_bounds i).1
  have tp : 0 < thin α n := by rw [U.thin_eq]; positivity
  have : (n:ℝ)^(1/4:ℝ)/g^2 ≤ n*thin α n^(4/3:ℝ) := by rw [U.thin_eq]; scale [h1, h2]
  calc _ ≤ 5*(n*thin α n^(4/3:ℝ)) := by gcongr
    _ ≤ _ := by gcongr

include x9 in
lemma Units.limit_one (i : Places ρ α n) : 1 ≤ 5*(n*placeWidth ρ α β n i^(4/3:ℝ)) := by
  have np := U.np; have gp := U.gp; have h1 := U.x1; have h2 := U.xg; have h3 := U.gn
  have : 1 ≤ 5*((n:ℝ)^(1/4:ℝ)/g^2) := by scale [h1, h2, h3]
  exact this.trans (U.limit_ge i)

lemma Units.width_pos (i : Places ρ α n) : 0 < placeWidth ρ α β n i := by
  have np := U.np; have gp := U.gp
  exact (by rw [U.thin_eq]; positivity : 0 < thin α n).trans_le (U.width_bounds i).1

/-- A sample for which the weight does not vanish is tame at every shift, before and after a change. -/
lemma tame_of {A : Sample n} (h : ∀ i : Places ρ α n, reg (placeWidth ρ α β n i)
      (tiltedQ d (s n) (placeShift z ρ α n i) A) ≤ 3*(5*(n*placeWidth ρ α β n i^(4/3:ℝ)))) {w : ℂ} (hw : ‖w‖ ≤ ρ) :
    A ∈ tameSet d (s n) (shiftAt z w n) α n ∧
      reg (wide β n) (tiltedQ d (s n) (shiftAt z w n) A) ≤ 27*(n*wide β n^(4/3:ℝ)) := by
  have np := U.np; have gp := U.gp
  have a := grid_control U h hw true
  have b := grid_control U h hw false
  simp only [ite_true, Bool.false_eq_true, ite_false] at a b
  refine ⟨?_, b⟩
  have tp : 0 < thin α n := by rw [U.thin_eq]; positivity
  change normTrace n (thin α n) _ ≤ _
  rw [normTrace, div_le_iff₀ (by positivity)]
  refine a.trans ?_
  have : 40*thin α n^(1/3:ℝ)*(n*thin α n) = 40*(n*thin α n^(4/3:ℝ)) := by scale []
  rw [this]; gcongr; norm_num

include x9 in
/-- The weight at the samples with one more bit. -/
lemma tame_near {A : Sample n} {i j : Fin n}
    (h : gridWeight d s z ρ α β n A ≠ 0 ∨ gridWeight d s z ρ α β n (setBit A i j) ≠ 0) {w : ℂ} (hw : ‖w‖ ≤ ρ)
    {A' : Sample n} (hA : A' = A ∨ A' = setBit A i j) : A' ∈ tameSet d (s n) (shiftAt z w n) α n ∧
      reg (wide β n) (tiltedQ d (s n) (shiftAt z w n) A') ≤ 27*(n*wide β n^(4/3:ℝ)) := by
  have t := weight_tame (fun i => U.width_pos i) (fun i => U.limit_one x9 i) A i j h.symm
  rcases hA with rfl | rfl
  · exact tame_of U (fun k => (t k).1) hw
  · exact tame_of U (fun k => (t k).2) hw

include x9 in
lemma tame_self {A : Sample n} (h : gridWeight d s z ρ α β n A ≠ 0) {w : ℂ} (hw : ‖w‖ ≤ ρ) :
    A ∈ tameSet d (s n) (shiftAt z w n) α n := by
  refine (tame_of U (fun k => ?_) hw).1
  have m := U.limit_one x9 (ρ := ρ) k
  have := weight_low (fun i => zero_lt_one.trans_le (U.limit_one x9 i)) h k
  linarith

include x9 hρ cB in
/-- The change of the weight by one more bit. -/
lemma grid_change (hd : 1 < d) (dx : d ≤ x) (A : Sample n) :
    (∀ i j, |gridWeight d s z ρ α β n (setBit A i j)-gridWeight d s z ρ α β n A| ≤ (1/x)^2) ∧
    ∑ i, ∑ j, (gridWeight d s z ρ α β n (setBit A i j)-gridWeight d s z ρ α β n A)^2 ≤ (1/x*stepOf d n)^2 := by
  have np := U.np; have gp := U.gp; have xp := U.xp
  have h1 := U.x1; have h2 := U.xg; have h3 := U.gn
  have dp : 0 < d := by linarith
  have card : (Fintype.card (Places ρ α n) : ℝ) ≤ x*((n:ℝ)^(1/8:ℝ)*g^2) := (U.places hρ).trans (by gcongr)
  constructor
  · intro i j
    refine (weight_step (fun i => U.width_pos i) (fun i => U.limit_one x9 i)
      (m := 5*((n:ℝ)^(1/4:ℝ)/g^2)) (by positivity) (fun i => U.limit_ge i) A i j).trans ?_
    calc _ ≤ x*((n:ℝ)^(1/8:ℝ)*g^2)/(5*((n:ℝ)^(1/4:ℝ)/g^2)) := by gcongr
      _ ≤ _ := by scale [h1, h2, h3]
  · have tp : 0 < thin α n := by rw [U.thin_eq]; positivity
    refine (weight_sum (fun i => U.width_pos i) (fun i => U.limit_one x9 i) hd.le tp
      (fun i => (U.width_bounds i).1) A).trans ?_
    have e : (1/x*stepOf d n)^2 = (n:ℝ)^(3/2:ℝ)/(x^2*d) := by
      rw [step_eq dp U, mul_pow, div_pow, div_pow, Real.sq_sqrt dp.le]
      have : ((n:ℝ)^(3/4:ℝ))^2 = (n:ℝ)^(3/2:ℝ) := by scale []
      rw [this]; field_simp
    rw [e]
    calc _ ≤ (x*((n:ℝ)^(1/8:ℝ)*g^2))^2*(120/thin α n^2) := by gcongr
      _ ≤ (n:ℝ)^(3/2:ℝ)/(x^2*x) := by rw [U.thin_eq]; scale [h1, h2, h3, x9]
      _ ≤ _ := by gcongr

end weight

/-! ### The tail of the mass -/

/-- The tail bound for Y gives the bounds for the mass 1+Y on the event F. -/
lemma mass_tail {n : ℕ} {d s κ : ℝ} (k : 0 < κ) {z : ℂ} {P : Measure (Sample n)} [IsProbabilityMeasure P]
    {F : Set (Sample n)} {C y₀ e D : ℝ} (C0 : 0 ≤ C) (y1 : 1 ≤ y₀) (e0 : 0 ≤ e) (e1 : e ≤ 1)
    (hD : (1+y₀)^2+4*C+2 ≤ D)
    (T : ∀ y ≥ y₀, ∫ A, {A | y < height d s κ z A ∧ A ∈ F}.indicator (fun A => 1+height d s κ z A^2) A ∂P ≤ C/y+e) :
    ∫ A, F.indicator (fun A => mass κ (units d s z A)^2) A ∂P ≤ D ∧
    ∀ y ≥ D, ∫ A, (F ∩ {A | y < mass κ (units d s z A)}).indicator (fun A => mass κ (units d s z A)^2) A ∂P ≤
      D*(1/y+e) := by
  let Y := fun A : Sample n => height d s κ z A
  have hm A : mass κ (units d s z A) = 1+Y A := rfl
  have Y0 A : 0 ≤ Y A := div_nonneg (Resolvent.reg_nonneg k _) k.le
  let J := fun (y : ℝ) (A : Sample n) => {A | y < Y A ∧ A ∈ F}.indicator (fun A => 1+Y A^2) A
  have J0 y A : 0 ≤ J y A := Set.indicator_nonneg (fun _ _ => by positivity) _
  have y0 : 0 < y₀ := by linarith
  constructor
  · have pt A : F.indicator (fun A => mass κ (units d s z A)^2) A ≤ (1+y₀)^2+2*J y₀ A := by
      have := J0 y₀ A
      by_cases f : A ∈ F
      · rw [Set.indicator_of_mem f, hm]
        by_cases l : y₀ < Y A
        · have : J y₀ A = 1+Y A^2 := Set.indicator_of_mem (show A ∈ {A | y₀ < Y A ∧ A ∈ F} from ⟨l, f⟩) _
          rw [this]; nlinarith [sq_nonneg (1-Y A), sq_nonneg (1+y₀)]
        · have := Y0 A
          have : (1+Y A)^2 ≤ (1+y₀)^2 := by gcongr; exact not_lt.1 l
          linarith
      · rw [Set.indicator_of_notMem f]; positivity
    refine (FiniteMean.mono pt).trans ?_
    rw [FiniteMean.add, FiniteMean.const, integral_const_mul]
    have t : ∫ A, J y₀ A ∂P ≤ C/y₀+e := T y₀ le_rfl
    have : C/y₀ ≤ C := div_le_self C0 y1
    linarith
  · intro y hy
    have yb : 2*y₀ ≤ y := by nlinarith
    have yp : 0 < y := by linarith
    have pt A : (F ∩ {A | y < mass κ (units d s z A)}).indicator (fun A => mass κ (units d s z A)^2) A ≤ 2*J (y/2) A := by
      by_cases f : A ∈ F ∩ {A | y < mass κ (units d s z A)}
      · have l : y < 1+Y A := f.2
        rw [Set.indicator_of_mem f, hm]
        have : J (y/2) A = 1+Y A^2 :=
          Set.indicator_of_mem (show A ∈ {A | y/2 < Y A ∧ A ∈ F} from ⟨by linarith, f.1⟩) _
        rw [this]; nlinarith [sq_nonneg (1-Y A)]
      · rw [Set.indicator_of_notMem f]; have := J0 (y/2) A; positivity
    refine (FiniteMean.mono pt).trans ?_
    rw [integral_const_mul]
    have t : ∫ A, J (y/2) A ∂P ≤ C/(y/2)+e := T (y/2) (by linarith)
    calc _ ≤ 2*(C/(y/2)+e) := by gcongr
      _ = 4*C*(1/y)+2*e := by field_simp; ring
      _ ≤ D*(1/y)+D*e := by gcongr <;> nlinarith
      _ = _ := by ring

/-! ### All conditions -/

/-- The tail bound at the tilts s, the width κ and the shift z+w/√n on the tame samples, with explicit constants. -/
def TailAt (d : ℝ) (s κ : ℕ → ℝ) (z : ℕ → ℂ) (ρ α α' C y₀ : ℝ) : Prop := ∀ᶠ n : ℕ in atTop, ∀ w : ℂ, ‖w‖ ≤ ρ → ∀ y ≥ y₀,
  ∫ A, {A | y < height d (s n) (κ n) (shiftAt (z n) w n) A ∧ A ∈ tameSet d (s n) (shiftAt (z n) w n) α n}.indicator
    (fun A => 1+height d (s n) (κ n) (shiftAt (z n) w n) A^2) A ∂tiltedLaw d s n ≤ C/y+(n:ℝ)^(-α')

/-- **The conditions of the first moment hold for large n**, uniformly in the disk |w| ≤ ρ. -/
theorem frames {d : ℝ} (hd : 1 < d) {s κ : ℕ → ℝ} (hs : ∀ n, 0 ≤ s n ∧ s n ≤ Closing.time n) (k1 : ∀ n, 1 ≤ κ n)
    (kT : ∀ᶠ n : ℕ in atTop, κ n ≤ (n:ℝ)^(1/16:ℝ)) {z : ℕ → ℂ} (hz : ∀ n, ‖z n‖ = 1) {ρ α α' β C y₀ : ℝ} (hρ : 0 < ρ) (β0 : 0 < β)
    (hβ : 100*β ≤ α) (hβ' : 100*β ≤ α') (hα : 200*α ≤ 1) (tail : TailAt d s κ z ρ α α' C y₀) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ n : ℕ in atTop, ∀ w : ℂ, ‖w‖ ≤ ρ →
      (∃ E F, Frame d (s n) (κ n) α β 1 D ((n:ℝ)^β) ((n:ℝ)^α) (shiftAt (z n) w n) (gridWeight d s (z n) ρ α β n) E F) ∧
      ∀ l : ℝ, 1 ≤ l → l*(n:ℝ)^(-(1/4):ℝ) ≤ 1 → ∀ b : Bool, ∫ A, (mass l (units d (s n) (shiftAt (z n) w n) A))⁻¹^2*
        (edge l (if b then Sum.inr else Sum.inl) (units d (s n) (shiftAt (z n) w n) A)^2/n)
          ∂bernoulliMatrix n (tilt d (s n) n) ≤ (n:ℝ)^β*((n:ℝ)^(-(1/4):ℝ))^2/l^2 := by
  have dp : 0 < d := by linarith
  obtain ⟨R, hR, rate⟩ := constant_rate hd
  obtain ⟨c, hc, diag⟩ := minor_diagonals hd (by norm_num : (0:ℝ) < 1/4)
  set y₁ := max y₀ 1 with hy₁
  set D := (1+y₁)^2+4*|C|+2 with hD
  have D1 : 1 ≤ D := by have := abs_nonneg C; nlinarith [sq_nonneg (1+y₁)]
  refine ⟨D, D1, ?_⟩
  have hc' : Subpower fun n => 30*c n := (sp_const 30).mul hc
  filter_upwards [tail, kT, rate, diag, hR.eventually_le β0, hc'.eventually_le β0,
    units_large β0 hβ hα (1000+d+2*(16*ρ+2)^2+D+2*ρ^4+2*(1+d)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop d)] with n tail kT rate diag Rx cx U nd w hw
  obtain ⟨c0, diag⟩ := diag
  have np := U.np; have gp := U.gp; have xp := U.xp
  have h1 := U.x1; have h2 := U.xg; have h3 := U.gn; have h4 := U.n1; have xB := U.xB
  set x := (n:ℝ)^β with ex
  set g := (n:ℝ)^α with eg
  have nn : 0 ≤ (16*ρ+2)^2 := sq_nonneg _
  have r4 : 0 ≤ ρ^4 := by positivity
  have x9 : 1000 ≤ x := by linarith
  have dx : d ≤ x := by linarith
  have Dx : D ≤ x := by linarith
  have cB : 2*(16*ρ+2)^2 ≤ x := by linarith
  have U' : Units α β 1 n x g := { U with xB := by linarith }
  have ap := Closing.scale_pos n
  have k := zero_lt_one.trans_le (k1 n)
  have Lp : 0 < width₁ n x := by unfold width₁; positivity
  have time : s n ≤ (n:ℝ)^(1/16:ℝ) := (hs n).2.trans (max_le (by scale [h4]) le_rfl)
  have near := (shift_circle (hz n) h4 hw).1
  have rn : ρ/√n ≤ 1/(n:ℝ)^(1/4:ℝ) := by
    have : ρ ≤ x := by nlinarith
    rw [Real.sqrt_eq_rpow]
    calc _ ≤ x/(n:ℝ)^(1/2:ℝ) := by gcongr
      _ ≤ _ := by scale [h1, h2, h3]
  have r2 : ρ/√n ≤ 1/2 := rn.trans (by scale [h1, h2, h3, x9])
  have nz : |‖shiftAt (z n) w n‖-1| ≤ 1/2 := by
    have a := abs_norm_sub_norm_le (shiftAt (z n) w n) (z n)
    rw [hz] at a; exact a.trans (near.trans r2)
  obtain ⟨z1, z2⟩ := abs_le.1 nz
  set z' := shiftAt (z n) w n
  refine ⟨⟨flatSet d (s n) (κ n) z' n x (c n), tameSet d (s n) z' α n, ?_⟩, fun l l1 top b => ?_⟩
  swap
  · refine (rate (s n) (hs n).1 z' (z n) (hz n) (near.trans rn) l l1 top b).trans ?_
    gcongr
  have small : (n:ℝ)^(-α') ≤ 1/x^100 := by
    rw [ex, ← Real.rpow_natCast, ← Real.rpow_mul np.le, one_div, ← Real.rpow_neg np.le]
    exact Real.rpow_le_rpow_of_exponent_le h4 (by push_cast; linarith)
  have T := mass_tail (P := bernoulliMatrix n (tilt d (s n) n)) (F := tameSet d (s n) z' α n) (D := D) k (abs_nonneg C)
    (le_max_right y₀ 1) (by positivity : 0 ≤ 1/x^100) (by rw [div_le_one (by positivity)]; exact one_le_pow₀ h1) le_rfl
    fun y hy => by
      have yp : 0 < y := zero_lt_one.trans_le ((le_max_right y₀ 1).trans hy)
      refine (tail w hw y ((le_max_left _ _).trans hy)).trans ?_
      gcongr; exact le_abs_self C
  exact {
    unit := U'
    dx := dx
    Cx := Dx
    x9 := x9
    C1 := D1
    k1 := k1 n
    kT := kT
    z1 := by linarith
    z2 := by linarith
    prob := tilt_le dp nd (hs n).1
    prob' := by
      obtain ⟨a, b⟩ := tilt_expansion dp nd (hs n).1
      have s0 := (hs n).1
      have e1 : s n/√n ≤ 1/2*(1/x) := by
        rw [Real.sqrt_eq_rpow]
        calc _ ≤ (n:ℝ)^(1/16:ℝ)/(n:ℝ)^(1/2:ℝ) := by gcongr
          _ ≤ _ := by scale [h1, h2, h3, x9]
      have e2 : (s n^2+d)/n ≤ 1/2*(1/x) := by
        calc _ ≤ (((n:ℝ)^(1/16:ℝ))^2+x*((n:ℝ)^(1/16:ℝ))^2)/n := by
              gcongr
              have : 1 ≤ ((n:ℝ)^(1/16:ℝ))^2 := by scale [h4]
              exact dx.trans (le_mul_of_one_le_right xp.le this)
          _ = (1+x)*(((n:ℝ)^(1/16:ℝ))^2/n) := by ring
          _ ≤ (2*x)*(((n:ℝ)^(1/16:ℝ))^2/n) := by gcongr; linarith
          _ ≤ _ := by scale [h1, h2, h3, x9]
      have : 0 ≤ s n/√n := by positivity
      have : 0 < 1/x := by positivity
      rw [abs_le]; constructor <;> linarith
    W0 := fun A => weight_nonneg A
    W1 := fun A => weight_le A
    step := fun A => (grid_change U' x9 hρ cB hd dx A).1
    total := fun A => (grid_change U' x9 hρ cB hd dx A).2
    near := fun A i j h => ⟨(tame_near U' x9 h hw (.inl rfl)).1, (tame_near U' x9 h hw (.inr rfl)).1⟩
    self := fun A h => tame_self U' x9 h hw
    good := fun A i j h A' hA e => by
      obtain ⟨f, r⟩ := tame_near U' x9 h hw hA
      exact good_sample U' x9 (k1 n) kT c0 cx f r e
    bad := by
      have a := diag n le_rfl (s n) (hs n).1 z' (z n) (hz n) (near.trans rn) (Closing.scale n*κ n) (by positivity)
      have b := diag n le_rfl (s n) (hs n).1 z' (z n) (hz n) (near.trans rn) (Closing.scale n*width₁ n x) (by positivity)
      refine (measureReal_mono (s₂ := {B | HighDiag (minorQ d (s n) z' n B) (Closing.scale n*κ n) n (c n)} ∪
        {B | HighDiag (minorQ d (s n) z' n B) (Closing.scale n*width₁ n x) n (c n)}) fun A hA => ?_).trans
        ((measureReal_union_le _ _).trans ((add_le_add a b).trans ?_))
      · by_contra h
        rw [Set.mem_union, not_or] at h
        exact hA ⟨h.1, h.2⟩
      · rw [← add_div]; gcongr; linarith
    low := fun A f => (mem_tame U').1 f
    top := fun A f => tame_top U' x9 (k1 n) kT f
    all := T.1
    tail := T.2 }

end SparseEdge.Nearby.First
