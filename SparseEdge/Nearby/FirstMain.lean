module

public import SparseEdge.Nearby.FirstTerms

@[expose] public section


/-! # The first moment at one n

Let φ be a complex function of the matrix with |φ| ≤ W for the weight W of a `Frame`, and suppose that one more bit changes
φ at most by the change of W plus v at the regular places. With ν = n^(-1/4) and Y = (count at the width κ)/κ,

    |z E φ Tr M₂₁ + n^(1/4) E φ - ν E φ Y²| ≤ ν (2 E W Y/κ + 80 d C/x) + 4 p E ∑ v_ij (|m_ij|+δ₀ x_j y_i),

where 1/x is a small negative power of n (`first_moment_one`). The shift z may be any number with 1/2 ≤ |z| ≤ 2, in
particular ±1. The term with E W Y/κ bounds the transposed trace Tr M₂₁M₂₁ᵀ. -/
open MeasureTheory ProbabilityTheory Matrix Finset Function
open scoped Matrix.Norms.Frobenius
noncomputable section
namespace SparseEdge.Nearby.First
open Resolvent SingularValues MicroLaw MicroLaw.Drift

variable {n : ℕ} {d s κ : ℝ} {z : ℂ}

/-- The trace and the sum of the entries of M₂₁ in terms of the mass. -/
lemma cross_bound (k1 : 1 ≤ κ) (P : Matrix (Fin n) (Fin n) ℂ) : ‖crossTrace κ P‖^2 ≤ n*(2*mass κ P) ∧
    ‖crossSum κ P‖^2 ≤ (n:ℝ)^2*(2*mass κ P) := by
  have k := zero_lt_one.trans_le k1
  have m := sum_cell_mass k P k1
  constructor
  · calc _ ≤ (∑ i, ‖cell κ P i i‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ n*∑ i, ‖cell κ P i i‖^2 := by simpa using sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => ‖cell κ P i i‖)
      _ ≤ n*∑ i, ∑ j, ‖cell κ P i j‖^2 := by
          gcongr with i
          exact single_le_sum (f := fun j => ‖cell κ P i j‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)
      _ ≤ _ := by gcongr
  · have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n × Fin n))) (f := fun p => ‖cell κ P p.1 p.2‖)
    simp only [Fintype.sum_prod_type, card_univ, Fintype.card_prod, Fintype.card_fin] at h
    calc _ ≤ (∑ i, ∑ j, ‖cell κ P i j‖)^2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (sum_le_sum fun i _ => norm_sum_le _ _)) 2
      _ ≤ _ := h
      _ ≤ (n:ℝ)^2*∑ i, ∑ j, ‖cell κ P i j‖^2 := by push_cast; rw [← sq]
      _ ≤ _ := by gcongr

section frame
variable {α β B C x g : ℝ} {W : Sample n → ℝ} {E F : Set (Sample n)}
variable (H : Frame d s κ α β B C x g z W E F) (hd : 1 < d)
include H hd

/-- The crude bounds for a tame sample. -/
lemma frame_crude {A : Sample n} (f : A ∈ F) : ‖onesSum κ (units d s z A) A‖ ≤ 10*d*(n:ℝ)^(5/8:ℝ) ∧
    (tilt d s n : ℝ)*‖∑ i, ∑ j, expand κ (stepOf d n) (units d s z A) i j‖ ≤ 5*d*(n:ℝ)^(1/4:ℝ) := by
  have U := H.unit; have Z := frame_sizes H hd
  have np := U.np; have gp := U.gp; have xp := U.xp; have k := zero_lt_one.trans_le H.k1; have kT := H.kT
  have h1 := U.x1; have h2 := U.xg; have h3 := U.gn; have h4 := U.n1
  have dp : 0 < d := by linarith
  have s1 : 1 ≤ √d := Real.one_le_sqrt.2 hd.le
  have sd : √d ≤ d := by nlinarith [Real.sq_sqrt dp.le]
  have p0 : (0:ℝ) ≤ tilt d s n := (tilt d s n).2.1
  have pd := H.prob
  set P := units d s z A
  have m1 := mass_one k P
  have N : mass κ P ≤ (n:ℝ)^(1/4:ℝ) := (H.top A f).trans (div_le_self (by positivity) ((one_le_pow₀ h1).trans h2))
  obtain ⟨t, X⟩ := cross_bound H.k1 P
  have t' : ‖crossTrace κ P‖ ≤ 2*(n:ℝ)^(5/8:ℝ) := by
    refine abs_le_of_sq_le_sq' (t.trans ?_) (by positivity) |>.2
    have : (2*(n:ℝ)^(5/8:ℝ))^2 = n*(4*(n:ℝ)^(1/4:ℝ)) := by scale []
    rw [this]; gcongr; linarith
  have X' : ‖crossSum κ P‖ ≤ n*(2*(n:ℝ)^(1/8:ℝ)) := by
    refine abs_le_of_sq_le_sq' (X.trans ?_) (by positivity) |>.2
    have : (n*(2*(n:ℝ)^(1/8:ℝ)))^2 = (n:ℝ)^2*(4*(n:ℝ)^(1/4:ℝ)) := by scale []
    rw [this]; gcongr; linarith
  obtain ⟨-, Y⟩ := reg_mass H.k1 P
  have Y0 : 0 ≤ reg κ P/κ := div_nonneg (Resolvent.reg_nonneg k P) k.le
  have e8 : (n:ℝ)^(1/8:ℝ) ≤ (n:ℝ)^(5/8:ℝ) := by scale [h4]
  have e4 : (n:ℝ)^(1/4:ℝ) ≤ (n:ℝ)^(5/8:ℝ) := by scale [h4]
  have e0 : 1 ≤ (n:ℝ)^(5/8:ℝ) := by scale [h4]
  constructor
  · have I := trace_identity (s := s) k dp z A
    have sc : ((√d:ℝ):ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le s1).ne'
    have e : onesSum κ P A = ((√d:ℝ):ℂ)*(z*crossTrace κ P-(((d/n-(tilt d s n : ℝ))/√d : ℝ) : ℂ)*crossSum κ P
        +((Closing.scale n*n : ℝ) : ℂ)-((Closing.scale n*reg κ P : ℝ) : ℂ)) := by
      rw [I]; field_simp; ring
    have b1 : ‖z*crossTrace κ P‖ ≤ 4*(n:ℝ)^(5/8:ℝ) := by
      rw [norm_mul]; calc _ ≤ 2*(2*(n:ℝ)^(5/8:ℝ)) := by gcongr; exact H.z2
        _ = _ := by ring
    have b2 : ‖(((d/n-(tilt d s n : ℝ))/√d : ℝ) : ℂ)*crossSum κ P‖ ≤ 2*√d*(n:ℝ)^(5/8:ℝ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith) (by positivity))]
      calc _ ≤ (d/n)/√d*(n*(2*(n:ℝ)^(1/8:ℝ))) := by gcongr; linarith
        _ = 2*(d/√d)*(n:ℝ)^(1/8:ℝ) := by field_simp
        _ ≤ _ := by rw [Real.div_sqrt]; gcongr
    have b3 : ‖((Closing.scale n*n : ℝ) : ℂ)‖ ≤ (n:ℝ)^(5/8:ℝ) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by have := Closing.scale_pos n; positivity), U.scale_eq]
      scale [h4]
    have b4 : ‖((Closing.scale n*reg κ P : ℝ) : ℂ)‖ ≤ (n:ℝ)^(5/8:ℝ) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Closing.scale_pos n).le (Resolvent.reg_nonneg k P)),
        U.scale_eq]
      have : reg κ P ≤ (n:ℝ)^(1/16:ℝ)*(n:ℝ)^(1/4:ℝ) := by
        calc _ = κ*(reg κ P/κ) := by field_simp
          _ ≤ _ := by gcongr; exact Y.trans N
      calc _ ≤ (n:ℝ)^(-(3/4):ℝ)*((n:ℝ)^(1/16:ℝ)*(n:ℝ)^(1/4:ℝ)) := by gcongr
        _ ≤ _ := by scale [h4]
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ √d*(4*(n:ℝ)^(5/8:ℝ)+2*√d*(n:ℝ)^(5/8:ℝ)+(n:ℝ)^(5/8:ℝ)+(n:ℝ)^(5/8:ℝ)) := by
          gcongr
          exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
            (add_le_add b1 b2)) b3)) b4)
      _ = (6*√d+2*(√d*√d))*(n:ℝ)^(5/8:ℝ) := by ring
      _ ≤ _ := by rw [Real.mul_self_sqrt dp.le]; gcongr; linarith
  · have st : stepOf d n ≤ (n:ℝ)^(3/4:ℝ) := by rw [step_eq dp U]; exact div_le_self (by positivity) s1
    have sq := square_one H.k1 P
    have Y2 := (reg_mass H.k1 P).1
    have N1 : 1 ≤ (n:ℝ)^(1/4:ℝ) := by scale [h4]
    have b : ‖∑ i, ∑ j, expand κ (stepOf d n) P i j‖ ≤ n*(2*(n:ℝ)^(1/8:ℝ))+(n:ℝ)^(3/4:ℝ)*(3*(n:ℝ)^(1/2:ℝ)) := by
      rw [expand_sum k]
      refine (norm_add_le _ _).trans (add_le_add X' ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg Z.d0.le]
      gcongr
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc _ ≤ ((n:ℝ)^(1/4:ℝ))^2+2*(n:ℝ)^(1/4:ℝ) := by
            gcongr
            · exact Y.trans N
            · exact sq.trans (by linarith)
        _ ≤ 3*((n:ℝ)^(1/4:ℝ))^2 := by nlinarith
        _ = _ := by scale []
    calc _ ≤ d/n*(n*(2*(n:ℝ)^(1/8:ℝ))+(n:ℝ)^(3/4:ℝ)*(3*(n:ℝ)^(1/2:ℝ))) := by gcongr
      _ = d*(2*(n:ℝ)^(1/8:ℝ)+3*((n:ℝ)^(3/4:ℝ)*(n:ℝ)^(1/2:ℝ)/n)) := by field_simp
      _ ≤ d*(2*(n:ℝ)^(1/4:ℝ)+3*(n:ℝ)^(1/4:ℝ)) := by
          have a : (n:ℝ)^(1/8:ℝ) ≤ (n:ℝ)^(1/4:ℝ) := by scale [h4]
          have b : (n:ℝ)^(3/4:ℝ)*(n:ℝ)^(1/2:ℝ)/n ≤ (n:ℝ)^(1/4:ℝ) := by scale []
          gcongr
      _ = _ := by ring

/-- The samples without the diagonal bounds do not matter. -/
lemma frame_rare : ∫ A, Eᶜ.indicator (fun A => W A*‖onesSum κ (units d s z A) A‖
      +(tilt d s n : ℝ)*(W A*‖∑ i, ∑ j, expand κ (stepOf d n) (units d s z A) i j‖)) A ∂bernoulliMatrix n (tilt d s n)
    +x*n*(topOf n x/stepOf d n)*(bernoulliMatrix n (tilt d s n)).real Eᶜ
    +3*topOf n x^2/stepOf d n*(2*(x*n)*(bernoulliMatrix n (tilt d s n)).real Eᶜ+2) ≤ 3*((n:ℝ)^(-(1/4):ℝ)/x) := by
  have U := H.unit; have Z := frame_sizes H hd
  have np := U.np; have gp := U.gp; have xp := U.xp
  have h1 := U.x1; have h2 := U.xg; have h3 := U.gn; have h4 := U.n1; have x9 := H.x9; have dx := H.dx
  have dp : 0 < d := by linarith
  have p0 : (0:ℝ) ≤ tilt d s n := (tilt d s n).2.1
  set b := (bernoulliMatrix n (tilt d s n)).real Eᶜ with hb
  have b0 : 0 ≤ b := measureReal_nonneg
  have bb : b ≤ x/n := H.bad
  have st : 1/stepOf d n ≤ x*(n:ℝ)^(-(3/4):ℝ) := by
    rw [step_eq dp U, one_div_div]
    have : √d ≤ x := (Real.sqrt_le_sqrt dx).trans (by rw [Real.sqrt_le_left xp.le]; nlinarith)
    calc _ ≤ x/(n:ℝ)^(3/4:ℝ) := by gcongr
      _ = _ := by scale []
  have d0 := Z.d0
  have T0 : 0 < topOf n x := by unfold topOf; positivity
  have a1 : ∫ A, Eᶜ.indicator (fun A => W A*‖onesSum κ (units d s z A) A‖
      +(tilt d s n : ℝ)*(W A*‖∑ i, ∑ j, expand κ (stepOf d n) (units d s z A) i j‖)) A ∂bernoulliMatrix n (tilt d s n) ≤
      15*d*(n:ℝ)^(5/8:ℝ)*b := by
    have pt (A : Sample n) : Eᶜ.indicator (fun A => W A*‖onesSum κ (units d s z A) A‖
        +(tilt d s n : ℝ)*(W A*‖∑ i, ∑ j, expand κ (stepOf d n) (units d s z A) i j‖)) A ≤
        Eᶜ.indicator (fun _ => 15*d*(n:ℝ)^(5/8:ℝ)) A := by
      refine Set.indicator_le_indicator ?_
      by_cases w : W A = 0
      · rw [w]; simp only [zero_mul, mul_zero, add_zero]; positivity
      obtain ⟨c1, c2⟩ := frame_crude H hd (H.self A w)
      have w0 := H.W0 A; have w1 := H.W1 A
      have e4 : (n:ℝ)^(1/4:ℝ) ≤ (n:ℝ)^(5/8:ℝ) := by scale [h4]
      have := mul_le_of_le_one_left (norm_nonneg (onesSum κ (units d s z A) A)) w1
      have := mul_le_of_le_one_left (mul_nonneg p0 (norm_nonneg
        (∑ i, ∑ j, expand κ (stepOf d n) (units d s z A) i j))) w1
      have := mul_le_mul_of_nonneg_left e4 dp.le
      linarith
    refine (FiniteMean.mono pt).trans_eq ?_
    rw [integral_indicator_const _ Eᶜ.toFinite.measurableSet, smul_eq_mul, mul_comm]
  have q1 : 15*d*(n:ℝ)^(5/8:ℝ)*b ≤ (n:ℝ)^(-(1/4):ℝ)/x := by
    calc _ ≤ 15*x*(n:ℝ)^(5/8:ℝ)*(x/n) := by gcongr
      _ ≤ _ := by scale [h1, h2, h3, x9]
  have q2 : x*n*(topOf n x/stepOf d n)*b ≤ (n:ℝ)^(-(1/4):ℝ)/x := by
    calc _ = x*n*(topOf n x*(1/stepOf d n))*b := by ring
      _ ≤ x*n*(topOf n x*(x*(n:ℝ)^(-(3/4):ℝ)))*(x/n) := by gcongr
      _ ≤ _ := by unfold topOf; scale [h1, h2, h3, x9]
  have q3 : 3*topOf n x^2/stepOf d n*(2*(x*n)*b+2) ≤ (n:ℝ)^(-(1/4):ℝ)/x := by
    have : 2*(x*n)*b+2 ≤ 4*x^2 := by
      have : (x*n)*b ≤ x^2 := by
        calc _ ≤ (x*n)*(x/n) := by gcongr
          _ = _ := by field_simp
      nlinarith
    calc _ = 3*topOf n x^2*(1/stepOf d n)*(2*(x*n)*b+2) := by ring
      _ ≤ 3*topOf n x^2*(x*(n:ℝ)^(-(3/4):ℝ))*(4*x^2) := by gcongr
      _ ≤ _ := by unfold topOf; scale [h1, h2, h3, x9]
  linarith

/-- **The first moment at one n**. The hypothesis `rate` is the estimate of `constant_rate` for the two
constant vectors. The function v bounds the change of φ beyond that of W at the regular places. -/
theorem first_moment_one (rate : ∀ l : ℝ, 1 ≤ l → l*(n:ℝ)^(-(1/4):ℝ) ≤ 1 → ∀ b : Bool,
      ∫ A, (mass l (units d s z A))⁻¹^2*(edge l (if b then Sum.inr else Sum.inl) (units d s z A)^2/n)
        ∂bernoulliMatrix n (tilt d s n) ≤ x*((n:ℝ)^(-(1/4):ℝ))^2/l^2)
    {φ : Sample n → ℂ} (hφ : ∀ A, ‖φ A‖ ≤ W A) {v : Sample n → Fin n → Fin n → ℝ} (v0 : ∀ A i j, 0 ≤ v A i j)
    (change : ∀ A i j, ¬A i j = true → stepOf d n*‖cell κ (units d s z A) i j‖ ≤ 1/x →
      ‖φ (setBit A i j)-φ A‖ ≤ |W (setBit A i j)-W A|+v A i j) :
    ‖z*∫ A, φ A*crossTrace κ (units d s z A) ∂bernoulliMatrix n (tilt d s n)
      +((n:ℝ)^(1/4:ℝ) : ℝ)*∫ A, φ A ∂bernoulliMatrix n (tilt d s n)
      -((n:ℝ)^(-(1/4):ℝ) : ℝ)*∫ A, φ A*((height d s κ z A^2 : ℝ) : ℂ) ∂bernoulliMatrix n (tilt d s n)‖ ≤
    (n:ℝ)^(-(1/4):ℝ)*(2*(∫ A, W A*height d s κ z A ∂bernoulliMatrix n (tilt d s n))/κ+80*d*C/x)
      +4*((tilt d s n : ℝ)*∫ A, extra κ (stepOf d n) (units d s z A) (v A) ∂bernoulliMatrix n (tilt d s n)) := by
  have U := H.unit; have Z := frame_sizes H hd
  have np := U.np; have gp := U.gp; have xp := U.xp; have k := zero_lt_one.trans_le H.k1; have kT := H.kT
  have h1 := U.x1; have h2 := U.xg; have h3 := U.gn; have h4 := U.n1; have x9 := H.x9; have C1 := H.C1
  have dp : 0 < d := by linarith
  have s1 : 1 ≤ √d := Real.one_le_sqrt.2 hd.le
  have sd : √d ≤ d := by nlinarith [Real.sq_sqrt dp.le]
  have p0 : (0:ℝ) ≤ tilt d s n := (tilt d s n).2.1
  have pd := H.prob
  have places := frame_places H hd
  have rare := frame_rare H hd
  have sum := frame_sum H rate
  have ex := expansion (p := tilt d s n) Z rfl H.W1 H.step H.total (E := E) (F := F)
    (fun A i j h => ⟨(H.near A i j h).1, fun e => H.good A i j h A (.inl rfl) e, fun e => H.good A i j h _ (.inr rfl) e⟩)
    hφ v0 change (B := x*n) (by positivity) (by
      calc _ ≤ d/n*(n:ℝ)^2 := by gcongr
        _ = d*n := by field_simp
        _ ≤ _ := by gcongr; exact H.dx)
  set μ := bernoulliMatrix n (tilt d s n)
  set ν := (n:ℝ)^(-(1/4):ℝ) with eν
  have νp : 0 < ν := by positivity
  set δ₀ := stepOf d n with eδ
  let P := fun A : Sample n => units d s z A
  let Y := fun A : Sample n => height d s κ z A
  have hY A : Y A = reg κ (P A)/κ := rfl
  have Y0 A : 0 ≤ Y A := div_nonneg (Resolvent.reg_nonneg k _) k.le
  have YN A : Y A ≤ mass κ (P A) := (reg_mass H.k1 (P A)).2
  -- the first and the second moment of Y
  have second : ∫ A, W A*Y A^2 ∂μ ≤ C := by
    refine (FiniteMean.mono fun A => ?_).trans H.all
    by_cases w : W A = 0
    · rw [w, zero_mul]; exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
    rw [Set.indicator_of_mem (H.self A w)]
    exact (mul_le_of_le_one_left (sq_nonneg _) (H.W1 A)).trans (pow_le_pow_left₀ (Y0 A) (YN A) 2)
  have first : ∫ A, W A*Y A ∂μ ≤ C := by
    refine (FiniteMean.mono fun A => ?_).trans H.all
    by_cases w : W A = 0
    · rw [w, zero_mul]; exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
    rw [Set.indicator_of_mem (H.self A w)]
    have m := mass_one k (P A)
    refine (mul_le_of_le_one_left (Y0 A) (H.W1 A)).trans ((YN A).trans ?_)
    change mass κ (P A) ≤ mass κ (P A)^2
    nlinarith
  have weigh {f : Sample n → ℂ} {b : Sample n → ℝ} (h : ∀ A, ‖f A‖ ≤ b A) : ‖∫ A, φ A*f A ∂μ‖ ≤ ∫ A, W A*b A ∂μ :=
    FiniteMean.norm_le fun A => by
      rw [norm_mul]; exact mul_le_mul (hφ A) (h A) (norm_nonneg _) (H.W0 A)
  -- the terms of the identity
  have t1 : ‖∫ A, φ A*crossSum κ (P A) ∂μ‖ ≤ n*(5*C*(ν/x)) := by
    refine (weigh fun A => le_rfl).trans ?_
    calc _ = n*∫ A, W A*(‖crossSum κ (P A)‖/n) ∂μ := by
          rw [← integral_const_mul]; congr 1; funext A; field_simp
      _ ≤ _ := by gcongr
  have t2 : ‖∫ A, φ A*((Y A^2 : ℝ) : ℂ) ∂μ‖ ≤ C := by
    refine (weigh (b := fun A => Y A^2) fun A => ?_).trans second
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have t3 : ‖∫ A, φ A*crossSquare κ (P A) ∂μ‖ ≤ 2*(∫ A, W A*Y A ∂μ)/κ := by
    refine (weigh fun A => square_one H.k1 (P A)).trans_eq ?_
    rw [mul_div_assoc, ← integral_div, ← integral_const_mul]
    congr 1; funext A; rw [hY]; field_simp
  have t4 : ‖∫ A, φ A*((reg κ (P A) : ℝ) : ℂ) ∂μ‖ ≤ κ*C := by
    refine (weigh (b := fun A => κ*Y A) fun A => ?_).trans ?_
    · rw [Complex.norm_real, Real.norm_of_nonneg (Resolvent.reg_nonneg k _), hY]
      exact le_of_eq (by field_simp)
    · calc _ = κ*∫ A, W A*Y A ∂μ := by rw [← integral_const_mul]; congr 1; funext A; ring
        _ ≤ _ := by gcongr
  -- the identity
  set O := ∫ A, φ A*onesSum κ (P A) A ∂μ
  set X := ∫ A, φ A*crossSum κ (P A) ∂μ
  set Q := ∫ A, φ A*((Y A^2 : ℝ) : ℂ) ∂μ
  set T := ∫ A, φ A*crossSquare κ (P A) ∂μ
  set R := ∫ A, φ A*((reg κ (P A) : ℝ) : ℂ) ∂μ
  have i1 : z*∫ A, φ A*crossTrace κ (P A) ∂μ = ((√d:ℝ):ℂ)⁻¹*O+(((d/n-(tilt d s n : ℝ))/√d : ℝ) : ℂ)*X
      -((Closing.scale n*n : ℝ) : ℂ)*∫ A, φ A ∂μ+((Closing.scale n : ℝ) : ℂ)*R := by
    simp only [O, X, R, ← integral_const_mul, ← FiniteMean.add, ← FiniteMean.sub]
    congr 1; funext A
    have := trace_identity (s := s) k dp z A
    simp only [P]; push_cast at this ⊢
    linear_combination φ A*this
  have i2 : ∫ A, φ A*∑ i, ∑ j, expand κ δ₀ (P A) i j ∂μ = X+(δ₀:ℂ)*(Q-T) := by
    simp only [X, Q, T, ← integral_const_mul, ← FiniteMean.add, ← FiniteMean.sub]
    congr 1; funext A
    rw [expand_sum k, hY]; ring
  rw [i2] at ex
  have an : Closing.scale n*n = (n:ℝ)^(1/4:ℝ) := by rw [U.scale_eq]; scale []
  have sc : ((√d:ℝ):ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le s1).ne'
  have nc : (n:ℂ) ≠ 0 := by exact_mod_cast np.ne'
  set c := (tilt d s n : ℝ)*δ₀/√d with ec
  have c0 : 0 ≤ c := by have := Z.d0; positivity
  have cν : c = ν*(n*(tilt d s n : ℝ)/d) := by
    have a : δ₀ = (n:ℝ)^(3/4:ℝ)/√d := step_eq dp U
    have b : (n:ℝ)^(3/4:ℝ) = ν*n := by rw [eν]; scale []
    calc _ = (tilt d s n : ℝ)*(ν*n)/(√d*√d) := by rw [ec, a, b]; field_simp
      _ = _ := by rw [Real.mul_self_sqrt dp.le]; ring
  have c1 : c ≤ ν := by
    rw [cν]; refine mul_le_of_le_one_right νp.le ?_
    rw [div_le_one dp]; calc _ ≤ n*(d/n) := by gcongr
      _ = d := by field_simp
  have c2 : |c-ν| ≤ ν/x := by
    have : c-ν = ν*(n*(tilt d s n : ℝ)/d-1) := by rw [cν]; ring
    rw [this, abs_mul, abs_of_pos νp]
    calc _ ≤ ν*(1/x) := by gcongr; exact H.prob'
      _ = _ := by ring
  have key : z*∫ A, φ A*crossTrace κ (P A) ∂μ+((n:ℝ)^(1/4:ℝ) : ℝ)*∫ A, φ A ∂μ-(ν:ℂ)*Q =
      ((√d:ℝ):ℂ)⁻¹*(O-((tilt d s n : ℝ):ℂ)*(X+(δ₀:ℂ)*(Q-T)))+((d/n/√d : ℝ) : ℂ)*X+((c-ν : ℝ) : ℂ)*Q-(c:ℂ)*T
        +((Closing.scale n : ℝ) : ℂ)*R := by
    rw [i1, an, ec]; push_cast; field_simp; ring
  change ‖z*∫ A, φ A*crossTrace κ (P A) ∂μ+((n:ℝ)^(1/4:ℝ) : ℝ)*∫ A, φ A ∂μ-(ν:ℂ)*Q‖ ≤ _
  rw [key]
  have νx : 0 < ν/x := by positivity
  have dC : 1 ≤ d*C := one_le_mul_of_one_le_of_one_le hd.le C1
  have ex0 : 0 ≤ (tilt d s n : ℝ)*∫ A, extra κ δ₀ (P A) (v A) ∂μ :=
    mul_nonneg p0 (integral_nonneg fun A => extra_nonneg k Z.d0.le _ (v0 A))
  have u1 : ‖((√d:ℝ):ℂ)⁻¹*(O-((tilt d s n : ℝ):ℂ)*(X+(δ₀:ℂ)*(Q-T)))‖ ≤
      63*(d*C*(ν/x))+4*((tilt d s n : ℝ)*∫ A, extra κ δ₀ (P A) (v A) ∂μ) := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ s1)).trans (ex.trans ?_)
    have : ν/x ≤ d*C*(ν/x) := le_mul_of_one_le_left νx.le dC
    simp only [P] at rare places ⊢
    linarith
  have u2 : ‖((d/n/√d : ℝ) : ℂ)*X‖ ≤ 5*(d*C*(ν/x)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ d/n/√d*(n*(5*C*(ν/x))) := by gcongr
      _ = (d/√d)*(5*C*(ν/x)) := by field_simp
      _ ≤ d*(5*C*(ν/x)) := by rw [Real.div_sqrt]; gcongr
      _ = _ := by ring
  have Cd : C*(ν/x) ≤ d*C*(ν/x) := by gcongr; exact le_mul_of_one_le_left (by linarith) hd.le
  have u3 : ‖((c-ν : ℝ) : ℂ)*Q‖ ≤ d*C*(ν/x) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ ν/x*C := by gcongr
      _ = C*(ν/x) := by ring
      _ ≤ _ := Cd
  have u4 : ‖(c:ℂ)*T‖ ≤ ν*(2*(∫ A, W A*Y A ∂μ)/κ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg c0]
    exact mul_le_mul c1 t3 (norm_nonneg _) νp.le
  have u5 : ‖((Closing.scale n : ℝ) : ℂ)*R‖ ≤ d*C*(ν/x) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Closing.scale_pos n).le, U.scale_eq]
    calc _ ≤ (n:ℝ)^(-(3/4):ℝ)*((n:ℝ)^(1/16:ℝ)*C) := by gcongr; exact t4.trans (by gcongr)
      _ = C*((n:ℝ)^(-(3/4):ℝ)*(n:ℝ)^(1/16:ℝ)) := by ring
      _ ≤ C*(ν/x) := by gcongr; rw [eν]; scale [h1, h2, h3]
      _ ≤ _ := Cd
  have fin : ν*(2*(∫ A, W A*Y A ∂μ)/κ+80*d*C/x) = ν*(2*(∫ A, W A*Y A ∂μ)/κ)+80*(d*C*(ν/x)) := by ring
  change _ ≤ ν*(2*(∫ A, W A*Y A ∂μ)/κ+80*d*C/x)+4*((tilt d s n : ℝ)*∫ A, extra κ δ₀ (P A) (v A) ∂μ)
  rw [fin]
  have : 0 < d*C*(ν/x) := by positivity
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add u1 u2)) u3)) u4)) u5).trans ?_)
  linarith

end frame
end SparseEdge.Nearby.First
