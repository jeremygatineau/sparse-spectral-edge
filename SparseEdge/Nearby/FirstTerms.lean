module

public import SparseEdge.Nearby.FirstSmall
public import SparseEdge.Nearby.FirstTrace

@[expose] public section


/-! # The constant direction

At one n and one shift with the facts of `Frame`, the mean of W|X|/n is at most a constant times n^(-1/4)/x (`frame_sum`),
where X = 1ᵀM₂₁1. Up to a small power of n for the mass, X is compared with the auxiliary width L = n^(3/16-α), where the
count is controlled by the weight. Above that value the tail bound and a crude bound suffice. The trace t = Tr M₂₁M₂₁ᵀ is
bounded by twice the mass over κ only (`square_one`). -/
open MeasureTheory ProbabilityTheory Matrix Finset Function
open scoped Matrix.Norms.Frobenius
noncomputable section
namespace SparseEdge.Nearby.First
open Resolvent SingularValues MicroLaw MicroLaw.Drift MicroLaw.Replace.Decor

variable {n : ℕ} {d s κ : ℝ} {z : ℂ} {α β B C x g : ℝ} {W : Sample n → ℝ} {E F : Set (Sample n)}

lemma square_one (k1 : 1 ≤ κ) (P : Matrix (Fin n) (Fin n) ℂ) : ‖crossSquare κ P‖ ≤ 2*(reg κ P/κ^2) := by
  have k := zero_lt_one.trans_le k1
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => norm_sum_le _ _).trans ?_)
  simp only [norm_pow]
  exact (sum_cell k P).trans_eq (by ring)

lemma reg_mass (k1 : 1 ≤ κ) (P : Matrix (Fin n) (Fin n) ℂ) : reg κ P/κ^2 ≤ mass κ P ∧ reg κ P/κ ≤ mass κ P := by
  have k := zero_lt_one.trans_le k1
  have r := Resolvent.reg_nonneg k P
  have a : reg κ P/κ^2 ≤ reg κ P/κ := div_le_div_of_nonneg_left r k (by nlinarith)
  have : reg κ P/κ ≤ mass κ P := by unfold mass; linarith
  exact ⟨a.trans this, this⟩

variable (H : Frame d s κ α β B C x g z W E F)
include H

/-- The mean of the squared mass above y. -/
lemma frame_tail {y : ℝ} (y0 : C ≤ y) (y1 : y ≤ x^100) :
    ∫ A, (F ∩ {A | y < mass κ (units d s z A)}).indicator (fun A => mass κ (units d s z A)^2) A
      ∂bernoulliMatrix n (tilt d s n) ≤ 2*C/y := by
  have yp : 0 < y := (zero_lt_one.trans_le H.C1).trans_le y0
  have C1 := H.C1
  refine (H.tail y y0).trans ?_
  have : 1/x^100 ≤ 1/y := one_div_le_one_div_of_le yp y1
  calc _ ≤ C*(1/y+1/y) := by gcongr
    _ = _ := by ring

/-- The count at the auxiliary width. -/
lemma frame_low {A : Sample n} (f : A ∈ F) : 0 < width₀ n g ∧ κ ≤ width₀ n g ∧
    √(2*reg (width₀ n g) (units d s z A)/width₀ n g^2) ≤ 9*width₀ n g^(-(1/3):ℝ) ∧
    mass (width₀ n g) (units d s z A) ≤ 41*width₀ n g^(1/3:ℝ) := by
  have U := H.unit
  have np := U.np; have gp := U.gp
  have h1 := U.x1; have h2 := U.xg; have h3 := U.gn; have kT := H.kT; have k := zero_lt_one.trans_le H.k1
  have Lp : 0 < width₀ n g := by unfold width₀; positivity
  have L1 : 1 ≤ width₀ n g := by unfold width₀; scale [h1, h2, h3]
  have r := H.low A f
  refine ⟨Lp, kT.trans (by unfold width₀; scale [h1, h2, h3]), ?_, ?_⟩
  · refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    have : (9*width₀ n g^(-(1/3):ℝ))^2*width₀ n g^2 = 81*width₀ n g^(4/3:ℝ) := by scale []
    rw [this]; have : 0 < width₀ n g^(4/3:ℝ) := by positivity
    linarith
  · have a : reg (width₀ n g) (units d s z A)/width₀ n g ≤ 40*width₀ n g^(1/3:ℝ) := by
      rw [div_le_iff₀ Lp]; exact r.trans_eq (by scale [])
    have b : 1 ≤ width₀ n g^(1/3:ℝ) := by scale [L1]
    unfold mass; linarith

/-- **The term X.** -/
theorem frame_sum (rate : ∀ l : ℝ, 1 ≤ l → l*(n:ℝ)^(-(1/4):ℝ) ≤ 1 → ∀ b : Bool,
      ∫ A, (mass l (units d s z A))⁻¹^2*(edge l (if b then Sum.inr else Sum.inl) (units d s z A)^2/n)
        ∂bernoulliMatrix n (tilt d s n) ≤ x*((n:ℝ)^(-(1/4):ℝ))^2/l^2) :
    ∫ A, W A*(‖crossSum κ (units d s z A)‖/n) ∂bernoulliMatrix n (tilt d s n) ≤ 5*C*((n:ℝ)^(-(1/4):ℝ)/x) := by
  have U := H.unit
  have np := U.np; have gp := U.gp; have xp := U.xp; have k := zero_lt_one.trans_le H.k1; have kT := H.kT
  have h1 := U.x1; have h2 := U.xg; have h3 := U.gn; have h4 := U.n1; have x9 := H.x9; have C1 := H.C1
  have Cx := H.Cx
  set L := width₀ n g with eL
  have Lp : 0 < L := by rw [eL]; unfold width₀; positivity
  have L1 : 1 ≤ L := by rw [eL]; unfold width₀; scale [h1, h2, h3]
  set ν := (n:ℝ)^(-(1/4):ℝ) with eν
  have νp : 0 < ν := by positivity
  have r1 := rate κ H.k1 (by
    calc _ ≤ (n:ℝ)^(1/16:ℝ)*ν := by gcongr
      _ ≤ 1 := by rw [eν]; scale [h4]) true
  have r2 := rate L L1 (by rw [eL, eν]; unfold width₀; scale [h1, h2, h3]) true
  have r3 := rate L L1 (by rw [eL, eν]; unfold width₀; scale [h1, h2, h3]) false
  simp only [ite_true, Bool.false_eq_true, ite_false] at r1 r2 r3
  let u := fun A : Sample n => (mass κ (units d s z A))⁻¹^2*(edge κ Sum.inr (units d s z A)^2/n)
  let v := fun A : Sample n => (mass L (units d s z A))⁻¹^2*(edge L Sum.inr (units d s z A)^2/n)
  let w := fun A : Sample n => (mass L (units d s z A))⁻¹^2*(edge L Sum.inl (units d s z A)^2/n)
  let I := fun A : Sample n => (F ∩ {A | x^4 < mass κ (units d s z A)}).indicator (fun A => mass κ (units d s z A)^2) A
  have I0 (A) : 0 ≤ I A := Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
  -- a product of two numbers in terms of their squares
  have amgm {a b t : ℝ} (tp : 0 < t) : a*b ≤ t*a^2+1/t*b^2 := by
    have e : t*a^2+1/t*b^2-a*b = ((t*a-b/2)^2+3/4*b^2)/t := by field_simp; ring
    have : 0 ≤ ((t*a-b/2)^2+3/4*b^2)/t := by positivity
    linarith
  have pt (A : Sample n) : W A*(‖crossSum κ (units d s z A)‖/n) ≤
      41*L^(1/3:ℝ)*(L/ν*v A+ν/L)+L*x^4*(41*L^(1/3:ℝ))*(1/L*u A+L*w A)+(ν*x^2*I A+1/(ν*x^2)*u A) := by
    have u0 : 0 ≤ u A := by positivity
    have v0 : 0 ≤ v A := by positivity
    have w0 : 0 ≤ w A := by positivity
    by_cases c : W A = 0
    · rw [c, zero_mul]; have := I0 A; positivity
    have f := H.self A c
    obtain ⟨-, kL, -, m⟩ := frame_low H f
    rw [← eL] at m kL
    refine (mul_le_of_le_one_left (by positivity) (H.W1 A)).trans ?_
    set P := units d s z A
    have m1 := mass_one k P
    have mL := mass_one Lp P
    have sn : 0 < √(n:ℝ) := Real.sqrt_pos.2 np
    have ss : √(n:ℝ)*√n = n := Real.mul_self_sqrt np.le
    -- the normalized norms
    have eu : u A = ((mass κ P)⁻¹*(edge κ Sum.inr P/√n))^2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt np.le]
    have ev : v A = ((mass L P)⁻¹*(edge L Sum.inr P/√n))^2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt np.le]
    have ew : w A = ((mass L P)⁻¹*(edge L Sum.inl P/√n))^2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt np.le]
    have pull {l : ℝ} (hl : 1 ≤ mass l P) (e : Fin n → Fin n ⊕ Fin n) :
        edge l e P = √n*(mass l P*((mass l P)⁻¹*(edge l e P/√n))) := by
      have : mass l P ≠ 0 := by positivity
      field_simp
    have a0 : 0 ≤ (mass κ P)⁻¹*(edge κ Sum.inr P/√n) := by unfold edge; positivity
    have b0 : 0 ≤ (mass L P)⁻¹*(edge L Sum.inr P/√n) := by unfold edge; positivity
    have c0 : 0 ≤ (mass L P)⁻¹*(edge L Sum.inl P/√n) := by unfold edge; positivity
    have pa := pull m1 Sum.inr; have pb := pull mL Sum.inr; have pc := pull mL Sum.inl
    rw [eu, ev, ew] at *
    generalize (mass κ P)⁻¹*(edge κ Sum.inr P/√n) = a at *
    generalize (mass L P)⁻¹*(edge L Sum.inr P/√n) = b at *
    generalize (mass L P)⁻¹*(edge L Sum.inl P/√n) = c at *
    have p1 : 0 ≤ 41*L^(1/3:ℝ)*(L/ν*b^2+ν/L) := by positivity
    have p2 : 0 ≤ L*x^4*(41*L^(1/3:ℝ))*(1/L*a^2+L*c^2) := by positivity
    by_cases l : x^4 < mass κ P
    · have : I A = mass κ P^2 := Set.indicator_of_mem (show A ∈ F ∩ _ from ⟨f, l⟩) _
      rw [this]
      have h := sum_one (κ := κ) P
      have : ‖crossSum κ P‖/n ≤ mass κ P*a := by
        rw [div_le_iff₀ np]
        calc _ ≤ √n*(√n*(mass κ P*a)) := by rw [← pa]; exact h
          _ = _ := by rw [← mul_assoc, ss]; ring
      have := amgm (a := mass κ P) (b := a) (t := ν*x^2) (by positivity)
      linarith
    · have l := not_lt.1 l
      have h := sum_two k kL P
      have i0 := I0 A
      have : ‖crossSum κ P‖/n ≤ mass L P*b+L*((mass κ P*a)*(mass L P*c)) := by
        rw [div_le_iff₀ np]
        calc _ ≤ √n*(√n*(mass L P*b))+L*(√n*(mass κ P*a)*(√n*(mass L P*c))) := by
              rw [← pa, ← pb, ← pc]; exact h
          _ = (√n*√n)*(mass L P*b+L*((mass κ P*a)*(mass L P*c))) := by ring
          _ = _ := by rw [ss]; ring
      have q1 : b ≤ L/ν*b^2+ν/L := by
        have := amgm (a := b) (b := 1) (t := L/ν) (by positivity)
        rw [mul_one, one_pow, mul_one, one_div_div] at this; exact this
      have q2 : a*c ≤ 1/L*a^2+L*c^2 := by
        have := amgm (a := a) (b := c) (t := 1/L) (by positivity)
        rwa [one_div_one_div] at this
      have q3 : 0 ≤ ν*x^2*I A+1/(ν*x^2)*a^2 := by positivity
      calc _ ≤ mass L P*b+L*((mass κ P*a)*(mass L P*c)) := this
        _ = mass L P*b+L*mass κ P*mass L P*(a*c) := by ring
        _ ≤ 41*L^(1/3:ℝ)*(L/ν*b^2+ν/L)+L*x^4*(41*L^(1/3:ℝ))*(1/L*a^2+L*c^2) := by gcongr
        _ ≤ _ := by linarith
  refine (FiniteMean.mono pt).trans ?_
  rw [FiniteMean.add, FiniteMean.add, FiniteMean.add, integral_const_mul, FiniteMean.add, integral_const_mul,
    FiniteMean.const, integral_const_mul, FiniteMean.add, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul]
  have t := frame_tail H (y := x^4) (Cx.trans (by scale [h1])) (by scale [h1])
  have r1' : ∫ A, u A ∂bernoulliMatrix n (tilt d s n) ≤ x*ν^2 := by
    refine r1.trans (div_le_self (by positivity) (one_le_pow₀ H.k1))
  have e1 : 41*L^(1/3:ℝ)*(L/ν*(x*ν^2/L^2)+ν/L) ≤ 1/2*(ν/x) := by
    have : L/ν*(x*ν^2/L^2)+ν/L ≤ 2*(x*ν/L) := by
      have : L/ν*(x*ν^2/L^2) = x*ν/L := by field_simp
      have : ν/L ≤ x*ν/L := by gcongr; nlinarith
      linarith
    calc _ ≤ 41*L^(1/3:ℝ)*(2*(x*ν/L)) := by gcongr
      _ ≤ _ := by rw [eL, eν]; unfold width₀; scale [h1, h2, h3, x9]
  have e2 : L*x^4*(41*L^(1/3:ℝ))*(1/L*(x*ν^2)+L*(x*ν^2/L^2)) ≤ 1/2*(ν/x) := by
    have : 1/L*(x*ν^2)+L*(x*ν^2/L^2) = 2*(x*ν^2/L) := by field_simp; ring
    rw [this, eL, eν]; unfold width₀; scale [h1, h2, h3, x9]
  have e3 : ν*x^2*(2*C/x^4)+1/(ν*x^2)*(x*ν^2) ≤ 3*C*(ν/x) := by
    have a : ν*x^2*(2*C/x^4) ≤ 2*C*(ν/x) := by
      calc _ = 2*C*(ν*x^2/x^4) := by ring
        _ ≤ _ := by gcongr 2*C*?_; scale [h1]
    have b : 1/(ν*x^2)*(x*ν^2) = ν/x := by field_simp
    have : ν/x ≤ C*(ν/x) := le_mul_of_one_le_left (by positivity) C1
    linarith
  have e4 : ν/x ≤ C*(ν/x) := le_mul_of_one_le_left (by positivity) C1
  calc _ ≤ 41*L^(1/3:ℝ)*(L/ν*(x*ν^2/L^2)+ν/L)+L*x^4*(41*L^(1/3:ℝ))*(1/L*(x*ν^2)+L*(x*ν^2/L^2))
        +(ν*x^2*(2*C/x^4)+1/(ν*x^2)*(x*ν^2)) := by gcongr
    _ ≤ 5*C*(ν/x) := by
      have : 0 ≤ ν/x := by positivity
      linarith

end SparseEdge.Nearby.First
