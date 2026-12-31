module

public import SparseEdge.Nearby.FirstPlace
public import SparseEdge.Nearby.FirstLog
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Changes at one shift against entries at another shift

Let P and P' be the matrices at two shifts, and let one entry (i,j) of both be increased by δ₀. `turn κ k δ₀ P' i j` is the
change of ½ log det(P'*P'+κ²) plus that of min(Y',k)². We bound ∑ turn' (|m|+δ₀ x_j y_i), where m, x, y belong to P. At
places which are regular for P' the change is linear in δ₀ up to small terms. With ∑|m|² ≤ 2Y/κ and ∑|(M'²)_ij|² ≤ 2Y'/κ³ the
linear part gives δ₀ (3(Y+Y')/κ+6(1+Y²+Y'²)/κ²). There are few irregular places, and the change there is at most a logarithm
(`pair_sum`). -/
open Matrix Finset
open scoped Matrix.Norms.Frobenius
noncomputable section
namespace SparseEdge.Nearby.First
open Resolvent Eigen

/-- The square of the count, capped at k. -/
def cap (k y : ℝ) : ℝ := min y k^2

lemma cap_near {k a b : ℝ} (k0 : 0 ≤ k) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (h : |a-b| ≤ 1) :
    |cap k a-cap k b| ≤ (2*min b k+1)*|a-b| := by
  have e : cap k a-cap k b = (min a k+min b k)*(min a k-min b k) := by unfold cap; ring
  have l : |min a k-min b k| ≤ |a-b| := by
    simpa using abs_min_sub_min_le_max a k b k
  have u := (abs_le.1 (l.trans h)).2
  have p := le_min a0 k0; have q := le_min b0 k0
  rw [e, abs_mul, abs_of_nonneg (add_nonneg p q)]
  exact mul_le_mul (by linarith) l (abs_nonneg _) (by linarith)

variable {n : ℕ} {κ L δ₀ θ Λ r q S N₀ y₁ k T μ : ℝ}

/-- The change of the log-determinant and of the capped square of the count. -/
def turn (κ k δ : ℝ) (P : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) : ℝ :=
  |smoothLog κ (bump P i j δ)-smoothLog κ P|+|cap k (reg κ (bump P i j δ)/κ)-cap k (reg κ P/κ)|

lemma turn_nonneg (κ k δ : ℝ) (P : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) : 0 ≤ turn κ k δ P i j :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

/-- The entries of the square of the resolvent at the two places. -/
def slope (κ : ℝ) (P : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) : ℝ :=
  ‖(res κ P*res κ P) (.inr j) (.inl i)‖+‖(res κ P*res κ P) (.inl i) (.inr j)‖

section one
variable (k1 : 1 ≤ κ) (h1 : 1 ≤ k) (d0 : 0 ≤ δ₀) (P : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n)
include k1

lemma height_step (δ : ℝ) : |reg κ (bump P i j δ)/κ-reg κ P/κ| ≤ 1 := by
  have kp := zero_lt_one.trans_le k1
  rw [← sub_div, abs_div, abs_of_pos kp, div_le_one kp]
  exact (count_one kp P i j).trans k1

lemma sum_slope : ∑ i, ∑ j, slope κ P i j^2 ≤ 4*(reg κ P/κ)/κ^3 := by
  have kp := zero_lt_one.trans_le k1
  have a := sum_blocks kp (res κ P*res κ P)
  have b := pow_le_pow_left₀ (by positivity) (res_contract kp P (res κ P)) 2
  rw [mul_pow, norm_res_sq kp] at b
  have c : ‖res κ P*res κ P‖^2 ≤ 2*(reg κ P/κ)/κ^3 := by
    rw [le_div_iff₀ (by positivity)]
    calc _ = κ*(κ^2*‖res κ P*res κ P‖^2) := by ring
      _ ≤ κ*(2*reg κ P/κ^2) := by gcongr
      _ = _ := by field_simp
  calc _ ≤ ∑ i, ∑ j, 2*(‖(res κ P*res κ P) (.inr j) (.inl i)‖^2+‖(res κ P*res κ P) (.inl i) (.inr j)‖^2) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => add_sq_le
    _ = 2*∑ i, ∑ j, (‖(res κ P*res κ P) (.inr j) (.inl i)‖^2+‖(res κ P*res κ P) (.inl i) (.inr j)‖^2) := by
        simp only [mul_sum]
    _ ≤ 2*(2*(reg κ P/κ)/κ^3) := by linarith
    _ = _ := by ring

include h1 d0
/-- The change at a regular place. -/
lemma turn_near (h : δ₀*‖cell κ P i j‖ ≤ 1/4) : turn κ k δ₀ P i j ≤
    δ₀*(3*‖cell κ P i j‖+(2*min (reg κ P/κ) k+1)*slope κ P i j
      +(1+4*(2*min (reg κ P/κ) k+1))*(δ₀*(lo κ P j*hi κ P i))) := by
  have kp := zero_lt_one.trans_le k1
  have y (Q : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ reg κ Q/κ := div_nonneg (Resolvent.reg_nonneg kp Q) kp.le
  have xy : 0 ≤ lo κ P j*hi κ P i := mul_nonneg (lo_pos kp P j).le (hi_pos kp P i).le
  have a := log_near kp P i j d0 h
  have b := cap_near (k := k) (by linarith) (y (bump P i j δ₀)) (y P) (height_step k1 P i j δ₀)
  have c := count_near kp P i j d0 (h.trans (by norm_num))
  have e : |reg κ (bump P i j δ₀)/κ-reg κ P/κ| ≤ δ₀*slope κ P i j+4*(δ₀^2*(lo κ P j*hi κ P i)) := by
    rw [← sub_div, abs_div, abs_of_pos kp, div_le_iff₀ kp]
    refine c.trans ?_
    have : 0 ≤ 4*(δ₀^2*(lo κ P j*hi κ P i)) := by positivity
    have := mul_le_mul_of_nonneg_left k1 this
    unfold slope; linarith
  have m : 0 ≤ 2*min (reg κ P/κ) k+1 := by have := le_min (y P) (by linarith : 0 ≤ k); linarith
  have f := b.trans (mul_le_mul_of_nonneg_left e m)
  unfold turn; linarith

/-- The change at any place. -/
lemma turn_any (hT : Real.log ((1+δ₀)^2+δ₀^2)/2+3*k ≤ T) : turn κ k δ₀ P i j ≤ T := by
  have kp := zero_lt_one.trans_le k1
  have y (Q : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ reg κ Q/κ := div_nonneg (Resolvent.reg_nonneg kp Q) kp.le
  have s := height_step k1 P i j δ₀
  have b := cap_near (k := k) (by linarith) (y (bump P i j δ₀)) (y P) s
  have m := min_le_right (reg κ P/κ) k
  have m0 := le_min (y P) (by linarith : 0 ≤ k)
  have c := b.trans (mul_le_of_le_one_right (by linarith) s)
  have := log_any k1 P i j d0
  unfold turn; linarith
end one

lemma amgm {t u v : ℝ} (ht : 0 < t) : u*v ≤ (t*u^2+v^2/t)/2 := by
  have : t*u^2+v^2/t-2*(u*v) = (t*u-v)^2/t := by field_simp; ring
  have : 0 ≤ (t*u-v)^2/t := by positivity
  linarith

/-- The products at a regular place. -/
lemma place_regular {a a' h h' s c : ℝ} (a0 : 0 ≤ a) (h0 : 0 ≤ h) (h0' : 0 ≤ h') (s0 : 0 ≤ s) (c0 : 0 ≤ c)
    (k1 : 1 ≤ κ) (h1 : 1 ≤ k) (t0 : 0 < θ) (ck : c ≤ 3*k) :
    (3*a'+c*s+(1+4*c)*h')*(a+h) ≤ 3/2*(a^2+a'^2)+c/2*(κ*s^2+a^2/κ)
      +k*(3/2*(θ*a'^2+h^2/θ)+3/2*(θ*s^2+h^2/θ)+13/2*(θ*a^2+h'^2/θ)+13/2*(h^2+h'^2)) := by
  have kp := zero_lt_one.trans_le k1
  have e1 : a'*a ≤ (a^2+a'^2)/2 := by nlinarith [sq_nonneg (a-a')]
  have e2 := mul_le_mul_of_nonneg_left (amgm (u := s) (v := a) kp) c0
  have e3 : a'*h ≤ k*((θ*a'^2+h^2/θ)/2) :=
    (amgm t0).trans (le_mul_of_one_le_left (by positivity) h1)
  have e4 : c*(s*h) ≤ 3*k*((θ*s^2+h^2/θ)/2) := mul_le_mul ck (amgm t0) (by positivity) (by positivity)
  have b : 1+4*c ≤ 13*k := by linarith
  have e5 : (1+4*c)*(a*h') ≤ 13*k*((θ*a^2+h'^2/θ)/2) := mul_le_mul b (amgm t0) (by positivity) (by positivity)
  have e6 : (1+4*c)*(h'*h) ≤ 13*k*((h^2+h'^2)/2) :=
    mul_le_mul b (by nlinarith [sq_nonneg (h-h')]) (by positivity) (by positivity)
  linarith

/-- The entry at the shift of the expansion. -/
def reach (κ δ₀ : ℝ) (P : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) : ℝ := ‖cell κ P i j‖+δ₀*(lo κ P j*hi κ P i)

/-- Sums of squares which do not need the diagonal bound. -/
lemma cell_height (k1 : 1 ≤ κ) (P : Matrix (Fin n) (Fin n) ℂ) :
    ∑ i, ∑ j, ‖cell κ P i j‖^2 ≤ 2*(reg κ P/κ)/κ := by
  have := sum_cell (zero_lt_one.trans_le k1) P
  rwa [show 2*(reg κ P/κ)/κ = 2*reg κ P/κ^2 by ring]

/-- The sum of the squares of the second order terms. -/
lemma sum_second (Z : Sizes κ L δ₀ θ Λ r q S N₀ y₁) {P : Matrix (Fin n) (Fin n) ℂ} (g : Good κ L r q S N₀ P) :
    ∑ i, ∑ j, (δ₀*(lo κ P j*hi κ P i))^2 ≤ θ^3*mass κ P^2 := by
  have d0 := Z.d0; have t0 := Z.t0
  calc _ ≤ ∑ i, ∑ j, θ^3*(lo κ P j*hi κ P i) := sum_le_sum fun i _ => sum_le_sum fun j _ => by
        refine (mul_pow _ _ 2).trans_le ((diag_bound Z g i j).1.trans_eq ?_)
        field_simp
    _ = θ^3*∑ i, ∑ j, lo κ P j*hi κ P i := by simp only [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_diag (zero_lt_one.trans_le Z.k1) P) (by positivity)

variable {P P' : Matrix (Fin n) (Fin n) ℂ}

/-- The irregular places. -/
lemma pair_irregular (Z : Sizes κ L δ₀ θ Λ r q S N₀ y₁) (g : Good κ L r q S N₀ P) (g' : Good κ L r q S N₀ P') (yp : 0 < y₁)
    (hμ : 0 < μ) :
    ∑ i, ∑ j, (if θ < δ₀*‖cell κ P' i j‖ then reach κ δ₀ P i j else 0) ≤
      δ₀*(2*μ*mass κ P^2+μ⁻¹*(θ^2)⁻¹*(4*S+2*mass κ P'^2/y₁)) := by
  have d0 := Z.d0; have t0 := Z.t0; have kp := zero_lt_one.trans_le Z.k1
  have n1 := mass_one kp P
  have t3 : θ^3 ≤ 1 := pow_le_one₀ t0.le (Z.t1.trans (by norm_num))
  have pt (i j : Fin n) : (if θ < δ₀*‖cell κ P' i j‖ then reach κ δ₀ P i j else 0) ≤
      δ₀*μ/2*‖cell κ P i j‖^2+δ₀*μ/2*(δ₀*(lo κ P j*hi κ P i))^2
        +δ₀*(μ⁻¹*(θ^2)⁻¹)*(if θ < δ₀*‖cell κ P' i j‖ then ‖cell κ P' i j‖^2 else 0) := by
    split_ifs with h
    · have b : 1/(δ₀*μ) ≤ δ₀*(μ⁻¹*(θ^2)⁻¹)*‖cell κ P' i j‖^2 := by
        have : θ^2 ≤ (δ₀*‖cell κ P' i j‖)^2 := pow_le_pow_left₀ t0.le h.le 2
        rw [div_le_iff₀ (by positivity)]
        calc (1:ℝ) = (θ^2)⁻¹*θ^2 := (inv_mul_cancel₀ (by positivity)).symm
          _ ≤ (θ^2)⁻¹*(δ₀*‖cell κ P' i j‖)^2 := by gcongr
          _ = _ := by field_simp
      have a1 := amgm (u := ‖cell κ P i j‖) (v := 1) (mul_pos d0 hμ)
      have a2 := amgm (u := δ₀*(lo κ P j*hi κ P i)) (v := 1) (mul_pos d0 hμ)
      rw [one_pow] at a1 a2
      unfold reach; linarith
    · positivity
  have s1 := sum_cell_mass kp P Z.k1
  have s2 := sum_second Z g
  have s3 := irregular_mass Z g'
  have s4 : (if y₁ < mass κ P' then 2*mass κ P' else 0) ≤ 2*mass κ P'^2/y₁ := by
    have n1' := mass_one kp P'
    split_ifs with h
    · rw [le_div_iff₀ yp]; nlinarith
    · positivity
  have i0 : 0 ≤ δ₀*(μ⁻¹*(θ^2)⁻¹) := by positivity
  have m0 : 0 ≤ δ₀*μ/2 := by positivity
  calc _ ≤ _ := sum_le_sum fun i _ => sum_le_sum fun j _ => pt i j
    _ = δ₀*μ/2*(∑ i, ∑ j, ‖cell κ P i j‖^2)+δ₀*μ/2*(∑ i, ∑ j, (δ₀*(lo κ P j*hi κ P i))^2)
        +δ₀*(μ⁻¹*(θ^2)⁻¹)*(∑ i, ∑ j, if θ < δ₀*‖cell κ P' i j‖ then ‖cell κ P' i j‖^2 else 0) := by
        simp only [sum_add_distrib, mul_sum]
    _ ≤ δ₀*μ/2*(2*mass κ P)+δ₀*μ/2*(θ^3*mass κ P^2)+δ₀*(μ⁻¹*(θ^2)⁻¹)*(4*S+2*mass κ P'^2/y₁) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left s1 m0) (mul_le_mul_of_nonneg_left s2 m0))
          (mul_le_mul_of_nonneg_left (by linarith) i0)
    _ ≤ _ := by
        have a : mass κ P ≤ mass κ P^2 := by nlinarith
        have b : θ^3*mass κ P^2 ≤ mass κ P^2 := mul_le_of_le_one_left (by positivity) t3
        have c := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left a zero_le_two) b) m0
        have : 0 ≤ δ₀*μ*mass κ P^2 := by positivity
        linarith

/-- The bounds for the regular places, summed. -/
lemma sum_regular {a a' h h' s : Fin n → Fin n → ℝ} {c Y Y' : ℝ} (k1 : 1 ≤ κ) (t0 : 0 < θ) (t1 : θ ≤ 1) (k0 : 0 ≤ k)
    (cY : c ≤ 1+2*Y') (y0 : 0 ≤ Y) (y0' : 0 ≤ Y') (A : ∑ i, ∑ j, a i j^2 ≤ 2*Y/κ)
    (A' : ∑ i, ∑ j, a' i j^2 ≤ 2*Y'/κ) (H : ∑ i, ∑ j, h i j^2 ≤ θ^3*(1+Y)^2) (H' : ∑ i, ∑ j, h' i j^2 ≤ θ^3*(1+Y')^2)
    (U : ∑ i, ∑ j, s i j^2 ≤ 4*Y'/κ^3) :
    ∑ i, ∑ j, (3/2*(a i j^2+a' i j^2)+c/2*(κ*s i j^2+a i j^2/κ)
      +k*(3/2*(θ*a' i j^2+h i j^2/θ)+3/2*(θ*s i j^2+h i j^2/θ)+13/2*(θ*a i j^2+h' i j^2/θ)+13/2*(h i j^2+h' i j^2))) ≤
    3*((Y+Y')/κ)+6*((1+Y^2+Y'^2)/κ^2)+23*(k*θ)*((1+Y)^2+(1+Y')^2) := by
  have kp := zero_lt_one.trans_le k1
  have split : ∑ i, ∑ j, (3/2*(a i j^2+a' i j^2)+c/2*(κ*s i j^2+a i j^2/κ)
        +k*(3/2*(θ*a' i j^2+h i j^2/θ)+3/2*(θ*s i j^2+h i j^2/θ)+13/2*(θ*a i j^2+h' i j^2/θ)+13/2*(h i j^2+h' i j^2))) =
      3/2*((∑ i, ∑ j, a i j^2)+∑ i, ∑ j, a' i j^2)+c/2*(κ*(∑ i, ∑ j, s i j^2)+(∑ i, ∑ j, a i j^2)/κ)
        +k*(3/2*(θ*(∑ i, ∑ j, a' i j^2)+(∑ i, ∑ j, h i j^2)/θ)+3/2*(θ*(∑ i, ∑ j, s i j^2)+(∑ i, ∑ j, h i j^2)/θ)
          +13/2*(θ*(∑ i, ∑ j, a i j^2)+(∑ i, ∑ j, h' i j^2)/θ)+13/2*((∑ i, ∑ j, h i j^2)+∑ i, ∑ j, h' i j^2)) := by
    simp only [← mul_sum, sum_add_distrib, sum_div]
  rw [split]
  have p0 : 0 ≤ ∑ i, ∑ j, a i j^2 := sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _
  have p4 : 0 ≤ ∑ i, ∑ j, s i j^2 := sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _
  generalize ∑ i, ∑ j, a i j^2 = Sa at *
  generalize ∑ i, ∑ j, a' i j^2 = Sa' at *
  generalize ∑ i, ∑ j, h i j^2 = Sh at *
  generalize ∑ i, ∑ j, h' i j^2 = Sh' at *
  generalize ∑ i, ∑ j, s i j^2 = Ss at *
  have m1 : 3/2*(Sa+Sa') ≤ 3*((Y+Y')/κ) := by
    rw [show 3*((Y+Y')/κ) = 3/2*(2*Y/κ+2*Y'/κ) by ring]; linarith
  have m2 : c/2*(κ*Ss+Sa/κ) ≤ 6*((1+Y^2+Y'^2)/κ^2) := by
    have e : κ*Ss+Sa/κ ≤ κ*(4*Y'/κ^3)+(2*Y/κ)/κ :=
      add_le_add (mul_le_mul_of_nonneg_left U kp.le) (div_le_div_of_nonneg_right A kp.le)
    calc _ ≤ (1+2*Y')/2*(κ*(4*Y'/κ^3)+(2*Y/κ)/κ) := mul_le_mul (by linarith) e (by positivity) (by positivity)
      _ = ((1+2*Y')*(2*Y'+Y))/κ^2 := by field_simp; ring
      _ ≤ (6*(1+Y^2+Y'^2))/κ^2 := div_le_div_of_nonneg_right
          (by nlinarith [sq_nonneg (Y-Y'), sq_nonneg (Y-1), sq_nonneg (Y'-1)]) (by positivity)
      _ = _ := by ring
  have b1 : Sa ≤ 2*(1+Y)^2 := A.trans ((div_le_self (by positivity) k1).trans (by nlinarith))
  have b2 : Sa' ≤ 2*(1+Y')^2 := A'.trans ((div_le_self (by positivity) k1).trans (by nlinarith))
  have b3 : Ss ≤ 4*(1+Y')^2 := U.trans ((div_le_self (by positivity) (one_le_pow₀ k1)).trans (by nlinarith))
  have t2 : θ^2 ≤ θ := by nlinarith
  have t3 : θ^3 ≤ θ := by nlinarith [mul_le_mul_of_nonneg_left t2 t0.le]
  have q {X Z : ℝ} (hX : X ≤ θ^3*Z) (hZ : 0 ≤ Z) : X/θ ≤ θ*Z ∧ X ≤ θ*Z := by
    refine ⟨?_, hX.trans (mul_le_mul_of_nonneg_right t3 hZ)⟩
    rw [div_le_iff₀ t0]
    have := mul_le_mul_of_nonneg_right t2 (mul_nonneg t0.le hZ)
    linarith [show θ^2*(θ*Z) = θ^3*Z by ring, show θ*(θ*Z) = θ*Z*θ by ring]
  obtain ⟨c1, c3⟩ := q H (sq_nonneg _)
  obtain ⟨c2, c4⟩ := q H' (sq_nonneg _)
  have m3 : k*(3/2*(θ*Sa'+Sh/θ)+3/2*(θ*Ss+Sh/θ)+13/2*(θ*Sa+Sh'/θ)+13/2*(Sh+Sh')) ≤ 23*(k*θ)*((1+Y)^2+(1+Y')^2) := by
    rw [show 23*(k*θ)*((1+Y)^2+(1+Y')^2) = k*(23*(θ*(1+Y)^2+θ*(1+Y')^2)) by ring]
    refine mul_le_mul_of_nonneg_left ?_ k0
    have d1 := mul_le_mul_of_nonneg_left b1 t0.le
    have d2 := mul_le_mul_of_nonneg_left b2 t0.le
    have d3 := mul_le_mul_of_nonneg_left b3 t0.le
    have : 0 ≤ θ*(1+Y)^2 := by positivity
    have : 0 ≤ θ*(1+Y')^2 := by positivity
    linarith
  linarith

/-- The regular places. -/
lemma pair_regular (Z : Sizes κ L δ₀ θ Λ r q S N₀ y₁) (g : Good κ L r q S N₀ P) (g' : Good κ L r q S N₀ P') (h1 : 1 ≤ k) :
    ∑ i, ∑ j, (if θ < δ₀*‖cell κ P' i j‖ then 0 else turn κ k δ₀ P' i j*reach κ δ₀ P i j) ≤
      δ₀*(3*((reg κ P/κ+reg κ P'/κ)/κ)+6*((1+(reg κ P/κ)^2+(reg κ P'/κ)^2)/κ^2)+23*(k*θ)*(mass κ P^2+mass κ P'^2)) := by
  have d0 := Z.d0; have t0 := Z.t0; have k1 := Z.k1; have kp := zero_lt_one.trans_le k1
  have y0 : 0 ≤ reg κ P/κ := div_nonneg (Resolvent.reg_nonneg kp P) kp.le
  have y0' : 0 ≤ reg κ P'/κ := div_nonneg (Resolvent.reg_nonneg kp P') kp.le
  have m0 := le_min y0' (by linarith : 0 ≤ k)
  have c0 : 0 ≤ 2*min (reg κ P'/κ) k+1 := by linarith
  have ck : 2*min (reg κ P'/κ) k+1 ≤ 3*k := by have := min_le_right (reg κ P'/κ) k; linarith
  have cY : 2*min (reg κ P'/κ) k+1 ≤ 1+2*(reg κ P'/κ) := by have := min_le_left (reg κ P'/κ) k; linarith
  have hh (Q : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) : 0 ≤ δ₀*(lo κ Q j*hi κ Q i) :=
    mul_nonneg d0.le (mul_nonneg (lo_pos kp Q j).le (hi_pos kp Q i).le)
  have b := sum_regular k1 t0 (Z.t1.trans (by norm_num)) (by linarith : 0 ≤ k) cY y0 y0' (cell_height k1 P)
    (cell_height k1 P') (sum_second Z g) (sum_second Z g') (sum_slope k1 P')
  refine le_trans ?_ (mul_le_mul_of_nonneg_left b d0.le)
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  split_ifs with t
  · positivity
  · have u := turn_near k1 h1 d0.le P' i j ((not_lt.1 t).trans Z.t1)
    refine (mul_le_mul_of_nonneg_right u (add_nonneg (norm_nonneg _) (hh P i j))).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (place_regular (norm_nonneg _) (hh P i j) (hh P' i j)
      (add_nonneg (norm_nonneg _) (norm_nonneg _)) c0 k1 h1 t0 ck) d0.le

/-- **The sum over all places** for two good matrices. -/
theorem pair_sum (Z : Sizes κ L δ₀ θ Λ r q S N₀ y₁) (g : Good κ L r q S N₀ P) (g' : Good κ L r q S N₀ P') (yp : 0 < y₁)
    (hμ : 0 < μ) (h1 : 1 ≤ k) (hT : Real.log ((1+δ₀)^2+δ₀^2)/2+3*k ≤ T) :
    ∑ i, ∑ j, turn κ k δ₀ P' i j*reach κ δ₀ P i j ≤
      δ₀*(3*((reg κ P/κ+reg κ P'/κ)/κ)+6*((1+(reg κ P/κ)^2+(reg κ P'/κ)^2)/κ^2)+23*(k*θ)*(mass κ P^2+mass κ P'^2)
        +T*(2*μ*mass κ P^2+μ⁻¹*(θ^2)⁻¹*(4*S+2*mass κ P'^2/y₁))) := by
  have d0 := Z.d0; have k1 := Z.k1; have kp := zero_lt_one.trans_le k1
  have T0 : 0 ≤ T := by
    refine (add_nonneg (div_nonneg (Real.log_nonneg ?_) zero_le_two) (by linarith)).trans hT
    nlinarith [sq_nonneg δ₀]
  have e (i j : Fin n) : turn κ k δ₀ P' i j*reach κ δ₀ P i j ≤
      (if θ < δ₀*‖cell κ P' i j‖ then 0 else turn κ k δ₀ P' i j*reach κ δ₀ P i j)
        +T*(if θ < δ₀*‖cell κ P' i j‖ then reach κ δ₀ P i j else 0) := by
    have r0 : 0 ≤ reach κ δ₀ P i j :=
      add_nonneg (norm_nonneg _) (mul_nonneg d0.le (mul_nonneg (lo_pos kp P j).le (hi_pos kp P i).le))
    split_ifs
    · rw [zero_add]; exact mul_le_mul_of_nonneg_right (turn_any k1 h1 d0.le P' i j hT) r0
    · simp
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => e i j).trans ?_
  have := pair_regular Z g g' h1
  have := mul_le_mul_of_nonneg_left (pair_irregular (μ := μ) Z g g' yp hμ) T0
  simp only [sum_add_distrib, ← mul_sum]
  linarith

/-- The sum over all places without the diagonal bound. -/
theorem pair_crude (k1 : 1 ≤ κ) (h1 : 1 ≤ k) (d0 : 0 ≤ δ₀) (P P' : Matrix (Fin n) (Fin n) ℂ) (np : (0:ℝ) < n)
    (hT : Real.log ((1+δ₀)^2+δ₀^2)/2+3*k ≤ T) :
    ∑ i, ∑ j, turn κ k δ₀ P' i j*reach κ δ₀ P i j ≤ T*(2*(n*mass κ P)+δ₀*mass κ P^2) := by
  have kp := zero_lt_one.trans_le k1
  have n1 := mass_one kp P
  have T0 : 0 ≤ T := by
    refine (add_nonneg (div_nonneg (Real.log_nonneg ?_) zero_le_two) (by linarith)).trans hT
    nlinarith [sq_nonneg δ₀]
  have r0 i j : 0 ≤ reach κ δ₀ P i j :=
    add_nonneg (norm_nonneg _) (mul_nonneg d0 (mul_nonneg (lo_pos kp P j).le (hi_pos kp P i).le))
  calc _ ≤ ∑ i, ∑ j, T*(n/2*‖cell κ P i j‖^2+1/n/2+δ₀*(lo κ P j*hi κ P i)) := by
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul (turn_any k1 h1 d0 P' i j hT) ?_ (r0 i j) T0
        have := amgm (u := ‖cell κ P i j‖) (v := 1) np
        rw [one_pow] at this
        unfold reach; linarith
    _ = T*(n/2*(∑ i, ∑ j, ‖cell κ P i j‖^2)+n/2+δ₀*∑ i, ∑ j, lo κ P j*hi κ P i) := by
        simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
    _ ≤ T*(n/2*(2*mass κ P)+n/2*mass κ P+δ₀*mass κ P^2) := by
        have a := sum_cell_mass kp P k1
        have b := sum_diag kp P
        gcongr
        exact le_mul_of_one_le_right (by positivity) n1
    _ ≤ _ := by
        have : 0 ≤ n*mass κ P := by positivity
        gcongr; linarith

end SparseEdge.Nearby.First
