module

public import SparseEdge.Nearby.FirstPair
public import SparseEdge.Nearby.FirstTrace

@[expose] public section


/-! # Changes at one shift against entries at another shift, in the mean

`frame_pair` is the mean of `pair_sum` with the weight W, under the conditions `Frame` at both shifts with the same
parameters. The sum over the places, times the probability p of an edge, is at most

    n^(-1/4) (6√d E W [(Y+Y')/κ+(1+Y²+Y'²)/κ²] + 60 d C k/x). -/
open MeasureTheory ProbabilityTheory Matrix Finset Function
open scoped Matrix.Norms.Frobenius
noncomputable section
namespace SparseEdge.Nearby.First
open Resolvent SingularValues MicroLaw MicroLaw.Drift Real

variable {n : ℕ} {d s κ k : ℝ} {z z' : ℂ} {α β B C x g : ℝ} {W : Sample n → ℝ} {E F E' F' : Set (Sample n)}

/-- The error of the main part. -/
def pairMean (κ : ℝ) (P P' : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (reg κ P/κ+reg κ P'/κ)/κ+(1+(reg κ P/κ)^2+(reg κ P'/κ)^2)/κ^2

/-- The sum over the places. -/
def pairTotal (κ k δ₀ : ℝ) (P P' : Matrix (Fin n) (Fin n) ℂ) : ℝ := ∑ i, ∑ j, turn κ k δ₀ P' i j*reach κ δ₀ P i j

section units
variable (U : Units α β B n x g) (x9 : 1000 ≤ x)
include U x9

/-- The size of the irregular part. -/
lemma Units.irregular_small : 4*x^5*(54*width₁ n x^(-(2/3):ℝ)) ≤ 1/x ∧ 2*x^5/cutOf n x ≤ 1/x := by
  have np := U.np; have xp := U.xp; have x1 := U.x1
  have r0 : 0 < (n:ℝ)^(1/6:ℝ) := rpow_pos_of_pos np _
  have r : x^25 ≤ (n:ℝ)^(1/6:ℝ) := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 6 ≠ 0) r0.le ?_
    rw [← rpow_natCast ((n:ℝ)^(1/6:ℝ)), ← rpow_mul np.le, ← pow_mul]
    norm_num
    calc x^150 ≤ (x^100)^200 := by rw [← pow_mul]; exact pow_le_pow_right₀ x1 (by norm_num)
      _ ≤ g^200 := pow_le_pow_left₀ (by positivity) U.xg _
      _ ≤ n := U.gn
  have w : width₁ n x^(-(2/3):ℝ) ≤ ((n:ℝ)^(1/6:ℝ))⁻¹ := by
    have q0 : 0 < (n:ℝ)^(1/4:ℝ) := rpow_pos_of_pos np _
    calc _ ≤ ((n:ℝ)^(1/4:ℝ))^(-(2/3):ℝ) :=
          rpow_le_rpow_of_nonpos q0 (le_mul_of_one_le_right q0.le (one_le_pow₀ x1)) (by norm_num)
      _ = _ := by rw [← rpow_mul np.le, ← rpow_neg np.le]; norm_num
  have x6 : 216*x^6 ≤ x^25 := by
    calc 216*x^6 ≤ x*x^6 := by gcongr; linarith
      _ = x^7 := by ring
      _ ≤ _ := pow_le_pow_right₀ x1 (by norm_num)
  constructor
  · calc _ ≤ 4*x^5*(54*((n:ℝ)^(1/6:ℝ))⁻¹) := by gcongr
      _ = 216*x^5/(n:ℝ)^(1/6:ℝ) := by ring
      _ ≤ _ := by
        rw [div_le_div_iff₀ r0 xp]
        linarith [show 216*x^5*x = 216*x^6 by ring]
  · rw [cutOf, div_div_eq_mul_div, div_le_div_iff₀ r0 xp]
    calc 2*x^5*x^18*x = 2*x^24 := by ring
      _ ≤ x*x^24 := by gcongr; linarith
      _ = x^25 := by ring
      _ ≤ _ := by linarith
end units

variable (H : Frame d s κ α β B C x g z W E F) (H' : Frame d s κ α β B C x g z' W E' F') (hd : 1 < d) (h1 : 1 ≤ k)
  (hT : Real.log ((1+stepOf d n)^2+stepOf d n^2)/2+3*k ≤ x)
include H H' hd h1 hT

/-- The sum over the places for one sample. -/
lemma pair_sample (A : Sample n) : W A*pairTotal κ k (stepOf d n) (units d s z A) (units d s z' A) ≤
    stepOf d n*(6*(W A*pairMean κ (units d s z A) (units d s z' A)))
      +stepOf d n*(27*(k/x))*(F.indicator (fun A => mass κ (units d s z A)^2) A
        +F'.indicator (fun A => mass κ (units d s z' A)^2) A)
      +(Eᶜ ∪ E'ᶜ).indicator (fun _ => 3*x*n*((n:ℝ)^(1/4:ℝ)/g)) A := by
  have U := H.unit
  have np := U.np; have xp := U.xp; have gp := U.gp; have k1 := H.k1; have kp := zero_lt_one.trans_le k1
  have Z := frame_sizes H hd
  have δp := Z.d0
  have y (Q : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ reg κ Q/κ := div_nonneg (Resolvent.reg_nonneg kp Q) kp.le
  have r1 : 0 ≤ stepOf d n*(6*(W A*pairMean κ (units d s z A) (units d s z' A))) := by
    have := H.W0 A; have := y (units d s z A); have := y (units d s z' A)
    unfold pairMean; positivity
  have r2 : 0 ≤ F.indicator (fun A => mass κ (units d s z A)^2) A+F'.indicator (fun A => mass κ (units d s z' A)^2) A :=
    add_nonneg (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _) (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)
  have r2' : 0 ≤ stepOf d n*(27*(k/x))*(F.indicator (fun A => mass κ (units d s z A)^2) A
      +F'.indicator (fun A => mass κ (units d s z' A)^2) A) := mul_nonneg (by positivity) r2
  have r3 : 0 ≤ (Eᶜ ∪ E'ᶜ).indicator (fun _ => 3*x*n*((n:ℝ)^(1/4:ℝ)/g)) A :=
    Set.indicator_nonneg (fun _ _ => by positivity) _
  have t0 : 0 ≤ pairTotal κ k (stepOf d n) (units d s z A) (units d s z' A) :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (turn_nonneg _ _ _ _ _ _)
      (add_nonneg (norm_nonneg _) (mul_nonneg δp.le (mul_nonneg (lo_pos kp _ j).le (hi_pos kp _ i).le)))
  by_cases c : W A = 0
  · rw [c, zero_mul] at r1 ⊢; linarith
  have f := H.self A c; have f' := H'.self A c
  by_cases e : A ∈ E ∧ A ∈ E'
  · have ne : Nonempty (Fin n) := ⟨⟨0, by exact_mod_cast np⟩⟩
    obtain ⟨i⟩ := ne
    have b := pair_sum Z (H.good A i i (.inl c) A (.inl rfl) e.1) (H'.good A i i (.inl c) A (.inl rfl) e.2)
      (by unfold cutOf; positivity) (by positivity : 0 < (x^2)⁻¹) h1 hT
    obtain ⟨s1, s2⟩ := U.irregular_small H.x9
    have n1 := mass_one kp (units d s z A)
    have n1' := mass_one kp (units d s z' A)
    set N := mass κ (units d s z A)
    set N' := mass κ (units d s z' A)
    have kx : 1/x ≤ k/x := div_le_div_of_nonneg_right h1 xp.le
    have rest : 23*(k*(1/x))*(N^2+N'^2)+x*(2*(x^2)⁻¹*N^2+((x^2)⁻¹)⁻¹*((1/x)^2)⁻¹*(4*(54*width₁ n x^(-(2/3):ℝ))
        +2*N'^2/cutOf n x)) ≤ 27*(k/x)*(N^2+N'^2) := by
      have e1 : x*(2*(x^2)⁻¹*N^2+((x^2)⁻¹)⁻¹*((1/x)^2)⁻¹*(4*(54*width₁ n x^(-(2/3):ℝ))+2*N'^2/cutOf n x)) =
          2*(1/x)*N^2+4*x^5*(54*width₁ n x^(-(2/3):ℝ))+2*x^5/cutOf n x*N'^2 := by field_simp; ring
      rw [e1]
      have a1 := mul_le_mul_of_nonneg_right s2 (sq_nonneg N')
      have a2 := mul_le_mul_of_nonneg_right kx (sq_nonneg N')
      have a3 := mul_le_mul_of_nonneg_right kx (sq_nonneg N)
      have a4 : k/x*1 ≤ k/x*N^2 := mul_le_mul_of_nonneg_left (one_le_pow₀ n1) (by positivity)
      have : 0 ≤ k/x*N'^2 := by positivity
      have : 0 ≤ k/x*N^2 := by positivity
      rw [show 23*(k*(1/x)) = 23*(k/x) by ring]
      linarith
    have m : 3*((reg κ (units d s z A)/κ+reg κ (units d s z' A)/κ)/κ)
        +6*((1+(reg κ (units d s z A)/κ)^2+(reg κ (units d s z' A)/κ)^2)/κ^2) ≤
        6*pairMean κ (units d s z A) (units d s z' A) := by
      have : 0 ≤ (reg κ (units d s z A)/κ+reg κ (units d s z' A)/κ)/κ := div_nonneg (add_nonneg (y _) (y _)) kp.le
      unfold pairMean; linarith
    have b' : pairTotal κ k (stepOf d n) (units d s z A) (units d s z' A) ≤
        stepOf d n*(6*pairMean κ (units d s z A) (units d s z' A)+27*(k/x)*(N^2+N'^2)) :=
      b.trans (mul_le_mul_of_nonneg_left (by linarith) δp.le)
    have w := mul_le_mul_of_nonneg_left b' (H.W0 A)
    have q : W A*(stepOf d n*(27*(k/x)*(N^2+N'^2))) ≤ stepOf d n*(27*(k/x)*(N^2+N'^2)) :=
      mul_le_of_le_one_left (by positivity) (H.W1 A)
    rw [Set.indicator_of_mem f, Set.indicator_of_mem f'] at *
    linarith
  · have m : A ∈ Eᶜ ∪ E'ᶜ := by
      simp only [Set.mem_union, Set.mem_compl_iff]; tauto
    rw [Set.indicator_of_mem m]
    have b := pair_crude k1 h1 δp.le (units d s z A) (units d s z' A) np hT
    have n1 := mass_one kp (units d s z A)
    have top := H.top A f
    have st : stepOf d n*mass κ (units d s z A) ≤ n := by
      have g1 : 1 ≤ g := (one_le_pow₀ U.x1).trans U.xg
      have e1 : stepOf d n ≤ (n:ℝ)^(3/4:ℝ) := by
        rw [step_eq (by linarith) U]; exact div_le_self (by positivity) (Real.one_le_sqrt.2 hd.le)
      calc _ ≤ (n:ℝ)^(3/4:ℝ)*(n:ℝ)^(1/4:ℝ) :=
            mul_le_mul e1 (top.trans (div_le_self (by positivity) g1)) (by linarith) (by positivity)
        _ = n := by rw [← rpow_add np]; norm_num
    have b' : pairTotal κ k (stepOf d n) (units d s z A) (units d s z' A) ≤ 3*x*n*((n:ℝ)^(1/4:ℝ)/g) := by
      refine b.trans ?_
      calc _ = x*((2*n+stepOf d n*mass κ (units d s z A))*mass κ (units d s z A)) := by ring
        _ ≤ x*((2*n+n)*((n:ℝ)^(1/4:ℝ)/g)) := by gcongr
        _ = _ := by ring
    have := (mul_le_of_le_one_left t0 (H.W1 A)).trans b'
    linarith

/-- **The sum over the places in the mean.** -/
theorem frame_pair : (tilt d s n : ℝ)*∫ A, W A*pairTotal κ k (stepOf d n) (units d s z A) (units d s z' A)
      ∂bernoulliMatrix n (tilt d s n) ≤
    (n:ℝ)^(-(1/4):ℝ)*(6*√d*(∫ A, W A*pairMean κ (units d s z A) (units d s z' A) ∂bernoulliMatrix n (tilt d s n))
      +60*d*C*(k/x)) := by
  have U := H.unit
  have np := U.np; have xp := U.xp; have gp := U.gp; have k1 := H.k1; have kp := zero_lt_one.trans_le k1
  have dp : 0 < d := by linarith
  have C1 := H.C1
  set p := tilt d s n
  set ν := (n:ℝ)^(-(1/4):ℝ) with eν
  have νp : 0 < ν := rpow_pos_of_pos np _
  have p0 : 0 ≤ (p:ℝ) := p.2.1
  have s1 : 1 ≤ √d := Real.one_le_sqrt.2 hd.le
  have sd : √d ≤ d := Real.sqrt_le_self_iff.2 (.inr hd.le)
  have step : (p:ℝ)*stepOf d n ≤ √d*ν := by
    have e : (n:ℝ)^(3/4:ℝ) = n*ν := by rw [eν, ← rpow_one_add' np.le (by norm_num)]; norm_num
    rw [step_eq dp U, e]
    calc _ ≤ d/n*(n*ν/√d) := by gcongr; exact H.prob
      _ = d/√d*ν := by field_simp
      _ = _ := by rw [Real.div_sqrt]
  have pt := FiniteMean.mono (P := bernoulliMatrix n p) (pair_sample H H' hd h1 hT)
  have f (h : Sample n → ℝ) : Integrable h (bernoulliMatrix n p) := .of_finite
  rw [integral_add (f _) (f _), integral_add (f _) (f _), integral_const_mul, integral_const_mul, integral_const_mul,
    integral_add (f _) (f _), integral_indicator_const _ (Set.toFinite _).measurableSet, smul_eq_mul] at pt
  have bad : (bernoulliMatrix n p).real (Eᶜ ∪ E'ᶜ) ≤ 2*x/n :=
    (measureReal_union_le _ _).trans ((add_le_add H.bad H'.bad).trans_eq (by ring))
  set I := ∫ A, W A*pairMean κ (units d s z A) (units d s z' A) ∂bernoulliMatrix n p
  have I0 : 0 ≤ I := integral_nonneg fun A => by
    have y (Q : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ reg κ Q/κ := div_nonneg (Resolvent.reg_nonneg kp Q) kp.le
    have := H.W0 A; have := y (units d s z A); have := y (units d s z' A)
    simp only [Pi.zero_apply]; unfold pairMean; positivity
  have a1 : (p:ℝ)*(stepOf d n*(6*I)) ≤ ν*(6*√d*I) := by
    calc _ = p*stepOf d n*(6*I) := by ring
      _ ≤ √d*ν*(6*I) := mul_le_mul_of_nonneg_right step (by positivity)
      _ = _ := by ring
  have all := add_le_add H.all H'.all
  have a2 : (p:ℝ)*(stepOf d n*(27*(k/x))*((∫ A, F.indicator (fun A => mass κ (units d s z A)^2) A ∂bernoulliMatrix n p)
      +∫ A, F'.indicator (fun A => mass κ (units d s z' A)^2) A ∂bernoulliMatrix n p)) ≤ ν*(54*d*C*(k/x)) := by
    have q : 0 ≤ 27*(k/x) := by positivity
    calc _ = p*stepOf d n*(27*(k/x)*((∫ A, F.indicator (fun A => mass κ (units d s z A)^2) A ∂bernoulliMatrix n p)
          +∫ A, F'.indicator (fun A => mass κ (units d s z' A)^2) A ∂bernoulliMatrix n p)) := by ring
      _ ≤ √d*ν*(27*(k/x)*(C+C)) := by
          refine mul_le_mul step (mul_le_mul_of_nonneg_left all q) (mul_nonneg q (add_nonneg ?_ ?_)) (by positivity)
          all_goals exact integral_nonneg fun A => Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
      _ ≤ d*ν*(27*(k/x)*(C+C)) := by gcongr
      _ = _ := by ring
  have a3 : (p:ℝ)*((bernoulliMatrix n p).real (Eᶜ ∪ E'ᶜ)*(3*x*n*((n:ℝ)^(1/4:ℝ)/g))) ≤ ν*(6*d*C*(k/x)) := by
    have e : (n:ℝ)^(1/4:ℝ) ≤ n*ν := by
      rw [eν, ← rpow_one_add' np.le (by norm_num)]
      exact rpow_le_rpow_of_exponent_le U.n1 (by norm_num)
    have g3 : x^3 ≤ g := (pow_le_pow_right₀ U.x1 (by norm_num)).trans U.xg
    calc _ ≤ d/n*(2*x/n*(3*x*n*(n*ν/x^3))) := by gcongr; exact H.prob
      _ = ν*(6*d*(1/x)) := by field_simp; ring
      _ ≤ ν*(6*d*C*(k/x)) := by
          have : 1/x ≤ C*(k/x) := by
            rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (one_le_mul_of_one_le_of_one_le C1 h1) xp.le
          calc _ ≤ ν*(6*d*(C*(k/x))) := by gcongr
            _ = _ := by ring
  have := mul_le_mul_of_nonneg_left pt p0
  linarith

end SparseEdge.Nearby.First
