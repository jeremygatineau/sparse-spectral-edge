module

public import SparseEdge.Nearby.FirstExpand
public import SparseEdge.Nearby.FirstTypical

@[expose] public section


/-! # The trace of M₂₁ in terms of the ones of the matrix

The resolvent equation gives z Tr M₂₁ = d^(-1/2) ∑ b_ij M₂₁(j,i)+(d/n-p)d^(-1/2) X-a n+a R for every sample, where b_ij are the
bits and R is the count (`trace_identity`). `Frame` lists the facts used at one n and one shift. From these,
`frame_error` bounds the error of the expansion of the first sum by C n^(-1/4)/x, where x is a small power of n. -/
open MeasureTheory ProbabilityTheory Matrix Finset Function
open scoped Matrix.Norms.Frobenius
noncomputable section
namespace SparseEdge.Nearby.First
open Resolvent SingularValues MicroLaw MicroLaw.Drift

variable {n : ℕ} {d s κ : ℝ} {z : ℂ}

/-- **The trace of M₂₁.** -/
theorem trace_identity (k : 0 < κ) (hd : 0 < d) (z : ℂ) (A : Sample n) : z*crossTrace κ (units d s z A) =
    ((√d:ℝ):ℂ)⁻¹*onesSum κ (units d s z A) A+(((d/n-(tilt d s n : ℝ))/√d : ℝ) : ℂ)*crossSum κ (units d s z A)
      -((Closing.scale n*n : ℝ) : ℂ)+((Closing.scale n*reg κ (units d s z A) : ℝ) : ℂ) := by
  set P := units d s z A with hP
  set a := Closing.scale n
  have a0 : (a:ℂ) ≠ 0 := by exact_mod_cast (Closing.scale_pos n).ne'
  have sd : ((√d:ℝ):ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hd).ne'
  -- the diagonal of the resolvent equation
  have eq (i : Fin n) : ∑ j, P i j*cell κ P i j = 1-(κ:ℂ)*hi κ P i := by
    have h := congrFun (congrFun (res_right k P) (.inl i)) (.inl i)
    rw [Matrix.mul_apply, Fintype.sum_sum_type] at h
    simp only [shift, herm, Matrix.sub_apply, Matrix.smul_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      Matrix.zero_apply, Matrix.one_apply, Sum.inl.injEq, reduceCtorEq, ite_false, smul_eq_mul, mul_zero, sub_zero,
      zero_sub, mul_ite, mul_one, neg_mul, ite_mul, zero_mul, sum_neg_distrib, sum_ite_eq,
      mem_univ, ite_true, hi_eq k] at h
    have : ∑ j, P i j*cell κ P i j = ∑ j, P i j*res κ P (.inr j) (.inl i) := rfl
    rw [this]; linear_combination h+(κ:ℂ)*hi κ P i*Complex.I_mul_I
  have tot : ∑ i, ∑ j, (a:ℂ)*P i j*cell κ P i j = a*n-a*reg κ P := by
    simp only [mul_assoc, ← mul_sum]
    rw [sum_congr rfl fun i _ => eq i, sum_sub_distrib, ← mul_sum]
    have : (reg κ P:ℂ) = κ*∑ i, (hi κ P i:ℂ) := by rw [← sum_hi k P]; push_cast; rfl
    rw [this]; simp; ring
  have ent (i j : Fin n) : (a:ℂ)*P i j*cell κ P i j = ((√d:ℝ):ℂ)⁻¹*(if A i j then cell κ P i j else 0)
      +(((d/n-(tilt d s n : ℝ))/√d : ℝ) : ℂ)*cell κ P i j-if i = j then z*cell κ P i j else 0 := by
    have : (a:ℂ)*P i j = tiltedQ d s z A i j := by
      rw [hP, units, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ a0, one_mul]
    rw [this]
    simp only [tiltedQ, shifted, Matrix.add_apply, of_apply]
    split_ifs <;> push_cast <;> ring
  simp only [ent, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_ite_eq, mem_univ, ite_true] at tot
  rw [crossTrace, onesSum, crossSum]
  push_cast at tot ⊢
  linear_combination -tot

/-- The sum of the expansion over all places. -/
lemma expand_sum (k : 0 < κ) (δ₀ : ℝ) (P : Matrix (Fin n) (Fin n) ℂ) : ∑ i, ∑ j, expand κ δ₀ P i j =
    crossSum κ P+δ₀*(((reg κ P/κ)^2 : ℝ)-crossSquare κ P) := by
  have e : ∑ i, ∑ j, lo κ P j*hi κ P i = (reg κ P/κ)^2 := by
    have : ∑ i, ∑ j, lo κ P j*hi κ P i = (∑ j, lo κ P j)*∑ i, hi κ P i := by rw [sum_mul_sum, sum_comm]
    have a := sum_hi k P; have b := sum_lo k P
    rw [this, div_pow, eq_div_iff (by positivity)]; linear_combination (κ*∑ i, lo κ P i)*a+reg κ P*b
  rw [← e, crossSum, crossSquare]
  simp only [expand, sum_add_distrib, ← mul_sum, sum_sub_distrib]
  push_cast; ring

/-! ### The facts at one n -/

/-- The threshold θ = 1/x, the bound Λ and the other parameters of `Sizes` in the units x = n^β and g = n^α. -/
def width₀ (n g : ℝ) : ℝ := n^(3/16:ℝ)/g
/-- The second width. -/
def width₁ (n x : ℝ) : ℝ := n^(1/4:ℝ)*x^10
/-- The bound for an entry. -/
def topOf (n x : ℝ) : ℝ := n^(1/6:ℝ)/x^2
/-- The mass above which m may differ from m_L. -/
def cutOf (n x : ℝ) : ℝ := n^(1/6:ℝ)/x^18

/-- The facts at one n and one shift: the units, the weight and its changes, the event E of the diagonal bounds, the event F
of a tame sample, and the tail of the mass on F. -/
structure Frame (d s κ α β B C x g : ℝ) (z : ℂ) {n : ℕ} (W : Sample n → ℝ) (E F : Set (Sample n)) : Prop where
  unit : Units α β B n x g
  dx : d ≤ x
  Cx : C ≤ x
  x9 : 1000 ≤ x
  C1 : 1 ≤ C
  k1 : 1 ≤ κ
  kT : κ ≤ (n:ℝ)^(1/16:ℝ)
  z1 : 1/2 ≤ ‖z‖
  z2 : ‖z‖ ≤ 2
  prob : (tilt d s n : ℝ) ≤ d/n
  prob' : |n*(tilt d s n : ℝ)/d-1| ≤ 1/x
  W0 : ∀ A, 0 ≤ W A
  W1 : ∀ A, W A ≤ 1
  step : ∀ A i j, |W (setBit A i j)-W A| ≤ (1/x)^2
  total : ∀ A, ∑ i, ∑ j, (W (setBit A i j)-W A)^2 ≤ (1/x*stepOf d n)^2
  near : ∀ A i j, W A ≠ 0 ∨ W (setBit A i j) ≠ 0 → A ∈ F ∧ setBit A i j ∈ F
  self : ∀ A, W A ≠ 0 → A ∈ F
  good : ∀ A i j, W A ≠ 0 ∨ W (setBit A i j) ≠ 0 → ∀ A' : Sample n, A' = A ∨ A' = setBit A i j → A' ∈ E →
    Good κ (width₁ n x) (x/n) (x*width₁ n x^(1/3:ℝ)/n) (54*width₁ n x^(-(2/3):ℝ)) ((n:ℝ)^(1/4:ℝ)/g) (units d s z A')
  bad : (bernoulliMatrix n (tilt d s n)).real Eᶜ ≤ x/n
  low : ∀ A ∈ F, reg (width₀ n g) (units d s z A) ≤ 40*width₀ n g^(4/3:ℝ)
  top : ∀ A ∈ F, mass κ (units d s z A) ≤ (n:ℝ)^(1/4:ℝ)/g
  all : ∫ A, F.indicator (fun A => mass κ (units d s z A)^2) A ∂bernoulliMatrix n (tilt d s n) ≤ C
  tail : ∀ y ≥ C, ∫ A, (F ∩ {A | y < mass κ (units d s z A)}).indicator (fun A => mass κ (units d s z A)^2) A
    ∂bernoulliMatrix n (tilt d s n) ≤ C*(1/y+1/x^100)

section frame
variable {α β B C x g : ℝ} {W : Sample n → ℝ} {E F : Set (Sample n)}

lemma step_eq (hd : 0 < d) {α β B x g : ℝ} (U : Units α β B n x g) : stepOf d n = (n:ℝ)^(3/4:ℝ)/√d := by
  rw [stepOf, U.scale_eq, Real.rpow_neg U.np.le]; field_simp

variable (H : Frame d s κ α β B C x g z W E F) (hd : 1 < d)
include H hd

/-- The parameters of the expansion. -/
lemma frame_sizes : Sizes κ (width₁ n x) (stepOf d n) (1/x) (topOf n x) (x/n) (x*width₁ n x^(1/3:ℝ)/n)
    (54*width₁ n x^(-(2/3):ℝ)) ((n:ℝ)^(1/4:ℝ)/g) (cutOf n x) := by
  have U := H.unit
  have np := U.np; have gp := U.gp; have xp := U.xp
  have h1 := U.x1; have h2 := U.xg; have h3 := U.gn; have h4 := U.n1; have x9 := H.x9
  have dp : 0 < d := by linarith
  have s1 : 1 ≤ √d := Real.one_le_sqrt.2 hd.le
  have st : stepOf d n ≤ (n:ℝ)^(3/4:ℝ) := by rw [step_eq dp U]; exact div_le_self (by positivity) s1
  have s0 : 0 < stepOf d n := by rw [step_eq dp U]; positivity
  have kT := H.kT; have k0 := zero_lt_one.trans_le H.k1
  have Lp : 0 < width₁ n x := by unfold width₁; positivity
  have sq : stepOf d n^2 ≤ (n:ℝ)^(3/2:ℝ) := (pow_le_pow_left₀ s0.le st 2).trans (by scale [])
  exact {
    k1 := H.k1
    kL := kT.trans (by unfold width₁; scale [h1, h4])
    d0 := s0
    t0 := by positivity
    t1 := by rw [div_le_div_iff₀ xp (by norm_num)]; linarith
    l1 := by unfold topOf; scale [h1, h2, h3]
    r0 := by positivity
    q0 := by positivity
    s0 := by positivity
    wide := by
      refine (mul_le_mul_of_nonneg_right sq (by positivity)).trans ?_
      unfold topOf width₁; scale [h1, h2, h3, x9]
    base := by
      refine (mul_le_mul_of_nonneg_right sq (by positivity)).trans ?_
      unfold topOf width₁; scale [h1, x9]
    close := by
      refine (mul_le_mul_of_nonneg_right sq (by unfold cutOf; positivity)).trans ?_
      unfold cutOf width₁; scale [h1, x9]
    tiny := by
      refine (mul_le_mul_of_nonneg_right sq (by positivity)).trans ?_
      scale [h1, h2] }

omit hd in
/-- The means of the mass over the tame samples. -/
lemma frame_cut : ∫ A, F.indicator (fun A => if cutOf n x < mass κ (units d s z A) then mass κ (units d s z A) else 0) A
    ∂bernoulliMatrix n (tilt d s n) ≤ C*(x^18/(n:ℝ)^(1/6:ℝ))*(x^18/(n:ℝ)^(1/6:ℝ)+1/x^100) := by
  have U := H.unit
  have np := U.np; have gp := U.gp; have xp := U.xp
  have h1 := U.x1; have h2 := U.xg; have h3 := U.gn; have Cx := H.Cx; have C1 := H.C1
  have yp : 0 < cutOf n x := by unfold cutOf; positivity
  have T := H.tail (cutOf n x) (Cx.trans (by unfold cutOf; scale [h1, h2, h3]))
  have pt (A : Sample n) : F.indicator (fun A => if cutOf n x < mass κ (units d s z A) then mass κ (units d s z A)
      else 0) A ≤ (cutOf n x)⁻¹*(F ∩ {A | cutOf n x < mass κ (units d s z A)}).indicator
        (fun A => mass κ (units d s z A)^2) A := by
    by_cases f : A ∈ F
    · by_cases l : cutOf n x < mass κ (units d s z A)
      · rw [Set.indicator_of_mem f, Set.indicator_of_mem (show A ∈ F ∩ _ from ⟨f, l⟩), ite_eq_left l, inv_mul_eq_div,
          le_div_iff₀ yp]
        nlinarith [mass_one (zero_lt_one.trans_le H.k1) (units d s z A)]
      · rw [Set.indicator_of_mem f, Set.indicator_of_notMem (fun h : A ∈ F ∩ _ => l h.2), ite_eq_right l, mul_zero]
    · rw [Set.indicator_of_notMem f, Set.indicator_of_notMem (fun h : A ∈ F ∩ _ => f h.1), mul_zero]
  refine (FiniteMean.mono pt).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left T (by positivity)).trans_eq ?_
  unfold cutOf; field_simp

/-- **The mean of the errors at the places** is at most C n^(-1/4)/x. -/
lemma frame_places : (tilt d s n : ℝ)*∫ A, F.indicator (fun A => errorOf κ (stepOf d n) (1/x) (topOf n x)
    (54*width₁ n x^(-(2/3):ℝ)) (cutOf n x) (units d s z A) (ones A)) A ∂bernoulliMatrix n (tilt d s n) ≤
      60*d*C*((n:ℝ)^(-(1/4):ℝ)/x) := by
  have U := H.unit; have Z := frame_sizes H hd
  have np := U.np; have gp := U.gp; have xp := U.xp
  have h1 := U.x1; have h2 := U.xg; have h3 := U.gn; have h4 := U.n1; have x9 := H.x9
  have dp : 0 < d := by linarith
  have C1 := H.C1; have dx := H.dx
  have δp := Z.d0
  have p0 : (0:ℝ) ≤ tilt d s n := (tilt d s n).2.1
  set δ₀ := stepOf d n with eδ
  set q := topOf n x/(1/x)^2 with hq
  set S := 54*width₁ n x^(-(2/3):ℝ)
  have q0 : 0 ≤ q := by rw [hq]; unfold topOf; positivity
  have S0 : 0 ≤ S := Z.s0
  let N := fun A : Sample n => mass κ (units d s z A)
  let I := fun A : Sample n => if cutOf n x < N A then N A else 0
  have pt (A : Sample n) : F.indicator (fun A => errorOf κ δ₀ (1/x) (topOf n x) S (cutOf n x) (units d s z A) (ones A)) A ≤
      δ₀*(42*(1/x)*F.indicator (fun A => N A^2) A+2*((1/x)^2/δ₀^2)*ones A+24*q*S+12*q*F.indicator I A) := by
    have o := ones_nonneg A
    by_cases f : A ∈ F
    · simp only [Set.indicator_of_mem f, errorOf]
      refine mul_le_mul_of_nonneg_left (le_of_eq ?_) δp.le
      simp only [N, I]; ring
    · simp only [Set.indicator_of_notMem f]; positivity
  have a := FiniteMean.mono (P := bernoulliMatrix n (tilt d s n)) pt
  rw [integral_const_mul, FiniteMean.add, FiniteMean.add, FiniteMean.add, FiniteMean.const, integral_const_mul,
    integral_const_mul, integral_const_mul, ones_mean] at a
  have pn : (tilt d s n : ℝ)*n^2 ≤ d*n := by
    calc _ ≤ d/n*(n:ℝ)^2 := by gcongr; exact H.prob
      _ = _ := by field_simp
  have pδ : (tilt d s n : ℝ)*δ₀ ≤ d*(n:ℝ)^(-(1/4):ℝ) := by
    have s1 : 1 ≤ √d := Real.one_le_sqrt.2 hd.le
    have st : δ₀ ≤ (n:ℝ)^(3/4:ℝ) := by rw [eδ, step_eq dp U]; exact div_le_self (by positivity) s1
    calc _ ≤ d/n*(n:ℝ)^(3/4:ℝ) := by gcongr; exact H.prob
      _ = _ := by scale []
  have low : (1/x)^2/δ₀^2*(d*n) ≤ 1/x := by
    have : δ₀^2 = (n:ℝ)^(3/2:ℝ)/d := by
      rw [eδ, step_eq dp U, div_pow, Real.sq_sqrt dp.le]; congr 1; scale []
    rw [this]
    calc _ = d^2*(n/((n:ℝ)^(3/2:ℝ)*x^2)) := by field_simp
      _ ≤ x^2*(n/((n:ℝ)^(3/2:ℝ)*x^2)) := by gcongr
      _ ≤ _ := by scale [h1, h2, h3]
  have qS : q*S ≤ 1/x*(1/10) := by rw [hq]; simp only [S]; unfold topOf width₁; scale [h1, x9]
  have qI : q*(C*(x^18/(n:ℝ)^(1/6:ℝ))*(x^18/(n:ℝ)^(1/6:ℝ)+1/x^100)) ≤ C*(1/x*(1/10)) := by
    have e1 : topOf n x/(1/x)^2*(x^18/(n:ℝ)^(1/6:ℝ))*(x^18/(n:ℝ)^(1/6:ℝ)) ≤ 1/x*(1/20) := by
      unfold topOf; scale [h1, h2, h3, x9]
    have e2 : topOf n x/(1/x)^2*(x^18/(n:ℝ)^(1/6:ℝ))*(1/x^100) ≤ 1/x*(1/20) := by unfold topOf; scale [h1, x9]
    calc _ = C*(topOf n x/(1/x)^2*(x^18/(n:ℝ)^(1/6:ℝ))*(x^18/(n:ℝ)^(1/6:ℝ))
          +topOf n x/(1/x)^2*(x^18/(n:ℝ)^(1/6:ℝ))*(1/x^100)) := by rw [hq]; ring
      _ ≤ C*(1/x*(1/20)+1/x*(1/20)) := by gcongr
      _ = _ := by ring
  have fc := frame_cut H
  have all := H.all
  have x1' : 0 < 1/x := by positivity
  calc _ ≤ (tilt d s n : ℝ)*(δ₀*(42*(1/x)*C+2*((1/x)^2/δ₀^2)*(d*n)+24*q*S
        +12*q*(C*(x^18/(n:ℝ)^(1/6:ℝ))*(x^18/(n:ℝ)^(1/6:ℝ)+1/x^100)))) := by
        refine mul_le_mul_of_nonneg_left (a.trans ?_) p0
        gcongr
    _ = (tilt d s n : ℝ)*δ₀*(42*(1/x)*C+2*((1/x)^2/δ₀^2*(d*n))+24*(q*S)
        +12*(q*(C*(x^18/(n:ℝ)^(1/6:ℝ))*(x^18/(n:ℝ)^(1/6:ℝ)+1/x^100)))) := by ring
    _ ≤ (tilt d s n : ℝ)*δ₀*(60*(1/x*C)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have : 1/x ≤ 1/x*C := le_mul_of_one_le_right x1'.le C1
        nlinarith
    _ ≤ d*(n:ℝ)^(-(1/4):ℝ)*(60*(1/x*C)) := by gcongr
    _ = _ := by ring

end frame
end SparseEdge.Nearby.First
