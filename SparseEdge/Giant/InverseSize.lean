module

public import SparseEdge.Giant.Inputs
public import SparseEdge.Giant.Operator

@[expose] public section


/-! # The rows and columns of the inverse

Let X be the inverse of M = A/√d-zₙ. With high probability the squares of the norms of all rows and columns of X are at
most n^(1/2+ε), and those of the row sums and the column sums at most n^(2+ε) (`inverse_size`). For the rows this is the
bound of the diagonal of the resolvent at the width η = n^(-3/4) (`minor_diagonals`), for the sums the bound for the
constant direction (`tilted_rate`). Since the least singular value is at least n^(-3/4-ε), the resolvent can be replaced
by the inverse (`inverse_row`). -/
open Finset Matrix MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace SparseEdge.Giant
open SingularValues Walks Resolvent MicroLaw MicroLaw.Closing MicroLaw.Drift Green Green.Micro Replace.Direction
variable {d : ℝ} {z : ℕ → ℂ} {v : ℂ} {w : ℝ}

/-- The matrix M has an inverse, whose rows have norms of order n^(1/4). The sum of its rows is of order n. -/
structure Tidy (d : ℝ) (z : ℂ) (ε : ℝ) {n : ℕ} (A : Sample n) : Prop where
  inv : shifted d z A*(shifted d z A)⁻¹ = 1
  row : ∀ i, ∑ j, ‖(shifted d z A)⁻¹ i j‖^2 ≤ (n:ℝ)^(1/2+ε)
  sum : ∑ j, ‖∑ i, (shifted d z A)⁻¹ i j‖^2 ≤ (n:ℝ)^(2+ε)

/-- The nearest point of the unit circle. -/
lemma unit_near (z : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ ‖z-u‖ ≤ |‖z‖-1| := by
  rcases eq_or_ne z 0 with rfl | h
  · exact ⟨1, by simp⟩
  have z0 := norm_ne_zero_iff.2 h
  refine ⟨z/‖z‖, by rw [norm_div, Complex.norm_real, norm_norm, div_self z0], le_of_eq ?_⟩
  have e : z-z/‖z‖ = ((‖z‖-1 : ℝ) : ℂ)*(z/‖z‖) := by
    have : (‖z‖:ℂ) ≠ 0 := by exact_mod_cast z0
    push_cast; field_simp
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_div, Complex.norm_real, norm_norm, div_self z0, mul_one]

/-- The distance of the shifts from the unit circle. -/
lemma Shift.near (hz : Shift z v w) : ∀ᶠ n : ℕ in atTop, ∃ u : ℂ, ‖u‖ = 1 ∧ ‖z n-u‖ ≤ 1/(n:ℝ)^(1/4:ℝ) := by
  filter_upwards [power_big (show (0:ℝ) < 1/4 by norm_num) (|w|+1), (hz.offset.abs).eventually_le_const (lt_add_one |w|),
    eventually_gt_atTop 0] with n h1 h2 hn
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨u, u1, hu⟩ := unit_near (z n)
  refine ⟨u, u1, hu.trans ?_⟩
  rw [le_div_iff₀ (by positivity)]
  have q : (n:ℝ)^(1/4:ℝ)*(n:ℝ)^(1/4:ℝ) = √n := by rw [← Real.rpow_add n0, Real.sqrt_eq_rpow]; norm_num
  set y := (n:ℝ)^(1/4:ℝ)
  have y0 : 0 < y := Real.rpow_pos_of_pos n0 _
  rw [← q, abs_mul, abs_of_pos (by positivity)] at h2
  have s : |‖z n‖-1| ≤ |‖z n‖^2-1| := by
    rw [show ‖z n‖^2-1 = (‖z n‖-1)*(‖z n‖+1) by ring, abs_mul]
    exact le_mul_of_one_le_right (abs_nonneg _) (by rw [abs_of_pos (by positivity)]; linarith [norm_nonneg (z n)])
  set a := |‖z n‖-1|
  have : y*(a*y) ≤ y*1 := by
    calc _ = y*y*a := by ring
      _ ≤ y*y*|‖z n‖^2-1| := by gcongr
      _ ≤ _ := by linarith
  exact le_of_mul_le_mul_left this y0

lemma minorQ_zero (hd : 0 < d) {n : ℕ} (hn : d ≤ n) (z : ℂ) (A : Sample n) : minorQ d 0 z n A = shifted d z A := by
  ext i j; simp [minorQ, tilt, hd, hn]

lemma tilt_zero (hd : 0 < d) {n : ℕ} (hn : d ≤ n) : tilt d 0 n = edgeProb d.toNNReal n := by
  refine Subtype.ext ?_
  rw [edgeProb_eq hd hn]; simp [tilt, hd, hn]

/-- **The diagonal of the resolvent**, at every sequence of widths, for shifts that tend to the unit circle at a rate. -/
theorem diagonal_width (hd : 1 < d) {α : ℝ} (hα : 0 < α)
    (hz : ∀ᶠ n : ℕ in atTop, ∃ u : ℂ, ‖u‖ = 1 ∧ ‖z n-u‖ ≤ 1/(n:ℝ)^α)
    {η : ℕ → ℝ} (hη : ∀ᶠ n in atTop, 0 < η n) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ x in sparse d, ∀ i,
    (res (η x.1) (shifted d (z x.1) x.2) i i).im ≤
      (x.1:ℝ)^ε*((1+reg (η x.1) (shifted d (z x.1) x.2))/(x.1*η x.1)+η x.1) := by
  have d0 : 0 < d := by linarith
  obtain ⟨c, hc, h⟩ := minor_diagonals hd hα
  have e : ∀ᶠ x in sparse d, ¬HighDiag (shifted d (z x.1) x.2) (η x.1) x.1 (c x.1) := by
    refine eventually_inProbability.2 (squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_
      (by simpa using ((hc 1 one_pos).const_mul 2)))
    filter_upwards [h, hz, tendsto_natCast_atTop_atTop.eventually_ge_atTop d, hη] with n hn ⟨u, u1, hu⟩ dn η0
    have := hn.2 n le_rfl 0 le_rfl (z n) u u1 hu _ η0
    simp only [minorQ_zero d0 dn, tilt_zero d0 dn] at this
    simpa only [not_not, Real.rpow_one, mul_div_assoc] using this
  filter_upwards [e, tendsto_index.eventually (subpower_le hc hε), tendsto_index.eventually hη] with ⟨n, A⟩ h1 h2 η0 i
  dsimp only at *
  by_contra c
  refine h1 ⟨i, lt_of_le_of_lt ?_ (not_le.1 c)⟩
  have := reg_nonneg η0 (shifted d (z n) A)
  gcongr

variable (hd : 1 < d) (hz : Shift z v w)
include hd hz

/-- The diagonal at the width n^(-3/4). -/
theorem diagonal_power {ε : ℝ} (hε : 0 < ε) : ∀ᶠ x in sparse d, ∀ i,
    (res (Closing.scale x.1) (shifted d (z x.1) x.2) i i).im ≤
      (x.1:ℝ)^ε*((1+reg (Closing.scale x.1) (shifted d (z x.1) x.2))/(x.1*Closing.scale x.1)+Closing.scale x.1) :=
  diagonal_width hd (by norm_num) hz.near (.of_forall scale_pos') hε

/-- **The constant direction.** -/
theorem constant_power {ε : ℝ} (hε : 0 < ε) : ∀ᶠ x in sparse d,
    ∑ j, ‖∑ i, res (Closing.scale x.1) (shifted d (z x.1) x.2) (.inr i) j‖^2 ≤
      (1+reg (Closing.scale x.1) (shifted d (z x.1) x.2))^2*(x.1^2*(x.1:ℝ)^ε) := by
  have d0 : 0 < d := by linarith
  obtain ⟨C, hC, h⟩ := tilted_rate hd (show (0:ℝ) < 1/4 by norm_num) one_pos
  let ν (n : ℕ) := (n:ℝ)^(-(1/4):ℝ)
  let f (n : ℕ) (A : Sample n) := rowTest (Closing.scale n) 1 (ν n^3) (√n)⁻¹ Sum.inr (shifted d (z n) A)
  have f0 (n) (A : Sample n) : 0 ≤ f n A := by unfold f rowTest; positivity
  have e : ∀ᶠ x in sparse d, f x.1 x.2 ≤ (x.1:ℝ)^ε*ν x.1^2 := by
    refine eventually_inProbability.2 (squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ (hC ε hε))
    filter_upwards [h, hz.near, tendsto_natCast_atTop_atTop.eventually_ge_atTop d, eventually_gt_atTop 0,
      power_big (show (0:ℝ) < 1/4 by norm_num) 1] with n hn ⟨u, u1, hu⟩ dn n0 top
    have n0 : (0:ℝ) < n := by exact_mod_cast n0
    have ν0 : 0 < ν n := Real.rpow_pos_of_pos n0 _
    have ν1 : 1*ν n ≤ 1 := by
      simp only [ν]; rw [one_mul, Real.rpow_neg n0.le]; exact inv_le_one_of_one_le₀ top
    have b := (hn n (by lia) (Function.Embedding.refl _) (fun _ => 0) le_rfl (z n) u u1 hu 1 le_rfl ν1).lower
    have e1 (A : Sample n) : (tiltedQ d 0 (z n) A).submatrix (Function.Embedding.refl _) (Function.Embedding.refl _) =
        shifted d (z n) A := by rw [minorQ_eq, ← minorQ_zero d0 dn]; rfl
    have e2 : 1*((n:ℝ)^(-(1/4):ℝ))^3 = Closing.scale n := by
      rw [one_mul, Closing.scale, ite_eq_right (by rintro rfl; simp at n0)]
    simp only [e1, e2, tiltedLaw, tilt_zero d0 dn, one_pow, div_one] at b
    refine (markov (f0 n) (by positivity)).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ ≤ C n*ν n^2*(n:ℝ)^ε := by gcongr
      _ = _ := by ring
  filter_upwards [e, tendsto_index.eventually (eventually_gt_atTop 0)] with ⟨n, A⟩ h1 hn
  dsimp only at *
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have ν0 : 0 < ν n := Real.rpow_pos_of_pos n0 _
  have ν4 : ν n^4 = (n:ℝ)⁻¹ := by
    simp only [ν]; rw [← Real.rpow_mul_natCast n0.le, ← Real.rpow_neg_one]; norm_num
  have r := reg_nonneg (scale_pos' n) (shifted d (z n) A)
  set T := ∑ j, ‖∑ i, res (Closing.scale n) (shifted d (z n) A) (.inr i) j‖^2
  have eT : f n A = (1+reg (Closing.scale n) (shifted d (z n) A))⁻¹^2*((ν n^3*(√n)⁻¹)^2*T) := by
    simp only [f, rowTest, div_one, T]
    congr 1; rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_sum, ← mul_assoc, norm_mul, mul_pow, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [eT, inv_pow, inv_mul_le_iff₀ (by positivity)] at h1
  have e3 : (ν n^3*(√n)⁻¹)^2 = ν n^2*((n:ℝ)^2)⁻¹ := by
    rw [mul_pow, inv_pow, Real.sq_sqrt n0.le, show (ν n^3)^2 = ν n^2*ν n^4 by ring, ν4]; field_simp
  rw [e3] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (ν n^2)⁻¹*(n:ℝ)^2 by positivity)
  calc T = (ν n^2)⁻¹*(n:ℝ)^2*(ν n^2*((n:ℝ)^2)⁻¹*T) := by field_simp
    _ ≤ _ := h2
    _ = _ := by field_simp

/-- **The size of the inverse.** -/
theorem inverse_size {ε : ℝ} (hε : 0 < ε) : ∀ᶠ x in sparse d, Tidy d (z x.1) ε x.2 := by
  have hδ : 0 < ε/7 := by positivity
  filter_upwards [count_power hd hz hδ, least_power hd hz hδ, diagonal_power hd hz hδ, constant_power hd hz hδ,
    tendsto_index.eventually (power_big hδ 8), tendsto_index.eventually (eventually_gt_atTop 0)]
    with ⟨n, A⟩ c l dg k y8 hn
  dsimp only at *
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have η0 := scale_pos' n
  set M := shifted d (z n) A
  set η := Closing.scale n with hη
  rw [Real.rpow_neg n0.le] at l
  set y := (n:ℝ)^(ε/7) with hy
  have y0 : 0 < y := by linarith
  have r := reg_nonneg η0 M
  have unit : IsUnit M.det := by
    rw [isUnit_iff_ne_zero]
    intro h
    obtain ⟨u, u0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    have := l (WithLp.toLp 2 u)
    rw [show lift M (WithLp.toLp 2 u) = 0 from WithLp.ofLp_injective _ (by simpa [lift] using hu), norm_zero] at this
    have p : 0 < ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Fin n))‖ := norm_pos_iff.2 fun c => u0 (by simpa using c)
    exact absurd this (not_le.2 (by positivity))
  have inv : M*M⁻¹ = 1 := mul_nonsing_inv _ unit
  have s0 : 0 < y⁻¹*η := by positivity
  have ratio : (η/(y⁻¹*η))^2 = y^2 := by congr 1; field_simp
  have y7 : y^7 = (n:ℝ)^ε := by rw [hy, ← Real.rpow_mul_natCast n0.le]; congr 1; push_cast; ring
  have η1 : η^2*n = (√n)⁻¹ ∧ η ≤ 1 := by
    have e : η = (n:ℝ)^(-(3/4):ℝ) := by
      rw [hη, Closing.scale, ite_eq_right hn.ne', ← Real.rpow_mul_natCast n0.le]; norm_num
    constructor
    · rw [e, Real.sqrt_eq_rpow, ← Real.rpow_neg n0.le, ← Real.rpow_mul_natCast n0.le]
      nth_rw 2 [← Real.rpow_one (n:ℝ)]
      rw [← Real.rpow_add n0]; norm_num
    · rw [e]; exact Real.rpow_le_one_of_one_le_of_nonpos n1 (by norm_num)
  have s1 : 1 ≤ √n := Real.one_le_sqrt.2 n1
  refine ⟨inv, fun i => ?_, ?_⟩
  · refine (inverse_one s0 l inv η0 i).trans ?_
    rw [ratio, Real.rpow_add n0, ← Real.sqrt_eq_rpow, ← y7]
    have dg := dg (.inr i)
    have a : (res η M (.inr i) (.inr i)).im/η ≤ y*((1+y)*√n+1) := by
      rw [div_le_iff₀ η0]
      refine dg.trans ?_
      have : √n*η = 1/(n*η) := by
        have := η1.1
        field_simp at this ⊢; linarith
      calc _ ≤ y*((1+y)/(n*η)+η) := by gcongr
        _ = y*((1+y)*(1/(n*η))+η) := by ring
        _ = _ := by rw [← this]; ring
    calc _ ≤ (1+y^2)*(y*((1+y)*√n+1)) := by gcongr
      _ ≤ (1+y^2)*(y*((1+y)*√n+√n)) := by gcongr
      _ = √n*((1+y^2)*(y*(2+y))) := by ring
      _ ≤ √n*y^7 := by
        gcongr
        calc _ ≤ (y^2+y^2)*(y*(y+y)) := by gcongr <;> nlinarith
          _ = 4*y^4 := by ring
          _ ≤ y^3*y^4 := by gcongr; nlinarith [sq_nonneg y]
          _ = _ := by ring
  · have b := inverse_row s0 l inv η0 fun _ => 1
    simp only [one_mul] at b
    refine b.trans ?_
    rw [ratio, Real.rpow_add n0, Real.rpow_two, ← y7]
    calc _ ≤ (1+y^2)*((1+y)^2*(n^2*y)) := by gcongr; exact k.trans (by gcongr)
      _ = n^2*((1+y^2)*((1+y)^2*y)) := by ring
      _ ≤ n^2*y^7 := by
        gcongr
        calc _ ≤ (y^2+y^2)*((y+y)^2*y) := by gcongr <;> nlinarith
          _ = 8*y^5 := by ring
          _ ≤ y^2*y^5 := by gcongr; nlinarith
          _ = _ := by ring

end SparseEdge.Giant
