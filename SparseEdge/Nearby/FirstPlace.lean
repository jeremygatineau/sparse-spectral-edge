module

public import SparseEdge.Nearby.FirstCount

@[expose] public section


/-! # The error of the second order expansion at one place

When the bit (i,j) is set, the entry m = M₂₁(j,i) becomes m' = m+δ(xy'-mm'), and the expansion of the first moment
keeps m+δ(xy-m²). A place is regular if δ|m| ≤ θ. There the error is of third order (`regular_error`). At the other
places m is compared with the entry m_L at a second, larger width L: the difference is small (`cell_width`), so m is of
the order of m_L, and the squares of m_L have a small sum (`irregular_mass`). The entries before and after the change
are bounded by the diagonals (`cell_bound`). `place_error` combines the cases. The parameters are listed in `Sizes`, the
bounds for a sample in `Good`. -/
open Matrix Finset
open scoped ComplexConjugate Matrix.Norms.Frobenius
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.Nearby.First
open Resolvent

variable {n : Type*} [Fintype n] [DecidableEq n] {κ L δ₀ θ Λ r q S N₀ y₁ : ℝ}

/-- One plus the level Y. -/
def mass (κ : ℝ) (P : Matrix n n ℂ) : ℝ := 1+reg κ P/κ

/-- The relations between the parameters: the step δ₀ of an entry, the threshold θ of a regular place, the bound Λ for
δ₀|m|, the diagonal bounds r and q at the widths κ and L, the bound S for the squares at the width L, the largest value
N₀ of the mass, and the value y₁ up to which m is close to m_L. -/
structure Sizes (κ L δ₀ θ Λ r q S N₀ y₁ : ℝ) : Prop where
  k1 : 1 ≤ κ
  kL : κ ≤ L
  d0 : 0 < δ₀
  t0 : 0 < θ
  t1 : θ ≤ 1/4
  l1 : 1 ≤ Λ
  r0 : 0 ≤ r
  q0 : 0 ≤ q
  s0 : 0 ≤ S
  wide : δ₀^2*(L*(r*N₀)*q) ≤ (Λ/2)^2
  base : δ₀^2*(q/L) ≤ (Λ/2)^2
  close : δ₀^2*(L*(r*y₁)*q) ≤ (θ/2)^2
  tiny : δ₀^2*(r*N₀)^2 ≤ θ^3

/-- The bounds for a sample. -/
structure Good (κ L r q S N₀ : ℝ) (P : Matrix n n ℂ) : Prop where
  diag : ∀ c, (res κ P c c).im ≤ r*mass κ P
  diagL : ∀ c, (res L P c c).im ≤ q
  sumL : ∑ i, ∑ j, ‖cell L P i j‖^2 ≤ S
  top : mass κ P ≤ N₀

section
variable (k : 0 < κ) (P : Matrix n n ℂ) (i j : n)
include k

lemma mass_one : 1 ≤ mass κ P := le_add_of_nonneg_right (div_nonneg (Resolvent.reg_nonneg k P) k.le)

lemma row_norm (a : n ⊕ n) : κ*∑ b, ‖res κ P a b‖^2 = (res κ P a a).im := (ward (herm_isHermitian P) k a).2
lemma col_norm (a : n ⊕ n) : κ*∑ b, ‖res κ P b a‖^2 = (res κ P a a).im := (ward (herm_isHermitian P) k a).1

/-- An entry is bounded by the diagonal. -/
lemma cell_diag : κ*‖cell κ P i j‖^2 ≤ hi κ P i := by
  rw [hi, ← col_norm k]
  exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun b => ‖res κ P b (.inl i)‖^2) (fun _ _ => sq_nonneg _)
    (mem_univ (Sum.inr j))) k.le

/-- **Two widths.** -/
lemma cell_width (kL : κ ≤ L) : ‖cell κ P i j-cell L P i j‖^2 ≤ L/κ*(lo κ P j*hi L P i) := by
  have l := k.trans_le kL
  have h := congrFun (congrFun (G_sub (herm_isHermitian P) k l) (.inr j)) (.inl i)
  have e : cell κ P i j-cell L P i j = (((κ-L : ℝ) : ℂ)*Complex.I)*∑ b, res κ P (.inr j) b*res L P b (.inl i) := by
    rw [← Matrix.mul_apply]; exact h
  have a : ‖∑ b, res κ P (.inr j) b*res L P b (.inl i)‖^2 ≤ (lo κ P j/κ)*(hi L P i/L) := by
    rw [lo, hi, ← row_norm k, ← col_norm l, mul_div_cancel_left₀ _ k.ne', mul_div_cancel_left₀ _ l.ne']
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simp only [norm_mul]
    exact sum_mul_sq_le_sq_mul_sq _ _ _
  rw [e, norm_mul, mul_pow, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have x := lo_pos k P j; have y := hi_pos l P i
  calc _ ≤ L^2*((lo κ P j/κ)*(hi L P i/L)) := by
        gcongr ?_*?_
        nlinarith
    _ = _ := by field_simp

/-- The exact change of the entry. -/
lemma cell_change (δ : ℝ) : cell κ (bump P i j δ) i j =
    cell κ P i j+δ*((lo κ P j*hi κ (bump P i j δ) i : ℝ)-cell κ P i j*cell κ (bump P i j δ) i j) := by
  have h := bump_res (δ := δ) k P i j (.inr j) (.inl i)
  rw [lo_eq k, hi_eq k, ← cell, ← cell] at h
  push_cast; linear_combination h-(δ:ℂ)*lo κ P j*hi κ (bump P i j δ) i*Complex.I_mul_I

/-- The sums over all places. -/
lemma sum_diag : ∑ i, ∑ j, lo κ P j*hi κ P i ≤ mass κ P^2 := by
  have e : ∑ i, ∑ j, lo κ P j*hi κ P i = (∑ j, lo κ P j)*∑ i, hi κ P i := by rw [sum_mul_sum, sum_comm]
  have a := sum_hi k P; have b := sum_lo k P
  have a' : ∑ i, hi κ P i = reg κ P/κ := by rw [eq_div_iff k.ne']; linarith
  have b' : ∑ i, lo κ P i = reg κ P/κ := by rw [eq_div_iff k.ne']; linarith
  have r0 : 0 ≤ reg κ P/κ := div_nonneg (Resolvent.reg_nonneg k P) k.le
  rw [e, a', b', mass]; nlinarith

lemma sum_cell_mass (k1 : 1 ≤ κ) : ∑ i, ∑ j, ‖cell κ P i j‖^2 ≤ 2*mass κ P := by
  refine (sum_cell k P).trans ?_
  have r0 := Resolvent.reg_nonneg k P
  rw [mass, div_le_iff₀ (by positivity)]
  have : reg κ P/κ*κ = reg κ P := div_mul_cancel₀ _ k.ne'
  nlinarith

lemma mass_bump (k1 : 1 ≤ κ) (δ : ℝ) : mass κ (bump P i j δ) ≤ 2*mass κ P := by
  have o := (abs_le.1 (count_one (δ := δ) k P i j)).2
  have m := mass_one k P
  have : reg κ (bump P i j δ)/κ ≤ reg κ P/κ+1 := by
    rw [div_add_one k.ne']; gcongr; linarith
  unfold mass at *; linarith
end

section good
variable (Z : Sizes κ L δ₀ θ Λ r q S N₀ y₁) {P : Matrix n n ℂ} (g : Good κ L r q S N₀ P) (i j : n)
include Z g

private lemma apart {N : ℝ} (hN : mass κ P ≤ N) : δ₀^2*‖cell κ P i j-cell L P i j‖^2 ≤ δ₀^2*(L*(r*N)*q) := by
  have k := zero_lt_one.trans_le Z.k1
  have l := k.trans_le Z.kL
  have := Z.r0; have := Z.q0
  have x := lo_pos k P j; have y := hi_pos l P i
  have a : lo κ P j ≤ r*N := (g.diag (.inr j)).trans (mul_le_mul_of_nonneg_left hN Z.r0)
  have b : hi L P i ≤ q := g.diagL (.inl i)
  have c : L/κ ≤ L := div_le_self l.le Z.k1
  refine mul_le_mul_of_nonneg_left ((cell_width k P i j Z.kL).trans ?_) (sq_nonneg _)
  calc _ ≤ L*((r*N)*q) := mul_le_mul c (mul_le_mul a b y.le (x.le.trans a)) (by positivity) l.le
    _ = _ := by ring

/-- **The bound for an entry.** -/
lemma cell_bound : δ₀*‖cell κ P i j‖ ≤ Λ := by
  have k := zero_lt_one.trans_le Z.k1
  have l := k.trans_le Z.kL
  have d := Z.d0; have l1 := Z.l1
  have a := (apart Z g i j g.top).trans Z.wide
  have b : δ₀^2*‖cell L P i j‖^2 ≤ (Λ/2)^2 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) Z.base
    rw [le_div_iff₀ l, mul_comm]
    exact (cell_diag l P i j).trans (g.diagL _)
  rw [← mul_pow] at a b
  have a := abs_le_of_sq_le_sq a (by positivity)
  have b := abs_le_of_sq_le_sq b (by positivity)
  have t := norm_sub_norm_le (cell κ P i j) (cell L P i j)
  have := mul_le_mul_of_nonneg_left t d.le
  linarith [le_abs_self (δ₀*‖cell κ P i j-cell L P i j‖), le_abs_self (δ₀*‖cell L P i j‖)]

/-- The product of the two diagonals. -/
lemma diag_bound : δ₀^2*(lo κ P j*hi κ P i)^2 ≤ θ^3/δ₀^2*(δ₀^2*(lo κ P j*hi κ P i)) ∧
    δ₀^2*(lo κ P j*hi κ P i) ≤ θ^3 := by
  have k := zero_lt_one.trans_le Z.k1
  have x := lo_pos k P j; have y := hi_pos k P i
  have := Z.r0; have d := Z.d0
  have m := mass_one k P
  have b : lo κ P j*hi κ P i ≤ (r*N₀)^2 := by
    have t : r*mass κ P ≤ r*N₀ := mul_le_mul_of_nonneg_left g.top Z.r0
    have a : lo κ P j ≤ r*N₀ := (g.diag (.inr j)).trans t
    have b : hi κ P i ≤ r*N₀ := (g.diag (.inl i)).trans t
    rw [sq]; exact mul_le_mul a b y.le (x.le.trans a)
  have c : δ₀^2*(lo κ P j*hi κ P i) ≤ θ^3 := (mul_le_mul_of_nonneg_left b (sq_nonneg _)).trans Z.tiny
  refine ⟨?_, c⟩
  have : θ^3/δ₀^2*(δ₀^2*(lo κ P j*hi κ P i)) = θ^3*(lo κ P j*hi κ P i) := by field_simp
  rw [this]
  nlinarith [mul_pos x y]

/-- **The irregular places** have a small sum of squares, unless the mass is above y₁. -/
theorem irregular_mass : ∑ i, ∑ j, (if θ < δ₀*‖cell κ P i j‖ then ‖cell κ P i j‖^2 else 0) ≤
    4*S+if y₁ < mass κ P then 2*mass κ P else 0 := by
  have k := zero_lt_one.trans_le Z.k1
  have d := Z.d0; have s := Z.s0; have t := Z.t0
  split_ifs with h
  · refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_) ((sum_cell_mass k P Z.k1).trans (by linarith))
    split_ifs <;> [exact le_rfl; positivity]
  · refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_) (b := ∑ i, ∑ j, 4*‖cell L P i j‖^2) ?_
    · split_ifs with c
      swap
      · positivity
      have a := (apart Z g i j (not_lt.1 h)).trans Z.close
      rw [← mul_pow] at a
      have a := (le_abs_self _).trans (abs_le_of_sq_le_sq a (by positivity))
      have t := norm_sub_norm_le (cell κ P i j) (cell L P i j)
      have : ‖cell κ P i j-cell L P i j‖ ≤ ‖cell κ P i j‖/2 :=
        le_of_mul_le_mul_left (by linarith : δ₀*‖cell κ P i j-cell L P i j‖ ≤ δ₀*(‖cell κ P i j‖/2)) d
      nlinarith [norm_nonneg (cell κ P i j)]
    · simp only [← mul_sum]; linarith [g.sumL]

/-- The expansion of the entry to second order. -/
def expand (κ δ₀ : ℝ) (P : Matrix n n ℂ) (i j : n) : ℂ :=
  cell κ P i j+δ₀*((lo κ P j*hi κ P i : ℝ)-cell κ P i j^2)

/-- The size of the expansion. -/
lemma expand_bound : δ₀*‖expand κ δ₀ P i j‖ ≤ 3*Λ^2 := by
  have k := zero_lt_one.trans_le Z.k1
  have x := lo_pos k P j; have y := hi_pos k P i
  have b := cell_bound Z g i j; have d := Z.d0; have l := Z.l1
  have c := (diag_bound Z g i j).2
  have t3 : θ^3 ≤ 1 := pow_le_one₀ Z.t0.le (by linarith [Z.t1])
  have h : ‖expand κ δ₀ P i j‖ ≤ ‖cell κ P i j‖+δ₀*(lo κ P j*hi κ P i+‖cell κ P i j‖^2) := by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg d.le]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) d.le
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_pow]
  have m := norm_nonneg (cell κ P i j)
  have s : (δ₀*‖cell κ P i j‖)^2 ≤ Λ^2 := pow_le_pow_left₀ (by positivity) b 2
  calc _ ≤ δ₀*(‖cell κ P i j‖+δ₀*(lo κ P j*hi κ P i+‖cell κ P i j‖^2)) := by gcongr
    _ = δ₀*‖cell κ P i j‖+δ₀^2*(lo κ P j*hi κ P i)+(δ₀*‖cell κ P i j‖)^2 := by ring
    _ ≤ _ := by nlinarith

/-- The error at a place where the bit is one. -/
lemma same_error : δ₀*‖cell κ P i j-expand κ δ₀ P i j‖ ≤
    2*θ^2+if θ < δ₀*‖cell κ P i j‖ then 2*(Λ/θ)*(δ₀*‖cell κ P i j‖)^2 else 0 := by
  have k := zero_lt_one.trans_le Z.k1
  have x := lo_pos k P j; have y := hi_pos k P i
  have d := Z.d0; have t := Z.t0; have t1 := Z.t1; have l := Z.l1
  have c := (diag_bound Z g i j).2
  have t3 : θ^3 ≤ θ^2 := pow_le_pow_of_le_one t.le (by linarith) (by norm_num)
  have h : δ₀*‖cell κ P i j-expand κ δ₀ P i j‖ ≤ δ₀^2*(lo κ P j*hi κ P i)+(δ₀*‖cell κ P i j‖)^2 := by
    rw [expand, sub_add_cancel_left, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg d.le]
    have : ‖((lo κ P j*hi κ P i : ℝ) : ℂ)-cell κ P i j^2‖ ≤ lo κ P j*hi κ P i+‖cell κ P i j‖^2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_pow]
    calc _ ≤ δ₀*(δ₀*(lo κ P j*hi κ P i+‖cell κ P i j‖^2)) := by gcongr
      _ = _ := by ring
  refine h.trans ?_
  split_ifs with b
  · have q : 1 ≤ Λ/θ := (one_le_div t).2 (by linarith)
    have := mul_le_mul_of_nonneg_right q (sq_nonneg (δ₀*‖cell κ P i j‖))
    linarith [sq_nonneg θ, sq_nonneg (δ₀*‖cell κ P i j‖)]
  · have := pow_le_pow_left₀ (by positivity) (not_lt.1 b) 2
    linarith

/-- **The error at a place where the bit is set.** The numbers V and V' are the values of a function of the matrix before and
after the change. Their difference matters only at the regular places. -/
theorem place_error {V V' : ℂ} (hV : ‖V‖ ≤ 1) (hV' : ‖V'‖ ≤ 1) (g' : Good κ L r q S N₀ (bump P i j δ₀)) :
    ‖V'*cell κ (bump P i j δ₀) i j-V*expand κ δ₀ P i j‖ ≤
      (if θ < δ₀*‖cell κ P i j‖ then 0 else ‖V'-V‖*(3*‖cell κ P i j‖+4*(δ₀*(lo κ P j*hi κ P i))))
      +12*(θ*δ₀*(lo κ P j*hi κ P i))+8*(θ*δ₀*‖cell κ P i j‖^2)
      +if θ < δ₀*‖cell κ P i j‖ then 5*(Λ/θ^2)*(δ₀*‖cell κ P i j‖^2) else 0 := by
  have k := zero_lt_one.trans_le Z.k1
  have x := lo_pos k P j; have y := hi_pos k P i; have y' := hi_pos k (bump P i j δ₀) i
  have d := Z.d0; have t := Z.t0; have t1 := Z.t1; have l := Z.l1
  have q1 : 1 ≤ Λ/θ := (one_le_div t).2 (by linarith)
  have b' := cell_bound Z g' i j
  have ch := cell_change k P i j δ₀
  obtain ⟨c2, c⟩ := diag_bound Z g i j
  have t3 : θ^3 ≤ θ := (pow_le_pow_of_le_one t.le (by linarith) (by norm_num : 1 ≤ 3)).trans_eq (pow_one θ)
  set m := cell κ P i j with hm
  set m' := cell κ (bump P i j δ₀) i j with hm'
  set a := lo κ P j*hi κ P i with ha
  have a0 : 0 < a := mul_pos x y
  have m0 := norm_nonneg m
  have split : V'*m'-V*expand κ δ₀ P i j = (V'-V)*m'+V*(m'-expand κ δ₀ P i j) := by ring
  have bound : ‖V'*m'-V*expand κ δ₀ P i j‖ ≤ ‖V'-V‖*‖m'‖+‖m'-expand κ δ₀ P i j‖ := by
    rw [split]
    refine (norm_add_le _ _).trans (add_le_add (norm_mul _ _).le ?_)
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hV
  refine bound.trans ?_
  split_ifs with irr
  · -- irregular places
    have big : 1 ≤ (δ₀*‖m‖)^2/θ^2 := by
      rw [one_le_div (by positivity)]; exact pow_le_pow_left₀ t.le irr.le 2
    have m1 : ‖m'‖ ≤ Λ/δ₀ := by rw [le_div_iff₀ d, mul_comm]; exact b'
    -- the products of the diagonals
    have y2 : lo κ P j*hi κ (bump P i j δ₀) i ≤ θ^3/δ₀^2 := by
      have r0 := Z.r0
      have a1 : lo κ P j ≤ r*N₀ := (g.diag (.inr j)).trans (mul_le_mul_of_nonneg_left g.top r0)
      have a2 : hi κ (bump P i j δ₀) i ≤ r*N₀ := (g'.diag (.inl i)).trans (mul_le_mul_of_nonneg_left g'.top r0)
      rw [le_div_iff₀ (by positivity)]
      calc _ ≤ (r*N₀)*(r*N₀)*δ₀^2 := by gcongr; exact x.le.trans a1
        _ = δ₀^2*(r*N₀)^2 := by ring
        _ ≤ _ := Z.tiny
    have y1 : a ≤ θ^3/δ₀^2 := by rw [le_div_iff₀ (by positivity)]; linarith
    have e : m'-expand κ δ₀ P i j = δ₀*((lo κ P j*hi κ (bump P i j δ₀) i-a : ℝ)-m*m'+m^2) := by
      rw [expand, ← hm, ← ha]; nth_rw 1 [ch]; push_cast; ring
    have s1 : ‖m'-expand κ δ₀ P i j‖ ≤ δ₀*(θ^3/δ₀^2+‖m‖*(Λ/δ₀)+‖m‖^2) := by
      rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg d.le]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
        (add_le_add ?_ ?_)) (norm_pow _ _).le)) d.le
      · rw [Complex.norm_real, Real.norm_eq_abs]
        exact abs_le.2 ⟨by linarith [mul_pos x y'], by linarith⟩
      · rw [norm_mul]; gcongr
    have n1 : ‖m‖*(Λ/δ₀) ≤ Λ/θ*‖m‖^2 := by
      rw [show ‖m‖*(Λ/δ₀) = ‖m‖*Λ/δ₀ by ring, div_le_iff₀ d]
      calc _ = Λ/θ*(θ*‖m‖) := by field_simp
        _ ≤ Λ/θ*((δ₀*‖m‖)*‖m‖) := by gcongr
        _ = _ := by ring
    have n2 : θ^3/δ₀^2 ≤ Λ/θ*‖m‖^2 := by
      calc _ ≤ θ^3/δ₀^2*((δ₀*‖m‖)^2/θ^2) := le_mul_of_one_le_right (by positivity) big
        _ = θ*‖m‖^2 := by field_simp
        _ ≤ _ := by gcongr; linarith
    have n3 : ‖m‖^2 ≤ Λ/θ*‖m‖^2 := le_mul_of_one_le_left (by positivity) q1
    have n4 : ‖V'-V‖*‖m'‖ ≤ 2*(Λ/θ^2*(δ₀*‖m‖^2)) := by
      calc _ ≤ 2*(Λ/δ₀) := by gcongr; exact (norm_sub_le _ _).trans (by linarith)
        _ ≤ 2*(Λ/δ₀)*((δ₀*‖m‖)^2/θ^2) := le_mul_of_one_le_right (by positivity) big
        _ = _ := by field_simp
    have n5 : δ₀*(θ^3/δ₀^2+‖m‖*(Λ/δ₀)+‖m‖^2) ≤ δ₀*(3*(Λ/θ*‖m‖^2)) := by gcongr; linarith
    have n6 : Λ/θ*(δ₀*‖m‖^2) ≤ Λ/θ^2*(δ₀*‖m‖^2) := by
      gcongr; exact pow_le_of_le_one t.le (by linarith) two_ne_zero
    have p2 : 0 ≤ θ*δ₀*a := by positivity
    have p3 : 0 ≤ θ*δ₀*‖m‖^2 := by positivity
    have p4 : 0 ≤ Λ/θ*(δ₀*‖m‖^2) := by positivity
    nlinarith
  · -- regular places
    have reg := not_lt.1 irr
    have e1 := entry_near k P i j d.le reg t1
    have e2 := (diag_near k P i j d.le reg t1).2
    rw [← hm, ← hm', ← ha] at e1
    rw [← ha] at e2
    have e : m'-expand κ δ₀ P i j = δ₀*(((lo κ P j*(hi κ (bump P i j δ₀) i-hi κ P i) : ℝ) : ℂ)-m*(m'-m)) := by
      rw [expand, ← hm]; nth_rw 1 [ch]; push_cast; ring
    have s0 : ‖m*(m'-m)‖ ≤ 4*(θ*a)+8*(θ*‖m‖^2) := by
      rw [norm_mul]
      calc _ ≤ ‖m‖*(4*(δ₀*a)+8*(θ*‖m‖)) := by gcongr
        _ = 4*((δ₀*‖m‖)*a)+8*(θ*‖m‖^2) := by ring
        _ ≤ _ := by gcongr
    have s2 : |lo κ P j*(hi κ (bump P i j δ₀) i-hi κ P i)| ≤ 8*(θ*a) := by
      rw [abs_mul, abs_of_pos x]
      calc _ ≤ lo κ P j*(2*hi κ P i*(3*θ+δ₀^2*a)) := by gcongr
        _ = 2*a*(3*θ+δ₀^2*a) := by rw [ha]; ring
        _ ≤ 2*a*(3*θ+θ) := by gcongr; linarith
        _ = _ := by ring
    have s1 : ‖m'-expand κ δ₀ P i j‖ ≤ δ₀*(12*(θ*a)+8*(θ*‖m‖^2)) := by
      rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg d.le]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) d.le
      rw [Complex.norm_real, Real.norm_eq_abs]; linarith
    have s3 : ‖m'‖ ≤ 3*‖m‖+4*(δ₀*a) := by
      have : ‖m'‖ ≤ ‖m‖+‖m'-m‖ := by simpa using norm_add_le m (m'-m)
      nlinarith
    have s4 : ‖V'-V‖*‖m'‖ ≤ ‖V'-V‖*(3*‖m‖+4*(δ₀*a)) := by gcongr
    linarith

end good
end SparseEdge.Nearby.First
