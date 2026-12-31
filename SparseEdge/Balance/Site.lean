module

public import SparseEdge.Balance.Model
public import SparseEdge.Entrance.Sparse
public import SparseEdge.Matrix.Entries
public import SparseEdge.Tools.Scale
public import SparseEdge.Vertex.Bounds

@[expose] public section


/-! # One deleted vertex of the tilted matrix

A `Site` fixes the parameters at one size: a matrix with n+1 = ν⁻⁴ vertices at the time T, the shifts z, and a
slack M. A statistic `stat` of the graph, which does not depend on the labels, accompanies the traces. In the main case
it is the score. The slack is larger than every constant and every squared list degree, but M¹⁶ ≤ T. The widths are
η = √k T ν³ for the indices α ∈ `Idx Γ`, which carry a shift and a squared width k.

The sample of n+1 vertices is split into the minor b, the incoming list y and the outgoing list x of the vertex 0.
The matrix `S.Q α b` and its statistics are defined for samples b of any size, so that they apply to the full matrix
and to the minor. The forms `S.a`, `S.c` and `S.mix` are functions of b, y, x.

The cutoff `S.gate` is a product: the minor is `Good`, a condition on b alone, and both lists are `Short`. On a
good minor all traces lie in a fixed box, the diagonal of each resolvent is at most Mν and the degrees are at
most l. So the two lists stay independent below the cutoff, and all statistics are bounded there (`big_tr`,
`overlap_le`, `form_le`). -/
noncomputable section
open MeasureTheory Matrix Finset Real
open scoped NNReal ComplexConjugate
namespace SparseEdge.MicroLaw.Balance
open Drift Signed Signed.NoisyClose SingularValues Green Green.Micro Resolvent
open Balance.Site.Data (listDeg listDeg_nonneg form_cap imagBlock_form)

/-- The parameters at one size and their relations. -/
structure Site (Γ : Type*) [Fintype Γ] (n : ℕ) where
  /-- the mean degree -/
  d : ℝ≥0
  /-- the time, which is also the scale of the traces -/
  T : ℝ
  /-- the power -1/4 of the size -/
  ν : ℝ
  /-- the slack -/
  M : ℝ
  /-- the maximal degree of a list -/
  l : ℝ
  /-- the shifts -/
  z : Γ → ℂ
  /-- the offsets of the shifts from the unit circle -/
  o : Γ → ℝ
  /-- the statistic which accompanies the traces, for the full matrix and for the minor -/
  stat : ∀ {m : ℕ}, Sample m → ℝ
  symm : ∀ {m : ℕ} (σ : Equiv.Perm (Fin m)) (b : Sample m), stat (relabel σ b) = stat b
  deg : 1 < (d:ℝ)
  νp : 0 < ν
  size_eq : size n*ν^4 = 1
  room : M^18 ≤ T
  small : T^2*ν ≤ 1
  slack : 10^6*(d+d/(d-1)+Fintype.card (Idx Γ))+(l+2*d)^2 ≤ M
  off : ∀ r, |o r|+1 ≤ M
  shift : ∀ r, ‖z r‖^2 = 1+o r*ν^2
  tail : size n^16*(2*exp (2*d-l)) ≤ 1

namespace Site
variable {Γ : Type*} [Fintype Γ] {n : ℕ} (S : Site Γ n)

/-! ### The matrices and their statistics -/

/-- The probability of an edge. -/
def p : unitInterval := tilt S.d S.T (n+1)
/-- The constant in every entry, the change of the mean of the matrix under the tilt. -/
def μ : ℝ := √S.d*S.ν^4
/-- The value of a bit as an entry of the matrix. -/
def val (b : Bool) : ℝ := centerBit S.d S.p b+S.μ
/-- The width of an index. -/
def η (α : Idx Γ) : ℝ := √(wd α)*S.T*S.ν^3
/-- The law of the full matrix. -/
abbrev law : Measure (Sample (n+1)) := bernoulliMatrix (n+1) S.p
/-- The law of the minor. -/
abbrev minorLaw : Measure (Sample n) := bernoulliMatrix n S.p

section
variable {m : ℕ} (α β : Idx Γ) (b : Sample m)

/-- The matrix of a sample at the shift of an index. -/
def Q : Matrix (Fin m) (Fin m) ℂ := Deletion.bitMatrix S.val (S.z α.1) b
/-- The trace per vertex of the resolvent. -/
def tr : ℝ := reg (S.η α) (S.Q α b)/(size n*S.η α)
/-- The normalized traces and the statistic. -/
def pt : Pt (Idx Γ) := (fun α => matrixTest (S.Q α b) (S.ν^3) S.T (wd α), S.stat b)
/-- The diagonal of the resolvent. -/
def diag (k : Fin m) : ℝ := imagDiag (S.η α) (S.Q α b) k
/-- The overlap of two diagonals. -/
def overlap : ℝ := (∑ k, S.diag α b k*S.diag β b k)/size n
/-- The diagonals of all resolvents are at most Mν. -/
def Cap : Prop := ∀ α, Low (S.M*S.ν) (S.η α) (S.Q α b)
/-- All degrees are at most c. -/
def Thin (c : ℝ) : Prop := ∀ i, listDeg (b i) ≤ c ∧ listDeg (fun j => b j i) ≤ c
/-- The traces lie in the box, the diagonals are small and so are all degrees. -/
def Good : Prop := Big S.T (S.pt b) ∧ S.Cap b ∧ Thin b S.l
/-- A block of the imaginary part of the resolvent. -/
def K (u : Fin m → Copy m) := imagBlock (herm (S.Q α b)) (S.η α) u
end

/-! ### The two lists of the vertex 0 -/

/-- The degree of the list is at most l. -/
def Short (y : Fin n → Bool) : Prop := listDeg y ≤ S.l

open Classical in
/-- The cutoff. -/
def gate (b : Sample n) (y : Fin n → Bool) (x : Bool × (Fin n → Bool)) : ℝ :=
  if S.Good b ∧ S.Short y ∧ S.Short x.2 then 1 else 0
/-- The quadratic form of the outgoing list. -/
def a (α : Idx Γ) (b : Sample n) (y : Fin n → Bool) : ℝ := Deletion.form S.val (S.η α) (S.K α b Sum.inr) y
/-- The quadratic form of the incoming list. -/
def c (α : Idx Γ) (b : Sample n) (y : Fin n → Bool) : ℝ := Deletion.form S.val (S.η α) (S.K α b Sum.inl) y
/-- The two bilinear forms. -/
def mix (i : Fin 2) (α : Idx Γ) (b : Sample n) : (Fin n → Bool) → Bool × (Fin n → Bool) → ℂ :=
  Deletion.mixed S.val (herm (S.Q α b)) (S.η α) i
/-- The sum of the centered entries of a list. -/
def total (y : Fin n → Bool) : ℝ := ∑ j, Green.Micro.coord S.d S.p j y

/-! ### Relations between the scales -/

/-- The degree is positive. -/
lemma dp : 0 < (S.d:ℝ) := zero_lt_one.trans S.deg
/-- The slack is larger than each constant. -/
lemma M_large : 10^6 ≤ S.M ∧ 10^6*(S.d:ℝ) ≤ S.M ∧ (S.d:ℝ)/(S.d-1) ≤ S.M ∧ 10^6*(Fintype.card (Idx Γ) : ℝ) ≤ S.M ∧
    (S.l+2*S.d)^2 ≤ S.M := by
  have := S.slack; have := S.deg; have h := sq_nonneg (S.l+2*S.d)
  have e : 0 < (S.d:ℝ)/(S.d-1) := div_pos S.dp (by linarith)
  have : (0:ℝ) ≤ Fintype.card (Idx Γ) := by positivity
  and_intros <;> linarith

/-- The input of `scale`. -/
lemma facts : 0 < S.ν ∧ 10^6 ≤ S.M ∧ 1 ≤ (S.d:ℝ) ∧ (S.d:ℝ) ≤ S.M ∧ S.M^18 ≤ S.T ∧ S.T^2*S.ν ≤ 1 :=
  ⟨S.νp, S.M_large.1, S.deg.le, by linarith [S.M_large.2.1, S.dp], S.room, S.small⟩

/-- The scale T is positive. -/
lemma Tp : 0 < S.T := lt_of_lt_of_le (by have := S.M_large.1; positivity) S.room
/-- The size in terms of ν. -/
lemma size_inv : size n = 1/S.ν^4 := eq_one_div_of_mul_eq_one_left S.size_eq
/-- The root of the size in terms of ν. -/
lemma root_size : √(size n) = 1/S.ν^2 := by
  have := S.νp; rw [S.size_inv]; scale []
/-- The degree is at most the size. -/
lemma d_le_size : (S.d:ℝ) ≤ size n := by
  obtain ⟨_, _, _, _, _, _⟩ := S.facts; rw [S.size_inv]; scale

/-- The mean number of edges at a vertex is at most d. -/
lemma mean_le : size n*S.p.val ≤ S.d ∧ n*S.p.val ≤ S.d := by
  have h : S.p.val ≤ S.d/size n := tilt_le S.dp S.d_le_size S.Tp.le
  have h := (le_div_iff₀' (size_pos n)).1 h
  exact ⟨h, (mul_le_mul_of_nonneg_right (le_size n) S.p.2.1).trans h⟩

/-- The constant μ is of order 1/n. -/
lemma μ_le : 0 ≤ S.μ ∧ S.μ ≤ S.d*S.ν^4 := by
  have := S.νp; have := S.deg
  unfold μ
  exact ⟨by positivity, by gcongr; exact sqrt_le_self_iff.2 (.inr S.deg.le)⟩

omit [Fintype Γ] in
/-- The widths of all indices are comparable. -/
lemma width (α : Idx Γ) : 1/2 ≤ wd α ∧ 1/2 ≤ √(wd α) ∧ √(wd α) ≤ 2 := by
  have h : 1/2 ≤ wd α := by obtain ⟨r, j, h⟩ := α; fin_cases j <;> cases h <;> norm_num [wd]
  exact ⟨h, le_sqrt_of_sq_le (by linarith), (sqrt_le_left two_pos.le).2 (by linarith [(wd_bound α).2])⟩

/-- The width is Tν³ up to a factor 2. -/
lemma η_bounds (α : Idx Γ) : 0 < S.η α ∧ S.T*S.ν^3/2 ≤ S.η α ∧ S.η α ≤ 2*(S.T*S.ν^3) := by
  obtain ⟨-, w⟩ := width α
  have h : 0 < S.T*S.ν^3 := mul_pos S.Tp (pow_pos S.νp 3)
  rw [η, mul_assoc]
  refine ⟨mul_pos (by linarith) h, ?_, ?_⟩ <;> nlinarith
/-- The width is positive. -/
lemma ηp (α : Idx Γ) : 0 < S.η α := (S.η_bounds α).1

/-- The shifts are close to the unit circle. -/
lemma shift_le (r : Γ) : ‖S.z r‖ ≤ 2 := by
  obtain ⟨p, m, -, -, r₁, s⟩ := S.facts
  have a : S.o r ≤ S.M := by linarith [S.off r, le_abs_self (S.o r)]
  have w : S.M*S.ν^2 ≤ 1 := by scale
  nlinarith [S.shift r, norm_nonneg (S.z r), mul_le_mul_of_nonneg_right a (sq_nonneg S.ν)]

/-- The matrix is the tilted matrix. -/
lemma Q_eq (α : Idx Γ) (A : Sample (n+1)) : S.Q α A = tiltedQ S.d S.T (S.z α.1) A := by
  have e : √S.d*S.ν^4 = (S.d:ℝ)/((n+1 : ℕ) : ℝ)/√S.d := by
    rw [div_right_comm, div_sqrt, div_eq_mul_one_div, show ((n+1 : ℕ) : ℝ) = size n from rfl, S.size_inv,
      one_div_one_div]
  ext i j : 1
  simp only [Q, Deletion.bitMatrix, val, centerBit, μ, e, tiltedQ, shifted, Matrix.add_apply, of_apply, p, sub_div,
    Complex.ofReal_add, Complex.ofReal_sub]
  ring!

/-- The trace per vertex in terms of the normalized trace. -/
lemma tr_eq {m : ℕ} (α : Idx Γ) (b : Sample m) : S.tr α b = S.ν*√(wd α)*rt S.T (S.pt b) α := by
  have h := S.νp; have t := S.Tp; have k := sqrt_pos.2 (wd_bound α).1
  change _ = _*ratio S.T (matrixTest (S.Q α b) (S.ν^3) S.T (wd α))
  rw [ratio_reg _ (by positivity) t (wd_bound α).1, tr, S.size_inv, η]
  nth_rw 5 [← mul_self_sqrt (wd_bound α).1.le]
  field_simp

/-- The trace of either diagonal block. -/
lemma K_trace {m : ℕ} (α : Idx Γ) (b : Sample m) : ∑ k, S.K α b Sum.inl k k = S.tr α b*size n ∧
    ∑ k, S.K α b Sum.inr k k = S.tr α b*size n := by
  have h := S.ηp α; have s := size_pos n
  have l : ∑ k, S.K α b Sum.inl k k = S.tr α b*size n := by
    have e := Deletion.count_eq (S.Q α b) h
    change ∑ k, imagDiag (S.η α) (S.Q α b) k = _
    rw [tr, ← e]; field_simp
  have t := trace_im h (S.Q α b)
  simp only [Matrix.trace, diag_apply, Fintype.sum_sum_type, Complex.add_im, Complex.im_sum] at t
  change (∑ j, S.K α b Sum.inl j j)+(∑ j, S.K α b Sum.inr j j) = 2*∑ j, S.K α b Sum.inl j j at t
  exact ⟨l, by linarith⟩

/-- The diagonal of the resolvent is nonnegative. -/
lemma diag_nonneg {m : ℕ} (α : Idx Γ) (b : Sample m) (k : Copy m) :
    0 ≤ (res (S.η α) (S.Q α b) k k).im := (diagonal_pos (herm_isHermitian _) (S.ηp α) k).le

/-- The traces in the box. -/
lemma big_tr {m : ℕ} {b : Sample m} (h : Big S.T (S.pt b)) (α : Idx Γ) : 0 ≤ S.tr α b ∧ S.tr α b ≤ 10*S.ν := by
  obtain ⟨l, u⟩ := h α
  have := S.νp
  have q := (width α).2.2
  have l : 0 ≤ rt S.T (S.pt b) α := by linarith
  rw [S.tr_eq]
  exact ⟨by positivity, by calc _ ≤ S.ν*2*5 := by gcongr
                              _ = _ := by ring⟩

/-- The overlap if both diagonals are capped. -/
lemma overlap_le {m : ℕ} (hm : m ≤ n+1) {b : Sample m} (h : ∀ α k, S.diag α b k ≤ S.M*S.ν) (α β : Idx Γ) :
    0 ≤ S.overlap α β b ∧ S.overlap α β b ≤ (S.M*S.ν)^2 := by
  have s := size_pos n
  have a (α) (k) : 0 ≤ S.diag α b k := S.diag_nonneg α b (.inl k)
  refine ⟨div_nonneg (sum_nonneg fun k _ => mul_nonneg (a α k) (a β k)) s.le, (div_le_iff₀ s).2 ?_⟩
  have M0 : 0 ≤ S.M*S.ν := by obtain ⟨_, _, _⟩ := S.facts; positivity
  calc _ ≤ ∑ _ : Fin m, (S.M*S.ν)^2 := sum_le_sum fun k _ => by
          rw [sq]; exact mul_le_mul (h α k) (h β k) (a β k) M0
    _ = (S.M*S.ν)^2*m := by simp [mul_comm]
    _ ≤ _ := by unfold size; gcongr

/-! ### The forms of a list -/

/-- The forms are nonnegative. -/
lemma form_nonneg {α : Idx Γ} {b : Sample n} {u : Fin n → Copy n} (y : Fin n → Bool) :
    0 ≤ Deletion.form S.val (S.η α) (S.K α b u) y :=
  add_nonneg (S.ηp α).le (imagBlock_form (herm_isHermitian _) (S.ηp α) u _)

/-- The absolute sum of a list and its centered sum are at most its degree plus 2d. -/
lemma val_sum (y : Fin n → Bool) : ∑ j, |S.val (y j)| ≤ listDeg y+2*S.d ∧ |S.total y| ≤ listDeg y+2*S.d := by
  obtain ⟨m0, m1⟩ := S.μ_le
  have nμ : n*S.μ ≤ S.d := (mul_le_mul (le_size n) m1 m0 (size_pos n).le).trans_eq
    (by linear_combination S.d*S.size_eq)
  have e : ∑ j, |S.val (y j)| ≤ ∑ j : Fin n, (|centerBit S.d S.p (y j)|+S.μ) := sum_le_sum fun j _ =>
    (abs_add_le _ _).trans_eq (by rw [abs_of_nonneg m0])
  have w := (wt_le (p := S.p) S.deg S.mean_le.2 y).1
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at e
  change ∑ j, |centerBit S.d S.p (y j)| ≤ _ at w
  exact ⟨by linarith, (abs_sum_le_sum_abs _ _).trans (w.trans (by linarith [S.dp]))⟩

/-- The forms below the cap. -/
lemma form_le {b : Sample n} (h : S.Cap b) (α : Idx Γ) (y : Fin n → Bool) :
    S.a α b y ≤ S.η α+(listDeg y+2*S.d)^2*(S.M*S.ν) ∧ S.c α b y ≤ S.η α+(listDeg y+2*S.d)^2*(S.M*S.ν) := by
  have M0 : 0 ≤ S.M*S.ν := by obtain ⟨_, _, _⟩ := S.facts; positivity
  have w (u : Fin n → Copy n) : Deletion.form S.val (S.η α) (S.K α b u) y ≤ S.η α+(listDeg y+2*S.d)^2*(S.M*S.ν) := by
    refine add_le_add le_rfl ((form_cap _ (imagBlock_form (herm_isHermitian _) (S.ηp α) u)
      (fun j => h α (u j)) _).trans ?_)
    gcongr
    exact (S.val_sum y).1
  exact ⟨w _, w _⟩

end Site
end SparseEdge.MicroLaw.Balance
