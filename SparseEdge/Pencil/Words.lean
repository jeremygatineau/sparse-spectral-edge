module

public import SparseEdge.Process.Loop
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section


/-! # Words in the resolvents of several pencils

Let M_q be the resolvents of the Hermitizations of matrices Δ_q + Q with one common variable Q, and let P be the
projections to the two halves of the index. A `Word` is a product of such letters. A scalar `Scal` is a test function of
the counts R_q times traces of words. In the direction X every M_q has the derivative -M_q (herm X) M_q. So the
derivatives of words and scalars are finite sums of terms of the same kind (`smooth_ev`, `smooth_scal`). The lists
`splits` and `Scal.d` of these terms do not depend on the matrices or their size, and hence neither do the constants of
the later estimates.

The degree `deg` of a word is its number of resolvents. Every trace that occurs has positive degree. This matters, since
the trace of a projection grows with the size of the matrix. -/

open Matrix Finset
open scoped ContDiff Matrix.Norms.Frobenius
noncomputable section
namespace SparseEdge.Pencil
open Resolvent MicroLaw.Process

variable {ι : Type} {n : Type*} [Fintype n] [DecidableEq n]

/-- The matrices of the Hermitized size. -/
abbrev Big (n : Type*) := Matrix (n ⊕ n) (n ⊕ n) ℂ

/-- A resolvent, or the projection to one half of the index. -/
inductive Letter (ι : Type)
  | M (q : ι)
  | P (b : Bool)

/-- A product of letters. -/
abbrev Word (ι : Type) := List (Letter ι)

/-- The projection to the first half (`false`) or the second half (`true`). -/
def half (n : Type*) [DecidableEq n] (b : Bool) : Big n := diagonal fun i => if i.isRight = b then 1 else 0

/-- The value of a word. -/
def ev (A : ι → Big n) : Word ι → Big n
  | [] => 1
  | .M q :: w => A q*ev A w
  | .P b :: w => half n b*ev A w

/-- The number of resolvents in a word. -/
def deg : Word ι → ℕ
  | [] => 0
  | .M _ :: w => deg w+1
  | .P _ :: w => deg w

@[simp] lemma ev_nil (A : ι → Big n) : ev A [] = 1 := rfl
@[simp] lemma ev_M (A : ι → Big n) (q : ι) (w : Word ι) : ev A (.M q :: w) = A q*ev A w := rfl
@[simp] lemma ev_P (A : ι → Big n) (b : Bool) (w : Word ι) : ev A (.P b :: w) = half n b*ev A w := rfl
omit [Fintype n] [DecidableEq n] in
@[simp] lemma deg_nil : deg ([] : Word ι) = 0 := rfl
@[simp] lemma deg_M (q : ι) (w : Word ι) : deg (.M q :: w) = deg w+1 := rfl
@[simp] lemma deg_P (b : Bool) (w : Word ι) : deg (.P b :: w) = deg w := rfl

@[simp] lemma ev_append (A : ι → Big n) (v w : Word ι) : ev A (v++w) = ev A v*ev A w := by
  induction v with
  | nil => simp
  | cons l v h => cases l <;> simp [h, Matrix.mul_assoc]

@[simp] lemma deg_append (v w : Word ι) : deg (v++w) = deg v+deg w := by
  induction v with
  | nil => simp
  | cons l v h => cases l <;> simp [h]; omega

/-- A word of projections has the same value for all families. -/
lemma ev_deg_zero (A B : ι → Big n) {w : Word ι} (h : deg w = 0) : ev A w = ev B w := by
  induction w with
  | nil => rfl
  | cons l w ih => cases l <;> simp_all

/-- The pairs (U,V) such that the derivative of the word is -Σ U (herm X) V. -/
def splits : Word ι → List (Word ι × Word ι)
  | [] => []
  | .M q :: w => ([.M q], .M q :: w) :: (splits w).map fun p => (.M q :: p.1, p.2)
  | .P b :: w => (splits w).map fun p => (.P b :: p.1, p.2)

lemma splits_deg {w : Word ι} {p : Word ι × Word ι} (h : p ∈ splits w) : 0 < deg p.1 ∧ 0 < deg p.2 := by
  induction w generalizing p with
  | nil => simp [splits] at h
  | cons l w ih =>
    cases l with
    | M q =>
      rcases List.mem_cons.1 h with rfl | h
      · simp
      · obtain ⟨p, hp', rfl⟩ := List.mem_map.1 h
        exact ⟨by simp, (ih hp').2⟩
    | P b =>
      obtain ⟨p, hp', rfl⟩ := List.mem_map.1 h
      have := ih hp'
      exact ⟨this.1, this.2⟩

/-- A test function of the counts times traces of words. -/
inductive Scal (ι : Type)
  | test (G : (ι → ℝ) → ℂ)
  | tr (s : Scal ι) (w : Word ι)

/-- The count R_q as a function of the resolvent. -/
def count (κ : ι → ℝ) (A : ι → Big n) (q : ι) : ℝ := κ q/2*(A q).trace.im

/-- The value of a scalar. -/
def Scal.ev (κ : ι → ℝ) (A : ι → Big n) : Scal ι → ℂ
  | .test G => G (count κ A)
  | .tr s w => s.ev κ A*(Pencil.ev A w).trace

variable [Fintype ι]

/-- The test function is smooth with compact support, and all words have positive degree. -/
def Scal.Good : Scal ι → Prop
  | .test G => ContDiff ℝ ∞ G ∧ HasCompactSupport G
  | .tr s w => s.Good ∧ 0 < deg w

/-- The derivative of a test function in the variable R_q, with the factor from dR_q. -/
def slope [DecidableEq ι] (κ : ι → ℝ) (G : (ι → ℝ) → ℂ) (q : ι) (r : ι → ℝ) : ℂ :=
  (κ q/(2*Complex.I))*fderiv ℝ G r (Pi.single q 1)

variable [DecidableEq ι]

/-- The pairs (t,Y) such that the derivative of the scalar is -Σ t Tr((herm X) Y). -/
def Scal.d (κ : ι → ℝ) : Scal ι → List (Scal ι × Word ι)
  | .test G => univ.toList.map fun q => (.test (slope κ G q), [.M q, .M q])
  | .tr s w => (s.d κ).map (fun p => (.tr p.1 w, p.2)) ++ (splits w).map fun p => (s, p.2++p.1)

lemma slope_good (κ : ι → ℝ) {G : (ι → ℝ) → ℂ} (h1 : ContDiff ℝ ∞ G) (h2 : HasCompactSupport G) (q : ι) :
    ContDiff ℝ ∞ (slope κ G q) ∧ HasCompactSupport (slope κ G q) := by
  constructor
  · exact contDiff_const.mul ((h1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
  · exact (h2.fderiv_apply (𝕜 := ℝ) _).mul_left

lemma Scal.d_good (κ : ι → ℝ) {s : Scal ι} (h : s.Good) {p : Scal ι × Word ι} (hp : p ∈ s.d κ) :
    p.1.Good ∧ 0 < deg p.2 := by
  induction s generalizing p with
  | test G =>
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
    exact ⟨slope_good κ h.1 h.2 q, by simp⟩
  | tr s w ih =>
    rcases List.mem_append.1 hp with hp | hp <;> obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hp
    · exact ⟨⟨(ih h.1 hp').1, h.2⟩, (ih h.1 hp').2⟩
    · have := splits_deg hp'
      exact ⟨h.1, by simp; omega⟩

/-! ### Derivatives -/

/-- The trace of a smooth field. -/
lemma smooth_tr {V : Matrix n n ℂ → Big n} {dV : Matrix n n ℂ → Matrix n n ℂ → Big n} (h : Smooth V dV) :
    Smooth (fun Q => (V Q).trace) fun Q X => (dV Q X).trace :=
  h.clm (LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (n ⊕ n) ℝ ℂ))

section smooth
variable {A : ι → Matrix n n ℂ → Big n}
  (hA : ∀ q, Smooth (A q) fun Q X => -(A q Q*herm X*A q Q))
include hA

omit [Fintype ι] [DecidableEq ι] in
/-- The derivative of a word. -/
lemma smooth_ev (w : Word ι) : Smooth (fun Q => ev (A · Q) w)
    fun Q X => -((splits w).map fun p => ev (A · Q) p.1*herm X*ev (A · Q) p.2).sum := by
  have const (B : Big n) : Smooth (fun _ : Matrix n n ℂ => B) fun _ _ => 0 :=
    ⟨nice_const B, fun _ => nice_const 0, fun _ _ => hasDerivAt_const _ _⟩
  induction w with
  | nil => exact (const 1).congr (fun _ => rfl) fun _ _ => by simp [splits]
  | cons l w ih =>
    cases l with
    | M q =>
      refine ((hA q).mul ih).congr (fun _ => rfl) fun Q X => ?_
      simp only [splits, List.map_cons, List.map_map, List.sum_cons, Function.comp_def, ev_M, ev_nil, mul_one,
        Matrix.mul_assoc, List.sum_map_mul_left]
      simp only [neg_mul, mul_neg, neg_add, Matrix.mul_assoc]
    | P b =>
      refine ((const (half n b)).mul ih).congr (fun _ => rfl) fun Q X => ?_
      simp only [splits, List.map_map, Function.comp_def, ev_P, Matrix.mul_assoc, List.sum_map_mul_left]
      simp

/-- The derivative of a scalar. -/
lemma smooth_scal (κ : ι → ℝ) (hi : ∀ q Q, ((A q Q).trace).re = 0) {s : Scal ι} (hs : s.Good) :
    Smooth (fun Q => s.ev κ (A · Q))
      fun Q X => -((s.d κ).map fun p => p.1.ev κ (A · Q)*(herm X*ev (A · Q) p.2).trace).sum := by
  have tr (w : Word ι) := smooth_tr (smooth_ev hA w)
  induction s with
  | test G =>
    let R (Q : Matrix n n ℂ) : ι → ℝ := count κ (A · Q)
    let L (q : ι) : ℂ →L[ℝ] ℝ := (κ q/2) • Complex.imCLM
    have hR (q : ι) := (smooth_tr (hA q)).clm (L q)
    have im (q : ι) (Q X : Matrix n n ℂ) : ((L q (-(A q Q*herm X*A q Q)).trace : ℝ) : ℂ)
        = -(κ q/(2*Complex.I)*(herm X*(A q Q*(A q Q*1))).trace) := by
      have z := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) ((smooth_tr (hA q)).deriv Q X)
      have z0 : (-(A q Q*herm X*A q Q)).trace.re = 0 := z.unique <| by
        have : (Complex.reCLM ∘ fun s : ℝ => (A q (Q+s • X)).trace) = fun _ => 0 := funext fun s => hi q _
        rw [this]; exact hasDerivAt_const _ _
      have e : (herm X*(A q Q*(A q Q*1))).trace = -(-(A q Q*herm X*A q Q)).trace := by
        rw [trace_neg, neg_neg, mul_one, ← Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
      have : (-(A q Q*herm X*A q Q)).trace = (-(A q Q*herm X*A q Q)).trace.im*Complex.I := by
        conv_lhs => rw [← Complex.re_add_im (trace _), z0]
        simp
      rw [e, this]
      simp only [L, _root_.smul_apply, Complex.imCLM_apply, smul_eq_mul]
      push_cast
      field_simp
      simp
    have nR : Nice R := by
      choose C hC using fun q => (hR q).nice.2
      refine ⟨continuous_pi fun q => (hR q).nice.1, ∑ q, |C q|, fun Q => ?_⟩
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun q => ((hC q Q).trans (le_abs_self _)).trans ?_
      exact single_le_sum (f := fun q => |C q|) (fun _ _ => abs_nonneg _) (mem_univ q)
    have cG (q : ι) : Continuous fun r => fderiv ℝ G r (Pi.single q 1) :=
      (hs.1.continuous_fderiv (by simp)).clm_apply continuous_const
    let H (Q X : Matrix n n ℂ) : ℂ :=
      ∑ q, L q (-(A q Q*herm X*A q Q)).trace • fderiv ℝ G (R Q) (Pi.single q 1)
    have key : Smooth (fun Q => G (R Q)) H := by
      refine ⟨nR.post hs.1.continuous, fun X => ?_, fun Q X => ?_⟩
      · have (S : Finset ι) : Nice fun Q => ∑ q ∈ S, L q (-(A q Q*herm X*A q Q)).trace •
            fderiv ℝ G (R Q) (Pi.single q 1) := by
          induction S using Finset.induction_on with
          | empty => simpa using nice_const 0
          | insert q S hq ih => simp only [sum_insert hq]; exact (((hR q).slope X).smul (nR.post (cG q))).add ih
        exact this univ
      · have d : HasDerivAt (fun s : ℝ => R (Q+s • X)) (fun q => L q (-(A q Q*herm X*A q Q)).trace) 0 :=
          hasDerivAt_pi.2 fun q => (hR q).deriv Q X
        have g := ((hs.1.differentiable (by simp)) (R Q)).hasFDerivAt
        refine (HasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) g d (by simp)).congr_deriv ?_
        rw [pi_eq_sum_univ' fun q => L q (-(A q Q*herm X*A q Q)).trace, map_sum]
        refine sum_congr rfl fun q _ => ?_
        rw [map_smul]
    refine key.congr (fun _ => rfl) fun Q X => ?_
    simp only [H, Scal.d, List.map_map, Finset.sum_map_toList, Function.comp_def, ev_M, ev_nil, Scal.ev, slope]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun q _ => ?_
    rw [Complex.real_smul, im]; ring
  | tr s w ih =>
    refine ((ih hs.1).mul (tr w)).congr (fun _ => rfl) fun Q X => ?_
    simp only [Scal.d, List.map_append, List.sum_append, List.map_map, Function.comp_def, Scal.ev, trace_neg,
      ev_append, List.sum_map_mul_left]
    have a : (List.map (fun p : Word ι × Word ι => ev (A · Q) p.1*herm X*ev (A · Q) p.2) (splits w)).sum.trace
        = ((splits w).map fun p => (herm X*(ev (A · Q) p.2*ev (A · Q) p.1)).trace).sum := by
      rw [← Matrix.traceAddMonoidHom_apply, map_list_sum, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
      simp only [Function.comp_def, Matrix.traceAddMonoidHom_apply]
      rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
    have b : (List.map (fun p => p.1.ev κ (A · Q)*(Pencil.ev (A · Q) w).trace*(herm X*Pencil.ev (A · Q) p.2).trace)
        (s.d κ)).sum = (List.map (fun p => p.1.ev κ (A · Q)*(herm X*Pencil.ev (A · Q) p.2).trace) (s.d κ)).sum
          *(Pencil.ev (A · Q) w).trace := by
      rw [← List.sum_map_mul_right]
      exact congrArg List.sum (List.map_congr_left fun p _ => by ring)
    rw [a, b]; ring

end smooth

end SparseEdge.Pencil
