module

public import SparseEdge.Resolvent.DiagonalSquares
public import SparseEdge.TraceLaw.Stage
public import SparseEdge.Vertex.Centered

@[expose] public section


/-! # One deleted vertex

Delete the vertex `k` of the full matrix `x`. The minor `M` has the trace `B`, with the scale `σ = B+r`, and the
mean square `D` of the diagonal. The two lists of the vertex give the outgoing form `A`, the incoming form `C`, and
the mixed form `e` with its derivative `v = η ∂_η e`. These numbers determine the diagonal entry
`X = C/(|z-e|²+AC)` at `k` and the change `b-B` of the trace.

If the diagonal bound holds for the minor (`good`) and the lists are short, then the forms are at most `L³σ`
(`forms_le`). The mixed form is recognized at the larger width: `|e-e₀|² ≤ (u/η) A C₀` is small by the choice of
`u`, as long as the trace at `u` is of the size `R` (`mixed_near`). -/
noncomputable section
open MeasureTheory Matrix Finset Filter Topology Real
open scoped NNReal
namespace SparseEdge.TraceLaw
open MicroLaw Resolvent
open MicroLaw.Signed MicroLaw.Signed.NoisyClose MicroLaw.Drift Green Green.Micro SingularValues
open MicroLaw.Balance.Site.Data (listDeg listDeg_tail)
namespace Stage
variable {d : ℝ≥0} {n : ℕ} {L : ℝ} (S : Stage d n L)

section minor
variable (M : Sample n)
/-- The trace of the minor at `η`, normalized by the size of the full matrix. -/
abbrev B : ℝ := normTrace (size n) S.η (core d S.p S.z M)
/-- The trace of the minor at the larger width `u`. -/
abbrev B₀ : ℝ := normTrace (size n) S.u (core d S.p S.z M)
/-- The scale `B+r` of the trace. -/
abbrev σ : ℝ := S.B M+S.r
/-- The mean square of the diagonal of the minor. -/
abbrev D : ℝ := diagSq (size n) S.η (core d S.p S.z M)
/-- The incoming form as a function of the minor and the incoming list. -/
abbrev inc (y : Fin n → Bool) : ℝ := inForm d S.p (herm (core d S.p S.z M)) S.η y
/-- The mean `𝖰` of the squared incoming form, given the minor. -/
abbrev sq : ℝ := ∫ y, S.inc M y^2 ∂bitLaw (Fin n) S.p
/-- The mean of the incoming and of the outgoing form, given the minor. -/
abbrev μ : ℝ := S.η+alpha n d S.p*S.B M
end minor

section full
variable (k : Fin (n+1)) (x : Sample (n+1))
/-- The trace of the full matrix at `η`. -/
abbrev b : ℝ := trace d S.s S.z S.η x
/-- The mean square of the diagonal of the full matrix. -/
abbrev D' : ℝ := diagSq (size n) S.η (core d S.p S.z x)
/-- The diagonal entry of the vertex `k` in the full matrix. -/
abbrev X : ℝ := imagDiag S.η (core d S.p S.z x) k
/-- The outgoing form of the vertex `k`. -/
abbrev A : ℝ := cA d S.p S.z k x S.η
/-- The incoming form. -/
abbrev C : ℝ := cC d S.p S.z k x S.η
/-- The mixed form. -/
abbrev e : ℂ := cE d S.p S.z k x S.η
/-- The derivative `η ∂_η` of the mixed form. -/
abbrev v : ℂ := cV d S.p S.z k x S.η
/-- The mixed form at `u`. -/
abbrev e₀ : ℂ := cE d S.p S.z k x S.u
/-- The squared mixed forms at `η`. -/
abbrev W : ℝ := ‖S.e k x‖^2+‖S.v k x‖^2
/-- The squared mixed forms at `u`. -/
abbrev W₀ : ℝ := ‖S.e₀ k x‖^2+‖cV d S.p S.z k x S.u‖^2
/-- The two lists have at most `√m-d` bits. -/
def Short (m : ℝ) : Prop :=
  (listDeg (NoisyClose.low k x)+d)^2 ≤ m ∧ (listDeg (out k x).2+d)^2 ≤ m
end full

/-- The minors which satisfy the diagonal bound at both widths. -/
def good : Set (Sample n) :=
  {M | (∀ i, (res S.η (core d S.p S.z M) i i).im ≤ L*(S.h+S.B M+S.η)) ∧
    ∀ i, (res S.u (core d S.p S.z M) i i).im ≤ L*(S.h₀+S.B₀ M+S.u)}

/-- The full matrices which satisfy the diagonal bound at `η`. -/
def whole : Set (Sample (n+1)) := {x | ∀ i, S.X i x ≤ L*(S.h+S.b x+S.η)}

variable {S} {M : Sample n} {k : Fin (n+1)} {x : Sample (n+1)}

lemma B0 : 0 ≤ S.B M := normTrace_nonneg S.ηp _ (size_pos n).le
lemma σ_pos : 0 < S.σ M := add_pos_of_nonneg_of_pos B0 S.rp
lemma r_le : S.r ≤ S.σ M := le_add_of_nonneg_left B0
lemma B_le : S.B M ≤ S.σ M := le_add_of_nonneg_right S.rp.le
lemma h_le : S.h ≤ S.σ M := by linarith [S.order.2.1,S.rp,r_le (S := S) (M := M)]
lemma θ_σ : S.h ≤ S.θ*S.σ M := by rw [S.h_eq]; have := S.θ_pos; gcongr; exact r_le
lemma forms_nonneg : 0 ≤ S.A k x ∧ 0 ≤ S.C k x := by
  obtain ⟨a,c⟩ := low_u d S.p S.z k x S.ηp
  exact ⟨S.ηp.le.trans a,S.ηp.le.trans c⟩

/-- The width is a small part of the scale. -/
lemma η_le : S.η ≤ 1/L^10*S.σ M := by
  have := S.L0; have := S.fine; have := S.rp
  calc _ ≤ S.r/L^100 := S.order.1
    _ = 1/L^100*S.r := by ring
    _ ≤ 1/L^10*S.r := by gcongr
    _ ≤ _ := by gcongr; exact r_le

lemma η_r : S.η ≤ S.r/1024 := by
  have := S.rp; have := S.L1
  refine S.order.1.trans ?_
  scale

/-! ### Diagonals and forms -/

/-- The diagonal of a good minor. -/
lemma diag_le (hM : M ∈ S.good) (i : Copy n) :
    (res S.η (core d S.p S.z M) i i).im ≤ L*S.σ M := by
  refine (hM.1 i).trans (mul_le_mul_of_nonneg_left ?_ S.L0.le)
  linarith [S.order.2.1,S.rp,η_r (S := S)]

/-- The trace changes by at most `h`. -/
lemma gap_le : |S.b x-S.B (cutBits k x)| ≤ S.h := trace_gap d S.p S.z k x S.ηp

/-- The diagonal of the full matrix, in terms of the minor. -/
lemma full_le (hx : x ∈ S.whole) (i : Fin (n+1)) : S.X i x ≤ L*S.σ (cutBits k x) := by
  refine (hx i).trans (mul_le_mul_of_nonneg_left ?_ S.L0.le)
  have := (abs_le.1 (gap_le (S := S) (k := k) (x := x))).2
  change S.h+S.b x+S.η ≤ _
  linarith [S.order.2.1,S.rp,η_r (S := S)]

/-- The mean squares of both diagonals. -/
lemma D_le (hM : M ∈ S.good) : 0 ≤ S.D M ∧ S.D M ≤ (L*S.σ M)^2 :=
  square_bound S.ηp _ (size_pos n) (by unfold size; push_cast; linarith) fun i => diag_le hM (.inl i)

lemma D'_le (hx : x ∈ S.whole) : 0 ≤ S.D' x ∧ S.D' x ≤ (L*S.σ (cutBits k x))^2 :=
  square_bound S.ηp _ (size_pos n) le_rfl fun i => full_le hx i

lemma edges : size n*S.p.val ≤ d := by
  have := S.d_le; have := S.L1; have := S.size_le; have np := size_pos n; have dp := zero_lt_one.trans S.deg
  have dn : (d:ℝ) ≤ size n := by scale
  rw [mul_comm]
  exact (le_div_iff₀ np).1 (tilt_le dp dn S.window.1)

/-- A bound for the diagonal of the minor gives a bound for both forms. -/
lemma forms_cap {w κ m : ℝ} (hw : 0 < w) (κ0 : 0 ≤ κ)
    (hQ : ∀ i, (res w (core d S.p S.z (cutBits k x)) i i).im ≤ κ) (short : Short (d := d) k x m) :
    cA d S.p S.z k x w ≤ w+m*κ ∧ cC d S.p S.z k x w ≤ w+m*κ := by
  have np : n*S.p.val ≤ d :=
    (mul_le_mul_of_nonneg_right (by unfold size; push_cast; linarith) S.p.2.1).trans (edges (S := S))
  have cap (y : Fin n → Bool) (h : (listDeg y+d)^2 ≤ m) : w+NoisyClose.wt d S.p y^2*κ ≤ w+m*κ := by
    have := pow_le_pow_left₀ (wt_nonneg y) (wt_le S.deg np y).1 2
    gcongr; exact this.trans h
  exact ⟨(NoisyClose.forms_le hw hQ _).2.trans (cap _ short.2),(NoisyClose.forms_le hw hQ _).1.trans (cap _ short.1)⟩

/-- The forms of a good minor are at most a multiple of the scale, for lists of any length. -/
lemma forms_le {m : ℝ} (hM : cutBits k x ∈ S.good) (m1 : 1 ≤ m) (short : Short (d := d) k x m) :
    S.A k x ≤ 2*m*L*S.σ (cutBits k x) ∧ S.C k x ≤ 2*m*L*S.σ (cutBits k x) := by
  have L1 := S.L1; have L0 := S.L0; have s0 := σ_pos (S := S) (M := cutBits k x)
  have a : S.η+m*(L*S.σ (cutBits k x)) ≤ 2*m*L*S.σ (cutBits k x) := by
    have : 1*S.σ (cutBits k x) ≤ m*L*S.σ (cutBits k x) := by gcongr; nlinarith
    linarith [η_r (S := S),r_le (S := S) (M := cutBits k x),S.rp]
  have f := forms_cap S.ηp (by positivity) (diag_le hM) short
  exact ⟨f.1.trans a,f.2.trans a⟩

/-- Both forms for short lists. -/
lemma forms_short (hM : cutBits k x ∈ S.good) (short : Short (d := d) k x L) :
    S.A k x ≤ L^3*S.σ (cutBits k x) ∧ S.C k x ≤ L^3*S.σ (cutBits k x) := by
  have L1 := S.L1; have s0 := σ_pos (S := S) (M := cutBits k x)
  have f := forms_le hM (by linarith) short
  have : 2*L*L*S.σ (cutBits k x) ≤ L^3*S.σ (cutBits k x) := by scale
  exact ⟨f.1.trans this,f.2.trans this⟩

/-- The incoming form at the larger width. -/
lemma wide_le (hM : cutBits k x ∈ S.good) (hu : S.B₀ (cutBits k x) ≤ L*S.R) (short : Short (d := d) k x L) :
    cC d S.p S.z k x S.u ≤ L^4*S.R := by
  have L1 := S.L1; have L0 := S.L0; have Rp := S.Rp; have up := S.up
  have hR : S.R ≤ 1/L := by have := S.small; scale
  have u1 : S.u ≤ S.R := pow_le_of_le_one Rp.le (hR.trans ((div_le_one L0).2 (by linarith))) (by decide)
  have h1 : S.h₀ ≤ S.R := S.grain
  have b0 : 0 ≤ S.B₀ (cutBits k x) := normTrace_nonneg up _ (size_pos n).le
  have key := (forms_cap up (by positivity : 0 ≤ L*(3*L*S.R)) (fun i => (hM.2 i).trans (by
    gcongr
    change S.h₀+S.B₀ _+S.u ≤ _
    linarith [mul_le_mul_of_nonneg_right L1 Rp.le])) short).2
  refine key.trans ?_
  calc _ ≤ S.R+L*(L*(3*L*S.R)) := by gcongr
    _ = (1+3*L^3)*S.R := by ring
    _ ≤ L^4*S.R := by gcongr; nlinarith [pow_pos L0 3,one_le_pow₀ (by linarith : 1 ≤ L) (n := 3)]

/-- **The mixed forms at the two widths are close.** -/
lemma mixed_near (hM : cutBits k x ∈ S.good) (hu : S.B₀ (cutBits k x) ≤ L*S.R) (s1 : S.σ (cutBits k x) ≤ 1)
    (short : Short (d := d) k x L) : ‖S.e₀ k x-S.e k x‖ ≤ 1/8 := by
  have L1 := S.L1; have L0 := S.L0; have Rp := S.Rp; have up := S.up; have ηp := S.ηp; have s0 := S.short
  have w := ward_width (herm_isHermitian (core d S.p S.z (cutBits k x))) ηp
    (show S.η ≤ S.u from (by have := S.wide; scale)) (Green.incident k (core d S.p S.z x)) 0 1
  have i := (inputs d S.p S.z k x S.η).1
  have j := (inputs d S.p S.z k x S.u).2
  unfold NoisyClose.H at i j
  have e : ∀ w, S.z-cE d S.p S.z k x w = _ := fun w => (errors d S.p S.z k x w).1.symm
  rw [i,j] at w
  have w : ‖S.e₀ k x-S.e k x‖^2 ≤ S.u/S.η*S.A k x*cC d S.p S.z k x S.u := by
    refine (le_of_eq ?_).trans w
    rw [← sub_sub_sub_cancel_left _ _ S.z,e,e,schurShift,schurShift,add_sub_add_left_eq_sub,core_delete]; rfl
  refine le_of_sq_le_sq (w.trans ?_) (by norm_num)
  calc _ ≤ S.u/S.η*(2*L*L*1)*(L^4*S.R) := by
        have a := (forms_le hM (by linarith) short).1.trans (mul_le_mul_of_nonneg_left s1 (by positivity))
        have c := up.le.trans (low_u d S.p S.z k x up).2
        exact mul_le_mul (mul_le_mul_of_nonneg_left a (by positivity)) (wide_le hM hu short) c (by positivity)
    _ = 2*L^6*(S.R^4/S.η) := by ring
    _ ≤ _ := by have : 0 < S.R^4 := by positivity
                scale

/-- The derivative of the mixed form is bounded by the two quadratic forms. -/
lemma mixed_deriv : ‖S.v k x‖^2 ≤ S.A k x*S.C k x := by
  have ηp := S.ηp
  have h := ward_mixed (herm_isHermitian (core d S.p S.z (cutBits k x))) ηp ηp (Green.incident k (core d S.p S.z x)) 0 1
  obtain ⟨a,b⟩ := inputs d S.p S.z k x S.η
  obtain ⟨la,lb⟩ := low_u d S.p S.z k x ηp
  rw [NoisyClose.H] at a b
  rw [a,b] at h
  change ‖cV d S.p S.z k x S.η‖^2 ≤ _
  rw [← (errors d S.p S.z k x S.η).2,dotE,core_delete]
  simp only [insertion,Matrix.add_apply,Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),zero_add,norm_mul,
    norm_neg,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ηp,mul_pow]
  rw [pow_two S.η]
  exact h.trans (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))

/-- The exact change of the trace. -/
lemma jump : ∃ Θ : ℝ, |Θ| ≤ S.A k x*S.C k x ∧ S.b x-S.B (cutBits k x) =
    S.h*Balance.jump S.z (S.e k x) (S.v k x) (S.A k x*S.C k x) Θ := by
  obtain ⟨Θ,t,e⟩ := site_jump d S.p S.z k x S.ηp
  refine ⟨Θ,t,?_⟩
  rw [← e]
  change reg _ _/(size n*S.η)-reg _ _/(size n*S.η) = 1/(size n*S.η)*_
  ring!

/-- The mean square of the diagonal changes by a multiple of `σ²/(nη)`. The factor `σ²` pays for the loss. -/
lemma D_change (hM : cutBits k x ∈ S.good) (hx : x ∈ S.whole) (short : Short (d := d) k x L)
    (small : L^3*S.σ (cutBits k x) ≤ 1) (he : ‖S.e k x‖ ≤ 1/4) :
    |S.D' x-S.D (cutBits k x)| ≤ L^4*S.h*S.σ (cutBits k x)^2 := by
  have ηp := S.ηp; have np := size_pos n; have L1 := S.L1; have L0 := S.L0; have h0 := S.h_pos
  have s0 := σ_pos (S := S) (M := cutBits k x)
  have η0 : S.η ≤ 1 := by
    have := (η_le (S := S) (M := cutBits k x)); scale
  obtain ⟨a,c⟩ := forms_le hM (by linarith) short
  have i := inputs d S.p S.z k x S.η
  unfold NoisyClose.H at i
  have one : 2*L*L*S.σ (cutBits k x) ≤ 1 := by scale
  have far : 1/2 ≤ ‖schurShift k (core d S.p S.z x) S.η‖ := by
    rw [(errors d S.p S.z k x S.η).1]
    have z := (Balance.unit_norm (S.shift.trans (by scale))).2.1
    have : 3/4 ≤ ‖S.z‖ := by nlinarith [norm_nonneg S.z]
    linarith [norm_sub_norm_le S.z (S.e k x)]
  have key := paired_square_change k (core d S.p S.z x) ηp far
    (fun j => by
      rw [core_delete]
      fin_cases j
      · exact i.1.trans_le (a.trans one)
      · exact i.2.trans_le (c.trans one))
    (M := L*S.σ (cutBits k x)) (by positivity) (full_le hx)
    (fun j => by rw [core_delete]; exact diag_le hM (.inl j))
  dsimp only at key
  rw [core_delete,i.1,i.2] at key
  have diff : S.D' x-S.D (cutBits k x) = S.h*(S.η*((∑ j, imagDiag S.η (core d S.p S.z x) j^2)-
      ∑ j, imagDiag S.η (core d S.p S.z (cutBits k x)) j^2)) := by
    change (∑ j, imagDiag S.η (core d S.p S.z x) j^2)/size n-
      (∑ j, imagDiag S.η (core d S.p S.z (cutBits k x)) j^2)/size n = _
    simp only [h]; field_simp
  rw [diff,abs_mul,abs_mul,abs_of_pos h0,abs_of_pos ηp]
  set s := S.σ (cutBits k x)
  calc _ ≤ S.h*(S.η*(L*s)^2+16*(L*s)*(S.A k x+S.C k x-2*S.η)) := by gcongr
    _ ≤ S.h*(1*(L*s)^2+16*(L*s)*(2*L*L*s+2*L*L*s)) := by gcongr; linarith
    _ = S.h*s^2*(L^2+64*L^3) := by ring
    _ ≤ S.h*s^2*(L^3+64*L^3) := by gcongr; exacts [by linarith,by decide]
    _ ≤ S.h*s^2*(L*L^3) := by gcongr; linarith [pow_pos L0 3,mul_le_mul_of_nonneg_right L1 (pow_pos L0 3).le]
    _ = _ := by ring

end Stage
end SparseEdge.TraceLaw
