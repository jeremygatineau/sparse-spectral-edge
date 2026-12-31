module

public import SparseEdge.Noise.TraceExchange

@[expose] public section


/-! # Schur data at a noisy vertex

The exact identities use both blocks of the Hermitization. All bounds
are deterministic and hold for arbitrary complex perturbations. -/
noncomputable section
open MeasureTheory Matrix Finset Filter Real
open scoped NNReal ComplexConjugate
namespace SparseEdge.TraceLaw.Noisy.Trial
open MicroLaw MicroLaw.Drift MicroLaw.Signed MicroLaw.Signed.NoisyClose Green Green.Micro Resolvent SingularValues
variable {n : ℕ} {d : ℝ≥0} {L : ℝ} (S : Trial d n L)

abbrev full := Q d S.s S.z S.F S.intensity (n := n)
abbrev prob := law n d S.s S.F
section defs
variable (x : Draw (n+1) S.F)
abbrev b := trace d S.s S.z S.F S.intensity S.η x
abbrev D' := diagSq (size n) S.η (S.full x)
end defs

section site
variable (k : Fin (n+1)) (x : Draw (n+1) S.F)
abbrev X := imagDiag S.η (S.full x) k
abbrev form (w : ℝ) := schurInput (herm (deleted k (S.full x))) w (Green.incident k (S.full x))
abbrev A := S.form k x S.η 0
abbrev C := S.form k x S.η 1
abbrev C₀ := S.form k x S.u 1
abbrev err (w : ℝ) := S.z-schurShift k (S.full x) w
abbrev e := S.err k x S.η
abbrev e₀ := S.err k x S.u
abbrev v := dotE k (S.full x) S.η
abbrev W := ‖S.e k x‖^2+‖S.v k x‖^2
abbrev W₀ := ‖S.e₀ k x‖^2+‖dotE k (S.full x) S.u‖^2
/-- Short lists at the two widths, phrased directly as form bounds. -/
def shortAt (m : ℝ) :=
  S.A k x ≤ 2*m*L*S.σ (remove S.F k x) ∧ S.C k x ≤ 2*m*L*S.σ (remove S.F k x) ∧
    (S.B₀ (remove S.F k x) ≤ L*S.R → S.C₀ k x ≤ L^4*S.R)
end site

def whole : Set (Draw (n+1) S.F) := {x | ∀ i, S.X i x ≤ L*(S.h+S.b x+S.η)}
variable {S} {M : Draw n S.F} {k : Fin (n+1)} {x : Draw (n+1) S.F}

lemma b0 : 0 ≤ S.b x := normTrace_nonneg S.ηp _ (size_pos n).le

lemma forms_nonneg : 0 ≤ S.A k x ∧ 0 ≤ S.C k x :=
  ⟨S.ηp.le.trans (le_schurInput (herm_isHermitian _) S.ηp _ _),
    S.ηp.le.trans (le_schurInput (herm_isHermitian _) S.ηp _ _)⟩

lemma gap_le : |S.b x-S.B (remove S.F k x)| ≤ S.h :=
  trace_gap S.s S.z S.F S.intensity k x S.ηp

lemma site_root : S.X k x = S.C k x/(‖S.z-S.e k x‖^2+S.A k x*S.C k x) := by
  rw [e,err,sub_sub_cancel]
  exact (paired_parameters k (S.full x) S.ηp).2

/-- The diagonal of the full matrix, in terms of the minor. -/
lemma full_le (hx : x ∈ S.whole) (i : Fin (n+1)) : S.X i x ≤ L*S.σ (remove S.F k x) := by
  refine (hx i).trans (mul_le_mul_of_nonneg_left ?_ S.L0.le)
  have := (abs_le.1 (gap_le (S := S) (k := k) (x := x))).2
  change S.h+S.b x+S.η ≤ _
  linarith [S.order.2.1,S.rp,η_r (S := S)]

lemma D'_le (hx : x ∈ S.whole) : 0 ≤ S.D' x ∧ S.D' x ≤ (L*S.σ (remove S.F k x))^2 :=
  square_bound S.ηp _ (size_pos n) le_rfl fun i => full_le hx i


lemma forms_le {m : ℝ} (short : S.shortAt k x m) :
    S.A k x ≤ 2*m*L*S.σ (remove S.F k x) ∧ S.C k x ≤ 2*m*L*S.σ (remove S.F k x) :=
  ⟨short.1,short.2.1⟩

lemma forms_short (short : S.shortAt k x L) :
    S.A k x ≤ L^3*S.σ (remove S.F k x) ∧ S.C k x ≤ L^3*S.σ (remove S.F k x) := by
  have L1 := S.L1; have s0 := σ_pos (S := S) (M := remove S.F k x)
  have : 2*L*L*S.σ (remove S.F k x) ≤ L^3*S.σ (remove S.F k x) := by scale
  exact ⟨short.1.trans this, short.2.1.trans this⟩

lemma mixed_near (hu : S.B₀ (remove S.F k x) ≤ L*S.R) (s1 : S.σ (remove S.F k x) ≤ 1)
    (short : S.shortAt k x L) : ‖S.e₀ k x-S.e k x‖ ≤ 1/8 := by
  have L1 := S.L1; have L0 := S.L0; have Rp := S.Rp; have up := S.up; have ηp := S.ηp; have s0 := S.short
  have w := ward_width (herm_isHermitian (deleted k (S.full x))) ηp
    (show S.η ≤ S.u from (by have := S.wide; scale)) (Green.incident k (S.full x)) 0 1
  have w : ‖S.e₀ k x-S.e k x‖^2 ≤ S.u/S.η*S.A k x*S.C₀ k x := by
    refine (le_of_eq ?_).trans w
    rw [e₀,e,err,err,sub_sub_sub_cancel_left,schurShift,schurShift,add_sub_add_left_eq_sub]; rfl
  refine le_of_sq_le_sq (w.trans ?_) (by norm_num)
  calc _ ≤ S.u/S.η*(2*L*L*1)*(L^4*S.R) := by
        have a := short.1.trans (mul_le_mul_of_nonneg_left s1 (by positivity))
        have c : 0 ≤ S.C₀ k x := up.le.trans (le_schurInput (herm_isHermitian _) up _ _)
        exact mul_le_mul (mul_le_mul_of_nonneg_left a (by positivity)) (short.2.2 hu) c (by positivity)
    _ = 2*L^6*(S.R^4/S.η) := by ring
    _ ≤ _ := by have : 0 < S.R^4 := by positivity
                scale

lemma mixed_deriv : ‖S.v k x‖^2 ≤ S.A k x*S.C k x := by
  have ηp := S.ηp
  have h := ward_mixed (herm_isHermitian (deleted k (S.full x))) ηp ηp (Green.incident k (S.full x)) 0 1
  have la : S.η ≤ S.A k x := le_schurInput (herm_isHermitian _) ηp _ _
  have lb : S.η ≤ S.C k x := le_schurInput (herm_isHermitian _) ηp _ _
  change _ ≤ (S.A k x-S.η)*(S.C k x-S.η) at h
  rw [v,dotE]
  simp only [insertion,Matrix.add_apply,Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),zero_add,norm_mul,
    norm_neg,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ηp,mul_pow]
  rw [pow_two S.η]
  exact h.trans (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))

lemma jump : ∃ Θ : ℝ, |Θ| ≤ S.A k x*S.C k x ∧ S.b x-S.B (remove S.F k x) =
    S.h*MicroLaw.Balance.jump S.z (S.e k x) (S.v k x) (S.A k x*S.C k x) Θ := by
  let J := Green.incident k (S.full x)
  let H := herm (deleted k (S.full x))
  let I := fun j => (insertion H S.η J j j).re
  have t (j) : |S.η*I j| ≤ S.form k x S.η j := by
    rw [abs_mul, abs_of_pos S.ηp]
    exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) S.ηp.le).trans
      (ward_insertion (herm_isHermitian _) S.ηp _ j)
  have a : 0 < S.A k x := S.ηp.trans_le (le_schurInput (herm_isHermitian _) S.ηp _ _)
  have c : 0 < S.C k x := S.ηp.trans_le (le_schurInput (herm_isHermitian _) S.ηp _ _)
  let Θ := (S.η*I 0*S.C k x+S.η*I 1*S.A k x)/2
  refine ⟨Θ,?_,?_⟩
  · unfold Θ
    rw [abs_div,abs_two,div_le_iff₀ zero_lt_two]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul _ (S.C k x), abs_mul _ (S.A k x), abs_of_pos a, abs_of_pos c]
    have a' : |S.η*I 0| ≤ S.A k x := t 0
    have c' : |S.η*I 1| ≤ S.C k x := t 1
    nlinarith [mul_le_mul_of_nonneg_right a' c.le,mul_le_mul_of_nonneg_right c' a.le]
  have h := paired_trace_formula k (S.full x) S.ηp
  dsimp only at h

  have diff : reg S.η (S.full x)-reg S.η (deleted k (S.full x)) =
      MicroLaw.Balance.jump S.z (S.e k x) (S.v k x) (S.A k x*S.C k x) Θ := by
    rw [MicroLaw.Balance.jump, e, err, sub_sub_cancel, reg_diag S.ηp,reg_diag S.ηp,← mul_sub]
    have den : 0 < ‖schurShift k (S.full x) S.η‖^2+S.A k x*S.C k x := by positivity
    rw [eq_div_iff den.ne']
    unfold A C form at den
    rw [eq_div_iff den.ne'] at h
    unfold Θ I H J A C form v
    linarith
  unfold b trace B mat
  rw [minor_eq,← diff]
  unfold normTrace full Trial.h
  ring

/-- The mean square of the diagonal changes by a multiple of `σ²/(nη)`. The factor `σ²` pays for the loss. -/
lemma D_change (hM : remove S.F k x ∈ S.good) (hx : x ∈ S.whole) (short : S.shortAt k x L)
    (small : L^3*S.σ (remove S.F k x) ≤ 1) (he : ‖S.e k x‖ ≤ 1/4) :
    |S.D' x-S.D (remove S.F k x)| ≤ L^4*S.h*S.σ (remove S.F k x)^2 := by
  have ηp := S.ηp; have np := size_pos n; have L1 := S.L1; have L0 := S.L0; have h0 := S.h_pos
  have s0 := σ_pos (S := S) (M := remove S.F k x)
  have η0 : S.η ≤ 1 := by
    have := (η_le (S := S) (M := remove S.F k x)); scale
  obtain ⟨a,c⟩ := forms_le short
  have one : 2*L*L*S.σ (remove S.F k x) ≤ 1 := by scale
  have far : 1/2 ≤ ‖schurShift k (S.full x) S.η‖ := by
    rw [show schurShift k (S.full x) S.η = S.z-S.e k x by rw [e,err,sub_sub_cancel]]
    have z := (Balance.unit_norm (S.shift.trans (by scale))).2.1
    have : 3/4 ≤ ‖S.z‖ := by nlinarith [norm_nonneg S.z]
    linarith [norm_sub_norm_le S.z (S.e k x)]
  have key := paired_square_change k (S.full x) ηp far
    (fun j => by
      fin_cases j
      · exact a.trans one
      · exact c.trans one)
    (M := L*S.σ (remove S.F k x)) (by positivity) (full_le hx)
    (fun j => by have tmp := diag_le hM (.inl j); unfold mat at tmp; rw [minor_eq] at tmp; exact tmp)
  dsimp only at key
  unfold full at key
  rw [← minor_eq] at key
  have diff : S.D' x-S.D (remove S.F k x) = S.h*(S.η*((∑ j, imagDiag S.η (S.full x) j^2)-
      ∑ j, imagDiag S.η (S.mat (remove S.F k x)) j^2)) := by
    change (∑ j, imagDiag S.η (S.full x) j^2)/size n-
      (∑ j, imagDiag S.η (S.mat (remove S.F k x)) j^2)/size n = _
    simp only [h]; field_simp
  rw [diff,abs_mul,abs_mul,abs_of_pos h0,abs_of_pos ηp]
  set s := S.σ (remove S.F k x)
  calc _ ≤ S.h*(S.η*(L*s)^2+16*(L*s)*(S.A k x+S.C k x-2*S.η)) := by
        unfold A C form full
        rw [← minor_eq]
        gcongr
    _ ≤ S.h*(1*(L*s)^2+16*(L*s)*(2*L*L*s+2*L*L*s)) := by gcongr; linarith
    _ = S.h*s^2*(L^2+64*L^3) := by ring
    _ ≤ S.h*s^2*(L^3+64*L^3) := by gcongr; exacts [by linarith,by decide]
    _ ≤ S.h*s^2*(L*L^3) := by gcongr; linarith [pow_pos L0 3,mul_le_mul_of_nonneg_right L1 (pow_pos L0 3).le]
    _ = _ := by ring

end SparseEdge.TraceLaw.Noisy.Trial
