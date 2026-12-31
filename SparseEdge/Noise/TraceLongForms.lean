module

public import SparseEdge.Noise.TracePenalty
public import SparseEdge.Noise.TraceForms

@[expose] public section


/-! # Bounding the forms by the two degrees and three projected Gaussian energies -/
noncomputable section
open MeasureTheory Matrix Finset Real
open scoped NNReal ComplexConjugate
namespace SparseEdge.TraceLaw.Noisy.Trial
open MicroLaw MicroLaw.Drift MicroLaw.Signed MicroLaw.Signed.NoisyClose Green Green.Micro Resolvent SingularValues
open MicroLaw.Balance.Site.Data (listDeg listDeg_tail listDeg_nonneg)
variable {n : ℕ} {d : ℝ≥0} {L : ℝ} (S : Trial d n L)

abbrev zA (M : Draw n S.F) (y : S.Lists) :=
  mark S.F S.t S.η (S.σ M) (S.mat M) y.2.2.2

abbrev zC (M : Draw n S.F) (y : S.Lists) :=
  mark (conjugated S.F) S.t S.η (S.σ M) (S.mat M)ᴴ y.1.2

abbrev zWide (M : Draw n S.F) (y : S.Lists) :=
  mark (conjugated S.F) S.t S.u (S.B₀ M+S.R) (S.mat M)ᴴ y.1.2

def charge (M : Draw n S.F) (y : S.Lists) : ℝ :=
  flag S.l y.1.1 + flag S.l y.2.2.1 + S.zA M y^100 + S.zC M y^100 + S.zWide M y^100

lemma wid_pos (M : Draw n S.F) : 0 < S.B₀ M+S.R :=
  add_pos_of_nonneg_of_pos (normTrace_nonneg S.up _ (size_pos n).le) S.Rp

lemma wt_pair (Y : Fin n → Bool) :
    wt d S.p Y ≤ listDeg Y+d ∧ wt d S.p Y ≤ size n := by
  have nn : (n:ℝ) ≤ size n := by unfold size; push_cast; linarith
  have hp := (mul_le_mul_of_nonneg_right nn S.p.2.1).trans S.edges
  exact ⟨(wt_le S.deg hp Y).1, (wt_le S.deg hp Y).2.trans nn⟩

lemma wt_short (Y : Fin n → Bool) (h : listDeg Y ≤ S.l) : wt d S.p Y ^2 ≤ L-2 := by
  have h' := (S.wt_pair Y).1.trans (add_le_add h le_rfl)
  exact (pow_le_pow_left₀ (wt_nonneg _) h' 2).trans (by linarith [S.slack, S.deg, one_le_coeff S.deg])

variable {S} {M : Draw n S.F} (hM : M ∈ S.good)
include hM

lemma cap_both (k : Fin (n+1)) (y : S.Lists) {W z : ℝ}
    (ha : wt d S.p y.2.2.1 ^2 ≤ W) (hc : wt d S.p y.1.1 ^2 ≤ W)
    (u : S.zA M y ≤ z) (v : S.zC M y ≤ z) :
    let x := assemble S.F k (M,y)
    let bound := 2*(S.η+W*(L*S.σ M))+2*(z*S.σ M)
    S.A k x ≤ bound ∧ S.C k x ≤ bound := by
  have p := σ_pos (S := S) (M := M)
  have l := S.L0
  have r := (NoisyClose.forms_le (d := d) (p := S.p) S.ηp (diag_le hM) y.2.2.1).2
  have c := (NoisyClose.forms_le (d := d) (p := S.p) S.ηp (diag_le hM) y.1.1).1
  dsimp only
  rw [A, C, (S.forms_assembled k M y S.ηp).1, (S.forms_assembled k M y S.ηp).2]
  constructor
  · refine (mark_le S.F S.t S.ηp p (S.mat M) y.2.2.2 (S.bits y.2.2.1)).trans ?_
    rw [(S.bit_inputs M _ S.ηp).1]
    exact add_le_add (mul_le_mul_of_nonneg_left (r.trans (by gcongr)) zero_le_two)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right u p.le) zero_le_two)
  · refine (mark_le (conjugated S.F) S.t S.ηp p (S.mat M)ᴴ y.1.2 (S.bits y.1.1)).trans ?_
    rw [(S.bit_inputs M _ S.ηp).2]
    exact add_le_add (mul_le_mul_of_nonneg_left (c.trans (by gcongr)) zero_le_two)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right v p.le) zero_le_two)

lemma cap_wide (k : Fin (n+1)) (y : S.Lists) (hc : wt d S.p y.1.1 ^2 ≤ L-2)
    (v : S.zWide M y ≤ 1) (hu : S.B₀ M ≤ L*S.R) :
    S.C₀ k (assemble S.F k (M,y)) ≤ L^4*S.R := by
  have L1 := S.L1; have L0 := S.L0; have Rp := S.Rp; have up := S.up
  have u1 : S.u ≤ S.R := by unfold u; have := S.small; scale
  have diag : Low (3*L^2*S.R) S.u (S.mat M) := by
    intro i
    have g : (res S.u (S.mat M) i i).im ≤ L*((1+reg S.u (S.mat M))/(size n*S.u)+S.u) :=
      le_of_not_gt fun h => hM.2 ⟨i,h⟩
    rw [add_div] at g
    change _ ≤ L*(S.h₀+S.B₀ M+S.u) at g
    refine g.trans ?_
    have a : S.h₀ ≤ S.R := S.grain
    calc _ ≤ L*(S.R+L*S.R+S.R) := by gcongr
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right L1 (mul_nonneg L0.le Rp.le)]
  have p := S.wid_pos M
  have c := (NoisyClose.forms_le (d := d) (p := S.p) S.up diag y.1.1).1
  rw [C₀, (S.forms_assembled k M y S.up).2]
  refine (mark_le (conjugated S.F) S.t S.up p (S.mat M)ᴴ y.1.2 (S.bits y.1.1)).trans ?_
  rw [(S.bit_inputs M _ S.up).2]
  have wtL : wt d S.p y.1.1 ^2 ≤ L := by linarith
  have mc := mul_le_mul_of_nonneg_right v p.le
  calc _ ≤ 2*(S.R+L*(3*L^2*S.R))+2*(1*(L*S.R+S.R)) := by
        exact add_le_add (mul_le_mul_of_nonneg_left (c.trans (by gcongr)) zero_le_two)
          (mul_le_mul_of_nonneg_left (mc.trans (by gcongr)) zero_le_two)
    _ = (4+6*L^3+2*L)*S.R := by ring
    _ ≤ _ := by
      gcongr
      linarith [le_self_pow₀ (show 1 ≤ L by linarith) (by decide : 3 ≠ 0),
        mul_le_mul_of_nonneg_right L1 (pow_nonneg L0.le 3)]

end SparseEdge.TraceLaw.Noisy.Trial
