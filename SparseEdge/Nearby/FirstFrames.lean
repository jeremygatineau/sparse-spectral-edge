module

public import SparseEdge.Nearby.FirstMain
public import SparseEdge.Rows.DirectionRate

@[expose] public section


/-! # The facts at one n hold for large n

The weight `gridWeight` satisfies the conditions of `Frame` for all large n, uniformly over the disk |w| ≤ ρ (`frames`). The
only input is the tail bound for the normalized count Y_w. The event F says that the count at the width n^(-9/16-α) is of
its typical order, and E contains the bounds for the diagonals of the resolvents at two widths. -/
open MeasureTheory ProbabilityTheory Matrix Finset Function Filter Topology
open scoped Matrix.Norms.Frobenius
noncomputable section
namespace SparseEdge.Nearby.First
open Resolvent SingularValues MicroLaw MicroLaw.Drift Green Green.Micro
open MicroLaw.Replace (diagLimit scale_diag)
open MicroLaw.Replace.Direction (minorQ minor_diagonals)

variable {n : ℕ} {d s κ : ℝ} {α β B C x g : ℝ}

/-- The event of a tame sample at the shift z. -/
def tameSet (d s : ℝ) (z : ℂ) (α : ℝ) (n : ℕ) : Set (Sample n) :=
  {A | normTrace n (thin α n) (tiltedQ d s z A) ≤ 40*thin α n^(1/3:ℝ)}

/-- The event of the diagonal bounds at the shift z, at the width κ and at the second width. -/
def flatSet (d s κ : ℝ) (z : ℂ) (n : ℕ) (x c : ℝ) : Set (Sample n) :=
  {A | ¬HighDiag (tiltedQ d s z A) (Closing.scale n*κ) n c ∧
    ¬HighDiag (tiltedQ d s z A) (Closing.scale n*width₁ n x) n c}

lemma reg_units {v : ℝ} (hv : 0 < v) (z : ℂ) (A : Sample n) :
    reg v (units d s z A) = reg (Closing.scale n*v) (tiltedQ d s z A) := by
  rw [← scale_units z A, (scale_res hv _ (Closing.scale_pos n)).2]

variable (U : Units α β B n x g) (x9 : 1000 ≤ x)
include U

lemma Units.thin_width : Closing.scale n*width₀ n g = thin α n := by
  have := U.np; have := U.gp
  rw [U.scale_eq, U.thin_eq, width₀]; scale []
lemma Units.wide_width : Closing.scale n*width₁ n x = wide β n := by
  have := U.np; have := U.xp
  rw [U.scale_eq, U.wide_eq, width₁]; scale []

lemma mem_tame {z : ℂ} {A : Sample n} : A ∈ tameSet d s z α n ↔
    reg (width₀ n g) (units d s z A) ≤ 40*width₀ n g^(4/3:ℝ) := by
  have np := U.np; have gp := U.gp
  have tp : 0 < thin α n := by rw [U.thin_eq]; positivity
  have wp : 0 < width₀ n g := by unfold width₀; positivity
  rw [reg_units wp, U.thin_width, tameSet, Set.mem_ofPred_eq, normTrace, div_le_iff₀ (by positivity)]
  have : 40*thin α n^(1/3:ℝ)*(n*thin α n) = 40*width₀ n g^(4/3:ℝ) := by
    rw [U.thin_eq]; unfold width₀; scale []
  rw [this]

include x9

/-- On a tame sample the mass is at most n^(1/4)/g. -/
lemma tame_top (k1 : 1 ≤ κ) (kT : κ ≤ (n:ℝ)^(1/16:ℝ)) {z : ℂ} {A : Sample n} (f : A ∈ tameSet d s z α n) :
    mass κ (units d s z A) ≤ (n:ℝ)^(1/4:ℝ)/g := by
  have np := U.np; have gp := U.gp; have xp := U.xp; have k := zero_lt_one.trans_le k1
  have h1 := U.x1; have h2 := U.xg; have h3 := U.gn; have h4 := U.n1
  have r := (reg_mono k (kT.trans (by unfold width₀; scale [h1, h2, h3])) _).trans ((mem_tame U).1 f)
  have : reg κ (units d s z A)/κ ≤ 40*width₀ n g^(4/3:ℝ) := (div_le_self (Resolvent.reg_nonneg k _) k1).trans r
  have a : 40*width₀ n g^(4/3:ℝ) ≤ 1/2*((n:ℝ)^(1/4:ℝ)/g) := by unfold width₀; scale [h1, h2, x9]
  have b : 1 ≤ 1/2*((n:ℝ)^(1/4:ℝ)/g) := by scale [h1, h2, h3, x9]
  unfold mass; linarith

/-- The bounds of `Good` for a sample with controlled counts and flat diagonals. -/
lemma good_sample (k1 : 1 ≤ κ) (kT : κ ≤ (n:ℝ)^(1/16:ℝ)) {c : ℝ} (c0 : 0 ≤ c) (cx : 30*c ≤ x) {z : ℂ} {A : Sample n}
    (f : A ∈ tameSet d s z α n) (w : reg (wide β n) (tiltedQ d s z A) ≤ 27*(n*wide β n^(4/3:ℝ)))
    (e : A ∈ flatSet d s κ z n x c) :
    Good κ (width₁ n x) (x/n) (x*width₁ n x^(1/3:ℝ)/n) (54*width₁ n x^(-(2/3):ℝ)) ((n:ℝ)^(1/4:ℝ)/g) (units d s z A) := by
  have np := U.np; have gp := U.gp; have xp := U.xp; have k := zero_lt_one.trans_le k1
  have h1 := U.x1; have h2 := U.xg; have h3 := U.gn; have h4 := U.n1
  have ap := Closing.scale_pos n
  have Lp : 0 < width₁ n x := by unfold width₁; positivity
  have L1 : 1 ≤ width₁ n x := by unfold width₁; scale [h1, h4]
  have rL : reg (width₁ n x) (units d s z A) ≤ 27*width₁ n x^(4/3:ℝ) := by
    rw [reg_units Lp, U.wide_width]
    refine w.trans_eq ?_
    rw [U.wide_eq]; unfold width₁; scale []
  obtain ⟨e1, e2⟩ := e
  rw [← scale_units z A] at e1 e2
  refine ⟨fun i => ?_, fun i => ?_, ?_, tame_top U x9 k1 kT f⟩
  · refine (scale_diag _ ap k c0 e1 le_rfl i).trans ?_
    have R := Resolvent.reg_nonneg k (units d s z A)
    set r := reg κ (units d s z A)
    have a : (1+r)/(n*κ) ≤ (1/n)*mass κ (units d s z A) := by
      have : (1+r)/(n*κ) = (1/n)*(1/κ+r/κ) := by field_simp
      rw [this]; unfold mass; gcongr; rw [div_le_one k]; exact k1
    have b : Closing.scale n^2*κ ≤ (1/n)*mass κ (units d s z A) := by
      rw [U.scale_eq]
      calc _ ≤ ((n:ℝ)^(-(3/4):ℝ))^2*(n:ℝ)^(1/16:ℝ) := by gcongr
        _ ≤ (1/n)*1 := by scale [h4]
        _ ≤ _ := by gcongr; exact mass_one k _
    have m1 := mass_one k (units d s z A)
    unfold diagLimit
    calc _ ≤ c*((1/n)*mass κ (units d s z A)+(1/n)*mass κ (units d s z A)) := by gcongr
      _ = 2*c/n*mass κ (units d s z A) := by ring
      _ ≤ _ := by gcongr; linarith
  · refine (scale_diag _ ap Lp c0 e2 rL i).trans ?_
    set L := width₁ n x with eL
    have a : (1+27*L^(4/3:ℝ))/(n*L) ≤ 28*(L^(1/3:ℝ)/n) := by
      have : 1 ≤ L^(4/3:ℝ) := by scale [L1]
      calc _ ≤ (28*L^(4/3:ℝ))/(n*L) := by gcongr; linarith
        _ = _ := by scale []
    have b : Closing.scale n^2*L ≤ L^(1/3:ℝ)/n := by
      rw [U.scale_eq, eL]; unfold width₁; scale [h1, h2, h3]
    unfold diagLimit
    calc _ ≤ c*(28*(L^(1/3:ℝ)/n)+L^(1/3:ℝ)/n) := by gcongr
      _ = 29*c*(L^(1/3:ℝ)/n) := by ring
      _ ≤ x*(L^(1/3:ℝ)/n) := by gcongr; linarith
      _ = _ := by ring
  · refine (sum_cell Lp (units d s z A)).trans ?_
    calc _ ≤ 2*(27*width₁ n x^(4/3:ℝ))/width₁ n x^2 := by gcongr
      _ = _ := by scale []

end SparseEdge.Nearby.First
