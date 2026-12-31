module

public import SparseEdge.Noise.TraceMeans
public import SparseEdge.Noise.TraceMixed
public import SparseEdge.Noise.TraceOuter

@[expose] public section


/-! # Elementary operations on conditional means -/
noncomputable section
open MeasureTheory Matrix Finset Real
open scoped NNReal ComplexConjugate
namespace SparseEdge.TraceLaw.Noisy
open MicroLaw MicroLaw.Drift MicroLaw.Signed MicroLaw.Signed.NoisyClose Green Green.Micro Resolvent SingularValues

section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {f g : X → ℝ} {a b : ℝ}

structure Avg (μ : Measure X) (f : X → ℝ) (a : ℝ) : Prop where
  i : Integrable f μ
  eq : ∫ x, f x ∂μ = a

lemma Avg.const (μ : Measure X) [IsProbabilityMeasure μ] (a : ℝ) : Avg μ (fun _ => a) a :=
  ⟨integrable_const _,by simp⟩
lemma Avg.add (h : Avg μ f a) (k : Avg μ g b) : Avg μ (fun x => f x+g x) (a+b) :=
  ⟨h.i.add k.i,by rw [integral_add h.i k.i,h.eq,k.eq]⟩
lemma Avg.sub (h : Avg μ f a) (k : Avg μ g b) : Avg μ (fun x => f x-g x) (a-b) :=
  ⟨h.i.sub k.i,by rw [integral_sub h.i k.i,h.eq,k.eq]⟩
lemma Avg.mul (h : Avg μ f a) (c : ℝ) : Avg μ (fun x => c*f x) (c*a) :=
  ⟨h.i.const_mul _,by rw [integral_const_mul,h.eq]⟩
lemma Avg.congr (h : Avg μ f a) (e : ∀ x, f x = g x) (v : a = b) : Avg μ g b :=
  (funext e : f = g) ▸ (v ▸ h : Avg μ f b)

end

namespace Trial
variable {n : ℕ} {d : ℝ≥0} {L : ℝ} (S : Trial d n L)

abbrev sq' (M : Draw n S.F) := ∫ y, S.colInput M y^2 ∂S.lawIn
abbrev wideMean (M : Draw n S.F) := S.u+S.varianceSum*S.B₀ M

lemma in_avg (M : Draw n S.F) : Avg S.lawIn (S.colInput M) (S.mean M) :=
  ⟨(S.col_mean M S.ηp).1,(S.col_mean M S.ηp).2⟩
lemma sq_avg (M : Draw n S.F) : Avg S.lawIn (fun y => S.colInput M y^2) (S.sq' M) :=
  ⟨(S.col_second M).1,rfl⟩
lemma wide_avg (M : Draw n S.F) : Avg S.lawIn (S.colWide M) (S.wideMean M) :=
  ⟨(S.col_mean M S.up).1,(S.col_mean M S.up).2⟩
lemma out_avg (M : Draw n S.F) : Avg S.ν (S.rowInput M) (S.mean M) :=
  ⟨(S.row_mean M).1,(S.row_mean M).2⟩

lemma variance_le_two : S.varianceSum ≤ 2 := by
  have l := S.L1
  unfold varianceSum
  linarith [S.extra.2,show (1:ℝ)/L^10 ≤ 1 by scale,S.variance.1.2]

lemma mean_bounds (M : Draw n S.F) : 0 ≤ S.mean M ∧ S.mean M ≤ 2*S.σ M := by
  have ηp := S.ηp
  have h := S.positive M
  have r := S.rp
  have v : 0 ≤ S.varianceSum := add_nonneg S.variance.1.1 S.extra.1
  unfold mean σ
  exact ⟨by positivity,by linarith [S.η_r, mul_le_mul_of_nonneg_right S.variance_le_two h]⟩

lemma second_diff (hmom : momC 2 + momC 100 ≤ L) (M : Draw n S.F) :
    |S.sq' M-S.sq M| ≤ 1/L^4*S.σ M^2 := by
  have h := (S.col_second M).2
  rw [abs_of_nonneg h.1]
  have L1 := S.L1; have L0 := S.L0
  have s0 := σ_pos (S := S) (M := M)
  have B := S.positive M
  have b : S.bitMean M ≤ S.σ M := by
    unfold bitMean σ
    linarith [S.η_r,S.rp,mul_le_of_le_one_left B S.variance.1.2]
  have b0 : 0 ≤ S.bitMean M := add_nonneg S.ηp.le (mul_nonneg S.variance.1.1 B)
  have extra := S.extra
  have t := momC_nonneg 2
  have e := mul_le_mul extra.2 (B_le (S := S) (M := M)) B (by positivity)
  have e0 := mul_nonneg extra.1 B
  refine h.2.trans ?_
  calc _ ≤ 6*S.σ M*(1/L^10*S.σ M)+L*(1/L^10*S.σ M)^2 := by gcongr; linarith [momC_nonneg 100]
    _ ≤ 1/(2*L^4)*S.σ M^2+1/(2*L^4)*S.σ M^2 := add_le_add (by scale) (by scale)
    _ = _ := by ring

end Trial
end SparseEdge.TraceLaw.Noisy
