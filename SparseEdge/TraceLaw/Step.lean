module

public import SparseEdge.TraceLaw.Balance

@[expose] public section


/-! # One step of the trace law

The mean of the test in `cubic` controls the probability that the trace `B` of the minor is away from the root `r`,
as long as `B` is small. The trace at the larger width gives the smallness: `η B ≤ u B₀`. One vertex changes the trace
by at most `h ≤ θr`. So the full matrix satisfies `|b/r-1| ≤ ε`, up to a constant times `θ = 1/(nηr)` and the
probability that `B₀` is larger than `L R` (`step`). -/
noncomputable section
open MeasureTheory Matrix Finset Filter Topology Real
open scoped NNReal
namespace SparseEdge.TraceLaw
open MicroLaw Resolvent
open MicroLaw.Signed MicroLaw.Signed.NoisyClose MicroLaw.Drift Green Green.Micro SingularValues
namespace Stage
variable {d : ℝ≥0} {n : ℕ} {L : ℝ} {S : Stage d n L}

/-- The minor deviation estimate with a variable bound on the cube of the root. -/
lemma minor_far_scaled (upper : S.Upper) {A : ℝ} (A1 : 1 ≤ A) (root : Root d S.η S.ω S.r)
    (cube : S.r^3 ≤ 3*A*S.η) {δ T : ℝ} (δ0 : 0 < δ) (δ1 : δ ≤ 1) (hL : 10^11*A*coeff d ≤ δ*L)
    (hr : S.r ≤ T) (hT : 8*T ≤ 1/L^39) :
    S.minorLaw.real (S.good ∩ {M | S.B M ≤ T ∧ 2*δ ≤ |gap S.r (S.B M)|}) ≤ 36*10^17*A*coeff d/δ^3*S.θ := by
  have Ap := zero_lt_one.trans_le A1
  have rp := S.rp; have ηp := S.ηp
  have X := cubic_scaled upper A1 root cube δ0 δ1 hL hr hT
  set V := {M | S.B M ≤ T ∧ 2*δ ≤ |gap S.r (S.B M)|}
  have low : δ^2/36*S.minorLaw.real (S.good ∩ V) ≤
      ∫ M in S.good, |test δ T S.r (S.B M)| *(S.η+S.σ M^3) ∂S.minorLaw := by
    rw [← integral_indicator_one (Set.toFinite _).measurableSet,← integral_const_mul,
      ← integral_indicator (Set.toFinite _).measurableSet]
    refine FiniteMean.mono fun M => ?_
    have s0 := σ_pos (S := S) (M := M)
    by_cases h : M ∈ S.good ∩ V
    swap
    · rw [Set.indicator_of_notMem h,mul_zero]
      exact Set.indicator_nonneg (fun M _ => by have := σ_pos (S := S) (M := M); positivity) _
    rw [Set.indicator_of_mem h,Set.indicator_of_mem h.1,Pi.one_apply,mul_one]
    have b := (bend_sign δ0.le (gap S.r (S.B M))).2 h.2.2
    have c := le_cut (rp.trans_le hr) B0 h.2.1
    have w0 : 0 ≤ weight T S.r (S.B M)*(1/S.σ M) := mul_nonneg weight_nonneg (by positivity)
    rw [test,abs_mul,abs_of_nonneg w0]
    calc _ = δ^2*(1/36*(1/S.σ M*(1/S.σ M))*(1/S.σ M))*(0+S.σ M^3) := by field_simp; ring
      _ ≤ _ := by unfold weight; gcongr
  have := low.trans X
  calc _ = 36/δ^2*(δ^2/36*S.minorLaw.real (S.good ∩ V)) := by field_simp
    _ ≤ 36/δ^2*(10^17*A*coeff d/δ*S.θ) := by gcongr
    _ = _ := by ring

/-- **The trace of the minor is close to the root.** -/
lemma minor_far (upper : S.Upper) (H : S.Rooted) {δ T : ℝ} (δ0 : 0 < δ) (δ1 : δ ≤ 1) (hL : 10^11*coeff d ≤ δ*L) (hr : S.r ≤ T) (hT : 8*T ≤ 1/L^39) :
    S.minorLaw.real (S.good ∩ {M | S.B M ≤ T ∧ 2*δ ≤ |gap S.r (S.B M)|}) ≤ 36*10^17*coeff d/δ^3*S.θ := by
  simpa only [mul_one] using minor_far_scaled upper (A := 1) le_rfl H.root (by simpa using H.cube) δ0 δ1 (by simpa using hL) hr hT

/-- The trace step with a variable bound on the cube of the root and a separate cutoff hypothesis. -/
theorem step_scaled (upper : S.Upper) {A : ℝ} (A1 : 1 ≤ A) (root : Root d S.η S.ω S.r)
    (cube : S.r^3 ≤ 3*A*S.η) (sr : S.r ≤ 1/L^40) {ε : ℝ} (ε0 : 0 < ε) (ε1 : ε ≤ 1) (hL : 10^12*A*coeff d ≤ ε*L) :
    S.law.real {x | ε < |S.b x/S.r-1|} ≤
      S.minorLaw.real {M | L*S.R < S.B₀ M}+10^23*A*coeff d/ε^3*S.θ := by
  have Ap := zero_lt_one.trans_le A1
  have L1 := S.L1; have L0 := S.L0; have rp := S.rp; have ηp := S.ηp; have θ0 := S.θ_pos; have np := size_pos n
  have c1 := one_le_coeff S.deg; have Rp := S.Rp; have up := S.up
  have P0 : 0 ≤ S.minorLaw.real {M | L*S.R < S.B₀ M} := measureReal_nonneg
  -- there is nothing to prove unless one vertex is small against `ε r`
  rcases le_total (ε/10) S.θ with large | fine
  · refine measureReal_le_one.trans (le_add_of_nonneg_of_le P0 ?_)
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    have : ε^3 ≤ ε := pow_le_of_le_one ε0.le ε1 (by decide)
    have ac := one_le_mul_of_one_le_of_one_le A1 c1
    nlinarith [mul_le_mul_of_nonneg_right ac θ0.le]
  set T := 1/L^40 with hT
  have T0 : 0 < T := by positivity
  have r1 : S.r ≤ T := sr
  have far := minor_far_scaled upper A1 root cube (δ := ε/10) (T := T) (by positivity) (by linarith) (by linarith) r1 (by scale)
  set V := {M | S.B M ≤ T ∧ 2*(ε/10) ≤ |gap S.r (S.B M)|}
  -- the trace is small if the wide trace has the size `R`
  have low {M : Sample n} (hM : S.B₀ M ≤ L*S.R) : S.B M ≤ T := by
    have mono := reg_mono ηp (show S.η ≤ S.u by have := S.wide; scale) (core d S.p S.z M)
    rw [reg_normTrace ηp _ np,reg_normTrace up _ np] at mono
    refine le_of_mul_le_mul_left ((le_of_mul_le_mul_left mono np).trans ?_) ηp
    have := S.short
    calc S.u*S.B₀ M ≤ S.R^3*(L*S.R) := by gcongr
      _ = L*S.R^4 := by ring
      _ ≤ _ := by scale
  have sub : {x | ε < |S.b x/S.r-1|} ⊆
      {x | cutBits 0 x ∈ {M | L*S.R < S.B₀ M}} ∪ ({x | cutBits 0 x ∈ S.good ∩ V} ∪ S.bad 0) := by
    refine fun x hx => or_iff_not_imp_left.2 fun a => or_iff_not_imp_right.2 fun b => ?_
    have B1 := low (not_lt.1 a)
    have B0 : 0 ≤ S.B (cutBits 0 x) := B0
    have good : cutBits 0 x ∈ S.good := not_not.1 (not_or.1 b).1
    have near := gap_le (S := S) (k := 0) (x := x)
    have hx : ε < |S.b x/S.r-1| := hx
    refine ⟨good,B1,?_⟩
    rw [show S.b x/S.r-1 = (S.b x-S.r)/S.r by field_simp,abs_div,abs_of_pos rp,lt_div_iff₀ rp] at hx
    have h1 : S.h ≤ ε/10*S.r := by rw [S.h_eq]; gcongr
    have t := abs_sub_le (S.b x) (S.B (cutBits 0 x)) S.r
    have t' := abs_sub_le (S.B (cutBits 0 x)) S.r 0
    rw [sub_zero,sub_zero,abs_of_nonneg B0,abs_of_pos rp] at t'
    rw [gap,abs_div,abs_of_pos (by positivity : 0 < S.r+S.B (cutBits 0 x)),le_div_iff₀ (by positivity),abs_sub_comm]
    nlinarith [abs_nonneg (S.B (cutBits 0 x)-S.r)]
  refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans
    ((add_le_add le_rfl (measureReal_union_le _ _)).trans ?_))
  rw [minor_real,minor_real]
  have rare : 6*L/size n ≤ S.θ := by
    have := S.diag_cost
    calc 6*L/size n = 6*L*S.r^2*(1/(size n*S.r^2)) := by field_simp
      _ ≤ 6*L*(1/L^40)^2*(S.θ/L^100) := by gcongr
      _ ≤ _ := by scale
  have := bad_prob (S := S) (k := 0)
  have one : S.θ ≤ A*coeff d/ε^3*S.θ := by
    have : 1 ≤ A*coeff d/ε^3 := (one_le_div (by positivity)).2 ((pow_le_one₀ ε0.le ε1).trans (one_le_mul_of_one_le_of_one_le A1 c1))
    exact le_mul_of_one_le_left θ0.le this
  have e : 36*10^17*A*coeff d/(ε/10)^3*S.θ = 36*10^20*(A*coeff d/ε^3*S.θ) := by field_simp
  have e' : 10^23*A*coeff d/ε^3*S.θ = 10^23*(A*coeff d/ε^3*S.θ) := by ring
  rw [e] at far
  rw [e']
  linarith

/-- **One step.** The trace is close to its root, up to the probability of a large trace at the larger width. -/
theorem step (upper : S.Upper) (H : S.Rooted) {ε : ℝ} (ε0 : 0 < ε) (ε1 : ε ≤ 1) (hL : 10^12*coeff d ≤ ε*L) :
    S.law.real {x | ε < |S.b x/S.r-1|} ≤
      S.minorLaw.real {M | L*S.R < S.B₀ M}+10^23*coeff d/ε^3*S.θ := by
  have sr : S.r ≤ 1/L^40 := by
    have := S.L1; have := S.L0; have := S.Rp; have := S.rp; have a := S.small; have b := H.small; scale
  simpa only [mul_one] using step_scaled upper (A := 1) le_rfl H.root (by simpa using H.cube) sr ε0 ε1 (by simpa using hL)

end Stage
end SparseEdge.TraceLaw
