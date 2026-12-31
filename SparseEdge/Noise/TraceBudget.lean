module

public import SparseEdge.Noise.TraceConditional

@[expose] public section


/-! # The conditional error at a fixed minor -/
noncomputable section
open MeasureTheory Matrix Finset Real Filter
open scoped NNReal ComplexConjugate
namespace SparseEdge.TraceLaw.Noisy.Trial
open MicroLaw MicroLaw.Drift MicroLaw.Signed MicroLaw.Signed.NoisyClose Green Green.Micro Resolvent SingularValues
variable {n : ℕ} {d : ℝ≥0} {L a T : ℝ} (S : Trial d n L) {f ψ : ℝ → ℝ}

/-- The only nonconstant costs are the local second moment and the exceptional set at the wider width. -/
def budget (a T : ℝ) (M : Draw n S.F) :=
  S.θ*(10^6*a*(1+S.good.indicator (S.localMoment S.sq T) M)+20+8*L^10*S.tameᶜ.indicator 1 M)

variable {S}

lemma Wide.wide_loss (H : S.Wide) (M : Draw n S.F) :
    S.wideWeight M*S.wideMean M ≤ S.θ := by
  have l := S.L1; have L0 := S.L0; have p := S.Rp; have t := S.θ_pos
  by_cases h : M ∈ S.tame
  swap
  · rw [wideWeight,Set.indicator_of_notMem h,zero_mul,zero_mul,zero_mul]; exact t.le
  change S.B₀ M ≤ L*S.R at h
  have b : 0 ≤ S.B₀ M := normTrace_nonneg S.up _ (size_pos n).le
  have u : S.u ≤ L*S.R := by have := S.small; unfold Trial.u; scale
  have wm : S.wideMean M ≤ 3*L*S.R := by
    unfold wideMean; linarith [mul_le_mul_of_nonneg_right S.variance_le_two b]
  have w := S.h₀_pos
  rw [wideWeight,Set.indicator_of_mem (show M ∈ S.tame from h),Pi.one_apply,one_mul]
  calc _ ≤ L^11/S.r^2*(4*S.h₀)*(3*L*S.R) := by gcongr
    _ = 12*L^12*(S.h₀*S.R/S.r^2) := by ring
    _ ≤ 12*L^12*(S.θ/L^100) := mul_le_mul_of_nonneg_left (S.wide_cost H.spaced) (by positivity)
    _ ≤ _ := by scale

lemma Tests.small_costs (E : S.Tests a T f ψ) :
    L^8*S.h ≤ S.θ ∧ 10/size n ≤ 10*S.θ ∧ L^12/S.r^2*(3*L/size n) ≤ S.θ := by
  have l := S.L1; have lp := S.L0; have h0 := S.h_pos; have t := S.θ_pos
  have r := S.rp; have np := size_pos n
  have small := E.root.trans E.small
  have ηp := S.ηp
  refine ⟨by rw [S.h_eq]; scale,?_,?_⟩
  · rw [S.θ_eq]
    have := S.width
    scale
  · have := S.diag_cost
    scale

lemma Tests.budget_pos (E : S.Tests a T f ψ) (M : Draw n S.F) : 0 ≤ S.budget a T M := by
  have t := S.θ_pos; have a0 := E.pos; have c := ind_nonneg S.tameᶜ M
  have m : 0 ≤ S.good.indicator (S.localMoment S.sq T) M := by
    refine Set.indicator_nonneg (fun x _ => ?_) _
    unfold localMoment
    split
    · exact div_nonneg (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
    · exact le_rfl
  unfold budget; positivity

lemma Tests.local_bound (E : S.Tests a T f ψ) (hmom : momC 2 + momC 100 ≤ L) (H : S.Wide)
    (k : Fin (n+1)) {M : Draw n S.F} (hM : M ∈ S.near T)
    (ig : Integrable (fun y => S.paidOuter f ψ k (assemble S.F k (M,y))) S.ρ) :
    S.term f ψ M-2/L*S.load f ψ M ≤
      (∫ y, S.paidOuter f ψ k (assemble S.F k (M,y)) ∂S.ρ)+S.budget a T M := by
  have h := (E.integrate_both hmom k hM ig).2
  have w : Integrable (S.cost a T M) S.lawIn ∧
      (∫ y, S.cost a T M y ∂S.lawIn) ≤
        S.θ*(10^6*a*(1+S.localMoment S.sq T M)+1+8*L^10*S.tameᶜ.indicator 1 M) :=
    weight_mean E hmom M hM
  have avg := ((((S.expectedInner_avg M f ψ).sub (Avg.mk w.1 rfl)).sub
    ((S.wide_avg M).mul (S.wideWeight M))).sub (.const _ (1/L*S.load f ψ M+L^8*S.h)))
  unfold lower at h
  rw [avg.eq] at h
  rw [budget,Set.indicator_of_mem hM.1,show (2:ℝ)/L = 2*(1/L) by ring]
  linarith only [h,w.2,S.expectedInner_near hmom M f ψ,H.wide_loss M,
    E.small_costs.1,E.small_costs.2.1,S.θ_pos]

lemma Tests.all_minors (E : S.Tests a T f ψ) (hmom : momC 2 + momC 100 ≤ L) (H : S.Wide)
    (k : Fin (n+1)) (w : Draw n S.F → ℝ)
    (hw : ∀ M ∈ S.good, w M ≤ S.term f ψ M-2/L*S.load f ψ M)
    (M : Draw n S.F) (ig : Integrable (fun y => S.paidOuter f ψ k (assemble S.F k (M,y))) S.ρ) :
    S.good.indicator w M ≤
      (∫ y, S.paidOuter f ψ k (assemble S.F k (M,y)) ∂S.ρ)+S.budget a T M := by
  by_cases hM : M ∈ S.near T
  · rw [Set.indicator_of_mem hM.1]
    exact (hw M hM.1).trans (E.local_bound hmom H k hM ig)
  have z : S.good.indicator w M ≤ 0 := by
    by_cases g : M ∈ S.good
    · have h : 2*T < S.B M := lt_of_not_ge fun h => hM ⟨g,h⟩
      have t := E.zero (S.B M) (by linarith [E.root,S.rp])
      rw [Set.indicator_of_mem g]
      exact (hw M g).trans (by simp [term,load,t.1,t.2])
    · rw [Set.indicator_of_notMem g]
  refine z.trans (add_nonneg (integral_nonneg fun y => ?_) (E.budget_pos M))
  let x := assemble S.F k (M,y)
  have rem : remove S.F k x = M := S.remove_assembled k M y
  change 0 ≤ S.outer f ψ k x+L^12/S.r^2*(S.bad k).indicator 1 x
  by_cases g : 2*T < S.B M
  · have gap : -S.h ≤ S.b x-S.B M := rem ▸ (abs_le.mp (gap_le (S := S) (k := k) (x := x))).1
    have t := E.zero (S.b x) (by linarith [E.root,S.order.2.1,S.rp])
    simp only [outer,t.1,t.2,zero_mul,add_zero,mul_zero,zero_add]
    exact mul_nonneg (by positivity) (ind_nonneg _ _)
  · have bad : x ∈ S.bad k := Or.inl (by rw [rem]; exact fun h => hM ⟨h,le_of_not_gt g⟩)
    rw [Set.indicator_of_mem bad,Pi.one_apply,mul_one]
    have l := S.L1
    have e : L^4/S.r^2 ≤ L^12/S.r^2 := by gcongr; exacts [by linarith,by decide]
    linarith [(abs_le.mp (E.outer_bound k x)).1]

end SparseEdge.TraceLaw.Noisy.Trial
