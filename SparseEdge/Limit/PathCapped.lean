module

public import SparseEdge.Limit.PathBox

@[expose] public section


/-! # The trace and the full path polynomial at the quantitative scale -/
open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace SparseEdge.Limit.PathPolynomial
open MicroLaw MicroLaw.Drift MicroLaw.Closing MicroLaw.Rate Walks Walks.PathPolynomial
open Green.Micro (Subpower sp_const sp_log)

variable {Γ : Type} [Fintype Γ] [DecidableEq Γ]
  {d : ℝ≥0} {z : Γ → ℕ → ℂ} {o : Γ → ℕ → ℝ} {O θ ε : ℝ}

/-- The actual retained simple-path sum, including every nonempty length. -/
def retainedZ (d θ : ℝ) (n : ℕ) (A : Sample n) := PathCoupling.Z d (tilt d (power θ n) n) A

def coordU (d θ : ℝ) (z : Γ → ℕ → ℂ) (o : Γ → ℕ → ℝ) (n : ℕ) (α : Γ × Fin 3) (A : Sample n) :=
  (primary d (power θ) scale z o n A).1 α

omit [Fintype Γ] [DecidableEq Γ] in
lemma coordU_eq (d θ : ℝ) (z : Γ → ℕ → ℂ) (o : Γ → ℕ → ℝ) (n : ℕ) (α : Γ × Fin 3) (A : Sample n) :
    coordU d θ z o n α A = (pathSample d (power θ) z n 1 A).1 (α.1,α.2,false) +
      (o α.1 n + d/(d-1)*wd (α.1,α.2,false)) := by
  simp [coordU, primary, traceVector, pathSample, sampleAt, wd, add_assoc]

lemma loss_rate {f : ℕ → ℝ} (hf : Subpower f) (e0 : 0 < ε) (θ : ℝ) :
    ∀ᶠ n in atTop, f n*((n:ℝ)^(ε/2)/power θ n) ≤ (n:ℝ)^ε/power θ n := by
  filter_upwards [hf.eventually_le (show 0 < ε/2 by positivity), eventually_gt_atTop 0] with n h hn
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (power_pos _ _).le
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (n:ℝ)^(ε/2))).trans_eq ?_
  rw [← Real.rpow_add (by positivity),add_halves]

variable (hd : 1 < (d:ℝ)) (ho : ∀ i n, |o i n| ≤ O)
  (rad : ∀ᶠ n : ℕ in atTop, ∀ i, ‖z i n‖^2 = 1+o i n/√n)
  (θ8 : θ ≤ 1/8) (e0 : 0 < ε) (eθ : ε ≤ θ)
include hd ho rad θ8 e0 eθ

theorem outside_bound [Nonempty Γ] : ∀ᶠ n : ℕ in atTop, ∀ α : Γ × Fin 3,
    (∫ w, outside (Real.log n) (coordU d θ z o n α w) ∂tiltedLaw d (power θ) n) ≤
      (n:ℝ)^ε/power θ n := by
  obtain ⟨C,hC⟩ := polynomial_box hd ho rad θ8 (show 0 < ε/2 by positivity) (by linarith)
  filter_upwards [hC, loss_rate (sp_const C) e0 θ] with n h e α
  refine le_trans ?_ (h.trans e)
  rw [← integral_indicator_one (Set.toFinite _).measurableSet]
  refine FiniteMean.mono fun w => ?_
  unfold outside
  split
  · rename_i h
    rw [Set.indicator_of_mem (show ∃ j, Real.log n ≤ |(primary d (power θ) scale z o n w).1 j| from ⟨α,h.le⟩)]
    exact le_rfl
  · exact Set.indicator_nonneg (fun _ _ => zero_le_one) w

/-- The capped square costs D/T for every primary label. No hypothesis on
a Stein error, path expansion, cutoff loss or comparison remains. -/
theorem polynomial_capped :
    ∀ᶠ n : ℕ in atTop, ∀ α : Γ × Fin 3,
    (∫ w, capped (coordU d θ z o n α w-retainedZ d θ n w) ∂tiltedLaw d (power θ) n) ≤
      (n:ℝ)^ε/power θ n := by
  cases isEmpty_or_nonempty Γ with
  | inl h => exact .of_forall fun _ α => (h.false α.1).elim
  | inr h =>
    have a0 : 0 < ε/2 := by positivity
    have aθ : ε/2 ≤ θ := by linarith
    obtain ⟨K,k1,a,b⟩ := cutoff_jets
    obtain ⟨A,a1,stein⟩ := polynomial_stein hd ho rad θ8 a0 aθ
    obtain ⟨B,b0,upper⟩ := clipped_upper hd ho rad θ8 a0 aθ b
    let v := 1/((d:ℝ)-1)
    have v0 : 0 < v := div_pos one_pos (by linarith)
    let R (n : ℕ) := (n:ℝ)^(ε/2)/power θ n
    let D (n : ℕ) := 1+B*(Real.log n)^2+v*(1+(32*K^2+1))+128*K^2*Real.log n*A
    have sp : Subpower fun n => 8*D n :=
      (sp_const 8).mul ((((sp_const 1).add ((sp_const B).mul (sp_log.pow 2))).add
        (sp_const _)).add (((sp_const _).mul sp_log).mul (sp_const A)))
    filter_upwards [stein, upper, sparse_power hd ho rad θ8 a0 aθ, outside_bound hd ho rad θ8 a0 aθ,
      loss_rate sp e0 θ, (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
        (1+v*(K+1))] with n ste up sparse tail rate l α
    let L := Real.log n
    change 1+v*(K+1) ≤ L at l
    have l1 : 1 ≤ L := by nlinarith
    have k0 : 0 < K := by linarith
    have t := power_pos θ n
    have lp : 0 < L := by linarith
    have r : 0 ≤ R n := by unfold R; positivity
    have d1 : 1+B*L^2 ≤ D n := by
      change _ ≤ 1+B*L^2+v*(1+(32*K^2+1))+128*K^2*L*A
      exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    have r1 : R n ≤ D n*R n := le_mul_of_one_le_left r (by nlinarith [mul_nonneg b0 (sq_nonneg L)])
    have c : 32*(v*(K+1)) ≤ (32*L)^2 := by nlinarith [sq_nonneg (L-1)]
    let P := tiltedLaw d (power θ) n
    let χ := cutoff d (power θ) scale z n
    let U := coordU d θ z o n α
    let Z := retainedZ d θ n
    have hc (w) : χ w ∈ Set.Icc (0:ℝ) 1 := cut_mem _ _
    have loss : (∫ w, 1-χ w ∂P) ≤ R n := cutoff_loss sparse.trace
    have out : (∫ w, outside L (U w) ∂P) ≤ R n := tail α
    have sec : (∫ w, Z w^2 ∂P) ≤ v := PathCoupling.tilted_second hd t.le n
    have sq : (∫ w, χ w*(U w*window L (U w))^2 ∂P) ≤ v+D n*R n :=
      (up α).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) r))
    have st := ste 1 (le_of_eq (abs_one))
    have mix := mixed_lower st (α := (α.1,α.2,false)) rfl v0.le a b l1
    have u (w) : (pathSample d (power θ) z n 1 w).1 (α.1,α.2,false) +
        (o α.1 n + d/(d-1)*wd (α.1,α.2,false)) = U w := (coordU_eq _ _ _ _ _ _ _).symm
    have zz (w) : (pathSample d (power θ) z n 1 w).2 = Z w := poly_one _ _ _
    have cc (w) : cut (power θ n) (pathSample d (power θ) z n 1 w) = χ w := rfl
    simp only [u,zz,cc] at mix
    rw [mul_assoc] at rate
    refine le_trans (absorb lp c (window_mem L) (window_inner lp) (window_out lp) hc
      (loss.trans r1) (out.trans r1) sec sq ?_) rate
    refine le_trans ?_ mix
    have e : v*((∫ w, 1-χ w ∂P)+(32*K^2+1)*(∫ w, outside L (U w) ∂P))+128*K^2*L*(A*R n) ≤ D n*R n := by
      grw [loss,out]
      change _ ≤ (1+B*L^2+v*(1+(32*K^2+1))+128*K^2*L*A)*R n
      linarith [show 0 ≤ (1+B*L^2)*R n by positivity]
    exact sub_le_sub_left e _ |> fun h => sub_le_sub h le_rfl

end SparseEdge.Limit.PathPolynomial
