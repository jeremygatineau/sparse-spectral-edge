module

public import SparseEdge.Nearby.CopyRate
public import SparseEdge.Assembly.Counts
public import SparseEdge.Prediction.Interface

@[expose] public section


/-! # One interpolation step at the shifts z_r + w/√n

The labels l have a direction o l, a shift w l and a width κ l. `slotMean` is the Gaussian mean of a test of all counts,
where the noise of the label l is the sum of a fixed part Σ_j V_{jl} Y_j and of √(s-b) G. The matrices Y_j and G are
independent, and independent for different directions. `replace_step` compares this mean at the time b, averaged over the
removed edges, with the one at the time S, in the mean over the graph retained at S. It is the comparison of
`Nearby/CopyRate` with an error uniform in the times b ≤ S ≤ n^(1/8) and in V. -/
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ContDiff NNReal ComplexConjugate Matrix.Norms.Frobenius
noncomputable section
namespace SparseEdge.Prediction
open Green Resolvent MicroLaw MicroLaw.Drift MicroLaw.Replace MicroLaw.Closing Nearby Nearby.Shared Assembly
open SingularValues hiding scale
open Nearby.Shared.Copies (Index initial)

variable {Γ Λ : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype Λ] [DecidableEq Λ] {n : ℕ}

/-- A graph from its list of entries. -/
abbrev graphOf (A : Fin n × Fin n → Bool) : Sample n := fun i j => A (i, j)

/-- The mean of a test of all counts of Δ_l + Σ_j V_{jl} Y_j + √(s-b) G. -/
def slotMean (o : Λ → Γ) (Z : Γ → Noise) (κ : Λ → ℝ) (F : (Λ → ℝ) → ℝ) (V : Γ → Matrix Λ Λ ℝ) (t : ℝ)
    (Δ : Λ → Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∫ y : Λ × Index Z n → ℝ, ∫ g : Index Z n → ℝ, F (fun l => reg (κ l) (Δ l+
    (∑ j, (V (o l) j l : ℂ) • (Z (o l)).mat (fun k => y (j, ⟨o l, k⟩))+√t • (Z (o l)).mat fun k => g ⟨o l, k⟩)))
    ∂std _ ∂std _

/-- The matrices of all labels at the time s. -/
def slotData (d : ℝ) (z : Λ → ℂ) (s : ℝ) (A : Sample n) (l : Λ) : Matrix (Fin n) (Fin n) ℂ :=
  (scale n:ℂ)⁻¹ • tiltedQ d s (z l) A

lemma sharedMean_eq {d : ℝ} (hd : 0 < d) (hn : 0 < n) (o : Λ → Γ) (Z : Γ → Noise) (z : Λ → ℂ) (κ : Λ → ℝ)
    (F : (Λ → ℝ) → ℝ) (V : Γ → Matrix Λ Λ ℝ) (b s : ℝ) (A : Fin n × Fin n → Bool) :
    sharedMean o d (scale n) z Z n (initial o Z n V) b (fun l (_ : Unit) => κ l)
      (fun x => F fun l => x (.inl ⟨l, ()⟩)) s A = slotMean o Z κ F V (s-b) (slotData d z s (graphOf A)) := by
  unfold sharedMean Replace.copyMean slotMean
  refine integral_congr_ae (.of_forall fun y => integral_congr_ae (.of_forall fun g => ?_))
  have co (m u : Space Λ (Fin n)) : coins (dir Λ (1/(√d*scale n)) (1/(√d*scale n)*(scale n/√n))) (m+u) (tilt d s n) A =
      coins (dir Λ (1/(√d*scale n)) (1/(√d*scale n)*(scale n/√n))) m (tilt d s n) A+u := by
    unfold coins; abel
  simp only [co, Copies.coins_eq hd (scale_pos n) hn, Copies.fixed_noise, Copies.common_noise, coords,
    Sum.elim_inl, Prod.fst_add, Pi.add_apply, Prod.smul_fst, Pi.smul_apply, slotData, add_assoc]

/-- The step costs less than any constant at times up to n^(1/8). -/
lemma cost_small (C : ℝ) : Tendsto (fun n : ℕ => (n:ℝ)^(1/8:ℝ)*(C/1^2*Rate.unitError n 1 ((n:ℝ)^(1/1000:ℝ))))
    atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => C*(n:ℝ)^(-(39/500):ℝ)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 39/500)).comp
      tendsto_natCast_atTop_atTop).const_mul C
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have e : (n:ℝ)^(-(39/500):ℝ) = (n:ℝ)^(1/8:ℝ)*(((n:ℝ)^(1/1000:ℝ))^47*(n:ℝ)^(-(1/4):ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul n0.le, ← Real.rpow_add n0, ← Real.rpow_add n0]; norm_num
  simp only [Rate.unitError, e]; ring

variable {d : ℝ≥0} {v : Γ → ℂ} {z : ℕ → Γ → ℂ}

/-- The shift of a label. -/
def shiftAt (z : ℕ → Γ → ℂ) (o : Λ → Γ) (w : Λ → ℂ) (l : Λ) (n : ℕ) : ℂ := z n (o l)+w l/√n

omit [Fintype Γ] [DecidableEq Γ] [DecidableEq Λ] [Fintype Λ] in
/-- The radial offsets are bounded. -/
lemma offset_shiftAt (hz : ∀ n r, ‖z n r‖ = 1) (o : Λ → Γ) (w : Λ → ℂ) (l : Λ) (n : ℕ) :
    |offset (shiftAt z o w) l n| ≤ ‖w l‖*(‖w l‖+2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [offset]; positivity
  have n1 : 1 ≤ √(n:ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have n0 : 0 < √(n:ℝ) := by linarith
  have e : ‖w l/√n‖ = ‖w l‖/√n := by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg n0.le]
  set x := ‖shiftAt z o w l n‖
  have a : |x-1| ≤ ‖w l‖/√n := by
    have := abs_norm_sub_norm_le (shiftAt z o w l n) (z n (o l))
    rwa [hz, shiftAt, add_sub_cancel_left, e] at this
  have b : ‖w l‖/√n ≤ ‖w l‖ := div_le_self (norm_nonneg _) n1
  have c : x+1 ≤ ‖w l‖+2 := by linarith [le_abs_self (x-1)]
  have x0 : 0 ≤ x := norm_nonneg _
  rw [show offset (shiftAt z o w) l n = √n*((x-1)*(x+1)) by simp only [offset, x]; ring, abs_mul, abs_mul,
    abs_of_pos n0, abs_of_nonneg (by positivity : 0 ≤ x+1)]
  calc _ ≤ √n*(‖w l‖/√n*(‖w l‖+2)) := by gcongr
    _ = _ := by field_simp

/-- The shifts of the labels are separated. -/
lemma shiftAt_apart (D : Directions v z) (o : Λ → Γ) (w : Λ → ℂ) :
    ∃ g, Shared.Apart o (shiftAt z o w) (fun r => symmetry (v r)) (1/4) g := by
  have root : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have size (l : Λ) (n : ℕ) : ‖shiftAt z o w l n-z n (o l)‖ = ‖w l‖/√n := by
    rw [shiftAt, add_sub_cancel_left, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine apart_of_limits o (by norm_num) D.unit (fun l => ?_) ?_ D.distinct fun r => symmetry_noise
  · have : Tendsto (fun n => shiftAt z o w l n-z n (o l)) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2
      (by simpa only [size] using root.const_div_atTop ‖w l‖)
    simpa using this.add (D.lim (o l))
  · refine eventually_all.2 fun l => ?_
    filter_upwards [((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop ‖w l‖, eventually_gt_atTop 0] with n h hn
    have n0 : (0:ℝ) < n := by exact_mod_cast hn
    have e : √(n:ℝ) = (n:ℝ)^(1/4:ℝ)*(n:ℝ)^(1/4:ℝ) := by rw [← Real.rpow_add n0, Real.sqrt_eq_rpow]; norm_num
    refine ⟨_, D.norm n (o l), (size l n).trans_le ?_⟩
    rw [e, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact mul_le_mul_of_nonneg_right h (by positivity)

/-- **One step of the comparison.** Removing the edges between the times b and S costs a small error in the mean over the
graph retained at S, uniformly in b ≤ S ≤ n^(1/8) and in the fixed part of the noise, of variance b. -/
theorem replace_step (hd : 1 < (d:ℝ)) (D : Directions v z) (o : Λ → Γ) (w : Λ → ℂ) {κ : Λ → ℝ} (hκ : ∀ l, 0 < κ l)
    {F : (Λ → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) (hs : HasCompactSupport F) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ b S : ℝ, 0 ≤ b → b ≤ S → S ≤ (n:ℝ)^(1/8:ℝ) → ∀ V : Γ → Matrix Λ Λ ℝ,
      (∀ r i, ((V r).transpose*V r) i i = b) →
      avg (tilt d S n) (fun A : Fin n × Fin n → Bool => |filling (tilt d S n) (tilt d b n) A (fun B =>
          slotMean o (fun r => symmetry (v r)) κ F V 0 (slotData d (fun l => shiftAt z o w l n) b (graphOf B)))-
        slotMean o (fun r => symmetry (v r)) κ F V (S-b) (slotData d (fun l => shiftAt z o w l n) S (graphOf A))|) ≤ ε := by
  obtain ⟨g, A⟩ := shiftAt_apart D o w
  obtain ⟨L, ρ, hρ, tame⟩ := tame_test (flat_const (E := ℝ) 1) hF hs
  simp only [one_mul] at tame
  have ho l n : |offset (shiftAt z o w) l n| ≤ ∑ l, ‖w l‖*(‖w l‖+2) := (offset_shiftAt D.norm o w l n).trans
    (single_le_sum (f := fun l => ‖w l‖*(‖w l‖+2)) (fun _ _ => by positivity) (mem_univ l))
  obtain ⟨C, C0, H⟩ := Copies.copies_rate (J := fun _ => Unit) (η := fun l _ => κ l) o hd ho (radial_eq _) A
    (fun l _ => hκ l) hρ tame (by norm_num : (0:ℝ) < 1/1000) le_rfl
  filter_upwards [H, (cost_small C).eventually_le_const hε, eventually_gt_atTop 0] with n h c hn b S hb hS hi V diag
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have := (h b S hb hS hi 1 (Real.rpow_le_one_of_one_le_of_nonpos n1 (by norm_num)) le_rfl _ V (fun _ => rfl) diag).2
  have e s := funext (sharedMean_eq (zero_lt_one.trans hd) hn o (fun r => symmetry (v r)) (fun l => shiftAt z o w l n)
    κ F V b s)
  simp only [one_mul, e, sub_self] at this
  refine this.trans (le_trans ?_ c)
  have : 0 ≤ C/1^2*Rate.unitError n 1 ((n:ℝ)^(1/1000:ℝ)) := by unfold Rate.unitError; positivity
  exact mul_le_mul_of_nonneg_right (by linarith) this

end SparseEdge.Prediction
