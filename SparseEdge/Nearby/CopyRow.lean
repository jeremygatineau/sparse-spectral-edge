module

public import SparseEdge.Nearby.CopyModel

@[expose] public section


/-! # Uniform decorrelation for copies

The weights of different observations may be different and may depend on the size and time.
Only the direction determines which Gaussian increments are shared. -/
open MeasureTheory ProbabilityTheory Matrix Finset Function Filter Topology
open scoped Matrix.Norms.Frobenius ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.Nearby.Shared.Copies
open Green SingularValues Resolvent MicroLaw MicroLaw.Drift MicroLaw.Replace MicroLaw.Replace.Decor

variable {Γ Λ : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype Λ] [DecidableEq Λ] {J : Λ → Type*} [∀ l, Fintype (J l)]
  [∀ l, DecidableEq (J l)] {η : ∀ l, J l → ℝ} (o : Λ → Γ) {n : ℕ}


/-- A term of `skew` in the products of two slots. -/
lemma copy_term {d s ν : ℝ} (hd : 0 < d) (hν : 0 < ν) (nν : (n:ℝ) = 1/ν^4) (he : ∀ l j, 0 < η l j)
    (z : Λ → ℂ) (Z : Γ → Noise) (P : Profile Λ) (l m : Σ l, J l) (ω : Fin n → Entry (Fin n) (Tones (ref Λ Z) n)) :
    let a : Slot (Fin n) (Entry (Fin n) (Tones (ref Λ Z) n)) := slotAt (field Z P l.1) d s ν n (o l.1) (z l.1) (η l.1 l.2)
    let b : Slot (Fin n) (Entry (Fin n) (Tones (ref Λ Z) n)) := slotAt (field Z P m.1) d s ν n (o m.1) (z m.1) (η m.1 m.2)
    term o η Z l m (matrices o Z P d (ν^3) s z n (toJoint (ref Λ Z) ω).1 (toJoint (ref Λ Z) ω).2) =
      if o l.1 = o m.1 then ‖1-twist (Z (o l.1))‖*a.mix b ω else a.conj.mix b ω+a.mix b ω := by
  intro a b
  set Q := matrices o Z P d (ν^3) s z n (toJoint (ref Λ Z) ω).1 (toJoint (ref Λ Z) ω).2 with hQ
  have e (l : Σ l, J l) : Q.1 l.1 = (show Slot (Fin n) (Entry (Fin n) (Tones (ref Λ Z) n)) from slotAt (field Z P l.1) d s ν n (o l.1) (z l.1) (η l.1 l.2)).P ω := by
    exact draw_model (field Z P l.1) (fun _ => z l.1) hd hν nν (o l.1) ω
  have h₁ := he l.1 l.2
  have h₂ := he m.1 m.2
  have mx : ∀ c : Slot (Fin n) (Entry (Fin n) (Tones (ref Λ Z) n)), c.κ = η l.1 l.2 → c.mix b ω =
      ((1+reg (η l.1 l.2) (c.P ω)+reg (η m.1 m.2) (b.P ω))^6)⁻¹*‖SS (η l.1 l.2) (η m.1 m.2) (c.P ω) (b.P ω)‖ :=
    fun c hc => by
      have := reg_nonneg h₁ (c.P ω); have := reg_nonneg h₂ (b.P ω)
      rw [Slot.mix, Slot.pairRoot, Slot.cross, Slot.count, Slot.count, hc, show b.κ = η m.1 m.2 from rfl, inv_pow,
        show 12 = 2*6 by norm_num, pow_mul, Real.sq_sqrt (by positivity)]
  rw [mx a rfl, mx a.conj rfl, a.conj_P ω, reg_conj, SS_conj h₁]
  unfold term cross SS
  rw [e l, e m]
  split_ifs <;> ring

/-- A sum of nonnegative terms bounded in second moment under the row parametrization. -/
lemma mean_sq {d a s X : ℝ} (z : Λ → ℂ) (Z : Γ → Noise) (P : Profile Λ)
    (he : ∀ l j, 0 < η l j) (xp : 0 < X)
    (h : ∀ i j : Σ l, J l, Avg (jointRows d s (ref Λ Z) n)
      (fun ω => term o η Z i j (matrices o Z P d a s z n
        (toJoint (ref Λ Z) ω).1 (toJoint (ref Λ Z) ω).2)^2) (X^2)) :
    mean o Z P d a s z n (Shared.skew o η Z) ≤ (Fintype.card (Σ l, J l))^2*X := by
  let Y := fun ω : JointSample Γ (ref Λ Z) n => matrices o Z P d a s z n ω.1 ω.2
  have mY : Measurable Y := matrices_meas o Z P _ _ _ _
  let f := fun i j ω => term o η Z i j (Y (toJoint (ref Λ Z) ω))
  have one (i j) : Avg (jointRows d s (ref Λ Z) n) (f i j) X := by
    refine ((Decor.avg_const (X/2)).add ((h i j).const_mul (by positivity : 0 ≤ 1/(2*X)))).mono
      (fun ω => ?_) (le_of_eq (by field_simp; ring))
    change f i j ω ≤ X/2+1/(2*X)*f i j ω^2
    field_simp
    nlinarith [sq_nonneg (f i j ω-X)]
  have m : Measurable fun ω => Shared.skew o η Z (Y ω) :=
    Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => (term_cont o he Z i j).measurable.comp mY
  unfold mean
  rw [← integral_pull (toJoint_law (n := n) (d := d) (s := s) (ref Λ Z)) m.aestronglyMeasurable]
  have all := Avg.sum (fun i => Avg.sum (one i))
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  apply Avg.integral_le
  refine all.mono (fun ω => ?_) (by simp; ring_nf; exact le_rfl)
  rw [Real.norm_of_nonneg (Shared.skew_nonneg o he Z _)]
  exact le_rfl

/-- **The weighted correlation at one n.** -/
theorem corr_finite {d g c D ν s : ℝ} (L : Large d g c D ν n) {U : ℝ} (one : 1 ≤ U) (small : D^9*ν*U ≤ 1) (P : Profile Λ) (he : ∀ l j, 0 < η l j)
    (W : ∀ l : Σ l, J l, η l.1 l.2*U ≤ D ∧ 1 ≤ D*U*η l.1 l.2) (s0 : 0 ≤ s) (sν : s*ν ≤ 1) {z : Λ → ℂ} {Z : Γ → Noise}
    (hz : ∀ l, ‖z l‖ ≤ (1+√d)/2)
    (diag : ∀ l : Σ l, J l, Diagonal (field Z P l.1) (fun _ => z l.1) d s c D ν (η l.1 l.2) n (o l.1))
    (hp : ∀ l m, o l ≠ o m → g ≤ ‖z l*z m-1‖ ∧ g ≤ ‖conj (z l)*z m-1‖)
    (hk : ∀ l m, o l = o m → Z (o l) = realNoise ∨ Z (o l) = complexNoise ∧ g ≤ ‖z l*z m-1‖) :
    mean o Z P d (ν^3) s z n (Shared.skew o η Z) ≤ (Fintype.card (Σ l, J l))^2*(2*(D^47*U^3*ν)) := by
  have hν := L.hν; have hd := L.hd; have dD := L.dD
  have D0 : 0 < D := by linarith
  have up : 0 < U := by linarith
  have ok := fun l : Σ l, J l => slot_ok_at (z := fun _ => z l.1) (r := o l.1) L one small (W l).1 (W l).2 s0 sν (hz l.1) (diag l)
  refine mean_sq o z Z P he (by positivity) fun l m => ?_
  simp only [copy_term o (show 0 < d by linarith) hν L.nν he]
  have tr := plain (o := o) (P := P) (Z := Z) (l := l.1) (m := m.1) L s0 sν (ok l) (ok m) (W l).1 (W m).1
  by_cases e : o l.1 = o m.1
  · simp only [ite_eq_left e]
    rcases hk _ _ e with k | ⟨k, h⟩
    · simp only [k, twist_real, sub_self, norm_zero, zero_mul]
      exact (avg_of (integrable_const (0:ℝ)) (by simp; positivity)).mono (fun _ => by simp) le_rfl
    · simp only [k, twist_complex, sub_zero, norm_one, one_mul]
      exact (tr (fun _ => by rw [k, twist_complex]) h).mono (fun _ => le_rfl)
        (pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_left (by positivity) one_le_two) 2)
  · simp only [ite_eq_right e]
    refine (((adj (o := o) (P := P) (Z := Z) (l := l.1) (m := m.1) L s0 sν (ok l) (ok m) (W l).1 (W m).1 e (hp _ _ e).2).const_mul zero_le_two).add
      ((tr (fun h => absurd h e) (hp _ _ e).1).const_mul zero_le_two)).mono (fun ω => ?_) (le_of_eq (by ring))
    exact add_sq_le.trans_eq (by ring_nf; rfl)

end SparseEdge.Nearby.Shared.Copies
