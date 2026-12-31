module

public import SparseEdge.Nearby.NoiseBound
public import SparseEdge.Noise.Typical

@[expose] public section


/-! # The interpolated law for shifts which share their noise

`shared o d a z Z n s φ` is the mean of φ over the matrices `a⁻¹ ((A-E A)/√d - z l) + √s G_{o l}` at all shifts l
and the score. Here `G_r` are independent Gaussian matrices, one for each name r. It is the law `noisy` of
`Noise/Law` with one matrix for each name and no shift, followed by the affine map `spread`, which copies the
matrix `o l` to the shift l and subtracts z l. So the matrix at one shift l is the matrix `o l` of `noisy` with
the constant shift z l (`spread_draw`), and every statement about one shift can be taken from there. In `sharedW`
the coins carry a weight. At time 0 the law is sparse (`shared_zero`), at time T it is tilted and carries the
noises (`shared_end`). -/
open MeasureTheory ProbabilityTheory Matrix Finset Function Filter Topology
open scoped Matrix.Norms.Frobenius ContDiff
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.Nearby.Shared
open Green SingularValues Resolvent MicroLaw MicroLaw.Drift MicroLaw.Replace

variable {Γ Λ : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype Λ] [DecidableEq Λ] {J : Λ → Type*} [∀ l, Fintype (J l)]
  [∀ l, DecidableEq (J l)] {η : ∀ l, J l → ℝ} (o : Λ → Γ) {n : ℕ}

/-- The matrix `o l` is copied to the shift l, and the shift is subtracted. -/
def spread (a : ℝ) (z : Λ → ℂ) (Q : Space Γ (Fin n)) : Space Λ (Fin n) :=
  (fun l => Q.1 (o l)-((a:ℂ)⁻¹*z l) • 1, Q.2)

lemma spread_continuous (a : ℝ) (z : Λ → ℂ) : Continuous (spread (n := n) o a z) :=
  (continuous_pi fun l => ((continuous_apply (o l)).comp continuous_fst).sub continuous_const).prodMk continuous_snd

/-- Expectations under the interpolated law at time s, where the shift l has the noise `o l`. -/
def shared (d a : ℝ) (z : Λ → ℂ) (Z : Γ → Noise) (n : ℕ) (s : ℝ) (φ : Space Λ (Fin n) → ℝ) : ℝ :=
  noisy d a (fun _ => 0) Z n s fun Q => φ (spread o a z Q)

/-- The same expectations with a weight which depends on the coins only. -/
def sharedW (d a : ℝ) (z : Λ → ℂ) (Z : Γ → Noise) (n : ℕ) (s : ℝ) (W : (Fin n × Fin n → Bool) → ℝ)
    (φ : Space Λ (Fin n) → ℝ) : ℝ :=
  noisyW d a (fun _ => 0) Z n s W fun Q => φ (spread o a z Q)

lemma sharedW_one (d a : ℝ) (z : Λ → ℂ) (Z : Γ → Noise) (n : ℕ) (s : ℝ) (φ : Space Λ (Fin n) → ℝ) :
    sharedW o d a z Z n s (fun _ => 1) φ = shared o d a z Z n s φ := noisyW_one _ _ _ _ _ _ _

/-- The matrix at one shift is a matrix of `noisy`. -/
lemma spread_draw (d a s : ℝ) (z : Λ → ℂ) (Z : Γ → Noise) (A : Sample n) (g : Coord Γ (Fin n) Z → ℝ) (l : Λ) :
    (spread o a z (draw d a (fun _ => 0) Z n s A g)).1 l = (draw d a (fun _ => z l) Z n s A g).1 (o l) := by
  ext i j
  by_cases h : i = j <;> simp [spread, draw, tiltedQ, shifted, h]; ring

/-- **The interpolated law** is the interpolation of `Noise/Flow` with the directions of `Nearby/NoiseHessian`. -/
lemma sharedW_wev {d a : ℝ} (hd : 0 < d) (ha : 0 < a) (z : Λ → ℂ) (Z : Γ → Noise) (hn : 0 < n) (s : ℝ)
    (W : (Fin n × Fin n → Bool) → ℝ) (φ : Space Λ (Fin n) → ℝ) : sharedW o d a z Z n s W φ =
      wev (basis o (Fin n) Z) (dir Λ (1/(√d*a)) (1/(√d*a)*(a/√n))) (baseQ d a z n) (tilt d s n) s W φ := by
  let c : Space Λ (Fin n) := (fun l => ((a:ℂ)⁻¹*z l) • 1, 0)
  have sp (Q : Space Γ (Fin n)) : spread o a z Q = tie o Q-c := Prod.ext rfl (sub_zero _).symm
  have b : baseQ d a z n = tie o (baseQ d a (fun _ => 0) n)-c := by
    refine Prod.ext (funext fun l => ?_) (sub_zero _).symm
    ext i j
    by_cases h : i = j <;> simp [baseQ, tie, c, h]; ring
  rw [sharedW, noisyW_wev hd ha _ Z hn]
  unfold wev
  congr 1; funext A
  refine congrArg (W A*·) (integral_congr_ae (.of_forall fun g => congrArg φ ?_))
  rw [sp, b]
  simp only [point, coins, noise, map_add, map_sum, map_smul]
  rw [sub_add_eq_add_sub, sub_add_eq_add_sub]; rfl

lemma shared_ev {d a : ℝ} (hd : 0 < d) (ha : 0 < a) (z : Λ → ℂ) (Z : Γ → Noise) (hn : 0 < n) (s : ℝ)
    (φ : Space Λ (Fin n) → ℝ) : shared o d a z Z n s φ =
      ev (basis o (Fin n) Z) (dir Λ (1/(√d*a)) (1/(√d*a)*(a/√n))) (baseQ d a z n) (tilt d s n) s φ := by
  rw [← sharedW_one, sharedW_wev o hd ha z Z hn, wev_one]

/-! ### The two ends -/

/-- At time 0 the law is sparse. -/
lemma sharedW_zero (d a : ℝ) (z : Λ → ℂ) (Z : Γ → Noise) (W : (Fin n × Fin n → Bool) → ℝ) (F : (Slot J → ℝ) → ℝ)
    (hd : 0 < d) (hn : d < n) : sharedW o d a z Z n 0 W (fun Q => F (coords η Q)) =
      ∫ w, W (fun k => w k.1 k.2)*
        F (Sum.elim (fun l => reg (η l.1 l.2) ((a:ℂ)⁻¹ • shifted d (z l.1) w)) fun _ => score d (d/n) w)
        ∂bernoulliMatrix n (edgeProb d.toNNReal n) := by
  have n0 : (0:ℝ) < n := hd.trans hn
  have t : (tilt d 0 n : ℝ) = d/n := by simp [tilt_formula hd hn.le]
  have e : edgeProb d.toNNReal n = tilt d 0 n := by
    refine Subtype.ext ?_
    rw [t]
    change min ((d.toNNReal : ℝ)/n) 1 = _
    rw [Real.coe_toNNReal _ hd.le, min_eq_left ((div_le_one n0).2 hn.le)]
  rw [e]
  refine integral_congr_ae (.of_forall fun A => congrArg (W _*·) ?_)
  have q l : tiltedQ d 0 (z l) A = shifted d (z l) A := by unfold tiltedQ; rw [t]; ext i j; simp
  have c (g : Coord Γ (Fin n) Z → ℝ) : coords η (spread o a z (draw d a (fun _ => 0) Z n 0 A g)) =
      Sum.elim (fun l => reg (η l.1 l.2) ((a:ℂ)⁻¹ • shifted d (z l.1) A)) fun _ => score d (d/n) A := by
    refine congrArg₂ Sum.elim (funext fun l => ?_) (funext fun _ => by rw [← t]; rfl)
    rw [spread_draw]; simp [draw, q]
  simp [c]

lemma shared_zero (d a : ℝ) (z : Λ → ℂ) (Z : Γ → Noise) (F : (Slot J → ℝ) → ℝ) (hd : 0 < d) (hn : d < n) :
    shared o d a z Z n 0 (fun Q => F (coords η Q)) =
      ∫ w, F (Sum.elim (fun l => reg (η l.1 l.2) ((a:ℂ)⁻¹ • shifted d (z l.1) w)) fun _ => score d (d/n) w)
        ∂bernoulliMatrix n (edgeProb d.toNNReal n) := by
  rw [← sharedW_one, sharedW_zero o d a z Z _ F hd hn]; simp only [one_mul]

/-- The noises, one matrix for each name. -/
abbrev noises (Z : Γ → Noise) (n : ℕ) : Measure (∀ r, Gauss n (Z r)) := Measure.pi fun _ => std _

/-- At time s the law is tilted, and the shifts with the same name share their Gaussian matrix. -/
lemma sharedW_end (d a s : ℝ) (z : Λ → ℂ) (Z : Γ → Noise) (W : (Fin n × Fin n → Bool) → ℝ)
    (F : (Slot J → ℝ) → ℝ) : sharedW o d a z Z n s W (fun Q => F (coords η Q)) =
      ∫ w, W (fun k => w k.1 k.2)*
        ∫ N, F (Sum.elim (fun l => reg (η l.1 l.2) ((a:ℂ)⁻¹ • tiltedQ d s (z l.1) w+√s • (Z (o l.1)).mat (N (o l.1))))
        fun _ => score d (tilt d s n) w) ∂noises Z n ∂bernoulliMatrix n (tilt d s n) := by
  refine integral_congr_ae (.of_forall fun A => congrArg (W _*·) ?_)
  dsimp only [noises]
  rw [← std_curry, integral_map_equiv]
  refine integral_congr_ae (.of_forall fun g => congrArg F (congrArg₂ Sum.elim (funext fun l => ?_) rfl))
  rw [spread_draw]
  exact congrArg (reg (η l.1 l.2)) (congrArg (_+·) (Complex.coe_smul _ _))

lemma shared_end (d a s : ℝ) (z : Λ → ℂ) (Z : Γ → Noise) (F : (Slot J → ℝ) → ℝ) :
    shared o d a z Z n s (fun Q => F (coords η Q)) =
      ∫ w, ∫ N, F (Sum.elim (fun l => reg (η l.1 l.2) ((a:ℂ)⁻¹ • tiltedQ d s (z l.1) w+√s • (Z (o l.1)).mat (N (o l.1))))
        fun _ => score d (tilt d s n) w) ∂noises Z n ∂bernoulliMatrix n (tilt d s n) := by
  rw [← sharedW_one, sharedW_end]; simp only [one_mul]

/-! ### Events -/

/-- The mean of the indicator of an open set is the probability of an event. -/
lemma shared_event (d a s : ℝ) (z : Λ → ℂ) (Z : Γ → Noise) {S : Set (Space Λ (Fin n))} (hS : IsOpen S) :
    shared o d a z Z n s (S.indicator fun _ => 1) =
      (jointLaw d s Z n).real {x | spread o a z (draw d a (fun _ => 0) Z n s x.1 x.2) ∈ S} := by
  have e : (fun Q => S.indicator (fun _ => (1:ℝ)) (spread o a z Q)) = (spread o a z ⁻¹' S).indicator fun _ => 1 :=
    funext fun Q => (Set.indicator_comp_right (g := fun _ => (1:ℝ)) (spread o a z)).symm
  rw [shared, e]; exact noisy_event d a s (fun _ => 0) Z (hS.preimage (spread_continuous o a z))

end SparseEdge.Nearby.Shared
