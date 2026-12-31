module

public import SparseEdge.Nearby.TailMoment

@[expose] public section


/-! # The tail of the normalized count at nearby shifts

Let `a = n^(-3/4)`, `z_w = z+w/√n` with `|z| = 1`, and let `Y = R(κ)/κ` be the normalized count (`Tail.level`) of the matrix
`a⁻¹(A/√d - z_w)`, or of its thinned version at the tilt `s`. Let `u = n^(-9/16-α)`. A matrix is tame (`Tail.Tame`) if its
trace per vertex at the width `u` is at most `K₂ u^(1/3)`. The theorem `tail`:

  `E[1+Y²; Y > y, tame] ≤ C/y + n^(-α')` for `y ≥ y₀`,  and  `E[(1+Y)²; tame] ≤ C`.

It is uniform in `|w| ≤ ρ`, in the tilts `0 ≤ s ≤ T = n^(1/16)` and in the widths `1 ≤ κ ≤ K (1+s)`. This contains the sparse
matrix at a fixed width (`tail_sparse`) and the thinned matrix at the tilt `T`, at a fixed width (`tail_thinned`) and at the
width `T` (`tail_entrance`). The restriction on `κ` is necessary: without tilt `Y` has the size `κ^(1/3)`. The direction `z`
may be real. `tail_minor` is the same for the matrix without one vertex, which keeps the edge probability and the
normalization of the full matrix. `tail_bound` is the form for sequences of tilts and widths.

**Proof.** The trace law tests the cubic equation for the trace against functions which vanish near its root. Here they
vanish below `y n^(-1/4)/2`. Then the error of one vertex has the factor `P(Y ≥ y/3)` (`TailExchange`), three iterations give
`P(Y > y, tame) ≤ C/y³ + n^(-α')/y²` (`TailStep`, `TailStage`), and the sum over dyadic `y` gives the claim (`TailSum`,
`TailMoment`). -/
noncomputable section
open MeasureTheory Matrix Finset Filter Topology Real
open scoped NNReal
namespace SparseEdge.Nearby
open MicroLaw Resolvent Tail
open MicroLaw.Signed MicroLaw.Drift Green Green.Micro SingularValues
open MicroLaw.Replace.Direction (minorQ)
variable {d : ℝ≥0}

/-- **The tail of the normalized count**, uniformly in the shift, the tilt and the width. -/
theorem tail (hd : 1 < (d:ℝ)) {z : ℕ → ℂ} (hz : ∀ n, ‖z n‖ = 1) (ρ K₂ K : ℝ) {α : ℝ} (α0 : 0 < α) (α1 : α ≤ 1/20) :
    ∃ C y₀ α' : ℝ, 0 ≤ C ∧ 1 ≤ y₀ ∧ 0 < α' ∧ ∀ᶠ n : ℕ in atTop, ∀ s ∈ Set.Icc 0 (Closing.time n),
      ∀ κ ∈ Set.Icc 1 (K*(1+s)), ∀ w : ℂ, ‖w‖ ≤ ρ →
        (∀ y, y₀ ≤ y → ∫ A in {A | y < level n κ (tiltedQ d s (shiftAt (z n) w n) A) ∧
            Tame α K₂ n (tiltedQ d s (shiftAt (z n) w n) A)},
          1+level n κ (tiltedQ d s (shiftAt (z n) w n) A)^2 ∂bernoulliMatrix n (tilt d s n) ≤ C/y+(n:ℝ)^(-α')) ∧
        ∫ A in {A | Tame α K₂ n (tiltedQ d s (shiftAt (z n) w n) A)},
          (1+level n κ (tiltedQ d s (shiftAt (z n) w n) A))^2 ∂bernoulliMatrix n (tilt d s n) ≤ C := by
  obtain ⟨C,y₀,α',C0,y1,α0',law⟩ := both hd hz ρ K₂ K α0 α1
  refine ⟨(1+y₀)^2+2*(C+1),y₀,α',by nlinarith [sq_nonneg (1+y₀)],y1,α0',ev_succ (law.mono fun n law s hs κ hκ w hw => ?_)⟩
  have hs : s ∈ Set.Icc 0 (size n^(1/16:ℝ)) := ⟨hs.1,hs.2.trans (time_le n)⟩
  have κ0 : 0 < κ := zero_lt_one.trans_le hκ.1
  exact finish (P := bernoulliMatrix (n+1) (tilt d s (n+1))) (V := {A | Tame α K₂ (n+1) (tiltedQ d s (shiftAt (z (n+1)) w (n+1)) A)})
    C0 y1 α0'.le (fun A => level_nonneg _ κ0 _) fun y hy => (law s hs κ hκ w hw y hy).1

/-- **The tail for the matrix without one vertex.** It has `n` vertices, with the edge probability and the normalization
for `n+1` vertices. -/
theorem tail_minor (hd : 1 < (d:ℝ)) {z : ℕ → ℂ} (hz : ∀ n, ‖z n‖ = 1) (ρ K₂ K : ℝ) {α : ℝ} (α0 : 0 < α) (α1 : α ≤ 1/20) :
    ∃ C y₀ α' : ℝ, 0 ≤ C ∧ 1 ≤ y₀ ∧ 0 < α' ∧ ∀ᶠ n : ℕ in atTop, ∀ s ∈ Set.Icc 0 (Closing.time (n+1)),
      ∀ κ ∈ Set.Icc 1 (K*(1+s)), ∀ w : ℂ, ‖w‖ ≤ ρ →
        (∀ y, y₀ ≤ y → ∫ M in {M : Sample n | y < level (n+1) κ (minorQ d s (shiftAt (z (n+1)) w (n+1)) (n+1) M) ∧
            Tame α K₂ (n+1) (minorQ d s (shiftAt (z (n+1)) w (n+1)) (n+1) M)},
          1+level (n+1) κ (minorQ d s (shiftAt (z (n+1)) w (n+1)) (n+1) M)^2 ∂bernoulliMatrix n (tilt d s (n+1)) ≤
            C/y+((n+1:ℕ):ℝ)^(-α')) ∧
        ∫ M in {M : Sample n | Tame α K₂ (n+1) (minorQ d s (shiftAt (z (n+1)) w (n+1)) (n+1) M)},
          (1+level (n+1) κ (minorQ d s (shiftAt (z (n+1)) w (n+1)) (n+1) M))^2 ∂bernoulliMatrix n (tilt d s (n+1)) ≤ C := by
  obtain ⟨C,y₀,α',C0,y1,α0',law⟩ := both hd hz ρ K₂ K α0 α1
  refine ⟨(1+y₀)^2+2*(C+1),y₀,α',by nlinarith [sq_nonneg (1+y₀)],y1,α0',law.mono fun n law s hs κ hκ w hw => ?_⟩
  have hs : s ∈ Set.Icc 0 (size n^(1/16:ℝ)) := ⟨hs.1,hs.2.trans (time_le n)⟩
  have κ0 : 0 < κ := zero_lt_one.trans_le hκ.1
  exact finish (P := bernoulliMatrix n (tilt d s (n+1)))
    (V := {M : Sample n | Tame α K₂ (n+1) (minorQ d s (shiftAt (z (n+1)) w (n+1)) (n+1) M)})
    C0 y1 α0'.le (fun M => level_nonneg _ κ0 _) fun y hy => (law s hs κ hκ w hw y hy).2

/-- **The tail for sequences of tilts and widths**, with all definitions written out. -/
theorem tail_bound (hd : 1 < (d:ℝ)) {z : ℂ} (hz : ‖z‖ = 1) {s κ : ℕ → ℝ} {K : ℝ}
    (hs : ∀ n, 0 ≤ s n ∧ s n ≤ Closing.time n) (hκ : ∀ n, 1 ≤ κ n ∧ κ n ≤ K*(1+s n)) :
    ∃ α₀ > (0:ℝ), ∀ α ∈ Set.Ioo 0 α₀, ∀ K₂ ρ : ℝ, 0 < K₂ → 0 < ρ → ∃ C y₀ α' : ℝ, 0 < α' ∧ ∀ᶠ n : ℕ in atTop,
      ∀ w : ℂ, ‖w‖ ≤ ρ → ∀ y ≥ y₀, ∫ A, {A : Sample n |
        y < reg (κ n) (((Closing.scale n : ℝ) : ℂ)⁻¹ • tiltedQ d (s n) (z+w/((√n : ℝ) : ℂ)) A)/κ n ∧
          normTrace n ((n:ℝ)^(-(9/16)-α)) (tiltedQ d (s n) (z+w/((√n : ℝ) : ℂ)) A) ≤
            K₂*((n:ℝ)^(-(9/16)-α))^(1/3:ℝ)}.indicator
        (fun A => 1+(reg (κ n) (((Closing.scale n : ℝ) : ℂ)⁻¹ • tiltedQ d (s n) (z+w/((√n : ℝ) : ℂ)) A)/κ n)^2) A
          ∂tiltedLaw d s n ≤ C/y+(n:ℝ)^(-α') := by
  refine ⟨1/20,by norm_num,fun α hα K₂ ρ _ _ => ?_⟩
  obtain ⟨C,y₀,α',-,-,α0',law⟩ := tail hd (z := fun _ => z) (fun _ => hz) ρ K₂ K hα.1 hα.2.le
  refine ⟨C,y₀,α',α0',law.mono fun n law w hw y hy => ?_⟩
  rw [integral_indicator (Set.toFinite _).measurableSet]
  exact (law (s n) (hs n) (κ n) (hκ n) w hw).1 y hy

/-- **Case (a).** The sparse matrix at a fixed width `κ ≥ 1`. -/
theorem tail_sparse (hd : 1 < (d:ℝ)) {z : ℂ} (hz : ‖z‖ = 1) (ρ K₂ : ℝ) {α κ : ℝ} (α0 : 0 < α) (α1 : α ≤ 1/20)
    (hκ : 1 ≤ κ) : ∃ C y₀ α' : ℝ, 0 ≤ C ∧ 1 ≤ y₀ ∧ 0 < α' ∧ ∀ᶠ n : ℕ in atTop, ∀ w : ℂ, ‖w‖ ≤ ρ →
      (∀ y, y₀ ≤ y → ∫ A in {A | y < level n κ (shifted d (shiftAt z w n) A) ∧ Tame α K₂ n (shifted d (shiftAt z w n) A)},
        1+level n κ (shifted d (shiftAt z w n) A)^2 ∂bernoulliMatrix n (edgeProb d n) ≤ C/y+(n:ℝ)^(-α')) ∧
      ∫ A in {A | Tame α K₂ n (shifted d (shiftAt z w n) A)},
        (1+level n κ (shifted d (shiftAt z w n) A))^2 ∂bernoulliMatrix n (edgeProb d n) ≤ C := by
  obtain ⟨C,y₀,α',C0,y1,α0',law⟩ := tail hd (z := fun _ => z) (fun _ => hz) ρ K₂ κ α0 α1
  refine ⟨C,y₀,α',C0,y1,α0',?_⟩
  filter_upwards [law,tendsto_natCast_atTop_atTop.eventually_ge_atTop (d:ℝ)] with n law hn w hw
  have h := law 0 ⟨le_rfl,(Closing.time_pos n).le⟩ κ ⟨hκ,by simp⟩ w hw
  obtain ⟨p,q⟩ := TraceLaw.tilt_zero (zero_lt_one.trans hd) hn (shiftAt z w n)
  simpa only [q,← p] using h

/-- **Case (b).** The thinned matrix at the tilt `T = n^(1/16)`, at a fixed width `κ ≥ 1`. -/
theorem tail_thinned (hd : 1 < (d:ℝ)) {z : ℂ} (hz : ‖z‖ = 1) (ρ K₂ : ℝ) {α κ : ℝ} (α0 : 0 < α) (α1 : α ≤ 1/20)
    (hκ : 1 ≤ κ) : ∃ C y₀ α' : ℝ, 0 ≤ C ∧ 1 ≤ y₀ ∧ 0 < α' ∧ ∀ᶠ n : ℕ in atTop, ∀ w : ℂ, ‖w‖ ≤ ρ →
      (∀ y, y₀ ≤ y → ∫ A in {A | y < level n κ (tiltedQ d (Closing.time n) (shiftAt z w n) A) ∧
          Tame α K₂ n (tiltedQ d (Closing.time n) (shiftAt z w n) A)},
        1+level n κ (tiltedQ d (Closing.time n) (shiftAt z w n) A)^2 ∂tiltedLaw d Closing.time n ≤ C/y+(n:ℝ)^(-α')) ∧
      ∫ A in {A | Tame α K₂ n (tiltedQ d (Closing.time n) (shiftAt z w n) A)},
        (1+level n κ (tiltedQ d (Closing.time n) (shiftAt z w n) A))^2 ∂tiltedLaw d Closing.time n ≤ C := by
  obtain ⟨C,y₀,α',C0,y1,α0',law⟩ := tail hd (z := fun _ => z) (fun _ => hz) ρ K₂ κ α0 α1
  refine ⟨C,y₀,α',C0,y1,α0',law.mono fun n law w hw => ?_⟩
  have T0 := Closing.time_pos n
  exact law _ ⟨T0.le,le_rfl⟩ κ ⟨hκ,le_mul_of_one_le_right (by linarith) (by linarith)⟩ w hw

/-- **Case (c).** The thinned matrix at the tilt `T = n^(1/16)` and at the width `T`. -/
theorem tail_entrance (hd : 1 < (d:ℝ)) {z : ℂ} (hz : ‖z‖ = 1) (ρ K₂ : ℝ) {α : ℝ} (α0 : 0 < α) (α1 : α ≤ 1/20) :
    ∃ C y₀ α' : ℝ, 0 ≤ C ∧ 1 ≤ y₀ ∧ 0 < α' ∧ ∀ᶠ n : ℕ in atTop, ∀ w : ℂ, ‖w‖ ≤ ρ →
      (∀ y, y₀ ≤ y → ∫ A in {A | y < level n (Closing.time n) (tiltedQ d (Closing.time n) (shiftAt z w n) A) ∧
          Tame α K₂ n (tiltedQ d (Closing.time n) (shiftAt z w n) A)},
        1+level n (Closing.time n) (tiltedQ d (Closing.time n) (shiftAt z w n) A)^2 ∂tiltedLaw d Closing.time n ≤
          C/y+(n:ℝ)^(-α')) ∧
      ∫ A in {A | Tame α K₂ n (tiltedQ d (Closing.time n) (shiftAt z w n) A)},
        (1+level n (Closing.time n) (tiltedQ d (Closing.time n) (shiftAt z w n) A))^2 ∂tiltedLaw d Closing.time n ≤ C := by
  obtain ⟨C,y₀,α',C0,y1,α0',law⟩ := tail hd (z := fun _ => z) (fun _ => hz) ρ K₂ 1 α0 α1
  refine ⟨C,y₀,α',C0,y1,α0',law.mono fun n law w hw => ?_⟩
  have T0 := Closing.time_pos n
  exact law _ ⟨T0.le,le_rfl⟩ (Closing.time n) ⟨le_max_left _ _,by linarith⟩ w hw

end SparseEdge.Nearby
