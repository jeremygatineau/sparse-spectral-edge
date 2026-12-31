module

public import SparseEdge.Nearby.DataExcept
public import SparseEdge.Pencil.Data

@[expose] public section


/-! # The data of the thinned graph at nearby shifts

Let K_w = a⁻¹(A - v - w/√n) be the scaled matrix at the end of
the thinning, T = n^(1/16), a = n^(-3/4), for a unit number v and w in a disk, and J_w = K_w⁻¹. With one
random variable P_n for all directions v, with high probability and uniformly on the disk (`nearby_data`),

  J_w exists,   T² Tr J_w J_{w'}* = T + P_n - v̄w - v w̄' + o(1),   T⁴ Tr J_{w₁}J_{w₂}*J_{w₃}J_{w₄}* = d/(d-1) + o(1),

and the pair of P_n and the score converges in law to the Gaussian pair of the entrance law. For finitely many
w the matrices are `Admissible`, so `Pencil.pencil_data_limit` applies.

The proof has three parts. The one-shift estimate (`DataShift`) gives the claims for one w with a rate. The
first moment of the smoothed zeros (`DataMass`) shows that there are no zeros and that T dJ_w/dw is small. The
step to all w is deterministic (`DataDisk`). The results on the first moment of the smoothed zeros enter as
the hypothesis `Inputs`. The numbers v only have to be on the unit circle. That a direction is not real is
used in the proof of `Inputs` alone. -/

open MeasureTheory ProbabilityTheory Topology Set Filter Matrix Metric
open scoped NNReal Matrix.Norms.Frobenius ComplexConjugate Real
noncomputable section
namespace SparseEdge.Nearby
open MicroLaw MicroLaw.Drift MicroLaw.Closing Pencil

/-- The random variable P_n = T² Tr J_0 J_0* - T at the reference direction u. -/
def common (d : ℝ) (u : ℂ) (n : ℕ) (A : Sample n) : ℝ := ‖inverse d u 0 n A‖^2-time n

/-- P_n in terms of the trace. -/
lemma common_eq (d : ℝ) (u : ℂ) (n : ℕ) (A : Sample n) :
    (common d u n A : ℂ) = gramT (time n) (fun w => nearby d u w n A) 0 0-time n := by
  rw [gramT_self, common, inverse_eq, norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (time_pos n).le]
  push_cast; ring

lemma gramT_inverse (d : ℝ) (v : ℂ) (n : ℕ) (A : Sample n) {ι : Type} (w : ι → ℂ) (q q' : ι) :
    gramT (time n) (fun q => nearby d v (w q) n A) q q' =
      (inverse d v (w q) n A*(inverse d v (w q') n A)ᴴ).trace := by
  rw [Pencil.gramT, inverse_eq, inverse_eq, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul]
  simp [sq]

lemma quartT_inverse (d : ℝ) (v : ℂ) (n : ℕ) (A : Sample n) {ι : Type} (w : ι → ℂ) (q₁ q₂ q₃ q₄ : ι) :
    quartT (time n) (fun q => nearby d v (w q) n A) q₁ q₂ q₃ q₄ =
      (inverse d v (w q₁) n A*(inverse d v (w q₂) n A)ᴴ*inverse d v (w q₃) n A*(inverse d v (w q₄) n A)ᴴ).trace := by
  rw [quartT]
  simp only [inverse_eq, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul]
  simp only [smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
  ring

/-- The statement for one sample: on the disk of radius ρ the inverses exist, and the traces of degree two and
four are within ε of their predictions, for the directions v r and with the reference direction u. -/
structure DataOn {Γ : Type*} (d : ℝ) (v : Γ → ℂ) (u : ℂ) (ρ ε : ℝ) (n : ℕ) (A : Sample n) : Prop where
  /-- The inverses exist. -/
  unit : ∀ r, ∀ w ∈ closedBall (0:ℂ) ρ, IsUnit (nearby d (v r) w n A).det
  /-- The traces of degree two, with the same P_n for all directions. -/
  gram : ∀ r, ∀ w ∈ closedBall (0:ℂ) ρ, ∀ w' ∈ closedBall (0:ℂ) ρ,
    ‖gramT (time n) (fun w => nearby d (v r) w n A) w w'-(time n+common d u n A-conj (v r)*w-v r*conj w')‖ ≤ ε
  /-- The traces of degree four. -/
  quart : ∀ r, ∀ w₁ ∈ closedBall (0:ℂ) ρ, ∀ w₂ ∈ closedBall (0:ℂ) ρ,
      ∀ w₃ ∈ closedBall (0:ℂ) ρ, ∀ w₄ ∈ closedBall (0:ℂ) ρ,
    ‖quartT (time n) (fun w => nearby d (v r) w n A) w₁ w₂ w₃ w₄-((d/(d-1) : ℝ) : ℂ)‖ ≤ ε

/-- **The data of the thinned graph at nearby shifts**. Let v r
be finitely many unit numbers and u one more, for instance one of them. Assume the first moment inputs at
every direction v r and on every disk. Then

* the pair (P_n, S) of the trace at u and of the score converges in law to the Gaussian pair with variances
  1/(d-1) and 1 and covariance 1/√d,
* for every disk and every ε > 0, with probability tending to one the inverses exist on the disk and the
  traces of degree two and four are uniformly within ε of T + P_n - v̄w - v w̄' and d/(d-1), for all
  directions,
* for every finite family of points w the matrices are `Admissible` with the exponent 1/48, with probability
  tending to one. -/
theorem nearby_data {d : ℝ≥0} (hd : 1 < (d:ℝ)) {Γ : Type*} [Finite Γ] {v : ℕ → Γ → ℂ} (hv : ∀ n r, ‖v n r‖ = 1) {u : ℂ}
    (hu : ‖u‖ = 1) (inp : ∀ r ρ, 0 ≤ ρ → ∃ W, Inputs d (fun n => v n r) ρ W) :
    TendstoInDistribution (fun n A => (common d u n A, S d time n A)) atTop id (tiltedLaw d time)
      (gaussPair (1/((d:ℝ)-1)) (1/√(d:ℝ))) ∧
    (∀ ρ ε, 0 ≤ ρ → 0 < ε → ∀ᶠ x in inProbability (tiltedLaw d time) atTop, DataOn d (v x.1) u ρ ε x.1 x.2) ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (r : Γ) (w : ι → ℂ), ∀ᶠ x in inProbability (tiltedLaw d time) atTop,
      Admissible (time x.1) (1/48) fun q => nearby d (v x.1 r) (w q) x.1 x.2 := by
  have null : Tendsto (fun n => time n^(-(1/8):ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp time_large
  have good (r) {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ : 0 < δ) (w : ℂ) (hw : w ∈ closedBall (0:ℂ) ρ) :
      ∀ᶠ x in inProbability (tiltedLaw d time) atTop, Good d δ u (v x.1 r) w x.1 x.2 :=
    eventually_inProbability.2 (squeeze_zero' (.of_forall fun _ => measureReal_nonneg)
      ((good_uniform hd (u := fun _ => u) (fun _ => hu) (fun n => hv n r) hρ hδ).mono fun n h => h w hw) null)
  have data (ρ ε : ℝ) (hρ : 0 ≤ ρ) (hε : 0 < ε) :
      ∀ᶠ x in inProbability (tiltedLaw d time) atTop, DataOn d (v x.1) u ρ ε x.1 x.2 := by
    have a := eventually_all.2 fun r => direction_data hd (fun n => hv n r) (inp r) hρ (half_pos hε)
    have b := eventually_all.2 fun r => good r le_rfl (half_pos hε) 0 (mem_closedBall_self le_rfl)
    filter_upwards [a, b] with ⟨n, A⟩ a b
    refine ⟨fun r w hw => isUnit_iff_ne_zero.2 ((a r).1 w hw), fun r w hw w' hw' => ?_,
      fun r w₁ h₁ w₂ h₂ w₃ h₃ w₄ h₄ => ?_⟩
    · have g := (a r).2.1 w hw w' hw'
      have c := (b r).two
      simp only [mul_zero, Complex.zero_re, add_zero] at c
      rw [gramT_inverse d (v n r) n A (fun w => w)]
      have e : (time n+common d u n A : ℂ) = ((‖inverse d u 0 n A‖^2 : ℝ) : ℂ) := by simp only [common]; push_cast; ring
      have s : ‖((‖inverse d (v n r) 0 n A‖^2 : ℝ) : ℂ)-((‖inverse d u 0 n A‖^2 : ℝ) : ℂ)‖ ≤ ε/2 := by
        rw [← Complex.ofReal_sub, Complex.norm_real]; exact c
      rw [e]
      refine (le_of_eq (congrArg norm ?_)).trans ((norm_add_le _ _).trans ((add_le_add g s).trans_eq (add_halves ε)))
      ring
    · rw [quartT_inverse d (v n r) n A (fun w => w)]
      have h := (a r).2.2 ![w₁, w₂, w₃, w₄] fun i => by fin_cases i <;> assumption
      exact h.trans (half_le_self hε.le)
  refine ⟨trace_law hd hu, data, fun {ι _ _} r w => ?_⟩
  obtain ⟨ρ, hρ⟩ := (Set.finite_range fun q => ‖w q‖).bddAbove
  have hw (q) : w q ∈ closedBall (0:ℂ) (max ρ 0) :=
    mem_closedBall_zero_iff.2 ((hρ ⟨q, rfl⟩).trans (le_max_left _ _))
  have large : ∀ᶠ x in inProbability (tiltedLaw d time) atTop, 2*(2*max ρ 0+1) ≤ √(time x.1) := tendsto_index.eventually
    ((Real.tendsto_sqrt_atTop.comp time_large).eventually_ge_atTop (2*(2*max ρ 0+1)))
  filter_upwards [data (max ρ 0) 1 (le_max_right _ _) one_pos, trace_tight hd (u := fun _ => u) (fun _ => hu) (by norm_num : (0:ℝ) < 1/2),
    eventually_all.2 fun q => good r (le_max_right _ _) one_pos (w q) (hw q), large] with ⟨n, A⟩ D t g large
  refine ⟨fun q => D.unit r _ (hw q), fun q => by simpa using (g q).small, fun q q' => ?_⟩
  have a := D.gram r _ (hw q) _ (hw q')
  rw [gramT_inverse d (v n r) n A (fun w => w)] at a
  rw [gramT_inverse d (v n r) n A w]
  have b (z z' : ℂ) (h : ‖z‖ ≤ 1) (h' : z' ∈ closedBall (0:ℂ) (max ρ 0)) : ‖z*z'‖ ≤ max ρ 0 := by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) h).trans (mem_closedBall_zero_iff.1 h')
  have b1 := b (conj (v n r)) (w q) (by rw [Complex.norm_conj, hv]) (hw q)
  have b2 := b (v n r) (conj (w q')) (hv n r).le (by simpa using hw q')
  have p : ‖(common d u n A : ℂ)‖ ≤ 1/2*√(time n) := by rw [Complex.norm_real]; exact t
  have large : 2*(2*max ρ 0+1) ≤ √(time n) := large
  calc _ = ‖((inverse d (v n r) (w q) n A*(inverse d (v n r) (w q') n A)ᴴ).trace-
          (time n+common d u n A-conj (v n r)*w q-v n r*conj (w q')))+common d u n A-conj (v n r)*w q-v n r*conj (w q')‖ := by
        congr 1; ring
    _ ≤ 1+1/2*√(time n)+max ρ 0+max ρ 0 := by
        refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add a p)) b1)) b2)
    _ ≤ √(time n) := by linarith

end SparseEdge.Nearby
