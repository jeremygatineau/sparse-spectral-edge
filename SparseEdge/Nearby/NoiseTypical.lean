module

public import SparseEdge.Nearby.NoiseLaw

@[expose] public section


/-! # Regular samples are typical for shifts which share their noise

This is `Noise/Typical` for the law `shared`. All events concern one shift at a time, so their probabilities are those for
one matrix with its noise, and independence of the noises plays no role. -/
open MeasureTheory ProbabilityTheory Matrix Finset Function Filter Topology
open scoped Matrix.Norms.Frobenius ContDiff
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.Nearby.Shared
open Green SingularValues Resolvent MicroLaw MicroLaw.Drift MicroLaw.Replace

variable {Γ Λ : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype Λ] [DecidableEq Λ] {J : Λ → Type*} [∀ l, Fintype (J l)]
  [∀ l, DecidableEq (J l)] {η : ∀ l, J l → ℝ} (o : Λ → Γ) {n : ℕ}

/-- **The regular event is typical**, up to the events that the count at the larger width is large. Those are bounded
by `b` at each shift, for the law `noisy` with this shift. -/
theorem typical_of_trace {d α : ℝ} (hd : 1 < d) (hα : 0 < α) (he : ∀ l j, 0 < η l j) :
    ∃ c : ℕ → ℝ, Micro.Subpower c ∧ ∀ᶠ n in atTop, 0 ≤ c n ∧
    ∀ (a s : ℝ), 0 < a → 0 ≤ s → ∀ (z v : Λ → ℂ), (∀ l, ‖v l‖ = 1) →
    (∀ l, ‖z l-v l‖ ≤ 1/(n:ℝ)^α) → ∀ (Z : Γ → Noise) (k : ℕ) (u K R ξ ξ' b : ℝ), 0 < u →
    (∀ l j, diagLimit n a (η l j) (c n) K ≤ ξ) → diagLimit n a u (c n) R ≤ ξ' →
    (∀ l, noisy d a (fun _ => z l) Z n s ((wideBad Γ n u R).indicator fun _ => 1) ≤ b) →
    shared o d a z Z n s ((Low η K \ Regular η u ξ ξ' R).indicator fun _ => 1) ≤
      Fintype.card Λ*b+(Fintype.card (Σ l, J l)+(Fintype.card Λ : ℝ))*diagRisk n (c n) (a*√s) k := by
  obtain ⟨c, hc, h⟩ := noisy_diagonals hd hα
  refine ⟨c, hc, ?_⟩
  filter_upwards [h] with n hn
  refine ⟨hn.1, ?_⟩
  intro a s ha hs z v hv hz Z k u K R ξ ξ' b hu hξ hξ' wide
  let P := jointLaw d s Z n
  let Y := fun x : JointSample Γ Z n => spread o a z (draw d a (fun _ => 0) Z n s x.1 x.2)
  have Ye x l : (Y x).1 l = (draw d a (fun _ => z l) Z n s x.1 x.2).1 (o l) := spread_draw o d a s z Z x.1 x.2 l
  let B := fun l w => {x : JointSample Γ Z n | HighDiag ((a:ℂ) • (Y x).1 l) (a*w) n (c n)}
  let B' := fun l => {x : JointSample Γ Z n | R < reg u ((Y x).1 l)}
  have one (l : Λ) (w : ℝ) (hw : 0 < w) : P.real (B l w) ≤ diagRisk n (c n) (a*√s) k := by
    have m := diag_meas (Q := fun x : Sample n × Gauss n (Z (o l)) =>
        tiltedQ d s (z l) x.1+perturb (Z (o l)) (a*√s) x.2)
      (fun i j => ((measurable_of_finite fun A : Sample n => tiltedQ d s (z l) A i j).comp measurable_fst).add
        ((perturb_meas _ _ i j).comp measurable_snd)) (a*w) (c n)
    refine le_trans ?_ (hn.2 s hs (z l) (v l) (hv l) (hz l) _ (mul_pos ha hw) (Z (o l)) (a*√s) k)
    rw [← (slot_law (n := n) d s Z (o l)).measureReal_preimage m.nullMeasurableSet]
    refine measureReal_mono fun x hx => ?_
    change HighDiag ((a:ℂ) • (Y x).1 l) _ _ _ at hx
    rwa [Ye, draw_scale ha] at hx
  have two (l : Λ) : P.real (B' l) ≤ b := by
    refine le_trans ?_ (wide l)
    rw [noisy_event _ _ _ _ _ (wide_open hu R)]
    exact measureReal_mono fun x hx => ⟨o l, by rw [← Ye]; exact hx⟩
  let U := ⋃ i : (Σ l, J l) ⊕ Λ, B (i.elim Sigma.fst id) (i.elim (fun l => η l.1 l.2) fun _ => u)
  have bound : P.real U ≤ (Fintype.card (Σ l, J l)+(Fintype.card Λ : ℝ))*diagRisk n (c n) (a*√s) k := by
    refine (measureReal_iUnion_fintype_le _).trans ((sum_le_sum fun i _ => one _ _ ?_).trans_eq ?_)
    · rcases i with l | r
      exacts [he _ _, hu]
    · simp
  have bound' : P.real (⋃ l, B' l) ≤ Fintype.card Λ*b :=
    (measureReal_iUnion_fintype_le _).trans ((sum_le_sum fun l _ => two l).trans_eq (by simp))
  rw [shared_event _ _ _ _ _ _ ((low_open he K).sdiff (regular_closed he hu))]
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add bound' bound))
  rintro x ⟨low, bad⟩
  by_contra hbad
  have count (l : Λ) : reg u ((Y x).1 l) ≤ R := le_of_not_gt fun a => hbad (Or.inl (Set.mem_iUnion.2 ⟨l, a⟩))
  have good i : x ∉ B _ _ := fun h => hbad (Or.inr (Set.mem_iUnion.2 ⟨i, h⟩))
  refine bad ⟨fun l p => ?_, fun r p => ?_, count⟩
  · exact (scale_diag _ ha (he _ _) hn.1 (good (.inl l)) (low l).le p).trans (hξ _ _)
  · exact (scale_diag _ ha hu hn.1 (good (.inr r)) (count r) p).trans hξ'

end SparseEdge.Nearby.Shared
