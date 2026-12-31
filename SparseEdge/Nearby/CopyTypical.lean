module

public import SparseEdge.Nearby.CopyRow
public import SparseEdge.Rate.Replacement

@[expose] public section


/-! # Regularity and correlation for arbitrary unit projections of the shared Gaussian coordinates -/
open MeasureTheory ProbabilityTheory Matrix Finset Function Filter Topology
open scoped Matrix.Norms.Frobenius ContDiff NNReal ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.Nearby.Shared.Copies
open Green SingularValues Resolvent MicroLaw MicroLaw.Drift MicroLaw.Replace MicroLaw.Replace.Decor MicroLaw.Closing MicroLaw.Rate

variable {Γ Λ : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype Λ] [DecidableEq Λ] {J : Λ → Type*} [∀ l, Fintype (J l)]
  [∀ l, DecidableEq (J l)] {η : ∀ l, J l → ℝ} (o : Λ → Γ) {n : ℕ}

/-- Only one-dimensional marginals of the noise enter the diagonal estimates. -/
theorem typical {d : ℝ≥0} {α : ℝ} (hd : 1 < (d:ℝ)) (hα : 0 < α) :
    ∃ c : ℕ → ℝ, Micro.Subpower c ∧ ∀ᶠ n in atTop, 0 ≤ c n ∧
    ∀ (η : ∀ l, J l → ℝ), (∀ l j, 0 < η l j) → ∀ (a s : ℝ), 0 < a → 0 ≤ s → ∀ (z v : Λ → ℂ),
    (∀ l, ‖v l‖ = 1) → (∀ l, ‖z l-v l‖ ≤ 1/(n:ℝ)^α) → ∀ (Z : Γ → Noise) (P : Profile Λ)
    (k : ℕ) (u K R ξ ξ' b : ℝ), 0 < u →
    (∀ l j, diagLimit n a (η l j) (c n) K ≤ ξ) → diagLimit n a u (c n) R ≤ ξ' →
    (∀ l (N : Noise), ((bernoulliMatrix n (tilt d s n)).prod (std _)).real
      {x : Sample n × Gauss n N | R < reg (a*u) (tiltedQ d s (z l) x.1+perturb N (a*√s) x.2)} ≤ b) →
    mean o Z P d a s z n ((Low η K \ Regular η u ξ ξ' R).indicator fun _ => 1) ≤
      Fintype.card Λ*b+(Fintype.card (Σ l, J l)+(Fintype.card Λ : ℝ))*diagRisk n (c n) (a*√s) k := by
  obtain ⟨c, hc, h⟩ := noisy_diagonals hd hα
  refine ⟨c, hc, ?_⟩
  filter_upwards [h] with n hn
  refine ⟨hn.1, ?_⟩
  intro η he a s ha hs z v hv hz Z M k u K R ξ ξ' b hu hξ hξ' wide
  let P := jointLaw d s (ref Λ Z) n
  let Y := fun x : JointSample Γ (ref Λ Z) n => matrices o Z M d a s z n x.1 x.2
  have Ye x l : (Y x).1 l = (draw d a (fun _ => z l) (field Z M l) n s x.1 x.2).1 (o l) := rfl
  let B := fun l w => {x : JointSample Γ (ref Λ Z) n | HighDiag ((a:ℂ) • (Y x).1 l) (a*w) n (c n)}
  let B' := fun l => {x : JointSample Γ (ref Λ Z) n | R < reg u ((Y x).1 l)}
  have one (l : Λ) (w : ℝ) (hw : 0 < w) : P.real (B l w) ≤ diagRisk n (c n) (a*√s) k := by
    have m := diag_meas (Q := fun x : Sample n × Gauss n (field Z M l (o l)) =>
        tiltedQ d s (z l) x.1+perturb (field Z M l (o l)) (a*√s) x.2)
      (fun i j => ((measurable_of_finite fun A : Sample n => tiltedQ d s (z l) A i j).comp measurable_fst).add
        ((perturb_meas _ _ i j).comp measurable_snd)) (a*w) (c n)
    refine le_trans ?_ (hn.2 s hs (z l) (v l) (hv l) (hz l) _ (mul_pos ha hw) (field Z M l (o l)) (a*√s) k)
    rw [← (slot_law (n := n) d s (field Z M l) (o l)).measureReal_preimage m.nullMeasurableSet]
    refine measureReal_mono fun x hx => ?_
    change HighDiag ((a:ℂ) • (Y x).1 l) _ _ _ at hx
    erw [Ye, draw_scale ha d s (fun _ => z l) (field Z M l) (o l) x] at hx
    exact hx
  have two (l : Λ) : P.real (B' l) ≤ b := by
    refine le_trans ?_ (wide l (field Z M l (o l)))
    rw [← (slot_law (n := n) d s (field Z M l) (o l)).measureReal_preimage
      (noisy_above _ _ _ _ _ _).nullMeasurableSet]
    refine measureReal_mono fun x hx => ?_
    have eq := (scale_res hu ((Y x).1 l) ha).2
    erw [Ye, draw_scale ha d s (fun _ => z l) (field Z M l) (o l) x] at eq
    exact lt_of_lt_of_eq hx eq.symm
  let U := ⋃ i : (Σ l, J l) ⊕ Λ, B (i.elim Sigma.fst id) (i.elim (fun l => η l.1 l.2) fun _ => u)
  have bound : P.real U ≤ (Fintype.card (Σ l, J l)+(Fintype.card Λ : ℝ))*diagRisk n (c n) (a*√s) k := by
    refine (measureReal_iUnion_fintype_le _).trans ((sum_le_sum fun i _ => one _ _ ?_).trans_eq ?_)
    · rcases i with l | r
      exacts [he _ _, hu]
    · simp
  have bound' : P.real (⋃ l, B' l) ≤ Fintype.card Λ*b :=
    (measureReal_iUnion_fintype_le _).trans ((sum_le_sum fun l _ => two l).trans_eq (by simp))
  rw [mean_event _ _ _ _ _ _ _ ((low_open he K).sdiff (regular_closed he hu))]
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add bound' bound))
  rintro x ⟨low, bad⟩
  by_contra hbad
  have count (l : Λ) : reg u ((Y x).1 l) ≤ R := le_of_not_gt fun a => hbad (Or.inl (Set.mem_iUnion.2 ⟨l, a⟩))
  have good i : x ∉ B _ _ := fun h => hbad (Or.inr (Set.mem_iUnion.2 ⟨i, h⟩))
  refine bad ⟨fun l p => ?_, fun r p => ?_, count⟩
  · exact (scale_diag _ ha (he _ _) hn.1 (good (.inl l)) (low l).le p).trans (hξ _ _)
  · exact (scale_diag _ ha hu hn.1 (good (.inr r)) (count r) p).trans hξ'

/-- **The weighted correlation at the widths tη.** -/
theorem correlation_rate {d : ℝ} (hd : 1 < d) (he : ∀ r j, 0 < η r j) {z : Λ → ℕ → ℂ} {Z : Γ → Noise} {α g : ℝ}
    (A : Shared.Apart o z Z α g) : ∃ D : ℕ → ℝ, Micro.Subpower D ∧ (∀ n, 0 ≤ D n) ∧ ∀ᶠ n : ℕ in atTop, ∀ t,
    (n:ℝ)^(-(1/64):ℝ) ≤ t → t ≤ 1 → ∀ s ∈ Set.Icc 0 ((n:ℝ)^(1/8:ℝ)), ∀ P : Profile Λ,
      mean o Z P d (((n:ℝ)^(-(1/4):ℝ))^3) s (fun r => z r n) n (Shared.skew o (fun r j => t*η r j) Z) ≤
        (Fintype.card (Σ r, J r))^2*(2*(D n^47/t^3*(n:ℝ)^(-(1/4):ℝ))) := by
  have sd : 0 < √d-1 := sub_pos.2 (Real.lt_sqrt_of_sq_lt (by linarith))
  obtain ⟨c, hc, hb⟩ := noisy_diagonals hd A.pos
  obtain ⟨D, sD, D1, hD⟩ := exists_large hd A.gap hc (hb.mono fun n h => h.1)
    (H := fun l : Σ r, J r => η l.1 l.2) fun l => he l.1 l.2
  refine ⟨D, sD, fun n => by linarith [D1 n], ?_⟩
  filter_upwards [hb, hD, (Micro.sp_const 1 α A.pos).eventually_le_const (half_pos sd), A.circle, A.pair, A.kind,
    eventually_gt_atTop 0, subpower_small sD (by norm_num : (0:ℝ) < 1/64)]
    with n hb ⟨L, W⟩ near hz hp hk hn Dx t t0 t1 s hs P
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0:ℝ) < n := by linarith
  have tp : 0 < t := (by positivity : 0 < (n:ℝ)^(-(1/64):ℝ)).trans_le t0
  have D0 : 0 < D n := by linarith [D1 n]
  have narrow : D n^9*(n:ℝ)^(-(1/4):ℝ)*(1/t) ≤ 1 := by scale [n1, Dx, t0, D0]
  have W' (l : Σ r, J r) : t*η l.1 l.2*(1/t) ≤ D n ∧ 1 ≤ D n*(1/t)*(t*η l.1 l.2) := by
    exact ⟨le_trans (le_of_eq (by field_simp)) (W l).1, (W l).2.trans_eq (by field_simp)⟩
  have sν : s*(n:ℝ)^(-(1/4):ℝ) ≤ 1 := by
    calc _ ≤ (n:ℝ)^(1/8:ℝ)*(n:ℝ)^(-(1/4):ℝ) := by have := hs.2; gcongr
      _ ≤ 1 := by scale [n1]
  choose v hv hzv using hz
  rw [show D n^47/t^3 = D n^47*(1/t)^3 by rw [div_pow,one_pow]; ring]
  refine corr_finite o (η := fun r j => t*η r j) L ((one_le_div tp).2 t1) narrow P (fun r j => mul_pos tp (he r j)) W' hs.1 sν (fun r => ?_)
    (fun l => ?_) hp hk
  · have t := norm_le_insert' (z r n) (v r)
    have := hzv r
    rw [hv] at t; linarith
  · exact diagonal_of_noisy L hs.1 sν (hb.2 s hs.1 (z l.1 n) (v l.1) (hv _) (hzv _) _
      (mul_pos (pow_pos L.hν 3) (mul_pos tp (he _ _))) (field Z P l.1 (o l.1)) (_*√s) 7)

end SparseEdge.Nearby.Shared.Copies
