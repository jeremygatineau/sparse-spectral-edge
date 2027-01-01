module

public import SparseEdge.Process.Shifts
public import SparseEdge.Rate.Replacement

@[expose] public section


/-! # Conditional comparison of general count tests

The conditioning variable is the retained bit array. The conditional kernel fills only its zeros.
The test can couple all observations, with several widths per shift. -/
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ContDiff
noncomputable section
namespace SparseEdge.MicroLaw.Rate
open Replace Replace.Decor Drift
open SingularValues hiding scale
open Closing hiding rate

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {J : Γ → Type*} [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)]
  {η : ∀ r, J r → ℝ} {f : ((Σ r, J r) → ℝ) → ℝ}

/-- Ignore the score coordinate. -/
def countsOnly (f : ((Σ r, J r) → ℝ) → ℝ) (x : Replace.Slot J → ℝ) := f fun l => x (.inl l)

omit [DecidableEq Γ] [∀ r, DecidableEq (J r)] in
lemma tame_countsOnly (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    ∃ L ρ, 0 ≤ ρ ∧ Tame (countsOnly f) L ρ := by
  have flat : Flat (countsOnly f) := (flat_compact hf hs).comp (ContinuousLinearMap.pi fun l =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Replace.Slot J => ℝ) (.inl l))
  choose C hC using flat.2
  obtain ⟨ρ, hρ⟩ := hs.isCompact.isBounded.exists_norm_le
  refine ⟨∑ k ∈ range 4, C k, |ρ|, abs_nonneg _, flat.1, fun k hk x => (hC k x).trans
    (single_le_sum (fun k _ => (norm_nonneg _).trans (hC k 0)) (mem_range.2 (by omega))), fun x l hl => ?_⟩
  by_contra ne
  apply hl.not_ge
  exact (le_abs_self _).trans ((norm_le_pi_norm (fun i => x (.inl i)) l).trans
    ((hρ _ (subset_tsupport f ne)).trans (le_abs_self ρ)))

/-- **Conditional comparison** for every smooth compactly supported joint test, with arbitrary
bounded offsets and any positive time sequence eventually bounded by n^(1/8). -/
theorem conditional_replacement {d : ℝ≥0} (hd : 1 < (d:ℝ)) {z : Γ → ℕ → ℂ} {o : Γ → ℕ → ℝ}
    {O : ℝ} (ho : ∀ r n, |o r n| ≤ O) (rad : ∀ᶠ n : ℕ in atTop, ∀ r, ‖z r n‖^2 = 1+o r n/√n)
    {α g : ℝ} {Z : Γ → Noise} (A : Apart z Z α g) (he : ∀ r j, 0 < η r j)
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) {T : ℕ → ℝ}
    (T0 : ∀ᶠ n in atTop, 0 < T n) (T8 : ∀ᶠ n : ℕ in atTop, T n ≤ (n:ℝ)^(1/8:ℝ)) :
    Tendsto (fun n => conditionalError d (scale n) (T n) (fun r => z r n) Z n η (countsOnly f))
      atTop (𝓝 0) := by
  obtain ⟨L, ρ, hρ, tame⟩ := tame_countsOnly hf hs
  obtain ⟨C, C0, rate⟩ := conditional_generator_rate hd ho rad A he hρ tame
    (by norm_num : (0:ℝ) < 1/1000) le_rfl
  refine squeeze_zero' (Eventually.of_forall fun n =>
    avg_nonneg (tilt d (T n) n).2.1 (tilt d (T n) n).2.2 fun _ => abs_nonneg _) ?_
    (show Tendsto (fun n : ℕ => C*(n:ℝ)^(-(1/16):ℝ)) atTop (𝓝 0) from by
      simpa using (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/16)).comp
        tendsto_natCast_atTop_atTop).const_mul C))
  filter_upwards [T0, T8, rate, eventually_gt_atTop 0] with n pos top estimate hn
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0:ℝ) < n := by linarith
  have h := (estimate (T n) pos top 1
    (Real.rpow_le_one_of_one_le_of_nonpos n1 (by norm_num)) le_rfl).1
  simp only [one_mul, one_pow, div_one, unitError] at h
  exact h.trans (mul_le_mul_of_nonneg_left (by scale [pos, top, n1]) C0)

open scoped ComplexConjugate

/-- Uniformize an eventual comparison by selecting one offending tuple at each bad size.
The pointwise restrictions apply separately at each size, so the diagonal is admissible. -/
lemma uniform_shifts {ι : Type*} (P Q : ℕ → (ι → ℂ) → Prop)
    (h : ∀ z : ι → ℕ → ℂ, (∀ n, P n (fun r => z r n)) → ∀ᶠ n in atTop, Q n (fun r => z r n)) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ι → ℕ → ℂ, (∀ m, P m (fun r => z r m)) → Q n (fun r => z r n) := by
  classical
  by_cases any : ∃ z : ι → ℕ → ℂ, ∀ n, P n (fun r => z r n)
  swap
  · exact Eventually.of_forall fun _ z hz => (any ⟨z,hz⟩).elim
  obtain ⟨z,hz⟩ := any
  have sel (n : ℕ) : ∃ x, P n x ∧ (Q n x → ∀ y, P n y → Q n y) := by
    by_cases a : ∀ y, P n y → Q n y
    · exact ⟨_,hz n, fun _ => a⟩
    push Not at a
    obtain ⟨y,p,q⟩ := a
    exact ⟨y,p,fun u => (q u).elim⟩
  choose x p q using sel
  exact (h (fun r n => x n r) p).mono fun n hn y hy => q n hn _ (hy n)

/-- Absorb any constant into half of the prescribed subpower loss. -/
lemma uniform_unitError {ζ : ℝ} (hζ : 0 < ζ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 0 < t →
      C/t^2*unitError n t ((n:ℝ)^(ζ/2)) ≤ 1/t^2*unitError n t ((n:ℝ)^ζ) := by
  filter_upwards [eventually_ge_atTop 1,
    ((tendsto_rpow_atTop (half_pos hζ)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C] with n hn h t ht
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0:ℝ) < n := by linarith
  have w : 1 ≤ (n:ℝ)^(ζ/2) := Real.one_le_rpow n1 (by positivity)
  have c : C ≤ ((n:ℝ)^(ζ/2))^47 := le_trans h (le_self_pow₀ w (by decide))
  unfold unitError
  rw [show (n:ℝ)^ζ = (n:ℝ)^(ζ/2)*(n:ℝ)^(ζ/2) by rw [← Real.rpow_add n0,add_halves]]
  calc _ ≤ ((n:ℝ)^(ζ/2))^47/t^2*(((n:ℝ)^(ζ/2))^47/t^3*(n:ℝ)^(-(1/4):ℝ)) := by gcongr
    _ = _ := by rw [mul_pow]; ring

/-- The two bounds for the generator and filling at one tuple of shifts. -/
def GeneratorEstimate (d ζ : ℝ) (Z : Γ → Noise) (η : ∀ r, J r → ℝ)
    (F : (Replace.Slot J → ℝ) → ℝ) (n : ℕ) (x : Γ → ℂ) : Prop :=
    ∀ T : ℝ, 0 < T → T ≤ (n:ℝ)^(1/8:ℝ) → ∀ t, (n:ℝ)^(-(1/64):ℝ) ≤ t → t ≤ 1 →
      let E := 1/t^2*unitError n t ((n:ℝ)^ζ)
      let u := noisyMean d (scale n) x Z n (fun r j => t*η r j) F
      conditionalError d (scale n) T x Z n (fun r j => t*η r j) F ≤ T*E ∧
      ∀ s ∈ Set.Icc 0 T, ∃ V : (Fin n × Fin n → Bool) → ℝ,
        (∀ B, HasDerivWithinAt (fun a => u a B) (V B) (Set.Ici 0) s) ∧
        avg (tilt d s n) (fun B => |V B - ((tilt d s n : ℝ)*(1-tilt d s n)/√n) *
          ∑ k, across (u s) k B|) ≤ E

/-- A single cutoff for all offset sequences bounded by O, with separation g from size N. -/
theorem uniform_conditional_generator {d : ℝ≥0} (hd : 1 < (d:ℝ)) (Z : Γ → Noise) (O : ℝ)
    (N : ℕ) {g : ℝ} (hg : 0 < g) (he : ∀ r j, 0 < η r j)
    {F : (Replace.Slot J → ℝ) → ℝ} {L ρ : ℝ} (hρ : 0 ≤ ρ) (tame : Tame F L ρ)
    {ζ : ℝ} (ζ0 : 0 < ζ) (ζ1 : ζ ≤ 1/1000) :
    ∀ᶠ n : ℕ in atTop, ∀ z : Γ → ℕ → ℂ, (∀ m, (∀ r, |offset z r m| ≤ O) ∧
      (N ≤ m → (∀ r l, r ≠ l → g ≤ ‖z r m*z l m-1‖ ∧ g ≤ ‖conj (z r m)*z l m-1‖) ∧
        ∀ r, Z r = realNoise ∨ Z r = complexNoise ∧ g ≤ ‖z r m^2-1‖)) →
    GeneratorEstimate d ζ Z η F n (fun r => z r n) := by
  refine uniform_shifts (fun m x => (∀ r, |√m*(‖x r‖^2-1)| ≤ O) ∧
      (N ≤ m → (∀ r l, r ≠ l → g ≤ ‖x r*x l-1‖ ∧ g ≤ ‖conj (x r)*x l-1‖) ∧
      ∀ r, Z r = realNoise ∨ Z r = complexNoise ∧ g ≤ ‖x r^2-1‖)) (GeneratorEstimate d ζ Z η F) ?_
  intro z p
  have ho : ∀ r n, |offset z r n| ≤ O := fun r n => (p n).1 r
  have rad := radial_eq z
  have A : Apart z Z (1/4) g := by
    refine ⟨by norm_num,hg,?_,(eventually_ge_atTop N).mono fun n hn => ((p n).2 hn).1,fun r => ?_⟩
    · filter_upwards [Signed.radial_near ho rad] with n h r
      exact ⟨_,Signed.unit_dir _,by simpa [Real.rpow_neg (Nat.cast_nonneg _), one_div] using h r⟩
    · by_cases k : Z r = realNoise
      · exact .inl k
      · exact .inr ⟨((((p N).2 le_rfl).2 r).resolve_left k).1,
          (eventually_ge_atTop N).mono fun n hn => ((((p n).2 hn).2 r).resolve_left k).2⟩
  obtain ⟨C,_,H⟩ := conditional_generator_rate hd ho rad A he hρ tame (half_pos ζ0) (by linarith)
  filter_upwards [H,uniform_unitError ζ0 C,eventually_gt_atTop 0] with n h b hn T hT hi t ht t1
  have a := b t ((by positivity : 0 < (n:ℝ)^(-(1/64):ℝ)).trans_le ht)
  obtain ⟨u,v⟩ := h T hT hi t ht t1
  refine ⟨u.trans (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left a hT.le), fun s hs => ?_⟩
  obtain ⟨W,der,bd⟩ := v s hs
  exact ⟨W,der,bd.trans a⟩

end SparseEdge.MicroLaw.Rate
