module

public import SparseEdge.Prediction.MixedCompare

@[expose] public section


/-! # Ginibre matrices of two sizes with given correlations

For copies with the correlations C_ij at the size k and C'_ij at the size m ≥ k the means `canonicalMixed` differ by at
most C(b + k^(-δ)), if b bounds all |√k(1-C_ij) - √m(1-C'_ij)| and all |w_q - w'_q|, and √k(1-C_ij), √m(1-C'_ij) ≤
k^(1/4)/8 (`mixed_canonical_close`). The constants depend only on the test, the widths and a bound of the points.

For k ≤ m ≤ k² this is `mixed_times` (`mixed_step`). For larger m one squares the size repeatedly and keeps all
√m(1-C_ij) fixed. At the size l the correlations 1 - √k(1-C_ij)/√l belong to the rows `closer (√k/√l) a`. The errors
k^(-δ), k^(-2δ), ... are summable (`mixed_far`). For real noise the conjugate points are added to the list. -/
open MeasureTheory Filter Topology Matrix
open scoped ContDiff ComplexConjugate
noncomputable section
namespace SparseEdge.Prediction
open Pencil Ginibre Resolvent
open MicroLaw (Noise complexNoise realNoise)

variable {ι I : Type} [Fintype ι] [Fintype I] [DecidableEq I] {N : Noise} {t : ℝ} {σ : I → I} {κ : I → ℝ}

/-- The comparison for the sizes k ≤ m ≤ k². -/
private lemma mixed_step [DecidableEq ι] (hN : Symmetry N t σ κ) (hκ : ∀ q, 0 < κ q) {F : (ι × I → ℝ) → ℝ}
    (hF : ContDiff ℝ ∞ F) (hs : HasCompactSupport F) {r : ℝ} (hr : 0 ≤ r) : ∃ C δ : ℝ, ∃ S : ℕ, 0 ≤ C ∧ 0 < δ ∧ 2 ≤ S ∧
      ∀ (K K' : Type) [Fintype K] [Fintype K'] (k m : ℕ) (a : ι → K → ℝ) (a' : ι → K' → ℝ) (b : ℝ) (w w' : I → ℂ),
      S ≤ k → k ≤ m → m ≤ k^2 → (∀ i, rowCorr a i i = 1) → (∀ i, rowCorr a' i i = 1) → 0 ≤ b →
      (∀ q, ‖w q‖ ≤ r) → (∀ q, ‖w' q‖ ≤ r) → (t ≠ 0 → ∀ q, w (σ q) = conj (w q)) →
      (t ≠ 0 → ∀ q, w' (σ q) = conj (w' q)) → (∀ i j, √(k:ℝ)*(1-rowCorr a i j) ≤ √√(k:ℝ)/8) →
      (∀ i j, √(m:ℝ)*(1-rowCorr a' i j) ≤ √√(m:ℝ)/8) →
      (∀ i j, |√(k:ℝ)*(1-rowCorr a i j)-√(m:ℝ)*(1-rowCorr a' i j)| ≤ b) → (∀ q, ‖w q-w' q‖ ≤ b) →
      |canonicalMixed N κ F k a w-canonicalMixed N κ F m a' w'| ≤ C*(b+(k:ℝ)^(-δ)) := by
  obtain ⟨C, δ, C0, d0, main⟩ := mixed_times hN hκ hF hs
  obtain ⟨D, S₀, D1, S1, data⟩ := slope_room (I := I) hr
  have root : Tendsto (fun m : ℕ => √(m:ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨S, hS⟩ := eventually_atTop.1 (root.eventually_ge_atTop S₀)
  refine ⟨C*(3*D+2*r+3), min δ 1/2, max S 2, by positivity, by positivity, le_max_right _ _,
    fun K K' _ _ k m a a' b w w' hk le sq h1 h1' b0 hw hw' l l' s s' d dw => ?_⟩
  have k2 := (le_max_right S 2).trans hk
  have hk := (le_max_left S 2).trans hk
  have T1 : 1 ≤ √(k:ℝ) := S1.trans (hS k hk)
  obtain ⟨g, u, B, room⟩ := data k _ w (hS k hk) (by simp) hw
  obtain ⟨g', u', B', room'⟩ := data m _ w' (hS m (hk.trans le)) (by simp) hw'
  have TT : √(k:ℝ) ≤ √(m:ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast le)
  have T2 : √(m:ℝ) ≤ √(k:ℝ)^2 := by
    rw [Real.sq_sqrt (Nat.cast_nonneg k)]
    exact Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg k, by exact_mod_cast sq⟩
  have er : (k:ℝ)^(-(min δ 1/2)) = √(k:ℝ)^(-min δ 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg k)]; congr 1; ring
  have R : RowRoom √(k:ℝ) (3/4) a (slopeLevels 1 √(k:ℝ) 0 k w) :=
    ⟨room _ le_rfl, h1, fun i j => (s i j).trans (by gcongr; norm_num)⟩
  have R' : RowRoom √(m:ℝ) (1/4) a' (slopeLevels 1 √(m:ℝ) 0 m w') :=
    ⟨room' _ (by norm_num), h1',
      fun i j => (s' i j).trans (by gcongr; norm_num)⟩
  rw [canonicalMixed_eq N κ F (by omega), canonicalMixed_eq N κ F (by omega), er]
  have cl (n : ℕ) {w : I → ℂ} (h : t ≠ 0 → ∀ q, w (σ q) = conj (w q)) : Closed t σ (slopeLevels 1 √(n:ℝ) 0 n w) :=
    fun ht q => slope_conj (map_one _) _ _ _ (h ht q)
  have L := cl k l
  have L' := cl m l'
  set T := √(k:ℝ)
  set T' := √(m:ℝ)
  have T0 : 0 < T := by linarith
  have grow : D/T' ≤ D/T := by gcongr
  have DT : 0 ≤ D/T := by positivity
  refine (main K K' k m _ _ a a' T T' (2*b+2*(D/T)) (D+2*r) L L' T1 TT T2 (by positivity) (by positivity) R R'
    (fun i j => (d i j).trans (by linarith)) B B' (fun q q' => ?_) (fun _ _ _ _ => (u _ _ _ _).trans (by linarith))
    fun _ _ _ _ => (u' _ _ _ _).trans (by linarith)).trans ?_
  · have e (x y : ℂ) : (x-T)-(y-T') = (x-(T-w q-conj (w q')))-(y-(T'-w' q-conj (w' q')))-(w q-w' q)
        -conj (w q'-w' q') := by rw [map_sub]; ring
    rw [e]
    have := norm_sub_le_of_le (norm_sub_le_of_le (norm_sub_le_of_le (g q q') ((g' q q').trans grow)) (dw q))
      ((RCLike.norm_conj (w q'-w' q')).trans_le (dw q'))
    linarith
  · have p₁ : T^(-δ) ≤ T^(-min δ 1) := Real.rpow_le_rpow_of_exponent_le T1 (neg_le_neg (min_le_left _ _))
    have p₂ : 1/T ≤ T^(-min δ 1) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le T1 (neg_le_neg (min_le_right _ _))
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ C0
    have q₁ := mul_le_mul_of_nonneg_left p₁ (by linarith : 0 ≤ 1+(D+2*r))
    have q₂ := mul_le_mul_of_nonneg_left p₂ (by linarith : 0 ≤ D)
    rw [mul_one_div] at q₂
    have x0 : 0 ≤ T^(-min δ 1) := by positivity
    nlinarith [mul_nonneg hr b0, mul_nonneg (by linarith : 0 ≤ D) b0]

omit [Fintype ι] in
/-- The rows at the size m with the same numbers √k(1-C_ij) as the rows a at the size k ≤ m. -/
lemma closer_size {K : Type} [Fintype K] {k m : ℕ} (k0 : 0 < k) (le : k ≤ m) (a : ι → K → ℝ) (i j : ι) :
    √(m:ℝ)*(1-rowCorr (closer (√(k:ℝ)/√(m:ℝ)) a) i j) = √(k:ℝ)*(1-rowCorr a i j) := by
  have m0 : 0 < √(m:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast k0.trans_le le)
  rw [closer_corr (by positivity) ((div_le_one m0).2 (Real.sqrt_le_sqrt (by exact_mod_cast le)))]
  field_simp; ring

omit [Fintype ι] in
/-- The comparison for two sizes k ≤ m with the same points and the same numbers √k(1-C_ij) = √m(1-C'_ij). -/
private lemma mixed_far {f : ∀ (K : Type) [Fintype K], ℕ → (ι → K → ℝ) → ℝ} {C δ : ℝ} {S : ℕ} (C0 : 0 ≤ C) (hS : 2 ≤ S)
    (step : ∀ (K K' : Type) [Fintype K] [Fintype K'] (k m : ℕ) (a : ι → K → ℝ) (a' : ι → K' → ℝ), S ≤ k → k ≤ m →
      m ≤ k^2 → (∀ i, rowCorr a i i = 1) → (∀ i j, √(k:ℝ)*(1-rowCorr a i j) ≤ √√(k:ℝ)/8) →
      (∀ i j, √(m:ℝ)*(1-rowCorr a' i j) = √(k:ℝ)*(1-rowCorr a i j)) → |f K k a-f K' m a'| ≤ C*(k:ℝ)^(-δ))
    (half : ∀ k : ℕ, S ≤ k → (k:ℝ)^(-δ) ≤ 1/2) : ∀ (d : ℕ) (K K' : Type) [Fintype K] [Fintype K'] (k m : ℕ)
      (a : ι → K → ℝ) (a' : ι → K' → ℝ), m-k ≤ d → S ≤ k → k ≤ m → (∀ i, rowCorr a i i = 1) →
      (∀ i j, √(k:ℝ)*(1-rowCorr a i j) ≤ √√(k:ℝ)/8) →
      (∀ i j, √(m:ℝ)*(1-rowCorr a' i j) = √(k:ℝ)*(1-rowCorr a i j)) → |f K k a-f K' m a'| ≤ 2*C*(k:ℝ)^(-δ) := by
  intro d
  induction d with
  | zero =>
    intro K K' _ _ k m a a' h0 hk le h s e
    have p0 : 0 ≤ (k:ℝ)^(-δ) := by positivity
    refine (step K K' k m a a' hk le (by obtain rfl : m = k := by omega
                                         nlinarith) h s e).trans ?_
    nlinarith [mul_nonneg C0 p0]
  | succ d ih =>
    intro K K' _ _ k m a a' dm hk le h s e
    have p0 : 0 ≤ (k:ℝ)^(-δ) := by positivity
    rcases le_total m (k^2) with sq | sq
    · refine (step K K' k m a a' hk le sq h s e).trans ?_
      nlinarith [mul_nonneg C0 p0]
    have big : k+1 ≤ k^2 := by nlinarith
    have up : √(k:ℝ) ≤ √((k^2 : ℕ):ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast (by omega : k ≤ k^2))
    have q0 : 0 < √((k^2 : ℕ):ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < k^2))
    let b := closer (√(k:ℝ)/√((k^2 : ℕ):ℝ)) a
    have e' := closer_size (by omega) (by omega : k ≤ k^2) a
    have one := step K (Option K) k (k^2) a b hk (by omega) le_rfl h s e'
    have two := ih (Option K) K' (k^2) m b a' (by omega) (by omega) sq
      (fun i => by rw [closer_corr (by positivity) ((div_le_one q0).2 up), h]; ring)
      (fun i j => (e' i j).trans_le ((s i j).trans (by gcongr))) fun i j => (e i j).trans (e' i j).symm
    have p : ((k^2 : ℕ):ℝ)^(-δ) = (k:ℝ)^(-δ)*(k:ℝ)^(-δ) := by
      push_cast; rw [pow_two, Real.mul_rpow (by positivity) (by positivity)]
    rw [p] at two
    have := mul_le_mul_of_nonneg_left (half k hk) (mul_nonneg C0 p0)
    have t := abs_sub_le (f K k a) (f (Option K) (k^2) b) (f K' m a')
    linarith

/-- The comparison for lists that are closed under conjugation. -/
private lemma mixed_canonical_closed (hN : Symmetry N t σ κ) (hκ : ∀ q, 0 < κ q) {F : (ι × I → ℝ) → ℝ}
    (hF : ContDiff ℝ ∞ F) (hs : HasCompactSupport F) {r : ℝ} (hr : 0 ≤ r) : ∃ C δ : ℝ, ∃ S : ℕ, 0 ≤ C ∧ 0 < δ ∧
      ∀ (K K' : Type) [Fintype K] [Fintype K'] (k m : ℕ) (a : ι → K → ℝ) (a' : ι → K' → ℝ) (b : ℝ) (w w' : I → ℂ),
      S ≤ k → k ≤ m → (∀ i, rowCorr a i i = 1) → (∀ i, rowCorr a' i i = 1) → 0 ≤ b →
      (∀ q, ‖w q‖ ≤ r) → (∀ q, ‖w' q‖ ≤ r) → (t ≠ 0 → ∀ q, w (σ q) = conj (w q)) →
      (t ≠ 0 → ∀ q, w' (σ q) = conj (w' q)) → (∀ i j, √(k:ℝ)*(1-rowCorr a i j) ≤ √√(k:ℝ)/8) →
      (∀ i j, √(m:ℝ)*(1-rowCorr a' i j) ≤ √√(k:ℝ)/8) →
      (∀ i j, |√(k:ℝ)*(1-rowCorr a i j)-√(m:ℝ)*(1-rowCorr a' i j)| ≤ b) → (∀ q, ‖w q-w' q‖ ≤ b) →
      |canonicalMixed N κ F k a w-canonicalMixed N κ F m a' w'| ≤ C*(b+(k:ℝ)^(-δ)) := by
  classical
  obtain ⟨C, δ, S, C0, d0, S2, step⟩ := mixed_step hN hκ hF hs hr
  have lim : Tendsto (fun m : ℕ => (m:ℝ)^(-δ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop d0).comp tendsto_natCast_atTop_atTop
  obtain ⟨S', hS'⟩ := eventually_atTop.1 (lim.eventually_le_const (show (0:ℝ) < 1/2 by norm_num))
  refine ⟨3*C, δ, max S S', by positivity, d0,
    fun K K' _ _ k m a a' b w w' hk le h1 h1' b0 hw hw' l l' s s' d dw => ?_⟩
  have k1 := (le_max_left S S').trans hk
  have k0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have km : (k:ℝ) ≤ m := by exact_mod_cast le
  have m0 : 0 < √(m:ℝ) := Real.sqrt_pos.2 (k0.trans_le km)
  -- the correlations of a at the size m
  let c := closer (√(k:ℝ)/√(m:ℝ)) a
  have e := closer_size (by omega) le a
  have hc (i) : rowCorr c i i = 1 := by
    rw [closer_corr (by positivity) ((div_le_one m0).2 (Real.sqrt_le_sqrt km)), h1]; ring
  have one := mixed_far (f := fun K _ k a => canonicalMixed N κ F k a w) (S := max S S') C0 (S2.trans (le_max_left _ _))
    (fun K K' _ _ k m a a' hk le sq h s e => by
      have k0 : 0 < k := by omega
      have mp : 0 < √(m:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast k0.trans_le le)
      have up : √√(k:ℝ) ≤ √√(m:ℝ) := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (by exact_mod_cast le))
      have := step K K' k m a a' 0 w w ((le_max_left _ _).trans hk) le sq h
        (fun i => by
          have := e i i
          rw [h, sub_self, mul_zero, mul_eq_zero] at this
          linarith [this.resolve_left mp.ne']) le_rfl hw hw l l s
        (fun i j => (e i j).trans_le ((s i j).trans (by linarith))) (fun i j => by simp [e]) (by simp)
      rwa [zero_add] at this)
    (fun k hk => hS' k ((le_max_right _ _).trans hk)) _ K (Option K) k m a c le_rfl hk le h1 s e
  have up : √√(k:ℝ) ≤ √√(m:ℝ) := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt km)
  have two := step (Option K) K' m m c a' b w w' (k1.trans le) le_rfl (by nlinarith) hc h1' b0 hw hw' l l'
    (fun i j => (e i j).trans_le ((s i j).trans (by linarith))) (fun i j => (s' i j).trans (by linarith))
    (fun i j => by rw [e]; exact d i j) dw
  have p : (m:ℝ)^(-δ) ≤ (k:ℝ)^(-δ) := Real.rpow_le_rpow_of_nonpos k0 km (by linarith)
  have := abs_sub_le (canonicalMixed N κ F k a w) (canonicalMixed N κ F m c w) (canonicalMixed N κ F m a' w')
  nlinarith [mul_nonneg C0 b0, mul_le_mul_of_nonneg_left p C0]

/-! ### Real noise -/

omit [DecidableEq I] in
/-- A test of a longer list which depends on the added counts only through a cutoff. -/
lemma exists_double {F : (ι × I → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) (hs : HasCompactSupport F) :
    ∃ G : (ι × (I ⊕ I) → ℝ) → ℝ, ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧
      ∀ x y, (∀ q, x (q.1, .inl q.2) = y q) → (∀ q, x (q.1, .inr q.2) = y q) → G x = F y := by
  obtain ⟨R, hR⟩ := hs.isBounded.subset_ball (0 : ι × I → ℝ)
  obtain ⟨χ, sχ, -, cχ, eχ⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) Metric.isOpen_ball
    (isClosed_tsupport F) hR
  have kχ : HasCompactSupport χ := Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport χ)
    (by rw [tsupport, cχ]; exact Metric.isBounded_ball.closure)
  let A (x : ι × (I ⊕ I) → ℝ) (q : ι × I) : ℝ := x (q.1, .inl q.2)
  let B (x : ι × (I ⊕ I) → ℝ) (q : ι × I) : ℝ := x (q.1, .inr q.2)
  let J (p : (ι × I → ℝ) × (ι × I → ℝ)) (q : ι × (I ⊕ I)) : ℝ := q.2.elim (fun i => p.1 (q.1, i)) fun i => p.2 (q.1, i)
  have sA : ContDiff ℝ ∞ A := by unfold A; fun_prop
  have sB : ContDiff ℝ ∞ B := by unfold B; fun_prop
  have cJ : Continuous J := continuous_pi fun ⟨i, q⟩ => by
    rcases q with q | q
    · exact (continuous_apply (i, q)).comp continuous_fst
    · exact (continuous_apply (i, q)).comp continuous_snd
  refine ⟨fun x => F (A x)*χ (B x), (hF.comp sA).mul (sχ.comp sB), ?_, fun x y a b => ?_⟩
  · refine .of_support_subset_isCompact ((hs.isCompact.prod kχ.isCompact).image cJ) fun x hx => ?_
    refine ⟨(A x, B x), ⟨subset_tsupport _ (left_ne_zero_of_mul hx), subset_tsupport _ (right_ne_zero_of_mul hx)⟩, ?_⟩
    funext ⟨i, q⟩
    rcases q with q | q <;> rfl
  · have a : A x = y := funext a
    have b : B x = y := funext b
    simp only [a, b]
    by_cases h : y ∈ tsupport F
    · rw [(eχ y).1 h, mul_one]
    · rw [image_eq_zero_of_notMem_tsupport h, zero_mul]

omit [Fintype ι] [Fintype I] [DecidableEq I] in
/-- For real noise the conjugate matrices can be added to the list. -/
lemma mixedMean_double {F : (ι × I → ℝ) → ℝ} {G : (ι × (I ⊕ I) → ℝ) → ℝ}
    (h : ∀ x y, (∀ q, x (q.1, .inl q.2) = y q) → (∀ q, x (q.1, .inr q.2) = y q) → G x = F y) (T : ℝ)
    {K : Type} [Fintype K] (a : ι → K → ℝ) {n : ℕ} {Δ : I ⊕ I → Matrix (Fin n) (Fin n) ℂ}
    (hΔ : ∀ q, Δ (.inr q) = (Δ (.inl q)).map conj) :
    mixedMean realNoise (Sum.elim κ κ) G T a Δ = mixedMean realNoise κ F T a fun q => Δ (.inl q) := by
  refine integral_congr_ae (.of_forall fun g => h _ _ (fun _ => rfl) fun q => ?_)
  have e : Δ (.inr q.2)+√T • realNoise.mat (mixed a q.1 g) =
      (Δ (.inl q.2)+√T • realNoise.mat (mixed a q.1 g)).map conj := by
    rw [hΔ]; ext i j; simp [Noise.mat, realNoise]
  dsimp only [Sum.elim_inr]
  rw [e, reg, Pencil.res_conj, trace_transpose, reg]

omit [Fintype ι] in
/-- The conjugate points can be added to the list. -/
lemma canonicalMixed_double {F : (ι × I → ℝ) → ℝ} {G : (ι × (I ⊕ I) → ℝ) → ℝ}
    (h : ∀ x y, (∀ q, x (q.1, .inl q.2) = y q) → (∀ q, x (q.1, .inr q.2) = y q) → G x = F y)
    {m : ℕ} (hm : 0 < m) {K : Type} [Fintype K] (a : ι → K → ℝ) (w : I → ℂ) :
    canonicalMixed realNoise (Sum.elim κ κ) G m a (Sum.elim w fun q => conj (w q)) =
      canonicalMixed realNoise κ F m a w := by
  rw [canonicalMixed_eq _ _ _ hm, canonicalMixed_eq _ _ _ hm, mixedMean_double h]
  · rfl
  · exact fun q => slope_conj (map_one _) _ _ _ rfl

/-- **Ginibre matrices of two sizes with nearly the same correlations have nearly the same counts.** The constants depend
only on the test, the widths and the bound r of the points. The points need not be closed under conjugation. -/
theorem mixed_canonical_close (hN : N = complexNoise ∨ N = realNoise) (hκ : ∀ q, 0 < κ q) {F : (ι × I → ℝ) → ℝ}
    (hF : ContDiff ℝ ∞ F) (hs : HasCompactSupport F) {r : ℝ} (hr : 0 ≤ r) : ∃ C δ : ℝ, ∃ S : ℕ, 0 ≤ C ∧ 0 < δ ∧
      ∀ (K K' : Type) [Fintype K] [Fintype K'] (k m : ℕ) (a : ι → K → ℝ) (a' : ι → K' → ℝ) (b : ℝ) (w w' : I → ℂ),
      S ≤ k → k ≤ m → (∀ i, rowCorr a i i = 1) → (∀ i, rowCorr a' i i = 1) → 0 ≤ b →
      (∀ q, ‖w q‖ ≤ r) → (∀ q, ‖w' q‖ ≤ r) → (∀ i j, √(k:ℝ)*(1-rowCorr a i j) ≤ √√(k:ℝ)/8) →
      (∀ i j, √(m:ℝ)*(1-rowCorr a' i j) ≤ √√(k:ℝ)/8) →
      (∀ i j, |√(k:ℝ)*(1-rowCorr a i j)-√(m:ℝ)*(1-rowCorr a' i j)| ≤ b) → (∀ q, ‖w q-w' q‖ ≤ b) →
      |canonicalMixed N κ F k a w-canonicalMixed N κ F m a' w'| ≤ C*(b+(k:ℝ)^(-δ)) := by
  rcases hN with rfl | rfl
  · obtain ⟨C, δ, S, C0, d0, main⟩ := mixed_canonical_closed (.circular complex_square κ) hκ hF hs hr
    exact ⟨C, δ, S, C0, d0, fun K K' _ _ k m a a' b w w' hk le h1 h1' b0 hw hw' =>
      main K K' k m a a' b w w' hk le h1 h1' b0 hw hw' (fun h => (h rfl).elim) fun h => (h rfl).elim⟩
  obtain ⟨G, sG, cG, hG⟩ := exists_double hF hs
  obtain ⟨C, δ, S, C0, d0, main⟩ := mixed_canonical_closed (κ := Sum.elim κ κ) (σ := Sum.swap)
    (.real (by rintro (q | q) <;> rfl)) (by rintro (q | q) <;> exact hκ q) sG cG hr
  refine ⟨C, δ, max S 1, C0, d0, fun K K' _ _ k m a a' b w w' hk le h1 h1' b0 hw hw' s s' d dw => ?_⟩
  have k1 := (le_max_right S 1).trans hk
  have ball {w : I → ℂ} (h : ∀ q, ‖w q‖ ≤ r) (q : I ⊕ I) : ‖Sum.elim w (fun q => conj (w q)) q‖ ≤ r := by
    rcases q with q | q
    exacts [h q, (RCLike.norm_conj _).trans_le (h q)]
  have swap (w : I → ℂ) (q : I ⊕ I) :
      Sum.elim w (fun q => conj (w q)) q.swap = conj (Sum.elim w (fun q => conj (w q)) q) := by
    rcases q with q | q <;> simp
  have := main K K' k m a a' b _ _ ((le_max_left _ _).trans hk) le h1 h1' b0 (ball hw) (ball hw') (fun _ => swap w)
    (fun _ => swap w') s s' d (by
      rintro (q | q)
      · exact dw q
      · simp only [Sum.elim_inr, ← map_sub]; exact (RCLike.norm_conj _).trans_le (dw q))
  rwa [canonicalMixed_double hG k1, canonicalMixed_double hG (k1.trans le)] at this

end SparseEdge.Prediction
