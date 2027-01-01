module

public import SparseEdge.Prediction.MixedCanonical

@[expose] public section


/-! # Families with the data of a Ginibre pencil, for copies with given correlations

Suppose that the matrices D(w) have the data of a Ginibre pencil with the parameters (c, z, T, p) (`PencilData`). The
counts of D(w_q) + √T G_i for copies G_i with the correlations C_ij are close to those of the canonical pencils of size m,
1 ≤ √m/(T/√c) ≤ T/√c, at the points (z̄w_q - p/2)/√c (`recenter`) and at the widths κ_q/c^(1/4), for copies with the
correlations C'_ij, if T(1-C_ij)/√c ≈ √m(1-C'_ij) (`mixed_gaussian_close`). To see this divide all matrices and widths by
c^(1/4) (`mixedMean_scale`) and compare first at equal times (`mixed_close`), then at two times (`mixed_times`). -/
open MeasureTheory Filter Topology Matrix
open scoped ContDiff ComplexConjugate
noncomputable section
namespace SparseEdge.Prediction
open Pencil Ginibre Resolvent
open MicroLaw (Noise complexNoise realNoise)

variable {ι I : Type}

/-! ### Scaling -/

/-- **Scaling.** The counts do not change if the matrices and the widths are divided by s. -/
theorem mixedMean_scale (N : Noise) {κ : I → ℝ} (hκ : ∀ q, 0 < κ q) (F : (ι × I → ℝ) → ℝ) (T : ℝ) {K : Type} [Fintype K]
    (a : ι → K → ℝ) {s : ℝ} (hs : 0 < s) {n : ℕ} (Δ : I → Matrix (Fin n) (Fin n) ℂ) : mixedMean N κ F T a Δ =
      mixedMean N (fun q => κ q/s) F (T/s^2) a fun q => ((s⁻¹ : ℝ):ℂ) • Δ q := by
  refine integral_congr_ae (.of_forall fun g => congrArg F (funext fun q => ?_))
  dsimp only
  rw [← (scale_res (hκ q.2) (inv_pos.2 hs) (Q := Δ q.2+√T • N.mat (mixed a q.1 g))).2, inv_mul_eq_div]
  congr 1
  rw [smul_add, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hs.le, div_eq_inv_mul, mul_smul, Complex.coe_smul,
    Complex.coe_smul]

open scoped Matrix.Norms.L2Operator in
/-- The data of a family divided by s, at the time T/s². -/
private lemma data_scaled {n : Type} [Fintype n] [DecidableEq n] {Δ : I → Matrix n n ℂ} (hΔ : ∀ q, IsUnit (Δ q).det)
    {s : ℝ} (hs : 0 < s) (T : ℝ) : (∀ q, IsUnit (((s⁻¹ : ℝ):ℂ) • Δ q).det) ∧
      (∀ q, opNorm (((s⁻¹ : ℝ):ℂ) • Δ q)⁻¹ = s*opNorm (Δ q)⁻¹) ∧
      (∀ q q', gramT (T/s^2) (fun q => ((s⁻¹ : ℝ):ℂ) • Δ q) q q' = gramT T Δ q q'/(s^2 : ℝ)) ∧
      ∀ a b c d, quartT (T/s^2) (fun q => ((s⁻¹ : ℝ):ℂ) • Δ q) a b c d = quartT T Δ a b c d/(s^4 : ℝ) := by
  have s0 : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have r (q : I) : (((s⁻¹ : ℝ):ℂ) • Δ q)*((s:ℂ) • (Δ q)⁻¹) = 1 := by
    rw [smul_mul_smul_comm, mul_nonsing_inv _ (hΔ q), ← Complex.ofReal_mul, inv_mul_cancel₀ hs.ne', Complex.ofReal_one,
      one_smul]
  have i (q : I) := inv_eq_right_inv (r q)
  refine ⟨fun q => isUnit_det_of_right_inverse (r q), fun q => ?_, fun q q' => ?_, fun a b c d => ?_⟩
  · rw [i, opNorm, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.le]; rfl
  all_goals
    simp only [gramT, quartT, i, conjTranspose_smul, smul_mul_smul_comm, trace_smul, smul_eq_mul, Complex.star_def,
      Complex.conj_ofReal]
    push_cast; field_simp

/-! ### The comparison -/

variable [Fintype ι] [Fintype I] [DecidableEq I] {N : Noise} {κ : I → ℝ}

/-- The comparison for lists that are closed under conjugation. -/
private lemma mixed_gaussian_closed {t : ℝ} {σ : I → I} (hN : Symmetry N t σ κ) (hκ : ∀ q, 0 < κ q) {F : (ι × I → ℝ) → ℝ}
    (hF : ContDiff ℝ ∞ F) (hs : HasCompactSupport F) {c ε r : ℝ} (hc : 0 < c) (hε : 0 < ε) (hr : 0 ≤ r) :
    ∃ C δ S : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ (K K' : Type) [Fintype K] [Fintype K'] (n m : ℕ) (A : Set ℂ)
      (D : ℂ → Matrix (Fin n) (Fin n) ℂ) (w : I → ℂ) (z : ℂ) (a : ι → K → ℝ) (a' : ι → K' → ℝ) (T p η : ℝ),
      S ≤ T → ‖z‖ = 1 → |p| ≤ r → (∀ q, ‖w q‖ ≤ r) → 0 ≤ η → η ≤ 1 →
      (∀ i, rowCorr a i i = 1) → (∀ i, rowCorr a' i i = 1) →
      (∀ q, w q ∈ A) → Closed t σ (fun q => D (w q)) →
      (t ≠ 0 → ∀ q, recenter c z p (w (σ q)) = conj (recenter c z p (w q))) → PencilData A T ε c p η z D →
      T/√c ≤ √(m:ℝ) → √(m:ℝ) ≤ (T/√c)^2 →
      (∀ i j, T/√c*(1-rowCorr a i j) ≤ √(T/√c)/16) → (∀ i j, |T/√c*(1-rowCorr a i j)-√(m:ℝ)*(1-rowCorr a' i j)| ≤ η) →
      |mixedMean N κ F T a (fun q => D (w q))-
        canonicalMixed N (fun q => κ q/√√c) F m a' (fun q => recenter c z p (w q))| ≤ C*(η+T^(-δ)) := by
  classical
  have b0 : 0 < √c := Real.sqrt_pos.2 hc
  have s0 : 0 < √√c := Real.sqrt_pos.2 b0
  have s2 : √√c^2 = √c := Real.sq_sqrt b0.le
  have s4 : √√c^4 = c := by rw [show √√c^4 = (√√c^2)^2 by ring, s2, Real.sq_sqrt hc.le]
  set b := √c with hb
  have hκ' (q) : 0 < κ q/√b := div_pos (hκ q) s0
  have hN' : Symmetry N t σ fun q => κ q/√b := ⟨hN.square, hN.entries, fun h q => by rw [hN.width h q]⟩
  let e := min (ε/2) (3/4)
  have e0 : 0 < e := by positivity
  obtain ⟨E, δ₁, E0, d1, close⟩ := mixed_close (ι := ι) hN' hκ' hF hs e0 1
  obtain ⟨C, δ₂, C0, d2, times⟩ := mixed_times (ι := ι) hN' hκ' hF hs
  have r0 : 0 ≤ 2*r/b := by positivity
  obtain ⟨G, S, G1, S1, slope⟩ := slope_room (I := I) r0
  let δ := min (min δ₁ δ₂) 1
  have d0 : 0 < δ := by positivity
  -- the conditions on T
  have scale : Tendsto (fun T : ℝ => T/b) atTop atTop := tendsto_id.atTop_div_const b0
  have pow : Tendsto (fun T : ℝ => 4/b*T^(-(ε/2))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (half_pos hε)).const_mul (4/b)
  have q0 : 0 < (b⁻¹)^(-(ε/2)) := Real.rpow_pos_of_pos (inv_pos.2 b0) _
  obtain ⟨L, hL⟩ := eventually_atTop.1 (((scale.eventually_ge_atTop S).and
    ((Real.tendsto_sqrt_atTop.comp scale).eventually_ge_atTop (max 16 (4*((1+4*r)/b))))).and
    ((pow.eventually_le_const q0).and (eventually_gt_atTop 0)))
  refine ⟨(E*(1/b+1/c+G+1)+C*(2*G+2+(G+2*(2*r/b))))*(1+(b⁻¹)^(-δ)), δ, L, by positivity, d0,
    fun K K' _ _ n m A D w z a a' T p η hT hz hp hw η0 η1 h1 h1' hA cl cl' data low high near diff => ?_⟩
  obtain ⟨⟨uK, uroot⟩, small, T0⟩ := hL T hT
  simp only [Function.comp_apply, max_le_iff] at uroot
  obtain ⟨root, uroot⟩ := uroot
  set u := T/b with hu
  have u1 : 1 ≤ u := S1.trans uK
  have u0 : 0 < u := by linarith
  let y (q : I) := recenter c z p (w q)
  have hy (q) : ‖y q‖ ≤ 2*r/b := recenter_norm hc hz hp (hw q)
  let k := ⌈u^2⌉₊
  have size : |(k:ℝ)-u^2| ≤ 1 := by
    have := Nat.le_ceil (u^2)
    have := Nat.ceil_lt_add_one (sq_nonneg u)
    rw [abs_le]; constructor <;> simp only [k] <;> linarith
  obtain ⟨g, v, -, room⟩ := slope k u y uK size hy
  have gb := (slope k u y uK size hy).2.2.1
  obtain ⟨g', v', gb', room'⟩ := slope m _ y (uK.trans low) (by simp) hy
  have slopes (m : ℕ) (T : ℝ) : Closed t σ (slopeLevels 1 T 0 m y) := fun ht q =>
    slope_conj (map_one _) _ _ _ (cl' ht q)
  have ru : √u ≤ √√(m:ℝ) := Real.sqrt_le_sqrt low
  obtain ⟨dU, dO, dG, dQ⟩ := data_scaled (fun q => data.unit _ (hA q)) s0 T
  have Gu : 0 ≤ G/u := by positivity
  -- the family after scaling
  let Δ (q : I) := (((√b)⁻¹ : ℝ):ℂ) • D (w q)
  have gΔ (q q') : gramT u Δ q q' = gramT T D (w q) (w q')/(b:ℝ) := by
    have := dG q q'
    rw [s2] at this; exact this
  have qΔ (q₁ q₂ q₃ q₄) : quartT u Δ q₁ q₂ q₃ q₄ = quartT T D (w q₁) (w q₂) (w q₃) (w q₄)/(c:ℝ) := by
    have := dQ q₁ q₂ q₃ q₄
    rw [s2, s4] at this; exact this
  have bc : (b:ℂ) ≠ 0 := by exact_mod_cast b0.ne'
  have gn (q q') : ‖gramT u Δ q q'-(u-y q-conj (y q'))‖ ≤ η/b := by
    have : gramT u Δ q q'-(u-y q-conj (y q')) =
        (gramT T D (w q) (w q')-(T+p-conj z*w q-z*conj (w q')))/(b:ℝ) := by
      rw [gΔ]
      simp only [y, recenter, hu, map_div₀, map_sub, map_mul, Complex.conj_conj, Complex.conj_ofReal, ← hb]
      push_cast; field_simp; ring
    rw [this, norm_div, Complex.norm_real, Real.norm_of_nonneg b0.le]
    gcongr; exact data.gram _ (hA q) _ (hA q')
  have R : RowRoom u e a Δ := by
    refine ⟨⟨fun q => dU q, fun q => ?_, fun q q' => ?_⟩,
      h1, fun i j => (near i j).trans (by linarith [Real.sqrt_nonneg u])⟩
    · have o : u*opNorm (Δ q)⁻¹ = T*opNorm (D (w q))⁻¹/√b := by
        rw [show opNorm (Δ q)⁻¹ = √b*opNorm (D (w q))⁻¹ from dO q, hu]
        nth_rw 1 [← s2]; field_simp
      have pT : T^(-ε) = T^(-(ε/2))*T^(-(ε/2)) := by rw [← Real.rpow_add T0]; ring_nf
      have pu : u^(-(ε/2)) = T^(-(ε/2))*(b⁻¹)^(-(ε/2)) := by
        rw [hu, div_eq_mul_inv, Real.mul_rpow T0.le (inv_pos.2 b0).le]
      calc (u*opNorm (Δ q)⁻¹)^2 = (T*opNorm (D (w q))⁻¹)^2/b := by rw [o, div_pow, s2]
        _ ≤ T^(-ε)/b := by gcongr; exact data.small _ (hA q)
        _ = T^(-(ε/2))*(4/b*T^(-(ε/2)))/4 := by rw [pT]; ring
        _ ≤ T^(-(ε/2))*(b⁻¹)^(-(ε/2))/4 := by gcongr
        _ = u^(-(ε/2))/4 := by rw [pu]
        _ ≤ u^(-e)/4 := by
          gcongr
          exact min_le_left _ _
    · rw [show gramT u Δ q q'-u = (gramT u Δ q q'-(u-y q-conj (y q')))-y q-conj (y q') by ring]
      have := norm_sub_le_of_le (norm_sub_le_of_le (gn q q') (hy q)) ((RCLike.norm_conj (y q')).trans_le (hy q'))
      have i : η/b ≤ 1/b := by gcongr
      have e : (1+4*r)/b = 1/b+2*r/b+2*r/b := by ring
      linarith
  have R₀ (ε) (hε : ε ≤ 3/4) : RowRoom u ε a (slopeLevels 1 u 0 k y) :=
    ⟨room ε hε, h1,
      fun i j => (near i j).trans (by linarith [Real.sqrt_nonneg u])⟩
  have R₃ : RowRoom √(m:ℝ) (1/4) a' (slopeLevels 1 √(m:ℝ) 0 m y) :=
    ⟨room' _ (by norm_num), h1',
      fun i j => by linarith [(abs_le.1 (diff i j)).1, near i j, Real.sqrt_nonneg u, Real.one_le_sqrt.2 u1]⟩
  -- equal times
  have one := close K K n k Δ (slopeLevels 1 u 0 k y) a a u 1 (η*(1/b+1/c)+G/u)
    (fun ht q => by
      change (_:ℂ) • D (w (σ q)) = ((_:ℂ) • D (w q)).map conj
      rw [show D (w (σ q)) = (D (w q)).map conj from cl ht q]
      ext i j; simp) (slopes k u) u1 zero_le_one le_rfl (by positivity) R (R₀ e (min_le_right _ _))
    (fun i j => by rw [sub_self, abs_zero, mul_zero]; positivity)
    (fun q q' => by
      rw [show gramT u Δ q q'-gramT u (slopeLevels 1 u 0 k y) q q' = (gramT u Δ q q'-(u-y q-conj (y q')))
        -(gramT u (slopeLevels 1 u 0 k y) q q'-(u-y q-conj (y q'))) by ring]
      refine (norm_sub_le_of_le (gn q q') (g q q')).trans ?_
      have : 0 ≤ η*(1/c) := by positivity
      rw [mul_add, mul_one_div]; linarith)
    (fun q₁ q₂ q₃ q₄ => by
      have cc : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
      rw [qΔ, Complex.ofReal_one, show ∀ x : ℂ, x/(c:ℝ)-1 = (x-c)/(c:ℝ) from fun x => by field_simp, norm_div,
        Complex.norm_real, Real.norm_of_nonneg hc.le]
      have : 0 ≤ η*(1/b) := by positivity
      have := div_le_div_of_nonneg_right (data.quart _ (hA q₁) _ (hA q₂) _ (hA q₃) _ (hA q₄)) hc.le
      rw [mul_add, mul_one_div η c]; linarith)
    fun q₁ q₂ q₃ q₄ => by
      rw [Complex.ofReal_one]
      have : 0 ≤ η*(1/b+1/c) := by positivity
      linarith [v q₁ q₂ q₃ q₄]
  -- two times
  have grow : G/√(m:ℝ) ≤ G/u := by gcongr
  have two := times K K' k m (slopeLevels 1 u 0 k y) (slopeLevels 1 √(m:ℝ) 0 m y) a a' u √(m:ℝ)
    (η+2*(G/u)) (G+2*(2*r/b))
    (slopes k u) (slopes m _) u1 low high (by positivity) (by positivity) (R₀ _ le_rfl) R₃
    (fun i j => (diff i j).trans (by linarith)) gb gb'
    (fun q q' => by
      rw [show ∀ a a' : ℂ, (a-u)-(a'-(√(m:ℝ):ℝ)) = (a-(u-y q-conj (y q')))-(a'-((√(m:ℝ):ℝ)-y q-conj (y q')))
        from fun a a' => by ring]
      exact (norm_sub_le_of_le (g q q') ((g' q q').trans grow)).trans (by linarith))
    (fun _ _ _ _ => (v _ _ _ _).trans (by linarith)) fun _ _ _ _ => (v' _ _ _ _).trans (by linarith)
  have m0 : 0 < m := by
    have : 0 < √(m:ℝ) := u0.trans_le low
    exact_mod_cast Real.sqrt_pos.1 this
  rw [mixedMean_scale N hκ F T a s0, s2, canonicalMixed_eq N _ F m0]
  refine (abs_sub_le _ _ _).trans ((add_le_add one two).trans ?_)
  -- the errors
  have p₁ : u^(-δ₁) ≤ u^(-δ) :=
    Real.rpow_le_rpow_of_exponent_le u1 (neg_le_neg ((min_le_left _ _).trans (min_le_left _ _)))
  have p₂ : u^(-δ₂) ≤ u^(-δ) :=
    Real.rpow_le_rpow_of_exponent_le u1 (neg_le_neg ((min_le_left _ _).trans (min_le_right _ _)))
  have p₃ : G/u ≤ G*u^(-δ) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one]
    gcongr
    exact min_le_right _ _
  have pu : u^(-δ) = T^(-δ)*(b⁻¹)^(-δ) := by rw [hu, div_eq_mul_inv, Real.mul_rpow T0.le (inv_pos.2 b0).le]
  have x0 : 0 ≤ u^(-δ) := by positivity
  have T0' : 0 ≤ T^(-δ) := by positivity
  have B0 : 0 ≤ (b⁻¹)^(-δ) := by positivity
  have a₁ : η*(1/b+1/c)+G/u+u^(-δ₁) ≤ (1/b+1/c+G+1)*(η+u^(-δ)) := by
    have : 0 ≤ (1/b+1/c)*u^(-δ) := by positivity
    have : 0 ≤ (G+1)*η := by positivity
    linarith
  have a₂ : η+2*(G/u)+(1+(G+2*(2*r/b)))*u^(-δ₂) ≤ (2*G+2+(G+2*(2*r/b)))*(η+u^(-δ)) := by
    have := mul_le_mul_of_nonneg_left p₂ (by positivity : 0 ≤ 1+(G+2*(2*r/b)))
    have : 0 ≤ (2*G+1+(G+2*(2*r/b)))*η := by positivity
    linarith
  have a₃ : η+u^(-δ) ≤ (1+(b⁻¹)^(-δ))*(η+T^(-δ)) := by
    rw [pu]
    have : 0 ≤ (b⁻¹)^(-δ)*η := by positivity
    linarith
  calc _ ≤ E*((1/b+1/c+G+1)*(η+u^(-δ)))+C*((2*G+2+(G+2*(2*r/b)))*(η+u^(-δ))) := by gcongr
    _ = (E*(1/b+1/c+G+1)+C*(2*G+2+(G+2*(2*r/b))))*(η+u^(-δ)) := by ring
    _ ≤ (E*(1/b+1/c+G+1)+C*(2*G+2+(G+2*(2*r/b))))*((1+(b⁻¹)^(-δ))*(η+T^(-δ))) := by gcongr
    _ = _ := by ring

/-- **A family with the data of a Ginibre pencil has the counts of a canonical pencil**, for all correlated copies and
for all sizes m with T/√c ≤ √m ≤ (T/√c)². For real noise the direction z is real, and the family D is compatible with
conjugation at the points of the list. The list need not be closed under conjugation. -/
theorem mixed_gaussian_close (hN : N = complexNoise ∨ N = realNoise) (hκ : ∀ q, 0 < κ q) {F : (ι × I → ℝ) → ℝ}
    (hF : ContDiff ℝ ∞ F) (hs : HasCompactSupport F) {c ε r : ℝ} (hc : 0 < c) (hε : 0 < ε) (hr : 0 ≤ r) :
    ∃ C δ S : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ (K K' : Type) [Fintype K] [Fintype K'] (n m : ℕ) (A : Set ℂ)
      (D : ℂ → Matrix (Fin n) (Fin n) ℂ) (w : I → ℂ) (z : ℂ) (a : ι → K → ℝ) (a' : ι → K' → ℝ) (T p η : ℝ),
      S ≤ T → ‖z‖ = 1 → |p| ≤ r → (∀ q, ‖w q‖ ≤ r) → 0 ≤ η → η ≤ 1 →
      (∀ i, rowCorr a i i = 1) → (∀ i, rowCorr a' i i = 1) →
      (∀ q, w q ∈ A) →
      (N = realNoise → conj z = z ∧ ∀ q, conj (w q) ∈ A ∧ D (conj (w q)) = (D (w q)).map conj) →
      PencilData A T ε c p η z D → T/√c ≤ √(m:ℝ) → √(m:ℝ) ≤ (T/√c)^2 →
      (∀ i j, T/√c*(1-rowCorr a i j) ≤ √(T/√c)/16) →
      (∀ i j, |T/√c*(1-rowCorr a i j)-√(m:ℝ)*(1-rowCorr a' i j)| ≤ η) →
      |mixedMean N κ F T a (fun q => D (w q))-
        canonicalMixed N (fun q => κ q/√√c) F m a' (fun q => recenter c z p (w q))| ≤ C*(η+T^(-δ)) := by
  rcases hN with rfl | rfl
  · obtain ⟨C, δ, S, C0, d0, main⟩ := mixed_gaussian_closed (.circular complex_square κ) hκ hF hs hc hε hr
    exact ⟨C, δ, S, C0, d0, fun K K' _ _ n m A D w z a a' T p η hT hz hp hw η0 η1 h1 h1' hA _ =>
      main K K' n m A D w z a a' T p η hT hz hp hw η0 η1 h1 h1' hA (closed_zero _ _) fun h => (h rfl).elim⟩
  obtain ⟨G, sG, cG, hG⟩ := exists_double hF hs
  obtain ⟨C, δ, S, C0, d0, main⟩ := mixed_gaussian_closed (κ := Sum.elim κ κ) (σ := Sum.swap)
    (.real (by rintro (q | q) <;> rfl)) (by rintro (q | q) <;> exact hκ q) sG cG hc hε hr
  refine ⟨C, δ, max S 1, C0, d0, fun K K' _ _ n m A D w z a a' T p η hT hz hp hw η0 η1 h1 h1' hA real data low high near
    diff => ?_⟩
  obtain ⟨hz', real⟩ := real rfl
  have m0 : 0 < m := by
    have T0 : 0 < T := by linarith [le_max_right S 1]
    have : 0 < √(m:ℝ) := (div_pos T0 (Real.sqrt_pos.2 hc)).trans_le low
    exact_mod_cast Real.sqrt_pos.1 this
  let x : I ⊕ I → ℂ := Sum.elim w fun q => conj (w q)
  have := main K K' n m A D x z a a' T p η ((le_max_left _ _).trans hT) hz hp
    (by rintro (q | q); exacts [hw q, (RCLike.norm_conj _).trans_le (hw q)]) η0 η1 h1 h1'
    (by rintro (q | q); exacts [hA q, (real q).1])
    (fun _ => by
      rintro (q | q)
      · exact (real q).2
      · change D (w q) = (D (conj (w q))).map conj
        rw [(real q).2]; ext i j; simp)
    (fun _ => by
      rintro (q | q)
      · exact recenter_conj hz' c p (w q)
      · change recenter c z p (w q) = conj (recenter c z p (conj (w q)))
        rw [recenter_conj hz', Complex.conj_conj]) data low high near diff
  rw [mixedMean_double hG T a fun q => (real q).2] at this
  have e₁ : (fun q => Sum.elim κ κ q/√√c) = Sum.elim (fun q => κ q/√√c) fun q => κ q/√√c := by
    funext q; rcases q with q | q <;> rfl
  have e₂ : (fun q => recenter c z p (x q)) = Sum.elim (fun q => recenter c z p (w q))
      fun q => conj (recenter c z p (w q)) := by
    funext q; rcases q with q | q
    · rfl
    · exact recenter_conj hz' c p (w q)
  rwa [e₁, e₂, canonicalMixed_double hG m0] at this

end SparseEdge.Prediction
