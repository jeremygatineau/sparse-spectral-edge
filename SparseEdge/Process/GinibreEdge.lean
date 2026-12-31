module

public import SparseEdge.Gauss.Frame
public import SparseEdge.Process.GinibreDilation

@[expose] public section


/-! # The Ginibre edge law

`ginibreEdge N p` is the limit law, as m → ∞, of the configuration of the numbers m^(3/4) s_j(G/√m - ζ_m), where G is an
m×m matrix of independent standard Gaussian entries, real or circular complex, and |ζ_m|² = 1 - p/√m+o(1/√m). This is
`ginibre_edge`. For real G the points ζ_m are real, for complex G their arguments are arbitrary.

It is defined as the law `gaussLaw N p 1` of the Gaussian lists. The reason is the identity
(u/√b) I + √u G = √(um) (r I + G/√m) with r² = u/(bm). For r = |ζ_m| and u = √(cm), b = √c/(r²√m) the right side is
c^(1/4) m^(3/4) (r I + G/√m), and it has the singular values of c^(1/4) m^(3/4) (G/√m - ζ_m I) up to a phase in front
of G, which does not change the law (`noise_phase`, `ginibre_test`). The list of m weights b at the time u has
mb - u → p and mb² → c if √m(|ζ_m|²-1) → -p/√c, so `gaussian_limit` applies (`ginibre_scaled`).

With general c the same argument shows that `gaussLaw N p c` is the law of the points of `ginibreEdge N (p/√c)`
multiplied by c^(1/4) (`gaussLaw_dilate`). -/
open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
open scoped ContDiff Matrix.Norms.Frobenius
noncomputable section
namespace SparseEdge.MicroLaw.Process
open SingularValues Replace Resolvent

/-! ### Convergence of laws of one configuration -/

/-- Laws of configurations converge if the smooth compactly supported tests of the counts do. -/
theorem tendsto_of_counts {μ : ℕ → ProbabilityMeasure Cloud} {ν : ProbabilityMeasure Cloud}
    (h : ∀ (J : Type) [Fintype J] [DecidableEq J] (η : J → ℝ) (F : (J → ℝ) → ℝ), (∀ j, 0 < η j) → ContDiff ℝ ∞ F →
      HasCompactSupport F → Tendsto (fun n => ∫ w, F (fun j => w.trace (η j)) ∂(μ n : Measure Cloud)) atTop
        (𝓝 (∫ w, F (fun j => w.trace (η j)) ∂(ν : Measure Cloud)))) : Tendsto μ atTop (𝓝 ν) := by
  let ι (w : Cloud) : State Unit := (fun _ => w, 0)
  have cι : Continuous ι := (continuous_pi fun _ => continuous_id).prodMk continuous_const
  have pr : Continuous fun y : State Unit => y.1 () := (continuous_apply ()).comp continuous_fst
  have back (ρ : ProbabilityMeasure Cloud) : (ρ.map ι).map (fun y => y.1 ()) = ρ :=
    Subtype.ext ((Measure.map_map pr.measurable cι.measurable).trans Measure.map_id)
  suffices Tendsto (fun n => (μ n).map ι) atTop (𝓝 (ν.map ι)) by
    simpa only [back] using ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ this pr
  refine tendsto_of_tests fun J _ _ η F g hg => ?_
  obtain ⟨φ, hφ⟩ := hg.exists_eq
  have e (ρ : ProbabilityMeasure Cloud) : ∫ y, test η F g y ∂(ρ.map ι : Measure (State Unit)) =
      g 0*∫ w, F () (fun j => w.trace (η j)) ∂(ρ : Measure Cloud) := by
    rw [← hφ, ← integral_const_mul]
    refine (integral_map cι.measurable.aemeasurable φ.continuous.aestronglyMeasurable).trans ?_
    simp [hφ, test, ι]
  simp only [e]
  exact (h J η (F ()) hg.pos (hg.smooth ()) (hg.supp ())).const_mul (g 0)

/-! ### The matrices -/

/-- The matrix m^(3/4) (G/√m - ζ I) for the m×m matrix G with the Gaussian coordinates g. -/
def ginibre (N : Noise) (ζ : ℂ) (m : ℕ) (g : Fin m × Fin m × Fin N.c → ℝ) : Matrix (Fin m) (Fin m) ℂ :=
  (((m:ℝ)^(3/4:ℝ) : ℝ) : ℂ) • (((√(m:ℝ) : ℝ) : ℂ)⁻¹ • N.mat g-ζ • 1)

variable {N : Noise} {ζ : ℂ} {m : ℕ}

lemma ginibre_measurable (N : Noise) (ζ : ℂ) (m : ℕ) : Measurable fun g => cloud (ginibre N ζ m g) := by
  refine Cloud.measurable_of_traces fun j => ?_
  simp only [cloud_trace _ (scale_pos j), ginibre, mat_sum]
  exact ((reg_smooth (scale_pos j)).continuous.comp (by fun_prop)).measurable

/-- The law of the configuration {m^(3/4) s_j(G/√m - ζ I)}, G a matrix of standard Gaussian entries. -/
def ginibreLaw (N : Noise) (ζ : ℂ) (m : ℕ) : ProbabilityMeasure Cloud :=
  ⟨(std (Fin m × Fin m × Fin N.c)).map fun g => cloud (ginibre N ζ m g), inferInstance⟩

/-- **The Ginibre edge law** with parameter p. See `ginibre_edge` for the limit theorem which characterizes it. -/
def ginibreEdge (N : Noise) (p : ℝ) : ProbabilityMeasure Cloud := gaussLaw N p 1

/-- The noise is the complex one, or it is the real one and the number is real. -/
def Matches (N : Noise) (ζ : ℂ) : Prop := N = complexNoise ∨ N = realNoise ∧ ζ.im = 0

lemma Matches.kind (h : Matches N ζ) : ∃ ϑ, Kind N ϑ := by
  rcases h with rfl | ⟨rfl, -⟩
  exacts [⟨_, kind_complex⟩, ⟨_, kind_real⟩]

/-- A phase in front of the matrix does not change its law. For real noise the phase is a sign. -/
lemma noise_phase {v : ℂ} (h : Matches N v) (hv : ‖v‖ = 1) (m : ℕ) :
    ∃ ρ, MeasurePreserving ρ (std (Fin m × Fin m × Fin N.c)) (std _) ∧ ∀ g, N.mat (ρ g) = v • N.mat g := by
  have hl : (v • (1 : Matrix (Fin m) (Fin m) ℂ))ᴴ*(v • 1) = 1 := by
    rw [conjTranspose_smul, conjTranspose_one, smul_mul_smul_comm, Matrix.one_mul, Complex.star_def, Complex.conj_mul',
      hv, Complex.ofReal_one, one_pow, one_smul]
  have hr : (1 : Matrix (Fin m) (Fin m) ℂ)*1ᴴ = 1 := by simp
  have e (g) : v • (1 : Matrix (Fin m) (Fin m) ℂ)*N.mat g*1 = v • N.mat g := by simp
  rcases h with rfl | ⟨rfl, h⟩
  · have s (x : Fin 2 → ℝ) : ∑ a, (x a : ℂ)*complexNoise.e a = ((√2)⁻¹ : ℝ)*(x 0+x 1*Complex.I) := by
      rw [Fin.sum_univ_two]; simp [complexNoise]; ring
    refine (rotate_noise complexNoise hl hr (c := 1/2) (by norm_num) (fun x => ?_) fun g i j => ?_).imp
      fun ρ h => ⟨h.1, fun g => (h.2 g).trans (e g)⟩
    · refine (congrArg (‖·‖^2) (s x)).trans ?_
      change _ = 1/2*∑ a : Fin 2, x a^2
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt zero_le_two,
        Complex.sq_norm, Complex.normSq_apply, Fin.sum_univ_two]
      simp; ring
    · rw [e]
      generalize (v • complexNoise.mat g) i j = z
      refine ⟨![√2*z.re, √2*z.im], (s _).trans ?_⟩
      have r : √2*√2 = 2 := Real.mul_self_sqrt zero_le_two
      apply Complex.ext <;> simp
      exacts [by linear_combination z.re/2*r, by linear_combination z.im/2*r]
  · have s (x : Fin 1 → ℝ) : ∑ a, (x a : ℂ)*realNoise.e a = x 0 := by simp [realNoise]
    refine (rotate_noise realNoise hl hr (c := 1) one_ne_zero (fun x => ?_) fun g i j => ?_).imp
      fun ρ h => ⟨h.1, fun g => (h.2 g).trans (e g)⟩
    · refine (congrArg (‖·‖^2) (s x)).trans ?_
      change _ = 1*∑ a : Fin 1, x a^2
      simp
    · refine ⟨fun _ => ((v • realNoise.mat g) i j).re, (s _).trans ?_⟩
      rw [e]
      exact Complex.ext rfl (by simp [realNoise, Noise.mat, h])

/-! ### The matrix as a list of equal weights -/

/-- The weight √c/(|ζ|²√m) of the list. -/
def listB (c : ℝ) (ζ : ℂ) (m : ℕ) : ℝ := √c/(‖ζ‖^2*√(m:ℝ))
/-- The time √(cm) of the list. -/
def listU (c : ℝ) (m : ℕ) : ℝ := √c*√(m:ℝ)

/-- The list with these parameters is the matrix c^(1/4) m^(3/4) (G/√m+|ζ| I). -/
lemma model_ginibre {c : ℝ} (hc : 0 < c) (hm : 0 < m) (hζ : ζ ≠ 0) (g : Fin m × Fin m × Fin N.c → ℝ) :
    model N (fun _ => listB c ζ m) (listU c m) g = ((c^(1/4:ℝ) : ℝ) : ℂ) • ginibre N (-‖ζ‖) m g := by
  have m0 : (0:ℝ) < m := Nat.cast_pos.2 hm
  have z0 : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
  have ec : c^(1/4:ℝ) = √√c := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hc.le]; norm_num
  have em : (m:ℝ)^(3/4:ℝ) = √(m:ℝ)*√√(m:ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul m0.le, ← Real.rpow_add m0]; norm_num
  have s0 : 0 < √(m:ℝ) := Real.sqrt_pos.2 m0
  have k0 : 0 < √c := Real.sqrt_pos.2 hc
  have hu : √(listU c m) = √√c*√√(m:ℝ) := Real.sqrt_mul k0.le _
  have hb : listU c m/√(listB c ζ m) = √√c*(√(m:ℝ)*√√(m:ℝ))*‖ζ‖ := by
    rw [listU, listB, Real.sqrt_div k0.le, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq z0.le]
    have a := Real.sq_sqrt k0.le
    have : 0 < √√c := Real.sqrt_pos.2 k0
    have : 0 < √√(m:ℝ) := Real.sqrt_pos.2 s0
    field_simp
    linear_combination -a
  have hn : √(listU c m) = √√c*(√(m:ℝ)*√√(m:ℝ))*(√(m:ℝ))⁻¹ := by rw [hu]; field_simp
  rw [ginibre, ec, em, model, hb, hn]
  ext i j
  by_cases h : i = j
  · subst h; simp; ring
  · simp [h]; ring

/-- The tests of c^(1/4) m^(3/4) (G/√m-ζ I) are the means of the list. -/
lemma ginibre_test {J : Type} [Fintype J] {η : J → ℝ} (he : ∀ j, 0 < η j) {F : (J → ℝ) → ℝ} (hF : Continuous F)
    {c : ℝ} (hc : 0 < c) (hm : 0 < m) (hζ : ζ ≠ 0) (h : Matches N ζ) :
    ∫ w, F (fun j => w.trace (η j)) ∂((ginibreLaw N ζ m).map (Cloud.dilate (c^(1/4:ℝ))) : Measure Cloud) =
      mean N η F (fun _ : Fin m => listB c ζ m) (listU c m) := by
  have c0 : 0 < c^(1/4:ℝ) := Real.rpow_pos_of_pos hc _
  have z0 : (‖ζ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hζ)
  -- the phase which rotates -ζ to |ζ|
  let v : ℂ := -(starRingEnd ℂ ζ/‖ζ‖)
  have hv : ‖v‖ = 1 := by
    simp only [v, norm_neg, norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm]
    exact div_self (norm_ne_zero_iff.2 hζ)
  have hz : v*ζ = -‖ζ‖ := by
    simp only [v]; field_simp; rw [Complex.conj_mul']
  have mv : Matches N v := h.imp_right fun ⟨a, b⟩ => ⟨a, by simp [v, Complex.div_ofReal_im, b]⟩
  obtain ⟨ρ, hρ, rot⟩ := noise_phase mv hv m
  have mF : Measurable fun w : Cloud => F fun j => w.trace (η j) :=
    (hF.comp (continuous_pi fun j => Cloud.continuous_trace (η j))).measurable
  have md : Measurable (Cloud.dilate (c^(1/4:ℝ))) := (Cloud.continuous_dilate _).measurable
  have mf : Measurable fun g => F fun j => reg (η j) (model N (fun _ : Fin m => listB c ζ m) (listU c m) g) :=
    hF.measurable.comp (measurable_regs (measurable_model N _ _))
  have turn : mean N η F (fun _ : Fin m => listB c ζ m) (listU c m) =
      ∫ g, F (fun j => reg (η j) (model N (fun _ : Fin m => listB c ζ m) (listU c m) (ρ g))) ∂std _ := by
    rw [mean]
    conv_lhs => rw [← hρ.map_eq]
    exact integral_map hρ.measurable.aemeasurable mf.aestronglyMeasurable
  refine (integral_map md.aemeasurable mF.aestronglyMeasurable).trans ?_
  refine (integral_map (ginibre_measurable N ζ m).aemeasurable (mF.comp md).aestronglyMeasurable).trans ?_
  rw [turn]
  refine integral_congr_ae (.of_forall fun g => congrArg F (funext fun j => ?_))
  have uni : (v • (1 : Matrix (Fin m) (Fin m) ℂ))ᴴ*(v • 1) = 1 := by
    rw [conjTranspose_smul, conjTranspose_one, smul_mul_smul_comm, Matrix.one_mul, Complex.star_def, Complex.conj_mul',
      hv, Complex.ofReal_one, one_pow, one_smul]
  rw [← cloud_dilate c0, cloud_trace _ (he j), model_ginibre hc hm hζ, ← reg_unitary (he j) uni]
  congr 1
  rw [ginibre, ginibre, rot, Matrix.smul_mul, Matrix.one_mul, ← hz]
  module

/-! ### The limit -/

/-- The parameters of the list converge. -/
lemma list_tendsto {c p : ℝ} (hc : 0 < c) {ζ : ℕ → ℂ}
    (lim : Tendsto (fun m : ℕ => √(m:ℝ)*(‖ζ m‖^2-1)) atTop (𝓝 (-(p/√c)))) :
    Tendsto (fun m => ‖ζ m‖^2) atTop (𝓝 1) ∧
    Tendsto (fun m => ∑ _ : Fin m, listB c (ζ m) m-listU c m) atTop (𝓝 p) ∧
    Tendsto (fun m => ∑ _ : Fin m, listB c (ζ m) m^2) atTop (𝓝 c) ∧
    Tendsto (fun m => listB c (ζ m) m) atTop (𝓝 0) ∧
    Tendsto (fun m => listU c m*(2*listB c (ζ m) m)^2) atTop (𝓝 0) ∧
    Tendsto (listU c) atTop atTop := by
  have k0 : 0 < √c := Real.sqrt_pos.2 hc
  have kk : √c*√c = c := Real.mul_self_sqrt hc.le
  have s : Tendsto (fun m : ℕ => √(m:ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have i : Tendsto (fun m : ℕ => (√(m:ℝ))⁻¹) atTop (𝓝 0) := s.inv_tendsto_atTop
  have big : ∀ᶠ m : ℕ in atTop, 0 < √(m:ℝ) := s.eventually_gt_atTop 0
  have q : Tendsto (fun m => ‖ζ m‖^2) atTop (𝓝 1) := by
    have := (lim.mul i).add_const 1
    rw [mul_zero, zero_add] at this
    refine this.congr' (big.mono fun m hm => ?_)
    field_simp; ring
  have q0 : ∀ᶠ m in atTop, 0 < ‖ζ m‖^2 := q.eventually (lt_mem_nhds one_pos)
  have card (m : ℕ) (x : ℝ) : ∑ _ : Fin m, x = √(m:ℝ)*√(m:ℝ)*x := by
    rw [Real.mul_self_sqrt (Nat.cast_nonneg m)]; simp
  have b : Tendsto (fun m => listB c (ζ m) m) atTop (𝓝 0) := by
    have := ((tendsto_const_nhds (x := √c)).div q one_ne_zero).mul i
    rw [mul_zero] at this
    refine this.congr' ((big.and q0).mono fun m ⟨hm, hq⟩ => ?_)
    simp only [Pi.div_apply, listB]; field_simp
  refine ⟨q, ?_, ?_, b, ?_, s.const_mul_atTop k0⟩
  · have := ((lim.neg.const_mul (√c)).div q one_ne_zero)
    rw [neg_neg, div_one, mul_div_cancel₀ _ k0.ne'] at this
    refine this.congr' ((big.and q0).mono fun m ⟨hm, hq⟩ => ?_)
    simp only [Pi.div_apply, card, listB, listU]
    generalize ‖ζ m‖^2 = y at hq ⊢
    field_simp; ring
  · have := (tendsto_const_nhds (x := c)).div (q.pow 2) (by norm_num)
    rw [one_pow, div_one] at this
    refine this.congr' ((big.and q0).mono fun m ⟨hm, hq⟩ => ?_)
    simp only [Pi.div_apply, card, listB]
    generalize ‖ζ m‖^2 = y at hq ⊢
    field_simp
    linear_combination -kk
  · have := ((((tendsto_const_nhds (x := 4*√c^3)).div (q.pow 2) (by norm_num))).mul i)
    rw [mul_zero] at this
    refine this.congr' ((big.and q0).mono fun m ⟨hm, hq⟩ => ?_)
    simp only [Pi.div_apply, listB, listU]
    generalize ‖ζ m‖^2 = y at hq ⊢
    field_simp; ring

/-- **The limit theorem at a general scale.** If √m(|ζ_m|²-1) → -p/√c, then the points
c^(1/4) m^(3/4) s_j(G/√m-ζ_m I) converge in law to `gaussLaw N p c`. -/
theorem ginibre_scaled {c p : ℝ} (hc : 0 < c) {ζ : ℕ → ℂ} (h : ∀ m, Matches N (ζ m))
    (lim : Tendsto (fun m : ℕ => √(m:ℝ)*(‖ζ m‖^2-1)) atTop (𝓝 (-(p/√c)))) :
    Tendsto (fun m => (ginibreLaw N (ζ m) m).map (Cloud.dilate (c^(1/4:ℝ)))) atTop (𝓝 (gaussLaw N p c)) := by
  obtain ⟨ϑ, kind⟩ := (h 0).kind
  obtain ⟨q, l1, l2, lb, lt, lu⟩ := list_tendsto hc lim
  have k0 : 0 < √c := Real.sqrt_pos.2 hc
  refine tendsto_of_counts fun J _ _ η F he hF hs => ?_
  rw [gaussLaw_test kind hc p he hF hs]
  obtain ⟨E, E0, bound⟩ := gaussian_limit he hF hs N
  have l3 : Tendsto (fun m => ∑ _ : Fin m, listB c (ζ m) m^3) atTop (𝓝 0) := by
    have := l2.mul lb
    rw [mul_zero] at this
    exact this.congr fun m => (sum_mul ..).trans (sum_congr rfl fun _ _ => by ring)
  have err : Tendsto (fun m => E*(|∑ _ : Fin m, listB c (ζ m) m-listU c m-p|+|∑ _ : Fin m, listB c (ζ m) m^2-c|
      +∑ _ : Fin m, listB c (ζ m) m^3+1/listU c m)) atTop (𝓝 0) := by
    simpa using (((l1.sub_const p).abs.add (l2.sub_const c).abs).add l3).add lu.inv_tendsto_atTop |>.const_mul E
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ err)
  filter_upwards [q.eventually (lt_mem_nhds one_pos), eventually_gt_atTop 0, lu.eventually_ge_atTop 1] with m hq hm hu
  have m0 : (0:ℝ) < m := Nat.cast_pos.2 hm
  have b0 : 0 < listB c (ζ m) m := by unfold listB; positivity
  rw [ginibre_test he hF.continuous hc hm (by rintro z; simp [z] at hq) (h m), Real.norm_eq_abs]
  exact bound _ _ _ p c hc.le (fun _ => b0) hu

lemma dilate_one (w : Cloud) : w.dilate 1 = w :=
  Cloud.ext_trace fun k => by rw [Cloud.dilate_trace _ one_pos, div_one]

/-- **The Ginibre edge law is the limit of Ginibre matrices.** Let G be the m×m matrix of independent standard Gaussian
entries, real or circular complex. If √m(|ζ_m|²-1) → -p, with real ζ_m in the real case, then the configurations
{m^(3/4) s_j(G/√m-ζ_m I)} converge in law to `ginibreEdge N p`. -/
theorem ginibre_edge {p : ℝ} {ζ : ℕ → ℂ} (h : N = complexNoise ∨ N = realNoise ∧ ∀ m, (ζ m).im = 0)
    (lim : Tendsto (fun m : ℕ => √(m:ℝ)*(‖ζ m‖^2-1)) atTop (𝓝 (-p))) :
    Tendsto (fun m => ginibreLaw N (ζ m) m) atTop (𝓝 (ginibreEdge N p)) := by
  have := ginibre_scaled (N := N) (p := p) one_pos (fun m => h.imp_right fun a => ⟨a.1, a.2 m⟩) (by simpa using lim)
  refine this.congr fun m => ?_
  rw [Real.one_rpow, show Cloud.dilate 1 = id from funext dilate_one]
  exact Subtype.ext Measure.map_id

/-- **Change of scale.** `gaussLaw N p c` is the law of the points of the Ginibre edge law with parameter p/√c,
multiplied by c^(1/4). -/
theorem gaussLaw_dilate (hN : N = complexNoise ∨ N = realNoise) (p : ℝ) {c : ℝ} (hc : 0 < c) :
    gaussLaw N p c = (ginibreEdge N (p/√c)).map (Cloud.dilate (c^(1/4:ℝ))) := by
  let ζ (m : ℕ) : ℂ := (√(1-p/√c/√(m:ℝ)) : ℝ)
  have real (m) : (ζ m).im = 0 := Complex.ofReal_im _
  have s : Tendsto (fun m : ℕ => √(m:ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have lim : Tendsto (fun m : ℕ => √(m:ℝ)*(‖ζ m‖^2-1)) atTop (𝓝 (-(p/√c))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [s.eventually_gt_atTop 0, s.eventually_ge_atTop (p/√c)] with m h0 h1
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (sub_nonneg.2 ((div_le_one h0).2 h1))]
    field_simp; ring
  exact tendsto_nhds_unique (ginibre_scaled hc (fun m => hN.imp_right fun a => ⟨a, real m⟩) lim)
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
      (ginibre_edge (hN.imp_right fun a => ⟨a, real⟩) lim) (Cloud.continuous_dilate _))

end SparseEdge.MicroLaw.Process
