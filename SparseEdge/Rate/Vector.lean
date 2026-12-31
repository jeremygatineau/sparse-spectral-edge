module

public import SparseEdge.Rate.Line

@[expose] public section


/-! # Collapse to the diagonal in the entrance law

Join the diagonal to the observed vector by a segment. Each term of the
derivative is a coordinate difference times a tame test. The common
equation bounds its signed mean uniformly along the segment.
-/
open MeasureTheory Filter Topology Finset
open scoped ContDiff
noncomputable section
namespace SparseEdge.MicroLaw.Rate
open Drift

variable {J ι Ω : Type} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
  [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {x : Ω → Pt ι} {s : ι → ℝ}
  {prim : ι → Prop} {T v ρ δ M : ℝ} {F : (J → ℝ) → ℝ}

omit [DecidableEq ι] in
private lemma partial_tame (hf : ContDiff ℝ 3 F)
    (bd : ∀ k : ℕ, k ≤ 3 → ∀ y, ‖iteratedFDeriv ℝ k F y‖ ≤ M)
    (j : J) (L : Pt ι →L[ℝ] (J → ℝ)) (b : J → ℝ) (hl : ‖L‖ ≤ 1) :
    Tame (fun y => (fderiv ℝ F (L y+b) (Pi.single j 1) : ℂ)) M := by
  let A : ((J → ℝ) →L[ℝ] ℝ) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1))
  have a : ‖A‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun B => ?_
    change ‖(B (Pi.single j 1) : ℂ)‖ ≤ _
    rw [Complex.norm_real, one_mul]
    refine (B.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
      by_cases hi : i = j <;> simp [hi]
  have d := hf.fderiv_right (m := 2) (by norm_num)
  let g := A ∘ fderiv ℝ F
  have c : ContDiff ℝ 2 (fun z => g (z+b)) := (A.contDiff.comp d).comp (contDiff_id.add contDiff_const)
  refine ⟨c.comp L.contDiff, fun k hk y => ?_⟩
  change ‖iteratedFDeriv ℝ k ((fun z => g (z+b)) ∘ L) y‖ ≤ _
  rw [L.iteratedFDeriv_comp_right c y (by exact_mod_cast hk), iteratedFDeriv_comp_add_right]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hl))).trans ?_)
  unfold g
  rw [A.iteratedFDeriv_comp_left d.contDiffAt (by exact_mod_cast hk)]
  refine (A.norm_compContinuousMultilinearMap_le _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) a).trans ?_)
  rw [norm_iteratedFDeriv_fderiv]
  exact bd _ (by omega) _

/-- The simultaneous comparison for any selection of primary coordinates, with repetitions. -/
theorem Tested.segment (h : Tested P x s prim T v ρ δ) {α : ι} (ha : prim α)
    (r : J → ι) (hr : ∀ j, prim (r j)) (τ : ℝ) (hf : ContDiff ℝ 3 F)
    (bd : ∀ k : ℕ, k ≤ 3 → ∀ y, ‖iteratedFDeriv ℝ k F y‖ ≤ M) :
    ‖(∫ w, (cut T (x w) : ℂ)*(Complex.exp ((τ*(x w).2 : ℝ)*Complex.I)*
      (F (fun j => (x w).1 (r j)+s (r j)) : ℂ)) ∂P)-
     (∫ w, (cut T (x w) : ℂ)*(Complex.exp ((τ*(x w).2 : ℝ)*Complex.I)*
      (F (fun _ => (x w).1 α+s α) : ℂ)) ∂P)‖ ≤ Fintype.card J*(2*(4*((1+|τ|)^2*M)*δ)) := by
  let u (y : Pt ι) i := y.1 i+s i
  let d (y : Pt ι) (j : J) := u y (r j)-u y α
  let z (t : ℝ) y := (fun _ : J => u y α)+t • d y
  let g (y : Pt ι) := Complex.exp ((τ*y.2 : ℝ)*Complex.I)
  let H (t : ℝ) := ∫ w, (cut T (x w) : ℂ)*(g (x w)*(F (z t (x w)) : ℂ)) ∂P
  let D (t : ℝ) := ∫ w, (cut T (x w) : ℂ)*(g (x w)*(fderiv ℝ F (z t (x w)) (d (x w)) : ℂ)) ∂P
  have der (t : ℝ) : HasDerivAt H (D t) t := by
    simp only [H, D, integral_fintype Integrable.of_finite]
    refine .fun_sum fun w _ => HasDerivAt.const_smul _ (HasDerivAt.const_mul _ (HasDerivAt.const_mul _ ?_))
    have dz : HasDerivAt (fun t => z t (x w)) (d (x w)) t := by
      simpa [z] using (((hasDerivAt_id' t).smul_const (d (x w))).const_add (fun _ : J => u (x w) α))
    exact (((hf.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t dz).ofReal_comp)
  have est (t : ℝ) (ht : t ∈ Set.Ico (0:ℝ) 1) : ‖D t‖ ≤ Fintype.card J*(2*(4*((1+|τ|)^2*M)*δ)) := by
    let L : Pt ι →L[ℝ] (J → ℝ) := ContinuousLinearMap.pi fun j =>
      (1-t) • crd α + t • crd (r j)
    have nL : ‖L‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
      rw [one_mul]
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
      change ‖(1-t) • crd α y + t • crd (r j) y‖ ≤ _
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.1, Real.norm_of_nonneg (sub_nonneg.2 ht.2.le)]
      have a i : ‖crd i y‖ ≤ ‖y‖ := (norm_le_pi_norm y.1 i).trans (norm_fst_le y)
      nlinarith [a α, a (r j), ht.1, ht.2]
    let φ (j : J) (y : Pt ι) := g y*(fderiv ℝ F (z t y) (Pi.single j 1) : ℂ)
    have tame (j : J) : Tame (φ j) (4*((1+|τ|)^2*M)) := by
      have tg : Tame g ((1+|τ|)^2) := by
        rw [show g = wave (0 : ι → ℝ) τ 0 by funext y; simp [g, wave]]
        simpa using wave_tame (0 : ι → ℝ) τ 0
      have ez : z t = fun y => L y+z t 0 := by
        funext y j; simp [L, z, d, u, crd]; ring
      unfold φ
      rw [ez]
      exact tg.mul (partial_tame hf bd j L _ nL)
    have each (j : J) := h.difference (hr j) ha (tame j) (by
      intro i hi y a
      have e (k) (hk : prim k) : u (y+a • dir i) k = u y k := by
        have : k ≠ i := fun eq => hi (eq ▸ hk)
        simp [u, dir, this]
      have ez : z t (y+a • dir i) = z t y := by
        funext k; simp [z, d, e α ha, e _ (hr k)]
      unfold φ; rw [ez]; simp [g, dir])
    let term (j : J) w := (cut T (x w) : ℂ)*((d (x w) j : ℂ)*φ j (x w))
    have eq : D t = ∑ j, ∫ w, term j w ∂P := by
      rw [← FiniteMean.sum]
      refine integral_congr_ae (.of_forall fun w => ?_)
      have e (B : (J → ℝ) →L[ℝ] ℝ) : B (d (x w)) = ∑ j, d (x w) j*B (Pi.single j 1) := by
        have a : d (x w) = ∑ j, d (x w) j • (Pi.single j 1 : J → ℝ) := by
          ext j; simp [Pi.single_apply]
        exact (congrArg B a).trans (by simp)
      dsimp only; rw [e]; push_cast
      simp only [term, φ, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [eq]
    exact (norm_sum_le _ _).trans ((sum_le_sum fun j _ => each j).trans_eq (by simp))
  have b := norm_image_sub_le_of_norm_deriv_le_segment' (fun t _ => (der t).hasDerivWithinAt)
    est 1 ⟨zero_le_one, le_rfl⟩
  have one (y) : z 1 y = fun j => u y (r j) := by ext j; simp [z, d]
  simpa [H, one, show z 0 = fun y _ => u y α by funext y; simp [z], g, u] using b

/-- Full smooth vector test with a Fourier weight in the score. -/
theorem Tested.vector (τ : ℝ) (hv : 0 < v) (hρ : ρ^2 ≤ v) (r : J → ι) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] {x : Ω → Pt ι} {s : ι → ℝ} {prim : ι → Prop} {T δ : ℝ},
      Tested P x s prim T v ρ δ → 0 < δ → (∃ α, prim α) → (∀ j, prim (r j)) →
      (∫ w, 1-cut T (x w) ∂P) ≤ δ →
      ‖(∫ w, Complex.exp ((τ*(x w).2 : ℝ)*Complex.I) ∂P)-(Real.exp (-(τ^2/2)) : ℂ)‖ ≤ δ →
      ∀ {F : (J → ℝ) → ℝ} {M : ℝ}, ContDiff ℝ 3 F →
        (∀ k : ℕ, k ≤ 3 → ∀ y, ‖iteratedFDeriv ℝ k F y‖ ≤ M) →
      ‖(∫ w, Complex.exp ((τ*(x w).2 : ℝ)*Complex.I)*(F (fun j => (x w).1 (r j)+s (r j)) : ℂ) ∂P)-
        ∫ p, Complex.exp ((τ*p.2 : ℝ)*Complex.I)*(F (fun _ => p.1) : ℂ) ∂gaussPair v ρ‖ ≤ C*M*δ := by
  let b := ρ*τ/v
  let A := Real.exp (b^2*v/2)
  have hb : v*b = ρ*τ := by unfold b; field_simp
  have a0 : 0 ≤ A := (Real.exp_pos _).le
  refine ⟨1+Fintype.card J*(8*(1+|τ|)^2)+256*((1+|b|)^5*(1+|τ|)^2)*A+2*A, by positivity,
    fun {Ω _ _ _ P _ x s prim T δ} h d0 ⟨α,ha⟩ hr loss score {F M} hf bd => ?_⟩
  let ψ (p : ℝ) := F fun _ => p
  have jet : Jet 3 M 1 ψ := by
    let L : ℝ →L[ℝ] (J → ℝ) := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ
    have hl : ‖L‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
      rw [one_mul]
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun _ => le_rfl
    refine ⟨hf.comp L.contDiff, fun k hk y => ?_⟩
    rw [one_pow, mul_one, ← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    change ‖iteratedFDeriv ℝ k (F ∘ L) y‖ ≤ _
    rw [L.iteratedFDeriv_comp_right hf y (by exact_mod_cast hk)]
    exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (prod_le_one₀ (fun _ _ => norm_nonneg _)
        (fun _ _ => hl))).trans (bd k hk _))
  let g w := Complex.exp ((τ*(x w).2 : ℝ)*Complex.I)
  have ng w : ‖g w‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  let χ w := cut T (x w)
  have uncut (f : Ω → ℂ) (K : ℝ) (k0 : 0 ≤ K) (fk : ∀ w, ‖f w‖ ≤ K) :
      ‖(∫ w, (χ w : ℂ)*f w ∂P)-∫ w, f w ∂P‖ ≤ δ*K := by
    rw [← FiniteMean.sub]
    refine (FiniteMean.norm_le (g := fun w => (1-χ w)*K) fun w => ?_).trans ?_
    · rw [← sub_one_mul, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (cut_mem T (x w)).2)]
      exact mul_le_mul_of_nonneg_left (fk w) (sub_nonneg.2 (cut_mem _ _).2)
    · rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right loss k0
  have e1 := uncut (fun w => g w*(F (fun j => (x w).1 (r j)+s (r j)) : ℂ)) M jet.nonneg (fun w => by
    rw [norm_mul, ng, one_mul, Complex.norm_real]; simpa using bd 0 (by decide) (fun j => (x w).1 (r j)+s (r j)))
  rw [norm_sub_rev] at e1
  have e2 := h.segment ha r hr τ hf bd
  have e3 := line_rate h hv.le d0 ha hb le_rfl jet
  have e4 : ‖(∫ w, (χ w : ℂ)*g w ∂P)*(A*tiltedMean v b ψ)-
      (Real.exp (-(τ^2/2)) : ℂ)*(A*tiltedMean v b ψ)‖ ≤ (δ*1+δ)*(A*M) := by
    rw [← sub_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg a0]
    refine mul_le_mul ((norm_sub_le_norm_sub_add_norm_sub _ (∫ w, g w ∂P) _).trans
      (add_le_add (uncut g 1 zero_le_one (fun w => (ng w).le)) score))
      (mul_le_mul_of_nonneg_left (tiltedMean_bound jet.val) a0) (by positivity) (by positivity)
  rw [pair_line hv hρ hb jet.smooth.continuous]
  have tri {a b c : ℂ} {p q : ℝ} (l : ‖a-b‖ ≤ p) (r : ‖b-c‖ ≤ q) : ‖a-c‖ ≤ p+q :=
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add l r)
  exact (tri (tri (tri e1 e2) e3) e4).trans_eq (by unfold A; ring)

end SparseEdge.MicroLaw.Rate
