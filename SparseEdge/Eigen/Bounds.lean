module

public import Mathlib.Algebra.Order.Chebyshev
public import SparseEdge.Eigen.Potential
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Local bounds from one good disk

Let Z = μ - (2π)⁻¹ Δ Λ with Λ, μ ≥ 0. If Λ ≤ A on half of a fixed disk and μ has mass at most A in a large disk, then on
a smaller disk about zero ∫ Λ ≤ C A and ∫ (Λ-k)⁺ ≤ C A²/k (`local_bounds`), and the number of zeros is at most C A
(`count_bound`). The first bound is `Girko.average_le` at a good point far from zero, where the annulus covers the disk.
The good point may be taken from any measure with bounded logarithmic potential (`mass_bound_of`), for instance from a
segment. The second bound is `Girko.value_le`: Λ is bounded by the zeros nearby, each with a square integrable
singularity, so ∫ Λ² ≤ C A² (`square_bound`). No estimate of small singular values enters. -/

open MeasureTheory Filter Topology Metric Set
open scoped Real Laplacian ENNReal
noncomputable section
namespace SparseEdge.Eigen
variable {R s : ℝ} {Λ : ℂ → ℝ} {Z : Multiset ℂ} {μ : Measure ℂ} {f : ℂ → ℝ}

lemma Girko.locallyFinite (h : Girko Z μ Λ) : IsLocallyFiniteMeasure μ :=
  ⟨fun x => ⟨closedBall 0 (‖x‖+1), mem_of_superset (ball_mem_nhds x one_pos) fun y hy => by
    have a := mem_ball_iff_norm.1 hy
    have b := norm_sub_norm_le y x
    simpa using (by linarith : ‖y‖ ≤ ‖x‖+1), h.finite _⟩⟩

/-- A finite multiset is a finite list of points. -/
lemma exists_points (Z : Multiset ℂ) : ∃ x : Fin Z.card → ℂ, ∀ f : ℂ → ℝ, (Z.map f).sum = ∑ i, f (x i) := by
  induction Z using Quotient.inductionOn with
  | h l => exact ⟨fun i => l[i], fun f => by
      change (l.map f).sum = ∑ i : Fin l.length, f l[i]
      rw [← List.sum_ofFn, ← List.ofFn_getElem_eq_map]
      rfl⟩

/-! ### Test functions -/

lemma Test.laplacian_continuous (h : Test f) : Continuous (Δ f) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  have := h.smooth.continuous_iteratedFDeriv (m := 2) (by simp)
  fun_prop

lemma Test.laplacian_zero {x : ℂ} (h : x ∉ tsupport f) : (Δ f) x = 0 := by
  have e : f =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 h
  rw [(InnerProductSpace.laplacian_congr_nhds e).eq_of_nhds]
  simp

/-- A test function and its Laplacian are bounded, and vanish outside of a disk. -/
lemma Test.bounded (h : Test f) : ∃ S R, 0 ≤ S ∧ 0 ≤ R ∧ ∀ x, |f x| ≤ S ∧ |(Δ f) x| ≤ S ∧
    (R < ‖x‖ → f x = 0 ∧ (Δ f) x = 0) := by
  obtain ⟨a, ha⟩ := h.compact.exists_bound_of_continuous h.smooth.continuous
  have cl : HasCompactSupport (Δ f) := HasCompactSupport.of_support_subset_isCompact h.compact
    fun x hx => by_contra fun c => hx (Test.laplacian_zero c)
  obtain ⟨b, hb⟩ := cl.exists_bound_of_continuous h.laplacian_continuous
  obtain ⟨R, hR⟩ := h.compact.isBounded.subset_closedBall 0
  refine ⟨max a b, max R 0, ((norm_nonneg _).trans (ha 0)).trans (le_max_left _ _), le_max_right _ _, fun x =>
    ⟨(ha x).trans (le_max_left _ _), (hb x).trans (le_max_right _ _), fun hx => ?_⟩⟩
  have : x ∉ tsupport f := fun c => by
    have := hR c
    rw [mem_closedBall_zero_iff] at this
    exact absurd ((le_max_left R 0).trans_lt hx) this.not_gt
  exact ⟨image_eq_zero_of_notMem_tsupport this, Test.laplacian_zero this⟩

lemma Girko.setIntegral_nonneg (h : Girko Z μ Λ) (s : Set ℂ) : 0 ≤ ∫ x in s, Λ x := integral_nonneg h.nonneg

lemma Girko.integrableOn (h : Girko Z μ Λ) (R : ℝ) : IntegrableOn Λ (closedBall 0 R) :=
  h.integrable.integrableOn_isCompact (isCompact_closedBall _ _)

lemma Girko.setIntegral_mono (h : Girko Z μ Λ) {t r : ℝ} (ht : t ≤ r) :
    ∫ x in closedBall 0 t, Λ x ≤ ∫ x in closedBall 0 r, Λ x :=
  setIntegral_mono_set (h.integrableOn r) (.of_forall h.nonneg) (.of_forall (closedBall_subset_closedBall ht))

/-- An integral against Λ of a bounded function that vanishes outside of a disk. -/
lemma Girko.abs_integral_le (h : Girko Z μ Λ) {g : ℂ → ℝ} {S R : ℝ} (hS : ∀ x, |g x| ≤ S)
    (hR : ∀ x, R < ‖x‖ → g x = 0) : |∫ x, Λ x*g x| ≤ S*∫ x in closedBall 0 R, Λ x := by
  rw [← integral_const_mul, ← integral_indicator measurableSet_closedBall, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((integrable_indicator_iff measurableSet_closedBall).2
    ((h.integrableOn R).const_mul S)) (.of_forall fun x => ?_)
  by_cases hx : x ∈ closedBall (0:ℂ) R
  · rw [indicator_of_mem hx, norm_mul, Real.norm_of_nonneg (h.nonneg x), mul_comm]
    exact mul_le_mul_of_nonneg_right (hS x) (h.nonneg x)
  · rw [indicator_of_notMem hx, hR x (by simpa using hx)]; simp

/-- The sum of a test function over the zeros is bounded by the local masses of μ and Λ. -/
theorem count_bound (h : Test f) : ∃ C R, 0 ≤ C ∧ 0 ≤ R ∧ ∀ (Z : Multiset ℂ) (μ : Measure ℂ) (Λ : ℂ → ℝ), Girko Z μ Λ →
    ∀ A, 0 ≤ A → μ (closedBall 0 R) ≤ .ofReal A → ∫ x in closedBall 0 R, Λ x ≤ A → |(Z.map f).sum| ≤ C*A := by
  obtain ⟨S, R, S0, R0, b⟩ := h.bounded
  refine ⟨S+(2*π)⁻¹*S, R, by positivity, R0, fun Z μ Λ g A A0 hμ hΛ => ?_⟩
  have := g.locallyFinite
  have a : |∫ x, f x ∂μ| ≤ S*A := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall 0 R)
      fun x hx => ((b x).2.2 (by simpa using hx)).1]
    refine (norm_setIntegral_le_of_norm_le_const (f := f) (g.finite R) fun x _ => (b x).1).trans ?_
    gcongr
    exact ENNReal.toReal_le_of_le_ofReal A0 hμ
  have c := g.abs_integral_le (g := Δ f) (fun x => (b x).2.1) (fun x hx => ((b x).2.2 hx).2)
  rw [g.green f h]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos (by positivity : 0 < (2*π)⁻¹), add_mul, mul_assoc]
  gcongr
  exact c.trans (by gcongr)

/-- The number of zeros in a disk. -/
theorem card_bound (ρ : ℝ) (hρ : 0 ≤ ρ) : ∃ C R, 0 ≤ C ∧ 0 ≤ R ∧
    ∀ (Z : Multiset ℂ) (μ : Measure ℂ) (Λ : ℂ → ℝ), Girko Z μ Λ → ∀ A, 0 ≤ A → μ (closedBall 0 R) ≤ .ofReal A →
      ∫ x in closedBall 0 R, Λ x ≤ A → ((Z.filter fun z => ‖z‖ ≤ ρ).card : ℝ) ≤ C*A := by
  let χ : ContDiffBump (0:ℂ) := ⟨ρ+1, ρ+2, by positivity, by linarith⟩
  obtain ⟨C, R, C0, R0, h⟩ := count_bound (f := χ) ⟨χ.contDiff, χ.hasCompactSupport⟩
  refine ⟨C, R, C0, R0, fun Z μ Λ g A A0 hμ hΛ => le_trans ?_ ((le_abs_self _).trans (h Z μ Λ g A A0 hμ hΛ))⟩
  have e := Multiset.filter_add_not (fun z : ℂ => ‖z‖ ≤ ρ) Z
  conv_rhs => rw [← e, Multiset.map_add, Multiset.sum_add]
  have a : ((Z.filter fun z => ‖z‖ ≤ ρ).map χ).sum = (Z.filter fun z => ‖z‖ ≤ ρ).card := by
    rw [Multiset.map_congr rfl (g := fun _ => (1:ℝ)) fun z hz => χ.one_of_mem_closedBall ?_]
    · simp
    · exact mem_closedBall_zero_iff.2 ((Multiset.mem_filter.1 hz).2.trans (by simp [χ]))
  rw [a]
  exact le_add_of_nonneg_right (Multiset.sum_nonneg fun y hy => by
    obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hy; exact χ.nonneg)

/-! ### The local mass of Λ -/

/-- **Good points control the integral of Λ over a disk.** Let ν be a measure near q = 4(ρ+1) with bounded logarithmic
potential. Suppose that on a set V with ν(V) ≥ c we have Λ ≤ A and the inequality of `average_le`. Then the integral of Λ
over the disk of radius ρ is at most C A. -/
theorem mass_bound_of {ρ : ℝ} (hρ : 0 ≤ ρ) (ν : Measure ℂ) [IsFiniteMeasure ν] {J c : ℝ} (J0 : 0 ≤ J) (c0 : 0 < c)
    (hν : ∀ᵐ w ∂ν, w ∈ closedBall ((4*(ρ+1) : ℝ) : ℂ) 1)
    (hJ : ∀ x, ∫⁻ w, poleTop (10*(ρ+1)) (x-w) ∂ν ≤ .ofReal J) (g : Girko Z μ Λ) {A : ℝ} (A0 : 0 ≤ A) {V : Set ℂ}
    (mV : NullMeasurableSet V ν) (hV : .ofReal c ≤ ν V) (hΛ : ∀ᵐ w ∂ν, w ∈ V → Λ w ≤ A ∧ ∀ B, 0 ≤ B →
      ∫⁻ x, poleTop (10*(ρ+1)) (x-w) ∂μ ≤ .ofReal B → ∫ x, Λ x*ker (10*(ρ+1)) (x-w) ≤ kerMass*Λ w+2*π*B)
    (hμ : μ (closedBall 0 (2*(10*(ρ+1)))) ≤ .ofReal A) :
    ∫ x in closedBall 0 ρ, Λ x ≤ (10*(ρ+1))^2*(kerMass+2*π*(c⁻¹*J))*A := by
  let q : ℂ := ((4*(ρ+1) : ℝ) : ℂ)
  have nq : ‖q‖ = 4*(ρ+1) := by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  set R := 10*(ρ+1) with hR
  have R0 : 0 < R := by positivity
  have := g.locallyFinite
  have mp : Measurable fun p : ℂ × ℂ => poleTop R (p.2-p.1) :=
    (measurable_poleTop R).comp (measurable_snd.sub measurable_fst)
  have V0 : ν V ≠ 0 := ((ENNReal.ofReal_pos.2 c0).trans_le hV).ne'
  have total : ∫⁻ w in V, ∫⁻ x, poleTop R (x-w) ∂μ ∂ν ≤ .ofReal J*.ofReal A := by
    calc _ ≤ ∫⁻ w, ∫⁻ x, poleTop R (x-w) ∂μ ∂ν := setLIntegral_le_lintegral _ _
      _ = ∫⁻ x, (∫⁻ w, poleTop R (x-w) ∂ν) ∂μ := lintegral_lintegral_swap mp.aemeasurable
      _ ≤ ∫⁻ x, (closedBall 0 (2*R)).indicator (fun _ => .ofReal J) x ∂μ := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ closedBall (0:ℂ) (2*R)
        · rw [indicator_of_mem hx]; exact hJ x
        · rw [indicator_of_notMem hx, nonpos_iff_eq_zero, lintegral_congr_ae (g := fun _ => 0)
            (hν.mono fun w hw => ?_), lintegral_zero]
          have a := mem_closedBall_iff_norm.1 hw
          have b := norm_sub_norm_le w q
          have c := norm_sub_norm_le x w
          have d : 2*R < ‖x‖ := by simpa using hx
          have far : R ≤ ‖x-w‖ := by linarith
          simp only
          rw [poleTop, ite_eq_right (norm_pos_iff.1 (R0.trans_le far)), pole_zero R0 far, ENNReal.ofReal_zero]
      _ = .ofReal J*μ (closedBall 0 (2*R)) := lintegral_indicator_const measurableSet_closedBall _
      _ ≤ _ := by gcongr
  have all : ∀ᵐ w ∂ν.restrict V, w ∈ closedBall q 1 ∧ Λ w ≤ A ∧ ∀ B, 0 ≤ B → ∫⁻ x, poleTop R (x-w) ∂μ ≤ .ofReal B →
      ∫ x, Λ x*ker R (x-w) ≤ kerMass*Λ w+2*π*B := by
    filter_upwards [ae_restrict_mem₀ mV, ae_restrict_of_ae hν, ae_restrict_of_ae hΛ] with w a b c
    exact ⟨b, c a⟩
  obtain ⟨w, hw, le⟩ := exists_notMem_null_le_laverage (μ := ν.restrict V)
    (by simpa [Measure.restrict_eq_zero] using V0) (mp.lintegral_prod_right' (ν := μ)).aemeasurable (ae_iff.1 all)
  obtain ⟨near, low, good⟩ := not_not.1 hw
  have small : ∫⁻ x, poleTop R (x-w) ∂μ ≤ .ofReal (c⁻¹*J*A) := by
    refine le.trans ?_
    rw [laverage_eq, Measure.restrict_apply_univ, ENNReal.div_eq_inv_mul, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos c0, mul_assoc]
    gcongr
  have a := good _ (by positivity) small
  have cover : ∫ x in closedBall 0 ρ, Λ x ≤ R^2*∫ x, Λ x*ker R (x-w) := by
    rw [← integral_const_mul, ← integral_indicator measurableSet_closedBall]
    refine integral_mono ((integrable_indicator_iff measurableSet_closedBall).2 (g.integrableOn ρ))
      ((integrable_mul_ker g.integrable R0 w).const_mul _) fun x => ?_
    by_cases hx : x ∈ closedBall (0:ℂ) ρ
    · rw [indicator_of_mem hx]
      have hx := mem_closedBall_zero_iff.1 hx
      have a := mem_closedBall_iff_norm.1 near
      have b := norm_sub_norm_le q w
      have c := norm_sub_norm_le w x
      have d := norm_sub_le x w
      have e := norm_sub_norm_le w q
      rw [norm_sub_rev] at b c
      have k := ker_ge R0 (x := x-w) (by linarith) (by linarith)
      rw [div_le_iff₀ (by positivity)] at k
      nlinarith [g.nonneg x]
    · rw [indicator_of_notMem hx]
      exact mul_nonneg (by positivity) (mul_nonneg (g.nonneg x) (ker_nonneg _ _))
  refine cover.trans ?_
  rw [mul_assoc]
  gcongr
  refine a.trans ?_
  have := mul_le_mul_of_nonneg_left low kerMass_pos.le
  linarith

/-- One disk on which Λ is often small controls the integral of Λ over another disk. -/
theorem mass_bound (ρ : ℝ) (hρ : 0 ≤ ρ) : ∃ (q : ℂ) (C R : ℝ), 0 ≤ C ∧ 0 ≤ R ∧
    ∀ (Z : Multiset ℂ) (μ : Measure ℂ) (Λ : ℂ → ℝ), Girko Z μ Λ → ∀ A, 0 ≤ A →
      ENNReal.ofReal (π/2) ≤ volume {w ∈ closedBall q 1 | Λ w ≤ A} → μ (closedBall 0 R) ≤ .ofReal A →
      ∫ x in closedBall 0 ρ, Λ x ≤ C*A := by
  have R0 : 0 < 10*(ρ+1) := by positivity
  set I := ∫⁻ x, poleTop (10*(ρ+1)) x with hI
  have I1 : I ≠ ⊤ := (lintegral_poleTop R0).ne
  refine ⟨((4*(ρ+1) : ℝ) : ℂ), (10*(ρ+1))^2*(kerMass+2*π*((π/2)⁻¹*I.toReal)), 2*(10*(ρ+1)),
    by have := kerMass_pos; positivity, by positivity, fun Z μ Λ g A A0 hV hμ => ?_⟩
  · have : IsFiniteMeasure (volume.restrict (closedBall ((4*(ρ+1) : ℝ) : ℂ) 1)) := ⟨by
      rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
    refine mass_bound_of hρ (volume.restrict (closedBall ((4*(ρ+1) : ℝ) : ℂ) 1)) (ENNReal.toReal_nonneg (a := I))
      (by positivity : 0 < π/2) (ae_restrict_mem measurableSet_closedBall) (fun x => ?_) g A0
      (V := {w | Λ w ≤ A}) ?_ ?_ (ae_restrict_of_ae ((g.average_le R0).mono fun w hw h => ⟨h, hw⟩)) hμ
    · rw [ENNReal.ofReal_toReal I1]
      exact (setLIntegral_le_lintegral _ _).trans_eq (lintegral_sub_left_eq_self (poleTop _) x)
    · exact (g.integrable.aestronglyMeasurable.aemeasurable.nullMeasurable measurableSet_Iic).mono_ac
        Measure.absolutelyContinuous_restrict
    · rw [Measure.restrict_apply₀' measurableSet_closedBall.nullMeasurableSet, inter_comm]; exact hV

/-! ### The upper tail of Λ -/

/-- The norm of Λ in L², from the local masses of Λ and μ. -/
theorem square_bound (ρ : ℝ) (hρ : 0 ≤ ρ) : ∃ C R, 0 ≤ C ∧ 0 ≤ R ∧
    ∀ (Z : Multiset ℂ) (μ : Measure ℂ) (Λ : ℂ → ℝ), Girko Z μ Λ → ∀ A, 0 ≤ A → μ (closedBall 0 R) ≤ .ofReal A →
      ∫ x in closedBall 0 R, Λ x ≤ A →
        IntegrableOn (fun x => Λ x^2) (closedBall 0 ρ) ∧ ∫ x in closedBall 0 ρ, Λ x^2 ≤ C*A^2 := by
  obtain ⟨a, r, a0, r0, card⟩ := card_bound (ρ+1) (by positivity)
  have c0 := kerMass_pos
  set c := kerMass
  set J := ∫ x, pole 1 x^2 with hJ
  have J0 : 0 ≤ J := integral_nonneg fun _ => sq_nonneg _
  set b := 2*Real.exp 4^2/c^2 with hb
  set e := 2*(2*π)^2*a/c^2 with he
  refine ⟨b*(π*ρ^2)+e*a*J, max r (ρ+1), by positivity, r0.trans (le_max_left _ _), fun Z μ Λ g A A0 hμ hΛ => ?_⟩
  have sub {t : ℝ} (ht : t ≤ max r (ρ+1)) : ∫ x in closedBall 0 t, Λ x ≤ A :=
    (g.setIntegral_mono ht).trans hΛ
  have num := card Z μ Λ g A A0
    ((measure_mono (closedBall_subset_closedBall (le_max_left _ _))).trans hμ) (sub (le_max_left _ _))
  set Z' := Z.filter fun z => ‖z‖ ≤ ρ+1 with hZ'
  obtain ⟨x, hx⟩ := exists_points Z'
  have point : ∀ᵐ w : ℂ, w ∈ closedBall (0:ℂ) ρ → Λ w^2 ≤ b*A^2+e*A*∑ i, pole 1 (x i-w)^2 := by
    filter_upwards [g.value_le one_pos] with w hw hwρ
    have hwρ := mem_closedBall_zero_iff.1 hwρ
    have near : (Z.map fun z => pole 1 (z-w)).sum = ∑ i, pole 1 (x i-w) := by
      rw [← hx fun z => pole 1 (z-w), ← Multiset.filter_add_not (fun z : ℂ => ‖z‖ ≤ ρ+1) Z, Multiset.map_add,
        Multiset.sum_add, add_eq_left]
      refine Multiset.sum_eq_zero fun y hy => ?_
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hy
      have := norm_sub_norm_le z w
      exact pole_zero one_pos (by linarith [not_le.1 (Multiset.mem_filter.1 hz).2])
    have avg : ∫ y, Λ y*ker 1 (y-w) ≤ Real.exp 4*A := by
      refine ((le_abs_self _).trans (g.abs_integral_le (S := Real.exp 4) (R := ρ+1) (fun y => ?_) fun y hy => ?_)).trans
        (by gcongr; exact sub (le_max_right _ _))
      · rw [abs_of_nonneg (ker_nonneg _ _)]; simpa using ker_le one_pos (y-w)
      · have := norm_sub_norm_le y w
        exact ker_zero one_pos (.inr (by linarith))
    rw [near] at hw
    set s := ∑ i, pole 1 (x i-w) with hs
    have s0 : 0 ≤ s := Finset.sum_nonneg fun i _ => pole_nonneg _ _
    have cs : s^2 ≤ a*A*∑ i, pole 1 (x i-w)^2 := by
      refine sq_sum_le_card_mul_sum_sq.trans ?_
      rw [Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right num (Finset.sum_nonneg fun i _ => sq_nonneg _)
    have sq : (c*Λ w)^2 ≤ 2*(Real.exp 4*A)^2+2*(2*π*s)^2 := by
      have l := g.nonneg w
      calc (c*Λ w)^2 ≤ (Real.exp 4*A+2*π*s)^2 := by gcongr; linarith
        _ ≤ _ := by nlinarith [sq_nonneg (Real.exp 4*A-2*π*s)]
    calc Λ w^2 = (c*Λ w)^2/c^2 := by field_simp
      _ ≤ (2*(Real.exp 4*A)^2+2*(2*π)^2*(a*A*∑ i, pole 1 (x i-w)^2))/c^2 := by
        gcongr
        refine sq.trans ?_
        rw [mul_pow (2*π) s]
        have : (2*π)^2*s^2 ≤ (2*π)^2*(a*A*∑ i, pole 1 (x i-w)^2) := by gcongr
        linarith
      _ = _ := by rw [hb, he]; ring
  have ip (i) : Integrable fun w => pole 1 (x i-w)^2 := (integrable_pole_sq one_pos).comp_sub_left (x i)
  have is : Integrable fun w => ∑ i, pole 1 (x i-w)^2 := integrable_finsetSum _ fun i _ => ip i
  have vol : IntegrableOn (fun _ : ℂ => b*A^2) (closedBall 0 ρ) := integrableOn_const measure_closedBall_lt_top.ne
  have ib : IntegrableOn (fun w => b*A^2+e*A*∑ i, pole 1 (x i-w)^2) (closedBall 0 ρ) :=
    vol.add (is.integrableOn.const_mul _)
  have point := (ae_restrict_iff' measurableSet_closedBall).2 point
  have im : IntegrableOn (fun w => Λ w^2) (closedBall 0 ρ) :=
    ib.mono' ((g.integrableOn ρ).aestronglyMeasurable.pow 2) (point.mono fun w hw => by
      rwa [Real.norm_of_nonneg (sq_nonneg _)])
  refine ⟨im, ?_⟩
  calc ∫ w in closedBall 0 ρ, Λ w^2
      ≤ ∫ w in closedBall 0 ρ, (b*A^2+e*A*∑ i, pole 1 (x i-w)^2) :=
        setIntegral_mono_ae_restrict im ib point
    _ ≤ b*A^2*(π*ρ^2)+e*A*(a*A*J) := by
      rw [integral_add vol (is.integrableOn.const_mul _), setIntegral_const, smul_eq_mul, integral_const_mul]
      refine add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_left ?_ (by positivity))
      · rw [measureReal_def, Complex.volume_closedBall]
        simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hρ, ENNReal.coe_toReal,
          NNReal.coe_real_pi]
        ring
      · refine (setIntegral_le_integral is (.of_forall fun w => Finset.sum_nonneg fun i _ => sq_nonneg _)).trans ?_
        rw [integral_finsetSum _ fun i _ => ip i]
        simp only [integral_sub_left_eq_self (fun w => pole 1 w^2)]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right num J0
    _ = _ := by ring

/-- The part of Λ above the level k, from the local masses of Λ and μ. -/
theorem tail_bound (ρ : ℝ) (hρ : 0 ≤ ρ) : ∃ C R, 0 ≤ C ∧ 0 ≤ R ∧
    ∀ (Z : Multiset ℂ) (μ : Measure ℂ) (Λ : ℂ → ℝ), Girko Z μ Λ → ∀ A, 0 ≤ A → μ (closedBall 0 R) ≤ .ofReal A →
      ∫ x in closedBall 0 R, Λ x ≤ A → ∀ k > 0, ∫ x in closedBall 0 ρ, max (Λ x-k) 0 ≤ C*A^2/k := by
  obtain ⟨C, R, C0, R0, h⟩ := square_bound ρ hρ
  refine ⟨C, R, C0, R0, fun Z μ Λ g A A0 hμ hΛ k k0 => ?_⟩
  obtain ⟨i, b⟩ := h Z μ Λ g A A0 hμ hΛ
  rw [le_div_iff₀' k0, ← integral_const_mul]
  refine le_trans (integral_mono ((((g.integrableOn ρ).sub (integrableOn_const measure_closedBall_lt_top.ne)).sup
    (integrable_zero _ _ _)).const_mul k) i fun w => ?_) b
  change k*max (Λ w-k) 0 ≤ Λ w^2
  rcases le_total (Λ w-k) 0 with h | h
  · rw [max_eq_right h, mul_zero]; positivity
  · rw [max_eq_left h]; nlinarith [g.nonneg w]

/-- All local bounds from one good disk. -/
theorem local_bounds (ρ : ℝ) (hρ : 0 ≤ ρ) : ∃ (q : ℂ) (C R : ℝ), 0 ≤ C ∧ 0 ≤ R ∧
    ∀ (Z : Multiset ℂ) (μ : Measure ℂ) (Λ : ℂ → ℝ), Girko Z μ Λ → ∀ A, 0 ≤ A →
      ENNReal.ofReal (π/2) ≤ volume {w ∈ closedBall q 1 | Λ w ≤ A} → μ (closedBall 0 R) ≤ .ofReal A →
      (∫ x in closedBall 0 ρ, Λ x ≤ C*A) ∧ ∀ k > 0, ∫ x in closedBall 0 ρ, max (Λ x-k) 0 ≤ C*A^2/k := by
  obtain ⟨c, r, c0, r0, tail⟩ := tail_bound ρ hρ
  obtain ⟨q, C, R, C0, R0, mass⟩ := mass_bound (max r ρ) (r0.trans (le_max_left _ _))
  refine ⟨q, C+c*(C+1)^2, max R r, by positivity, R0.trans (le_max_left _ _), fun Z μ Λ g A A0 hV hμ => ?_⟩
  have m := mass Z μ Λ g A A0 hV ((measure_mono (closedBall_subset_closedBall (le_max_left _ _))).trans hμ)
  have sub {t : ℝ} (ht : t ≤ max r ρ) : ∫ x in closedBall 0 t, Λ x ≤ C*A :=
    (g.setIntegral_mono ht).trans m
  refine ⟨(sub (le_max_right _ _)).trans (by gcongr; exact le_add_of_nonneg_right (by positivity)), fun k k0 => ?_⟩
  refine (tail Z μ Λ g ((C+1)*A) (by positivity) (((measure_mono
    (closedBall_subset_closedBall (le_max_right _ _))).trans
    hμ).trans (ENNReal.ofReal_le_ofReal (by nlinarith))) ((sub (le_max_left _ _)).trans (by nlinarith)) k k0).trans ?_
  rw [mul_pow, ← mul_assoc]
  gcongr
  exact le_add_of_nonneg_left C0

end SparseEdge.Eigen
