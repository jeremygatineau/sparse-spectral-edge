module

public import SparseEdge.Eigen.SoftLine
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The two alternatives in Jensen's formula

Use the same center for the segment and the disk by fixing the radius of
the mass estimate first. Continuity away from zeros turns the kernel
comparison into a pointwise bound when the count is small. -/

open MeasureTheory Filter Topology Metric Set
open scoped Real ENNReal
noncomputable section
namespace SparseEdge.Eigen

/-- Disk alternative with an explicit real center. -/
theorem disk_mass_at_real_center (ρ : ℝ) (hρ : 0 ≤ ρ) : ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧
    ∀ (Z : Multiset ℂ) (μ : Measure ℂ) (Λ : ℂ → ℝ), Girko Z μ Λ → ∀ A, 0 ≤ A →
      ENNReal.ofReal (π/2) ≤ volume {w ∈ closedBall ((4*(ρ+1) : ℝ) : ℂ) 1 | Λ w ≤ A} → μ (closedBall 0 R) ≤ .ofReal A →
      ∫ x in closedBall 0 ρ, Λ x ≤ C*A := by
  have R0 : 0 < 10*(ρ+1) := by positivity
  set I := ∫⁻ x, poleTop (10*(ρ+1)) x with hI
  have I1 : I ≠ ⊤ := (lintegral_poleTop R0).ne
  refine ⟨(10*(ρ+1))^2*(kerMass+2*π*((π/2)⁻¹*I.toReal)), 2*(10*(ρ+1)),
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

lemma zero_free_value {ρ M r : ℝ} {Z : Multiset ℂ} {μ : Measure ℂ} {Λ : ℂ → ℝ}
    (g : Girko Z μ Λ) (hr : 0 < r)
    (mass : ∫ x in closedBall 0 (ρ+r), Λ x ≤ M)
    {w : ℂ} (h : ‖w‖ ≤ ρ) (far : ∀ z ∈ Z, r ≤ ‖z-w‖) (cont : ContinuousAt Λ w) :
    Λ w ≤ (Real.exp 4/r^2)*M/kerMass := by
  rw [le_div_iff₀ kerMass_pos, mul_comm]
  have b : ∫ x, Λ x*ker r (x-w) ≤ (Real.exp 4/r^2)*(M) := by
    calc _ ≤ ∫ x, (closedBall 0 (ρ+r)).indicator (fun x => (Real.exp 4/r^2)*Λ x) x := by
          refine integral_mono (integrable_mul_ker g.integrable hr w) ((integrable_indicator_iff
            measurableSet_closedBall).2 ((g.integrable.integrableOn_isCompact (isCompact_closedBall _ _)).const_mul _))
            fun x => ?_
          by_cases hx : x ∈ closedBall (0:ℂ) (ρ+r)
          · rw [indicator_of_mem hx, mul_comm]
            exact mul_le_mul_of_nonneg_right (ker_le hr _) (g.nonneg x)
          · rw [indicator_of_notMem hx, ker_zero hr (.inr ?_), mul_zero]
            have := norm_sub_norm_le x w
            rw [mem_closedBall_zero_iff, not_le] at hx; linarith
      _ ≤ _ := by
          rw [integral_indicator measurableSet_closedBall, integral_const_mul]
          exact mul_le_mul_of_nonneg_left mass (by positivity)
  have p (n : ℕ) : 0 < r/((n:ℝ)+1) := by positivity
  have t : Tendsto (fun n : ℕ => r/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  refine le_of_tendsto (tendsto_ker_of_continuousAt g.integrable cont _ p t) (.of_forall fun n => ?_)
  have l : r/((n:ℝ)+1) ≤ r := div_le_self hr.le (by linarith [n.cast_nonneg (α := ℝ)])
  have z : (Z.map fun z => radial r (r/((n:ℝ)+1)) (z-w)).sum ≤ 0 := by
    refine (Multiset.sum_map_le_sum_map (fun z => radial r (r/((n:ℝ)+1)) (z-w))
      (fun _ => (0:ℝ)) ?_).trans (by simp)
    intro z hz
    have sep := far z hz
    exact (radial_le_pole _ _ (norm_pos_iff.1 (by linarith : 0 < ‖z-w‖))).trans_eq (pole_zero hr sep)
  rw [g.kernels (p n) l w]
  exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (sub_nonpos.2 (z.trans (integral_nonneg fun x => radial_nonneg (p n) l _))))).trans b

/-- The count and L² estimate, with pointwise control in the zero-free case.
The real-valued representative of the potential is tested away from its poles. -/
theorem jensen_full (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ∃ q C R : ℝ, 0 < C ∧ 0 ≤ R ∧
    ∀ (Z : Multiset ℂ) (μ : Measure ℂ) (Λ : ℂ → ℝ), Girko Z μ Λ →
    (∀ w, w ∉ Z → ContinuousAt Λ w) → ∀ A, 0 ≤ A → μ (closedBall 0 R) ≤ .ofReal A →
    ((∃ V : Set ℝ, MeasurableSet V ∧ 1 ≤ volume (V ∩ Icc (q-1) (q+1)) ∧
      ∀ t ∈ V, Λ t ≤ A ∧ (t:ℂ) ∉ Z) ∨
      ENNReal.ofReal (π/2) ≤ volume {w ∈ closedBall (q:ℂ) 1 | Λ w ≤ A}) →
    IntegrableOn (fun x => Λ x^2) (closedBall 0 ρ) ∧
    ((Z.filter fun z => ‖z‖ ≤ ρ).card : ℝ) + √(∫ x in closedBall 0 ρ, Λ x^2) ≤ C*A ∧
    (C*A < 1 → (∀ z ∈ Z, ρ < ‖z‖) ∧ ∀ w, ‖w‖ ≤ ρ → Λ w ≤ C*A) := by
  obtain ⟨a,r,a0,r0,card⟩ := card_bound (ρ+1) (by positivity)
  obtain ⟨b,s,b0,s0,sq⟩ := square_bound ρ hρ
  let L := max r (max s (ρ+1))
  have L0 : 0 ≤ L := r0.trans (le_max_left _ _)
  obtain ⟨c,u,c0,u0,line⟩ := real_mass_bound L L0
  obtain ⟨d,v,d0,v0,disk⟩ := disk_mass_at_real_center L L0
  let M := c+d+1
  let K := Real.exp 4/kerMass
  have kp := kerMass_pos
  have K0 : 0 < K := by unfold K; positivity
  have M0 : 0 < M := by unfold M; positivity
  refine ⟨4*(L+1),(a+√b+K)*M,max L (max u v),by positivity,L0.trans (le_max_left _ _),
    fun Z μ Λ g cont A A0 hμ good => ?_⟩
  have mu {t} (ht : t ≤ max L (max u v)) :=
    (measure_mono (μ := μ) (closedBall_subset_closedBall (x := (0:ℂ)) ht)).trans hμ
  have mass : ∫ x in closedBall 0 L, Λ x ≤ M*A := by
    rcases good with ⟨V,mV,hV,h⟩ | h
    · refine (line Z μ Λ g A A0 V mV hV (fun t ht => ⟨(h t ht).1,cont _ (h t ht).2⟩)
        (mu (le_max_of_le_right (le_max_left _ _)))).trans ?_
      exact mul_le_mul_of_nonneg_right (by unfold M; linarith) A0
    · refine (disk Z μ Λ g A A0 h (mu (le_max_of_le_right (le_max_right _ _)))).trans ?_
      exact mul_le_mul_of_nonneg_right (by unfold M; linarith) A0
  have sub {t} (ht : t ≤ L) := (g.setIntegral_mono ht).trans mass
  have small {t} (ht : t ≤ L) := (mu (ht.trans (le_max_left _ _))).trans
    (ENNReal.ofReal_le_ofReal (show A ≤ M*A from le_mul_of_one_le_left A0 (by unfold M; linarith)))
  have lr : r ≤ L := le_max_left _ _
  have ls : s ≤ L := le_max_of_le_right (le_max_left _ _)
  have few := card Z μ Λ g (M*A) (by positivity) (small lr) (sub lr)
  obtain ⟨int,bound⟩ := sq Z μ Λ g (M*A) (by positivity) (small ls) (sub ls)
  have extra : 0 ≤ K*(M*A) := by positivity
  have root : 0 ≤ √b*(M*A) := by positivity
  refine ⟨int,?_,fun hA => ?_⟩
  · have f : ((Z.filter fun z => ‖z‖ ≤ ρ).card : ℝ) ≤ a*(M*A) := by
      refine le_trans ?_ few
      exact_mod_cast Multiset.card_le_card (Multiset.monotone_filter_right Z fun z hz => by linarith)
    have e := Real.sqrt_le_sqrt bound
    rw [Real.sqrt_mul b0, Real.sqrt_sq (by positivity)] at e
    linarith
  have none : Z.filter (fun z => ‖z‖ ≤ ρ+1) = 0 := by
    rw [← Multiset.card_eq_zero]
    have : ((Z.filter fun z => ‖z‖ ≤ ρ+1).card : ℝ) < 1 := by linarith
    exact_mod_cast Nat.lt_one_iff.1 (by exact_mod_cast this)
  have far : ∀ z ∈ Z, ρ+1 < ‖z‖ := fun z hz => not_le.1 fun h => Multiset.filter_eq_nil.1 none z hz h
  refine ⟨fun z hz => by linarith [far z hz], fun w hw => ?_⟩
  have e := zero_free_value g one_pos (sub (le_max_of_le_right (le_max_right _ _))) hw
    (fun z hz => by linarith [far z hz, norm_sub_norm_le z w])
    (cont w fun hz => by linarith [far w hz])
  rw [one_pow, div_one, mul_div_right_comm] at e
  have : 0 ≤ a*(M*A) := by positivity
  change Λ w ≤ K*(M*A) at e
  linarith

end SparseEdge.Eigen
