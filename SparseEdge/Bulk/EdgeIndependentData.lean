module

public import SparseEdge.Bulk.EdgeCanonicalLaw
public import SparseEdge.Limit.PairSumMove
public import SparseEdge.Assembly.Radial

@[expose] public section


/-! # Independent circular windows, with shared samples within each direction -/
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped BoundedContinuousFunction NNReal
noncomputable section
namespace SparseEdge.Bulk.EdgeIndependent
open MicroLaw MicroLaw.Process Eigen Assembly Limit Limit.WindowPencil EdgeCanonical

variable {Γ I : Type*} [Fintype Γ] [Fintype I]

abbrev noise (Γ : Type*) [Fintype Γ] (m : ℕ) := Measure.pi fun _ : Γ => law m

def shift (d : ℝ) (center : Bool) (p : ℝ) : ℂ :=
  if center then 0 else ((p/(2*√(d/(d-1))) : ℝ) : ℂ)

abbrev Score := ℝ × ℝ
abbrev TestFn := PairParam → ℝ

def values (d : ℝ) (r : I → Γ) (f : I → TestFn) (center : I → Bool)
    (m : ℕ) (y : Score) (g : Γ → Index m → ℝ) (i : I) :=
  pairs (f i) 1 (shift d (center i) y.1) 1 (window m (g (r i)))

def mean (d : ℝ) (r : I → Γ) (f : I → TestFn) (center : I → Bool)
    (F : Score × (I → ℝ) →ᵇ ℝ) (m : ℕ) (y : Score) :=
  ∫ g, F (y, values d r f center m y g) ∂noise Γ m

variable (d : ℝ) (r : I → Γ) {f : I → TestFn} (cf : ∀ i, Continuous (f i))
  (sf : ∀ i, HasCompactSupport (f i)) (center : I → Bool) (F : Score × (I → ℝ) →ᵇ ℝ)

omit [Fintype Γ] [Fintype I] in
lemma measurable_values (m : ℕ) (cf : ∀ i, Continuous (f i)) :
    Measurable fun x : Score × (Γ → Index m → ℝ) => values d r f center m x.1 x.2 := by
  refine Measurable.of_eval fun i => ?_
  have mb : Measurable fun x : Score × (Γ → Index m → ℝ) => shift d (center i) x.1.1 := by
    unfold shift; split_ifs <;> fun_prop
  exact measurable_pairs (cf i) measurable_const mb measurable_const
    ((matrix_measurable m).comp ((measurable_pi_apply (r i)).comp measurable_snd)) measurable_const

lemma measurable_mean (m : ℕ) (cf : ∀ i, Continuous (f i)) :
    Measurable (mean d r f center F m) :=
  (F.continuous.measurable.comp (measurable_fst.prodMk
    (measurable_values d r center m cf))).stronglyMeasurable.integral_prod_right'.measurable

omit [Fintype I] in
lemma mean_bound (f : I → TestFn) (m : ℕ) (y : Score) : |mean d r f center F m y| ≤ ‖F‖ :=
  by unfold mean; exact (norm_integral_le_of_norm_le_const (.of_forall fun g => F.norm_coe_le_norm _)).trans (by simp)

def reference (r : I → Γ) (F : Score × (I → ℝ) →ᵇ ℝ) (y : Score) (D : I → TestData) :=
  ∫ u : Γ → I → ℝ, F (y, fun i => u (r i) i) ∂Measure.pi (fun _ => (limitLaw D : Measure (I → ℝ)))

lemma independent (y : Score) (D : I → TestData) :
    Tendsto (fun m => ∫ g, F (y, fun i => vector D m (g (r i)) i) ∂noise Γ m) atTop
      (𝓝 (reference r F y D)) := by
  let G : (Γ → I → ℝ) →ᵇ ℝ := F.compContinuous ⟨fun u => (y, fun i => u (r i) i), by fun_prop⟩
  have laws (_ : Γ) := (converge D).tendsto
  have joint := ((ProbabilityMeasure.continuous_pi (α := fun _ : Γ => I → ℝ)).tendsto _).comp
    (tendsto_pi_nhds.2 laws)
  have key := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 joint G
  have t : Tendsto (fun m => ∫ u, G u ∂Measure.pi (fun _ : Γ => (law m).map (vector D m))) atTop
      (𝓝 (∫ u, G u ∂Measure.pi (fun _ : Γ => (limitLaw D : Measure (I → ℝ)).map id))) := key
  simp only [Measure.map_id] at t
  exact t.congr fun m => pi_mean _ (fun _ => measurable_vector D m) G

private def trunc (f : TestFn) (b : ℂ) (K : ℕ) : MarkFamily :=
  fun k x => if k ≤ K then ∑ i, ∑ j, f (1*x.1 i+b,1*x.1 j+b,1*x.2 i j) else 0

lemma truncate {f : TestFn} (cf : Continuous f) (sf : HasCompactSupport f)
    (b : ℂ) {R : ℝ} (hr : 0 < R) (clear : Clear R) (K : ℕ)
    (out : ∀ x y z : ℂ, R < ‖x‖ ∨ R < ‖y‖ → f (1*x+b,1*y+b,1*z) = 0) :
    ∃ D : TestData, ∀ m g, diskSize R (window m g) ≤ K →
      D.eval m g = pairs f 1 b 1 (window m g) := by
  obtain ⟨B,hB⟩ := sf.exists_bound_of_continuous cf
  have ct (k) : Continuous (trunc f b K k) := by
    unfold trunc; split_ifs
    · exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        cf.comp (by fun_prop)
    · exact continuous_const
  have sym : SymmetricMarks (trunc f b K) := by
    intro k e u H
    simp only [trunc, Function.comp_apply]
    split_ifs
    · let a := fun i j => f (1*u i+b,1*u j+b,1*H i j)
      exact (Finset.sum_congr rfl fun i _ => Equiv.sum_comp e (a (e i))).trans
        (Equiv.sum_comp e (fun i => ∑ j, a i j))
    · rfl
  have bd (k x) : |trunc f b K k x| ≤ (K:ℝ)*(K*|B|) := by
    unfold trunc
    split_ifs with h
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ => (hB _).trans (le_abs_self B))).trans ?_
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      gcongr
    · simp [mul_nonneg,abs_nonneg]
  refine ⟨⟨R,hr,clear,trunc f b K,ct,sym,_,bd⟩,fun m g h => ?_⟩
  rw [pairs_inside _ _ (diskList_eq R (window m g)) out]
  simp only [TestData.eval,markedTest,markedValue,trunc,ite_eq_left h]

end SparseEdge.Bulk.EdgeIndependent
