module

public import SparseEdge.Assembly.Regular
public import SparseEdge.Ginibre.Sequence
public import SparseEdge.Process.GinibreEdge
public import SparseEdge.Process.Proper

@[expose] public section


/-! # The singular values of Ginibre pencils at real points are regular

At the time T = √m and at a real point t the Ginibre pencil is m^(3/4) (G/√m - ζ) with ζ = -(1+t/√m) (`pencil_edge`).
Its configuration of singular values converges in law to `ginibreEdge` (`Process.ginibre_edge`), and almost surely the
limit has no mass at infinity and no point at zero. Hence the counts are tight and small at small widths
(`edge_regular`), so Λ_κ(t) is tight (`edge_log`). -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ComplexConjugate ENNReal
noncomputable section
namespace SparseEdge.Limit
open Resolvent MicroLaw MicroLaw.Process Eigen Assembly

/-- The Ginibre pencil of size m at the time √m: the matrix m^(3/4) + m^(1/4) G. -/
abbrev edgeMatrix (N : Noise) (m : ℕ) (g : Fin m × Fin m × Fin N.c → ℝ) : Matrix (Fin m) (Fin m) ℂ :=
  Ginibre.base N √(m:ℝ) 0 g

/-- The slope of the Ginibre pencil of size m at the time √m, for z = 1. -/
abbrev edgeSlope (m : ℕ) : ℂ := Ginibre.slope 1 √(m:ℝ) m

/-- At a real point the pencil is the matrix of `Process.ginibre_edge`. -/
lemma pencil_edge (N : Noise) {m : ℕ} (hm : 0 < m) (t : ℝ) (g : Fin m × Fin m × Fin N.c → ℝ) :
    pencil (edgeMatrix N m g) (edgeSlope m) t = Process.ginibre N ((-(1+t/√(m:ℝ)) : ℝ) : ℂ) m g := by
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  have T0 : 0 < √(m:ℝ) := Real.sqrt_pos.2 m0
  have s0 : 0 < √√(m:ℝ) := Real.sqrt_pos.2 T0
  have q := Real.sq_sqrt m0.le
  have r := Real.sq_sqrt T0.le
  have em : (m:ℝ)^(3/4:ℝ) = √(m:ℝ)*√√(m:ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul m0.le, ← Real.rpow_add m0]; norm_num
  have es : Ginibre.scalar √(m:ℝ) 0 m = √(m:ℝ)*√√(m:ℝ) := by
    rw [Ginibre.scalar, add_zero, Real.div_sqrt]
  rw [edgeSlope, Ginibre.slope, edgeMatrix, Ginibre.model_pencil, es, Process.ginibre, em, Ginibre.shifted,
    Ginibre.tilt, map_one, one_mul, smul_sub, smul_smul, smul_smul, sub_eq_add_neg, add_comm, ← neg_smul]
  have c0 : ((√(m:ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast T0.ne'
  congr 1
  · rw [← Complex.coe_smul]; congr 1; push_cast; field_simp
  · congr 1; push_cast; ring

variable {N : Noise}

/-- The configurations of singular values at a real point converge. -/
lemma edge_tendsto (hN : N = complexNoise ∨ N = realNoise) (t : ℝ) :
    Tendsto (fun m : ℕ => ginibreLaw N ((-(1+t/√(m:ℝ)) : ℝ) : ℂ) m) atTop (𝓝 (ginibreEdge N (-(2*t)))) := by
  refine ginibre_edge (hN.imp_right fun h => ⟨h, fun m => Complex.ofReal_im _⟩) ?_
  have root : Tendsto (fun m : ℕ => √(m:ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have lim := (root.const_div_atTop (t^2)).const_add (2*t)
  rw [add_zero] at lim
  rw [neg_neg]
  refine lim.congr' ((root.eventually_gt_atTop 0).mono fun m hm => ?_)
  beta_reduce
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  field_simp; ring

/-- If nonnegative continuous functions f_n of a configuration tend to zero almost surely in the limit law, then for
some n the function f_n is small with high probability for all large matrices. -/
lemma small_of_limit {μ : ℕ → ProbabilityMeasure Cloud} {ν : ProbabilityMeasure Cloud} (lim : Tendsto μ atTop (𝓝 ν))
    {f : ℕ → Cloud → ℝ} (cf : ∀ n, Continuous (f n))
    (zero : ∀ᵐ w ∂(ν : Measure Cloud), Tendsto (fun n => f n w) atTop (𝓝 0)) {θ ε : ℝ} (hθ : 0 < θ) (hε : 0 < ε) :
    ∃ n, ∀ᶠ m in atTop, (μ m : Measure Cloud).real {w | θ ≤ f n w} ≤ ε := by
  have conv := tendstoInMeasure_of_tendsto_ae (μ := (ν : Measure Cloud)) (fun n => (cf n).aestronglyMeasurable) zero
  have small := (tendstoInMeasure_iff_norm.1 conv θ hθ).eventually_lt_const
    (show (0:ℝ≥0∞) < .ofReal ε from ENNReal.ofReal_pos.2 hε)
  obtain ⟨n, hn⟩ := small.exists
  refine ⟨n, ?_⟩
  have closed : IsClosed {w | θ ≤ f n w} := isClosed_le continuous_const (cf n)
  have le : (ν : Measure Cloud) {w | θ ≤ f n w} < .ofReal ε := (measure_mono
    (s := {w | θ ≤ f n w}) (t := {w | θ ≤ ‖f n w-0‖}) fun w (hw : θ ≤ f n w) => by
      change θ ≤ ‖f n w-0‖; rw [sub_zero]; exact hw.trans (le_abs_self _)).trans_lt hn
  have sup := (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto lim closed).trans_lt le
  filter_upwards [eventually_lt_of_limsup_lt sup] with m hm
  exact ENNReal.toReal_le_of_le_ofReal hε.le hm.le

/-- The law of a count at a real point is the law of a trace of the configuration. -/
lemma edge_count (N : Noise) (t : ℝ) {κ : ℝ} (hκ : 0 < κ) {m : ℕ} (hm : 0 < m) {S : Set ℝ} (hS : MeasurableSet S) :
    (std (Fin m × Fin m × Fin N.c)).real {g | reg κ (pencil (edgeMatrix N m g) (edgeSlope m) t) ∈ S} =
      (ginibreLaw N ((-(1+t/√(m:ℝ)) : ℝ) : ℂ) m : Measure Cloud).real {w | w.trace κ ∈ S} := by
  have e := map_measureReal_apply (μ := std (Fin m × Fin m × Fin N.c))
    (ginibre_measurable N ((-(1+t/√(m:ℝ)) : ℝ) : ℂ) m) ((Cloud.continuous_trace κ).measurable hS)
  refine Eq.trans ?_ e.symm
  congr 1
  ext g
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, pencil_edge N hm, cloud_trace _ hκ]

attribute [local irreducible] reg pencil Process.ginibreLaw

/-- **The singular values of the Ginibre pencils are regular** at each real point. -/
theorem edge_regular (hN : N = complexNoise ∨ N = realNoise) (t : ℝ) :
    Regular (fun m => std (Fin m × Fin m × Fin N.c)) (edgeMatrix N) edgeSlope t := by
  obtain ⟨ϑ, kind⟩ : ∃ ϑ, Kind N ϑ := by
    rcases hN with rfl | rfl
    exacts [⟨_, kind_complex⟩, ⟨_, kind_real⟩]
  have lim := edge_tendsto hN t
  constructor
  · intro κ hκ ε hε
    obtain ⟨n, hn⟩ := small_of_limit lim (f := fun n w => w.trace κ*(1/((n:ℝ)+1)))
      (fun n => (Cloud.continuous_trace κ).mul_const _) (.of_forall fun w => by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (w.trace κ)) one_pos hε
    refine ⟨n+1, (hn.and (eventually_gt_atTop 0)).mono fun m ⟨a, m0⟩ => ?_⟩
    simp only [abs_of_nonneg (reg_nonneg hκ _)]
    have e := edge_count N t hκ m0 (measurableSet_Ioi (a := (n:ℝ)+1))
    simp only [Set.mem_Ioi] at e
    refine e.trans_le ((measureReal_mono fun w hw => ?_).trans a)
    have hw : (n:ℝ)+1 < w.trace κ := hw
    change 1 ≤ w.trace κ*(1/((n:ℝ)+1))
    rw [mul_one_div, one_le_div (by positivity)]; exact hw.le
  · intro θ hθ ε hε
    obtain ⟨n, hn⟩ := small_of_limit lim (f := fun n w => w.trace (1/((n:ℝ)+1)))
      (fun n => Cloud.continuous_trace _) ((gaussLaw_pos kind one_pos _).mono fun w hw => by
        have p := (tendsto_pi_nhds.1 w.power_narrow) 1
        simp only [Cloud.power_one] at p
        have z (i : ℕ) : w.pt i ≠ 1 := ((w.pt_anti i.zero_le).trans_lt hw).ne
        simpa [z] using p) hθ hε
    refine ⟨1/((n:ℝ)+1), by positivity, (hn.and (eventually_gt_atTop 0)).mono fun m ⟨a, m0⟩ => ?_⟩
    have e := edge_count N t (κ := 1/((n:ℝ)+1)) (by positivity) m0 (measurableSet_Ioi (a := θ))
    simp only [Set.mem_Ioi] at e
    refine e.trans_le ((measureReal_mono fun w hw => ?_).trans a)
    exact (show θ < _ from hw).le

/-- **The regularized logarithm is tight** at each real point. -/
theorem edge_log (hN : N = complexNoise ∨ N = realNoise) {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    TightLog (fun m => std (Fin m × Fin m × Fin N.c)) κ (edgeMatrix N) edgeSlope t :=
  (edge_regular hN t).tightLog hκ

end SparseEdge.Limit
