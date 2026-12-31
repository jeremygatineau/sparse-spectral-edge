module

public import SparseEdge.Limit.PathPrimary
public import SparseEdge.Limit.PathMarks

@[expose] public section


/-! # The Gaussian pair in the full path record

Read the first primary trace and score of a single reference shift.
Their limiting law identifies the pair marginal directly. -/
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal
noncomputable section
namespace SparseEdge.Limit.PathRound
open Walks Perron Perron.PathTransfer Perron.PathCoupling MicroLaw MicroLaw.Drift MicroLaw.Closing
open SingularValues hiding scale test

variable {d : ℝ≥0} {μ : ProbabilityMeasure WalkVector}

/-- The one-step ratio and the edge count agree exactly. -/
lemma one_step {n : ℕ} (hd : 1 < (d:ℝ)) (A : Sample n) :
    growth d 1 A = score d (d/n) A / √(d:ℝ) := by
  have d0 : 0 < (d:ℝ) := by linarith
  rw [← walkStat_one d0]
  have eq : total (centered (d/n) A) = total (adjacency A) - (n:ℝ)^2*(d/n) := by
    simp [total,adjacency,centered,sum_sub_distrib,sq,mul_assoc]
  rw [growth,walkStat,range_one,sum_singleton,zero_add,walkMean,pow_one,eq]
  simp only [Walks.walks,pow_one,tsub_self,pow_zero,total_one]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · field_simp

set_option maxHeartbeats 500000 in
/-- Projection to the same Gaussian pair as in the moving-shift theorem. -/
theorem mark_pair (h : WalkLimit d id μ) :
    (markLaw d μ : Measure Marks).map Prod.fst = gaussPair (1/((d:ℝ)-1)) (1/√(d:ℝ)) := by
  have hd := h.degree
  have d0 : 0 < (d:ℝ) := by linarith
  let z := fun (_ : Unit) (_ : ℕ) => (1:ℂ)
  have lim : ∀ r, Tendsto (offset z r) atTop (𝓝 0) := by
    intro r
    change Tendsto (fun n : ℕ => √n*(‖z r n‖^2-1)) atTop (𝓝 0)
    simp [z]
  obtain ⟨O,ho⟩ := offset_bound (p := fun _ => 0) lim
  have sp := sparse_balance hd ho (radial_eq z) (TraceLaw.entrance hd ho (radial_eq z))
  have t := entrance_law hd time_large ho sp time_pos time_slow
    (small_of_rate time_pos time_large sp (by norm_num) rate)
  let X := fun n (A : Sample n) => ((primary d time scale z (offset z) n A).1 ((),0), S d time n A)
  let ν : ProbabilityMeasure (ℝ × ℝ) := ⟨gaussPair (1/((d:ℝ)-1)) (1/√(d:ℝ)),inferInstance⟩
  have a : Tendsto (distLaw (tiltedLaw d time) X) atTop (𝓝 ν) := by
    have u := t.continuous_comp (g := fun y => (y.1 ((),0),y.2)) (by fun_prop)
    have b := u.tendsto
    have eq : (⟨(gaussPair (1/((d:ℝ)-1)) (1/√(d:ℝ))).map id,inferInstance⟩ : ProbabilityMeasure (ℝ × ℝ)) = ν :=
      Subtype.ext Measure.map_id
    rw [← eq]
    exact b
  have b := push (retained_marks h) continuous_fst
  have e := primary_paths (v := fun _ => 1) hd (by simp) (fun _ => tendsto_const_nhds)
    (fun r s ne => (ne (Subsingleton.elim r s)).elim) (p := fun _ => 0) lim ()
  have q : Tendsto (fun w : SampleSeq => S d time w.1 w.2 - √(d:ℝ)*(vector d w.1 w.2).2 0)
      (thinProb d) (𝓝 0) := by
    have m := (Walks.PathCoupling.returning_vanish d0 (tilt_degree d0 time_slow) 0).const_mul √(d:ℝ)
    rw [mul_zero] at m
    refine m.congr fun w => ?_
    have eq := congrArg (√(d:ℝ) * ·) (walkStat_one d0 (tilt d (time w.1) w.1) w.2)
    rw [mul_div_cancel₀ _ (Real.sqrt_pos.2 d0).ne'] at eq
    unfold S
    rw [← eq]
    simp only [walkStat,range_one,sum_singleton,walkMean,total_split,vector,
      Walks.PathCoupling.coeff,Walks.PathCoupling.scale,retained]
    ring
  have c := transfer a (Y := fun n A => (record d (vector d n A)).1) (e.prodMk_nhds q)
  exact congrArg (fun m : ProbabilityMeasure (ℝ × ℝ) => (m : Measure (ℝ × ℝ))) (tendsto_nhds_unique b c)

end SparseEdge.Limit.PathRound
