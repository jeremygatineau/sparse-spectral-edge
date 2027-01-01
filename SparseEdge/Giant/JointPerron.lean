module

public import SparseEdge.Giant.JointSpectrum
public import SparseEdge.Perron.Ratio

@[expose] public section


/-! # The Perron root of the full graph occurs in the giant block -/

open MeasureTheory Filter Topology
noncomputable section
namespace SparseEdge.Giant
open SingularValues Walks Perron

private lemma likely_of_one {d : ℝ} {S : ∀ n, Set (Sample n)}
    (h : Tendsto (fun n => (bernoulliMatrix n (edgeProb d.toNNReal n)).real (S n)) atTop (𝓝 1)) :
    ∀ᶠ x in sparse d, x.2 ∈ S x.1 := by
  refine eventually_inProbability.2 ?_
  have t := h.const_sub 1
  rw [sub_self] at t
  exact t.congr fun n => (probReal_compl_eq_one_sub (μ := bernoulliMatrix n (edgeProb d.toNNReal n))
    (S n).toFinite.measurableSet).symm

/-- A common separation event for the block Perron root and both local windows. -/
lemma perron_above_sqrt {d : ℝ} (hd : 1 < d) : ∀ᶠ x in sparse d, √d < perronRoot x.2 := by
  have sd : 1 < √d := by rw [Real.lt_sqrt zero_le_one]; simpa
  obtain ⟨a,ha,ha'⟩ := exists_between sd
  have e : 0 < a-1 := sub_pos.mpr ha
  have low : √d < (1+(a-1))*√d := by rw [show 1+(a-1) = a by ring]; nlinarith
  have high : (1+(a-1))*√d < d := by
    rw [show 1+(a-1) = a by ring]
    exact (mul_lt_mul_of_pos_right ha' (by linarith : 0 < √d)).trans_eq (Real.mul_self_sqrt (by linarith))
  exact (likely_of_one (ratio_likely hd e high)).mono fun _ h => low.trans h.1

/-- With high probability H is one strong component and the Perron root of
the full graph is a simple eigenvalue of its principal block. -/
theorem giant_perron {d : ℝ} (hd : 1 < d) : ∀ᶠ x in sparse d,
    (∃ v, giant x.2 = comp x.2 v) ∧ 1 < perronRoot x.2 ∧
      (perronRoot x.2 : ℂ) ∈ spectrum ℂ (cx (adjacency (part x.2 (giant x.2)))) ∧
      (cx (adjacency (part x.2 (giant x.2)))).charpoly.rootMultiplicity (perronRoot x.2 : ℂ) = 1 := by
  obtain ⟨p, hp⟩ := exists_root hd
  have sd : 1 < √d := by rw [Real.lt_sqrt zero_le_one]; simpa
  filter_upwards [giant_comp hd hp, perron_above_sqrt hd, likely_of_one (perron_simple hd zero_lt_one)]
    with ⟨n,A⟩ ⟨v,hv,_⟩ hbig hsimple
  have big : 1 < perronRoot A := sd.trans hbig
  have norm : 1 < ‖(perronRoot A : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact big
  have simple := (giant_rootMultiplicity A norm).symm.trans hsimple.2.1
  refine ⟨⟨v,hv⟩,big,Matrix.mem_spectrum_iff_isRoot_charpoly.2 ?_,simple⟩
  exact (Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic _).ne_zero).1 (by rw [simple]; exact one_pos)

end SparseEdge.Giant
