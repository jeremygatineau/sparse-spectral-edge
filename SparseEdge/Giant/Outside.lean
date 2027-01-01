module

public import SparseEdge.Giant.Coordinates

@[expose] public section


/-! # The outer blocks for all shifts at once

Let H be the giant component, O the set of the vertices that do not reach it, and I the set of those which are not
reached from it. With high probability there is a number s = O(log n) such that, for all d^(-1/4) ≤ |z| ≤ 2 at once,

* ‖u‖ ≤ s‖M[O,O]u‖ and ‖u‖ ≤ s‖M*[I,I]u‖ for all u supported on O or I (`Bounded.apriori`),
* ‖M‖ ≤ s (`Outside.norm`).

The first statement follows from the bound for the sums over the walks in `Giant/Surplus`, the second one from a bound for
the degrees (`degrees_likely`). -/
open Finset Matrix Real MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace SparseEdge.Giant
open SingularValues Walks
variable {n : ℕ} {d p s : ℝ} {z : ℂ} {A : Sample n} {O R : Finset (Fin n)}

/-- **The degrees are at most 2d+2log n.** -/
theorem degrees_likely (hd : 0 < d) : ∀ᶠ x in sparse d, ∀ i, ∑ j, adjacency x.2 i j ≤ 2*d+2*log x.1 := by
  refine eventually_inProbability.2 (squeeze_zero' (.of_forall fun n => measureReal_nonneg) ?_
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually_ge_atTop d] with n hn dn
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have hq : (edgeProb d.toNNReal n : ℝ) = d/n := edgeProb_eq hd dn
  set q := edgeProb d.toNNReal n
  have one (i : Fin n) : (bernoulliMatrix n q).real {A | ¬∑ j, adjacency A i j ≤ 2*d+2*log n} ≤ ((n:ℝ)^2)⁻¹ := by
    have m : MeasurePreserving (fun A : Sample n => A i) (bernoulliMatrix n q) (row n q) := measurePreserving_eval _ i
    have t := (Green.Micro.freshBits_pi (ι := Fin n) q).count_tail univ (2*log n)
    have e : exp (-(2*log n)) = ((n:ℝ)^2)⁻¹ := by
      rw [exp_neg, two_mul, exp_add, exp_log n0, sq]
    rw [e, ← m.measureReal_preimage (Set.toFinite _).measurableSet.nullMeasurableSet] at t
    refine (measureReal_mono (fun A hA => ?_) (measure_ne_top _ _)).trans t
    have hA := (not_le.1 hA).le
    have x : exp 1-1 ≤ 2 := by linarith [exp_one_lt_three]
    have y : (n:ℝ)*(q:ℝ) = d := by rw [hq]; field_simp
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, card_univ, Fintype.card_fin]
    change _ ≤ ∑ j, adjacency A i j
    have := mul_le_mul_of_nonneg_right x hd.le
    change (exp 1-1)*((n:ℝ)*(q:ℝ))+2*log n ≤ _
    rw [y]; linarith
  calc _ ≤ (bernoulliMatrix n q).real (⋃ i ∈ (univ : Finset (Fin n)), {A | ¬∑ j, adjacency A i j ≤ 2*d+2*log n}) := by
        refine measureReal_mono (fun A hA => ?_) (measure_ne_top _ _)
        obtain ⟨i, hi⟩ := not_forall.1 hA
        exact Set.mem_biUnion (mem_coe.2 (mem_univ i)) hi
    _ ≤ ∑ i : Fin n, ((n:ℝ)^2)⁻¹ := (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun i _ => one i)
    _ = (n:ℝ)⁻¹ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

/-- The norm of the matrix is at most the largest degree over √d, plus two. -/
lemma shifted_norm (hz : ‖z‖ ≤ 2) {D : ℝ} (r : ∀ i, ∑ j, adjacency A i j ≤ D) (c : ∀ i, ∑ j, adjacency (flip A) i j ≤ D)
    (u : EuclideanSpace ℂ (Fin n)) : ‖lift (shifted d z A) u‖ ≤ (D/√d+2)*‖u‖ := by
  rcases isEmpty_or_nonempty (Fin n) with _ | ⟨⟨i0⟩⟩
  · rw [Subsingleton.elim u 0]; simp
  have D0 : 0 ≤ D := (sum_nonneg fun j _ => by simp only [adjacency, of_apply]; split_ifs <;> norm_num).trans (r i0)
  let B : Matrix (Fin n) (Fin n) ℂ := of fun i j => ((adjacency A i j/√d : ℝ) : ℂ)
  have e : shifted d z A = B-z • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j; simp [shifted, B, adjacency, Matrix.one_apply]
  have a0 (i j) : 0 ≤ adjacency A i j/√d := by
    simp only [adjacency, of_apply]; split_ifs <;> positivity
  have hB : ‖lift B u‖ ≤ D/√d*‖u‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have t := schur (σ := D/√d) a0 (fun i => by rw [← sum_div]; gcongr; exact r i)
      (fun j => by rw [← sum_div]; gcongr; exact c j) fun j => ‖u j‖
    rw [mul_pow, EuclideanSpace.norm_sq_eq u, norm_lift]
    refine (sum_le_sum fun i _ => ?_).trans t
    gcongr
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    rw [norm_mul]; simp only [B, of_apply]
    rw [Complex.norm_real, Real.norm_of_nonneg (a0 i j)]
  have e2 : lift (shifted d z A) u = lift B u-z • u := by
    rw [e]; simp [lift, map_sub, map_smul]
  rw [e2, add_mul]
  refine (norm_sub_le _ _).trans (add_le_add hB ?_)
  rw [norm_smul]; gcongr

/-- The inner radius d^(-1/4) of the shifts in this file. It lies between 1/√d and 1. -/
def rad (d : ℝ) : ℝ := (√(√d))⁻¹

/-- The shifts for which the outer blocks are controlled. -/
def Annulus (d : ℝ) (z : ℂ) : Prop := rad d ≤ ‖z‖ ∧ ‖z‖ ≤ 2

lemma rad_pos (hd : 0 < d) : 0 < rad d := by unfold rad; positivity

lemma rad_lt_one (hd : 1 < d) : rad d < 1 :=
  inv_lt_one_of_one_lt₀ (lt_sqrt_of_sq_lt (by simpa using lt_sqrt_of_sq_lt (by simpa using hd)))

lemma rad_sq : rad d*rad d = (√d)⁻¹ := by rw [rad, ← mul_inv, mul_self_sqrt (sqrt_nonneg _)]

lemma Annulus.unit (hd : 1 < d) (hz : ‖z‖ = 1) : Annulus d z := by
  rw [Annulus, hz]; exact ⟨(rad_lt_one hd).le, one_le_two⟩

lemma Annulus.conj (hz : Annulus d z) : Annulus d (conj z) := by rwa [Annulus, Complex.norm_conj]

/-- **A bound without an inverse matrix**, for all shifts at once. -/
lemma Bounded.apriori (h : Bounded (rad d) R A (s*rad d)) (hd : 0 < d) (s0 : 0 ≤ s) (hz : Annulus d z) (u : EuclideanSpace ℂ (Fin n))
    (hu : lift (ind R) u = u) : ‖u‖ ≤ s*‖lift (ind R*shifted d z A) u‖ := by
  have off {i} (hi : i ∉ R) : u i = 0 := by rw [← hu, lift_ind]; simp [hi]
  have w0 := rad_pos hd
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine (h (fun i => ‖u i‖) (fun i => (rad d)⁻¹*‖lift (ind R*shifted d z A) u i‖) (fun _ => norm_nonneg _)
    (fun _ => by positivity) fun i => ?_).trans_eq (by simp only [mul_pow, ← mul_sum]; field_simp)
  by_cases hi : i ∈ R
  swap
  · rw [off hi, norm_zero]
    have : 0 ≤ ∑ j, if inside R A i j then ‖u j‖ else 0 := sum_nonneg fun j _ => by split_ifs <;> positivity
    positivity
  have e : lift (ind R*shifted d z A) u i = ((√d)⁻¹ : ℝ)*∑ j, (if inside R A i j then u j else 0)-z*u i := by
    rw [lift_ind_mul, ite_eq_left hi]
    change ∑ j, shifted d z A i j*u j = _
    simp only [shifted, of_apply, sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    rw [mul_sum]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ R
    · by_cases a : A i j <;> simp [inside, a, hi, hj]
    · simp [inside, hj, off hj]
  have k : z*u i = ((√d)⁻¹ : ℝ)*∑ j, (if inside R A i j then u j else 0)-lift (ind R*shifted d z A) u i := by rw [e]; ring
  have l := congrArg norm k
  rw [norm_mul] at l
  have b := (mul_le_mul_of_nonneg_right hz.1 (norm_nonneg (u i))).trans (l.le.trans (norm_sub_le _ _))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← rad_sq, ← le_div_iff₀' w0] at b
  refine b.trans (le_trans (le_of_eq ?_) (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (?_ : ‖∑ j, if inside R A i j then u j else 0‖ ≤ _) w0.le)))
  · field_simp; ring
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  split_ifs <;> simp

/-- The outer sets O and I of the component H, and the bounds for them. -/
structure Outside (d s : ℝ) (A : Sample n) (H O I : Finset (Fin n)) : Prop where
  one_le : 1 ≤ s
  heart : H = Oᶜ \ I
  closed : ∀ i ∈ O, ∀ j ∉ O, A i j = false
  closed' : ∀ i ∈ I, ∀ j ∉ I, flip A i j = false
  bound : Bounded (rad d) O A (s*rad d)
  bound' : Bounded (rad d) I (flip A) (s*rad d)
  norm : ∀ z : ℂ, ‖z‖ ≤ 2 → ∀ u, ‖lift (shifted d z A) u‖ ≤ s*‖u‖
  norm' : ∀ z : ℂ, ‖z‖ ≤ 2 → ∀ u, ‖lift (shifted d z (flip A)) u‖ ≤ s*‖u‖

/-- **The outer blocks are bounded by a multiple of log n.** -/
theorem outside_likely (hd : 1 < d) (h : Root d p) : ∃ C, 0 < C ∧ ∀ᶠ x in sparse d, ∃ O I w w',
    Split x.2 O w ∧ Split (flip x.2) I w' ∧ Outside d (C*log x.1) x.2 (giant x.2) O I := by
  have d0 : 0 < d := by linarith
  have w0 := rad_pos d0
  have w1 := rad_lt_one hd
  have s0 : 0 < 1-rad d := by linarith
  have c0 : 0 < logConst (rate d p) := by
    have l0 : 0 < (1+d*p)/2 := by have := h.pos; positivity
    have l1 : (1+d*p)/2 < 1 := by linarith [h.sub]
    have a : 0 < rate d p := by unfold rate; positivity
    have b : rate d p < 1 := rate_lt_one l1.ne
    have := neg_pos.2 (log_neg a b)
    unfold logConst; positivity
  obtain ⟨c, hc⟩ : ∃ c, c = logConst (rate d p)+1 := ⟨_, rfl⟩
  have c1 : 1 ≤ c := by linarith
  obtain ⟨C, hC⟩ : ∃ C, C = c*(1-rad d)⁻¹*(rad d)⁻¹+((2*d+2)/√d+2) := ⟨_, rfl⟩
  have ex : ∀ᶠ x in sparse d, ∃ O w, Split x.2 O w := (branching_likely hd).mono fun _ => exists_split
  have lg : Tendsto (fun n : ℕ => log n) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨C, by rw [hC]; positivity, ?_⟩
  filter_upwards [ex, eventually_flip ex, outer_graph hd h, eventually_flip (outer_graph hd h), outer_once hd h,
    eventually_flip (outer_once hd h), degrees_likely d0, eventually_flip (degrees_likely d0), giant_comp hd h,
    tendsto_index.eventually (lg.eventually_ge_atTop 1)]
    with ⟨n, A⟩ ⟨O, w, s⟩ ⟨I, w', s'⟩ g g' t t' D D' ⟨u, eu, hu⟩ L1
  dsimp only at *
  have g := g O w s
  have g' := g' I w' s'
  have same := s.same_flip g.simple s'
  obtain ⟨b, sb, hb⟩ := (branching_iff u).1 hu
  have k : Same A u w := sb.trans (s.same g.simple hb).symm
  have L0 : 0 < log n := by linarith
  have cl {x : ℝ} (hx : x ≤ logConst (rate d p)*log n) : x ≤ c*log n := hx.trans (by gcongr; linarith)
  have cL : 1 ≤ c*log n := one_le_mul_of_one_le_of_one_le c1 L1
  have B := bounded_of (fun i hi => (t O w s i hi).2) cL (fun i hi => cl (g.below i hi)) (fun i hi => cl (g.above i hi))
    w0.le w1
  have B' := bounded_of (fun i hi => (t' I w' s' i hi).2) cL (fun i hi => cl (g'.below i hi))
    (fun i hi => cl (g'.above i hi)) w0.le w1
  have E0 : 0 ≤ ((2*d+2)/√d+2)*log n := by positivity
  have E1 : 0 ≤ c*(1-rad d)⁻¹*(rad d)⁻¹*log n := by positivity
  have eC : C*log n = c*(1-rad d)⁻¹*(rad d)⁻¹*log n+((2*d+2)/√d+2)*log n := by rw [hC]; ring
  have le1 : c*log n*(1-rad d)⁻¹ ≤ C*log n*rad d := by
    calc _ = c*(1-rad d)⁻¹*(rad d)⁻¹*log n*rad d := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) w0.le
  have le2 : (2*d+2*log n)/√d+2 ≤ C*log n := by
    have a : (2*d+2*log n)/√d ≤ (2*d+2)/√d*log n := by
      rw [div_mul_eq_mul_div]; gcongr; nlinarith
    linarith
  have up {O' : Finset (Fin n)} {A' : Sample n} (b : Bounded (rad d) O' A' (c*log n*(1-rad d)⁻¹)) :
      Bounded (rad d) O' A' (C*log n*rad d) := fun u f u0 f0 e => (b u f u0 f0 e).trans (by gcongr)
  refine ⟨O, I, w, w', s, s', ⟨?_, ?_, s.closed, s'.closed, up B, up B', fun z hz u => ?_, fun z hz u => ?_⟩⟩
  · have : 0 ≤ (2*d+2*log n)/√d := by positivity
    linarith
  · rw [eu]; ext i
    rw [mem_comp, Finset.mem_sdiff, mem_compl, ← s.above, ← s'.above, reach_flip]
    exact ⟨fun m => ⟨m.2.trans k.1, (same.2.trans k.2).trans m.1⟩, fun m => ⟨(k.1.trans same.1).trans m.2, m.1.trans k.2⟩⟩
  · exact (shifted_norm hz D D' u).trans (by gcongr)
  · exact (shifted_norm hz D' D u).trans (by gcongr)

end SparseEdge.Giant
