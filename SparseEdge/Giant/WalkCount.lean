module

public import SparseEdge.Giant.Likely
public import SparseEdge.Rows.Law

@[expose] public section


/-! # The number of walks inside the outer set

Let N_k be the number of walks with k steps inside O. For a fixed set O with m vertices the recursion for the number of
walks (`Walks.normalized_succ`) and the second moments of the centered walks give N_k/(m(mq)^k) → 1 in probability,
uniformly for a ≤ mq ≤ b (`walks_close`). So N_k/n → p(dp)^k for the random set O (`outer_walks`). -/
open Finset MeasureTheory Real Filter Topology
noncomputable section
namespace SparseEdge.Giant
open SingularValues Walks MicroLaw.Replace.Decor
variable {n m : ℕ} {d p : ℝ}

/-- The second moment of the centered walks, with an explicit dependence on the parameters. -/
lemma walkMean_bound {a b : ℝ} (ha : 0 < a) (hb : 1 ≤ b) (j : ℕ) : ∃ C, 0 ≤ C ∧ ∀ (m : ℕ) (q : unitInterval), 0 < m →
    a ≤ m*(q:ℝ) → m*(q:ℝ) ≤ b → ∫ A, walkMean (m*q) q (j+1) A^2 ∂bernoulliMatrix m q ≤ C/m := by
  let R := (2*b)^(2*(j+1))*(2*(j+1:ℕ)+3)^(2*(j+1)+2)
  have R0 : 0 ≤ R := by positivity
  refine ⟨2*(b^(j+1)+R)/(a^(j+1))^2, by positivity, fun m q hm h1 h2 => ?_⟩
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have s : ∫ A : Sample m, simpleTotal q (j+1) A^2 ∂bernoulliMatrix m q ≤ m*b^(j+1) := by
    simp only [sq]; rw [simple_self]
    calc _ ≤ (m:ℝ)^(j+2)*(q*1)^(j+1) := by
          have h0 := q.2.1
          have h1 := sub_nonneg.2 q.2.2
          have h2 : 1-(q:ℝ) ≤ 1 := by linarith
          gcongr
          exact_mod_cast Nat.descFactorial_le_pow m (j+2)
      _ = m*(m*q)^(j+1) := by ring
      _ ≤ _ := by have := q.2.1; gcongr
  have r := returning_second_moment (n := m) (C := 2*b) (by linarith) q
    (by rw [le_div_iff₀ m0]; linarith) hm (j+1)
  have e (A : Sample m) : walkMean (m*q) q (j+1) A^2 ≤
      2*(simpleTotal q (j+1) A^2+returning q (j+1) A^2)/((m:ℝ)*(m*q)^(j+1))^2 := by
    rw [walkMean, div_pow, total_split]
    gcongr
    linarith [sq_nonneg (simpleTotal (q:ℝ) (j+1) A-returning (q:ℝ) (j+1) A)]
  integrate e
  calc _ ≤ 2*(m*b^(j+1)+m*R)/((m:ℝ)*a^(j+1))^2 := by
        gcongr
        exact r.trans (le_mul_of_one_le_left R0 m1)
    _ = _ := by field_simp

/-- **The recursion**: if the centered walks are small, then the number of walks is close to its mean. -/
lemma normalized_close {δ τ : ℝ} (hδ : 0 < δ) (hm : 0 < m) (τ0 : 0 ≤ τ) (τ1 : τ ≤ 1) (A : Sample m) {K : ℕ}
    (h : ∀ i < K, |walkMean δ (δ/m) (i+1) A| ≤ τ) : ∀ k ≤ K, |normalized δ k A-1| ≤ (4^k-1)*τ := by
  have geo (k : ℕ) : ∑ j ∈ range k, ((4:ℝ)^j-1) ≤ (4^k-1)/3-k := by
    rw [sum_sub_distrib, geom_sum_eq (by norm_num)]; simp; norm_num
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases k with _ | k
    · rw [normalized_zero hm]; simp
    have a1 : |∑ i ∈ range (k+1), walkMean δ (δ/m) (i+1) A| ≤ (k+1)*τ := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i hi => h i ?_).trans (le_of_eq (by simp)))
      have := mem_range.1 hi; lia
    have a2 : |∑ i ∈ range k, walkMean δ (δ/m) (i+1) A*(normalized δ (k-(i+1)) A-1)| ≤ ((4^k-1)/3-k)*τ := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ i ∈ range k, ((4:ℝ)^(k-1-i)-1)*τ := by
            refine sum_le_sum fun i hi => ?_
            have hi := mem_range.1 hi
            rw [abs_mul, show k-(i+1) = k-1-i by lia]
            have b := ih (k-1-i) (by lia) (by lia)
            exact (mul_le_of_le_one_left (abs_nonneg _) ((h i (by lia)).trans τ1)).trans b
        _ = (∑ j ∈ range k, ((4:ℝ)^j-1))*τ := by rw [← sum_mul, sum_range_reflect (fun j => (4:ℝ)^j-1) k]
        _ ≤ _ := mul_le_mul_of_nonneg_right (geo k) τ0
    have b := ih k (by lia) (by lia)
    rw [normalized_succ hδ hm, show normalized δ k A+∑ i ∈ range (k+1), walkMean δ (δ/m) (i+1) A+
      ∑ i ∈ range k, walkMean δ (δ/m) (i+1) A*(normalized δ (k-(i+1)) A-1)-1 = (normalized δ k A-1)+
      ∑ i ∈ range (k+1), walkMean δ (δ/m) (i+1) A+
      ∑ i ∈ range k, walkMean δ (δ/m) (i+1) A*(normalized δ (k-(i+1)) A-1) by ring]
    refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add b a1) a2).trans ?_)
    have : (1:ℝ) ≤ 4^k := one_le_pow₀ (by norm_num)
    have : ((4:ℝ)^k-1)*τ+(k+1)*τ+((4^k-1)/3-k)*τ = (4*(4^k-1)/3+1)*τ := by ring
    rw [this, pow_succ]
    exact mul_le_mul_of_nonneg_right (by linarith) τ0

/-- **The number of walks in a graph with m vertices**, uniformly in the density. -/
theorem walks_close {a b : ℝ} (ha : 0 < a) (hb : 1 ≤ b) {η : ℝ} (hη : 0 < η) (k : ℕ) : ∃ C, 0 ≤ C ∧
    ∀ (m : ℕ) (q : unitInterval), 0 < m → a ≤ m*(q:ℝ) → m*(q:ℝ) ≤ b →
      (bernoulliMatrix m q).real {A | ¬|walks A k-m*(m*q)^k| ≤ η*m} ≤ C/m := by
  let τ := min 1 (η/(4^k*b^k))
  have τ0 : 0 < τ := by have : 0 < b := by linarith
                        positivity
  choose C C0 hC using fun j => walkMean_bound ha hb j
  refine ⟨∑ j ∈ range k, C j/τ^2, sum_nonneg fun j _ => div_nonneg (C0 j) (by positivity), fun m q hm h1 h2 => ?_⟩
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  have δ0 : 0 < m*(q:ℝ) := ha.trans_le h1
  have e : m*(q:ℝ)/m = q := by field_simp
  have one (j : ℕ) : (bernoulliMatrix m q).real {A | τ^2 ≤ walkMean (m*q) q (j+1) A^2} ≤ C j/τ^2/m := by
    rw [div_right_comm, le_div_iff₀' (by positivity)]
    exact (mul_meas_ge_le_integral_of_nonneg (.of_forall fun A => sq_nonneg _) .of_finite _).trans (hC j m q hm h1 h2)
  calc _ ≤ (bernoulliMatrix m q).real (⋃ j ∈ range k, {A | τ^2 ≤ walkMean (m*q) q (j+1) A^2}) := by
        refine measureReal_mono (fun A hA => ?_) (measure_ne_top _ _)
        by_contra c
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le, exists_prop, not_and] at c
        have near := normalized_close (A := A) (K := k) δ0 hm τ0.le (min_le_left _ _) (fun i hi => by
          rw [e]; exact (abs_lt_of_sq_lt_sq (c i (mem_range.2 hi)) τ0.le).le) k le_rfl
        apply hA
        have w : walks A k-m*(m*q)^k = m*(m*q)^k*(normalized (m*q) k A-1) := by
          rw [normalized]; field_simp
        rw [w, abs_mul, abs_of_pos (by positivity)]
        calc _ ≤ m*b^k*((4^k-1)*(η/(4^k*b^k))) := by
              gcongr
              refine near.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.2 (one_le_pow₀ (by norm_num))))
          _ ≤ m*b^k*(4^k*(η/(4^k*b^k))) := by gcongr; linarith
          _ = _ := by have : 0 < b := by linarith
                      field_simp
    _ ≤ ∑ j ∈ range k, C j/τ^2/m := (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun j _ => one j)
    _ = _ := by rw [sum_div]

/-! ### The graph inside O -/

/-- The number of walks with k steps from i inside O. -/
def steps (O : Finset (Fin n)) (A : Sample n) (k : ℕ) (i : Fin n) : ℝ := ∑ j, (adjacency (inside O A)^k) i j

/-- A walk from O inside O ends in O. -/
lemma pow_outside {O : Finset (Fin n)} (A : Sample n) (k : ℕ) {i j : Fin n} (hi : i ∈ O) (hj : j ∉ O) :
    (adjacency (inside O A)^k) i j = 0 := by
  rcases k with _ | k
  · rw [pow_zero, Matrix.one_apply_ne]; rintro rfl; exact hj hi
  · rw [pow_succ, Matrix.mul_apply]
    exact sum_eq_zero fun l _ => by simp [adjacency, inside, hj]

/-- The graph inside O has the law of a graph with |O| vertices. -/
lemma relabel_law (q : unitInterval) (e : Fin m ↪ Fin n) :
    MeasurePreserving (fun (A : Sample n) i j => A (e i) (e j)) (bernoulliMatrix n q) (bernoulliMatrix m q) :=
  (measurePreserving_pi _ _ fun _ => restrict_law (ProbabilityTheory.bernoulliMeasure true false q) e).comp
    (restrict_law (Measure.pi fun _ : Fin n => ProbabilityTheory.bernoulliMeasure true false q) e)

lemma walks_relabel (O : Finset (Fin n)) (A : Sample n) (k : ℕ) :
    walks (fun i j => A (O.orderEmbOfFin rfl i) (O.orderEmbOfFin rfl j)) k = ∑ i ∈ O, steps O A k i := by
  let e := O.orderEmbOfFin rfl
  have me (i) : e i ∈ O := O.orderEmbOfFin_mem rfl i
  have sum (f : Fin n → ℝ) : ∑ i ∈ O, f i = ∑ i, f (e i) := by
    conv_lhs => rw [← O.map_orderEmbOfFin_univ rfl]
    exact sum_map univ e.toEmbedding f
  have entry (k : ℕ) (i j) : (adjacency (fun i j => A (e i) (e j))^k) i j = (adjacency (inside O A)^k) (e i) (e j) := by
    induction k generalizing j with
    | zero => simp [Matrix.one_apply]
    | succ k ih =>
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, ← sum_subset (subset_univ O), sum]
      · exact sum_congr rfl fun l _ => by rw [ih]; simp [adjacency, inside, me]
      · intro l _ hl; simp [adjacency, inside, hl]
  rw [walks, total, sum]
  refine sum_congr rfl fun i _ => ?_
  rw [steps, ← sum_subset (subset_univ O) fun j _ hj => pow_outside A k (me i) hj, sum]
  exact sum_congr rfl fun j _ => entry k i j

/-- **The number of walks inside the outer set.** -/
theorem outer_walks (hd : 1 < d) (h : Root d p) {η : ℝ} (hη : 0 < η) (k : ℕ) :
    ∀ᶠ x in sparse d, ∀ O w, Split x.2 O w → |∑ i ∈ O, steps O x.2 k i-p*(d*p)^k*x.1| ≤ η*x.1 := by
  have d0 : 0 < d := by linarith
  have p0 := h.pos
  -- the function of the density of O
  have cont : Continuous fun y : ℝ => y*(d*y)^k := by fun_prop
  obtain ⟨ε, ε0, near⟩ := Metric.continuous_iff.1 cont p (η/2) (half_pos hη)
  obtain ⟨C, C0, hC⟩ := walks_close (a := d*(p/2)) (by positivity) le_rfl (half_pos hη) k
  have m0 : 0 < min (margin d p) (p/2) := lt_min (margin_pos hd h) (half_pos p0)
  let R (n : ℕ) (O : Finset (Fin n)) (A : Sample n) : Prop :=
    |∑ i ∈ O, steps O A k i-#O*(#O*(edgeProb d.toNNReal n : ℝ))^k| ≤ η/2*#O
  have main : ∀ᶠ x in sparse d, ∀ O w, Split x.2 O w → R x.1 O x.2 := by
    refine outer_likely_inside (R := R) hd h (tendsto_const_div_atTop_nhds_zero_nat (C/(p/2)))
      (fun n O A B e r => ?_) m0 ?_
    · simpa only [R, steps, e] using r
    filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually_ge_atTop d] with n hn dn O hO
    have n0 : (0:ℝ) < n := by exact_mod_cast hn
    have hq : (edgeProb d.toNNReal n : ℝ) = d/n := edgeProb_eq d0 dn
    have low : p/2*n ≤ #O := by
      have := (abs_le.1 hO).1
      have := mul_le_mul_of_nonneg_right (min_le_right (margin d p) (p/2)) n0.le
      linarith
    have hO1 : Nice p (margin d p) O := hO.trans (by gcongr; exact min_le_left _ _)
    have up := hO1.sub hn d0.le hq
    rw [margin_sub hd] at up
    have O0 : (0:ℝ) < #O := lt_of_lt_of_le (by positivity) low
    have := hC #O (edgeProb d.toNNReal n) (by exact_mod_cast O0) (by
      rw [hq, mul_div_assoc' (#O:ℝ), le_div_iff₀ n0]
      calc _ = d*(p/2*n) := by ring
        _ ≤ d*#O := by gcongr
        _ = _ := mul_comm _ _) (by linarith [h.sub])
    rw [← (relabel_law _ (O.orderEmbOfFin rfl).toEmbedding).measureReal_preimage
      (Set.toFinite _).measurableSet.nullMeasurableSet] at this
    refine le_trans (le_of_eq ?_) (this.trans (show C/(#O:ℝ) ≤ C/(p/2)/n by
      rw [div_div]; exact div_le_div_of_nonneg_left C0 (by positivity) low))
    refine congrArg _ (Set.ext fun A => ?_)
    simp only [R, Set.mem_ofPred_eq, Set.mem_preimage]
    rw [← walks_relabel]; rfl
  filter_upwards [main, split_nice hd h (half_pos ε0), tendsto_index.eventually (eventually_gt_atTop 0),
    tendsto_index.eventually (tendsto_natCast_atTop_atTop.eventually_ge_atTop d)] with ⟨n, A⟩ r nice hn dn O w s
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have hq : (edgeProb d.toNNReal n : ℝ) = d/n := edgeProb_eq d0 dn
  have r : |_| ≤ _ := r O w s
  have N : |(#O:ℝ)-p*n| ≤ ε/2*n := nice O w s
  have On : (#O:ℝ) ≤ n := by exact_mod_cast (card_le_univ O).trans_eq (Fintype.card_fin n)
  have close := near (#O/n) (by
    rw [Real.dist_eq, show (#O:ℝ)/n-p = (#O-p*n)/n by field_simp, abs_div, abs_of_pos n0, div_lt_iff₀ n0]
    exact N.trans_lt (by gcongr; linarith))
  rw [Real.dist_eq] at close
  have e : (#O:ℝ)*(#O*(d/n))^k-p*(d*p)^k*n = (#O/n*(d*(#O/n))^k-p*(d*p)^k)*n := by
    rw [show (#O:ℝ)*(d/n) = d*(#O/n) by ring]; field_simp
  dsimp only at r ⊢
  rw [hq] at r
  calc _ ≤ |∑ i ∈ O, steps O A k i-#O*(#O*(d/n))^k|+|(#O:ℝ)*(#O*(d/n))^k-p*(d*p)^k*n| := abs_sub_le _ _ _
    _ ≤ η/2*n+η/2*n := by
        rw [e, abs_mul, abs_of_pos n0]
        exact add_le_add (r.trans (by gcongr)) (by gcongr)
    _ = _ := by ring

end SparseEdge.Giant
