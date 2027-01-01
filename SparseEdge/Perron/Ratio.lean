module

public import Mathlib.Analysis.Matrix.Normed
public import SparseEdge.Perron.Outlier
public import SparseEdge.Perron.Analytic

@[expose] public section


/-! # Walk ratios on one graph

Cayley–Hamilton annihilates the successive differences of the powers normalized
by the dominant root. Removing a contracting linear factor preserves absolute
summability. The normalized walk total is at least one by the row sum bound. -/
open Finset Matrix Polynomial Filter Topology
open scoped Matrix.Norms.Operator NNReal
noncomputable section
namespace SparseEdge.Perron
open SingularValues Walks
variable {n : ℕ} {r : ℝ}

private lemma remove_factor {u : ℕ → ℂ} {a : ℂ} (ha : ‖a‖ < r) (hr : 0 < r)
    (h : Summable fun k => ‖u (k+1)-a*u k‖/r^k) :
    Summable fun k => ‖u k‖/r^k := by
  let f (k : ℕ) := ‖u k‖/r^k
  let g (k : ℕ) := ‖u (k+1)-a*u k‖/r^k
  have b (k : ℕ) : r*f (k+1) ≤ g k + ‖a‖*f k := by
    have t := norm_sub_norm_le (u (k+1)) (a*u k)
    rw [norm_mul] at t
    unfold f g
    rw [pow_succ, ← mul_div_assoc, mul_comm r, mul_div_mul_right _ _ hr.ne', ← mul_div_assoc, ← add_div]
    gcongr
    linarith
  refine summable_of_sum_range_le (c := ((∑' k, g k)+r*f 0)/(r-‖a‖)) (fun k => by positivity) fun N => ?_
  have p := sum_le_sum (s := range N) fun i _ => b i
  rw [← mul_sum, sum_add_distrib, ← mul_sum] at p
  have t : ∑ i ∈ range N, g i ≤ ∑' i, g i := h.sum_le_tsum _ (fun i _ => by positivity)
  have e : ∑ i ∈ range N, f (i+1) + f 0 = ∑ i ∈ range N, f i + f N :=
    (sum_range_succ' f N).symm.trans (sum_range_succ f N)
  change ∑ i ∈ range N, f i ≤ _
  rw [le_div_iff₀ (by linarith : 0 < r-‖a‖)]
  have nn : 0 ≤ r*f N := by unfold f; positivity
  linarith [congrArg (r * ·) e]

private lemma decay (M B : Matrix (Fin n) (Fin n) ℂ) (hr : 0 < r) (s : Multiset ℂ)
    (small : ∀ a ∈ s, ‖a‖ < r)
    (zero : B * aeval M (s.map fun a => X - C a).prod = 0) (i j : Fin n) :
    Summable fun k : ℕ => ‖(B*M^k) i j‖/r^k := by
  induction s using Multiset.induction_on generalizing B with
  | empty => simp at zero; simp [zero]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul, ← mul_assoc] at zero
    have h := ih _ (fun b hb => small b (Multiset.mem_cons_of_mem hb)) zero
    refine remove_factor (u := fun k => (B*M^k) i j) (small a (by simp)) hr ?_
    simpa only [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, mul_sub, mul_smul_comm, mul_one,
      sub_mul, smul_mul_assoc, mul_assoc, ← pow_succ', Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] using h

private lemma diff_decay (M : Matrix (Fin n) (Fin n) ℂ) (hr : 0 < r)
    (hs : M.charpoly.rootMultiplicity (r:ℂ) = 1)
    (gap : ∀ a ∈ spectrum ℂ M, a ≠ r → ‖a‖ < r) (i j : Fin n) :
    Tendsto (fun k : ℕ => ‖((M-(r:ℂ)•(1 : Matrix (Fin n) (Fin n) ℂ))*M^k) i j‖/r^k) atTop (𝓝 0) := by
  classical
  have count : M.charpoly.roots.count (r:ℂ) = 1 := by rw [Polynomial.count_roots, hs]
  have mem := Multiset.count_pos.1 (show 0 < M.charpoly.roots.count (r:ℂ) by omega)
  refine (decay M _ hr (M.charpoly.roots.erase (r:ℂ)) ?_ ?_ i j).tendsto_atTop_zero
  · intro a ha
    refine gap a (Matrix.mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots
      (Multiset.mem_of_mem_erase ha))) ?_
    rintro rfl
    have := Multiset.count_pos.2 ha
    rw [Multiset.count_erase_self, count] at this
    contradiction
  · have e := (IsAlgClosed.splits M.charpoly).eq_prod_roots_of_monic M.charpoly_monic
    rw [← Multiset.cons_erase mem, Multiset.map_cons, Multiset.prod_cons] at e
    have t := M.aeval_self_charpoly
    rw [e, map_mul, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one] at t
    exact t

private lemma walks_lower [Nonempty (Fin n)] (A : Sample n) (hr : 0 < r)
    (he : (r:ℂ) ∈ spectrum ℂ (cx (adjacency A))) (k : ℕ) : r^k ≤ walks A k := by
  have h := spectrum.norm_le_norm_of_mem (spectrum.pow_mem_pow _ k he)
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le, cx_pow, linfty_opNorm_def] at h
  have nn (m : ℕ) (i j : Fin n) : 0 ≤ (adjacency A ^ m) i j := by
    induction m generalizing i j with
    | zero => simp [Matrix.one_apply]; split <;> simp
    | succ m ih =>
      rw [pow_succ, Matrix.mul_apply]
      exact sum_nonneg fun l _ => mul_nonneg (ih _ _) (by simp [adjacency]; split <;> simp)
  refine h.trans ?_
  obtain ⟨i, _, eq⟩ := Finset.exists_mem_eq_sup univ univ_nonempty
    (fun i => ∑ j, ‖cx (adjacency A ^ k) i j‖₊)
  rw [eq, NNReal.coe_sum]
  simp only [coe_nnNorm, cx, Matrix.map_apply, show ∀ x, Complex.ofRealHom x = (x:ℂ) from fun _ => rfl,
    Complex.norm_real, Real.norm_of_nonneg (nn _ _ _)]
  exact single_le_sum (f := fun i => ∑ j, (adjacency A^k) i j)
    (fun i _ => sum_nonneg fun j _ => nn _ _ _) (mem_univ i)

/-- On a fixed graph with simple strictly dominant positive eigenvalue r the
ratio of consecutive walk counts tends to r. Every denominator is positive. -/
theorem walks_ratio [Nonempty (Fin n)] (A : Sample n) (hr : 0 < r)
    (he : (r:ℂ) ∈ spectrum ℂ (cx (adjacency A)))
    (hs : (cx (adjacency A)).charpoly.rootMultiplicity (r:ℂ) = 1)
    (gap : ∀ a ∈ spectrum ℂ (cx (adjacency A)), a ≠ r → ‖a‖ < r) :
    Tendsto (fun k => walks A (k+1)/walks A k) atTop (𝓝 r) := by
  have h := tendsto_finsetSum univ fun i _ => tendsto_finsetSum univ fun j _ => diff_decay _ hr hs gap i j
  simp only [sum_const_zero, sub_mul, one_mul, smul_mul_assoc, ← pow_succ'] at h
  simp only [cx_pow, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, cx, Matrix.map_apply, show ∀ x, Complex.ofRealHom x = (x:ℂ) from fun _ => rfl,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← sum_div] at h
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) h)
  have p := walks_lower A hr he k
  have pos : 0 < walks A k := lt_of_lt_of_le (by positivity) p
  rw [Real.norm_eq_abs, div_sub' pos.ne', abs_div, abs_of_pos pos, mul_comm (walks A k) r]
  refine div_le_div₀ (sum_nonneg fun i _ => sum_nonneg fun j _ => abs_nonneg _) ?_ (by positivity) p
  simp only [walks, total, mul_sum, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => abs_sum_le_sum_abs _ _)

open MeasureTheory

/-- With high probability the root lies strictly outside the stated disk and
the walk ratios converge to it on the sampled graph. -/
theorem ratio_likely {d ε : ℝ} (hd : 1 < d) (he : 0 < ε) (small : (1+ε)*√d < d) :
    Tendsto (fun n : ℕ => (bernoulliMatrix n (edgeProb d.toNNReal n)).real
      {A | (1+ε)*√d < perronRoot A ∧
        Tendsto (fun k => walks A (k+1)/walks A k) atTop (𝓝 (perronRoot A))}) atTop (𝓝 1) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => .of_forall fun n => measureReal_le_one.trans_lt ha⟩
  have d0 : 0 < d := by linarith
  let δ := 1-(1+ε)*√d/d
  have hδ : 0 < δ := sub_pos.2 ((div_lt_one d0).2 small)
  let η := (1-a)/4
  have hη : 0 < η := by unfold η; linarith
  obtain ⟨k,hk⟩ := perron_near_walks hd one_pos hη
  have t := tendsto_finsetSum (range k) fun i _ => walkMean_zero d0 i
  rw [sum_const_zero] at t
  have b := eventually_inProbability.1 (t.eventually_const_lt (show -(δ/2) < 0 by linarith))
  obtain ⟨C,hC⟩ := perron_outlier hd he hη
  filter_upwards [hk k le_rfl, hC, b.eventually_le_const hη, eventually_gt_atTop 0,
    sqrt_atTop.eventually (eventually_gt_atTop (2/δ))] with n h1 h2 h3 hn h4
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let μ := bernoulliMatrix n (edgeProb d.toNNReal n)
  let B := {A : Sample n | 1 < |perron d A-walkStat d (d/n) k A|} ∪
    {A | ¬Outlier d ε C A} ∪ {A | ¬ (-(δ/2) < ∑ i ∈ range k, walkMean d (d/n) (i+1) A)}
  have bad : μ.real B ≤ η+η+η := (measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add h1 h2)) h3)
  have ok : a < μ.real Bᶜ := by
    rw [probReal_compl_eq_one_sub B.toFinite.measurableSet]
    unfold η at bad; linarith
  refine ok.trans_le (measureReal_mono fun A hA => ?_)
  simp only [B, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_lt] at hA
  obtain ⟨⟨close,out⟩,lo⟩ := hA
  have big : (1+ε)*√d < perronRoot A := by
    have c := (abs_le.1 close).1
    rw [perron, walkStat] at c
    have p := mul_lt_mul_of_pos_left (not_le.1 lo) (Real.sqrt_pos.2 (Nat.cast_pos.2 hn))
    have u := (div_lt_iff₀ hδ).1 h4
    have v : -δ < perronRoot A/d-1 := by
      apply lt_of_mul_lt_mul_left _ (Real.sqrt_nonneg (n:ℝ))
      linarith
    rw [show -δ = (1+ε)*√d/d-1 by unfold δ; ring, sub_lt_sub_iff_right] at v
    exact (div_lt_div_iff_of_pos_right d0).1 v
  refine ⟨big, walks_ratio A (lt_trans (by positivity) big) out.eigenvalue out.simple fun l hl ne => ?_⟩
  exact lt_trans (not_le.1 fun h => ne (out.only l hl h)) big

end SparseEdge.Perron
