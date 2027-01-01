module

public import SparseEdge.Rate.Microscopic

@[expose] public section


/-! # The first singular values have size n^(-3/4)

Fix a unit shift z. The least singular value of the Bernoulli matrix is of order n^(-3/4), with
both tails controlled (`least_singular_order`). Hence it has exponent 3/4 (`least_singular_exponent`) and is nonzero with
probability tending to one (`nonsingular_whp`). The number of singular values below t n^(-3/4) is tight
(`count_tight`).

All four statements are corollaries of the process limit `MicroLaw.Closing.microscopic_process_fixed` at the
single shift z. After rescaling by n^(3/4) the least singular value converges in law to the first
point of the limiting configuration, which is almost surely positive, and the regularized count
converges in law to a finite total mass. Convergence in law keeps a functional away from zero if
its limit is positive (`near_zero`), and always keeps it bounded (`near_infinity`). -/
open MeasureTheory Filter Topology Finset Matrix
open scoped NNReal ENNReal
noncomputable section

namespace SparseEdge.SingularValues
variable {m : ℕ} {c : ℝ}

/-- A positive multiple of a Hermitian matrix has the multiplied eigenvalues, in the same order. -/
lemma eigenvalues_smul {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.IsHermitian) (hc : 0 < c)
    (hB : (c • A).IsHermitian) (j : Fin m) : hB.eigenvalues j = c * hA.eigenvalues j := by
  have roots : (c • A).charpoly.roots.map RCLike.re =
      (A.charpoly.roots.map RCLike.re).map (c * ·) := by
    rw [← cfc_const_mul_id c A hA.isSelfAdjoint, hA.charpoly_cfc_eq,
      hA.roots_charpoly_eq_eigenvalues,
      Polynomial.roots_prod _ _ (prod_ne_zero_iff.2 fun _ _ => Polynomial.X_sub_C_ne_zero _)]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Multiset.map_map]
    rfl
  have sorted : hB.eigenvalues₀ = fun i => c * hA.eigenvalues₀ i := by
    rw [← List.ofFn_inj, ← hB.sort_roots_charpoly_eq_eigenvalues₀, roots,
      ← Multiset.map_sort (r := (· ≥ ·)) (hs := fun a _ b _ => (mul_le_mul_iff_right₀ hc).symm),
      hA.sort_roots_charpoly_eq_eigenvalues₀, List.map_ofFn]
    rfl
  exact congrFun sorted _

/-- Rescaling a matrix rescales its singular values. -/
lemma singularValues_smul (hc : 0 < c) (Q : Matrix (Fin m) (Fin m) ℂ) (j : Fin m) :
    singularValues ((c:ℂ) • Q) j = c * singularValues Q j := by
  have gram : ((c:ℂ) • Q)ᴴ * ((c:ℂ) • Q) = (c^2) • (Qᴴ * Q) := by
    rw [conjTranspose_smul, smul_mul_smul_comm, ← Complex.coe_smul]; simp [sq]
  have := isHermitian_conjTranspose_mul_self Q
  simp only [singularValues, gramEigenvalues, gram]
  rw [eigenvalues_smul this (by positivity), Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]

end SparseEdge.SingularValues

namespace SparseEdge.Green
open Micro SingularValues MicroLaw MicroLaw.Closing MicroLaw.Process
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

section
variable {d : ℝ≥0} (M : BernoulliModel P d) (z : ℂ)

/-- The least singular value is not much larger than n^(-3/4). -/
def Micro.UpperTight : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
    P.real {ω | ∀ j, K*edgeWidth n < M.singular z n ω j} ≤ ε

/-- The least singular value is not much smaller than n^(-3/4). -/
def Micro.LowerTight : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
    P.real {ω | ∃ j, M.singular z n ω j < c*edgeWidth n} ≤ ε

/-- The matrix whose singular values converge in the process limit at the single shift z. -/
abbrev rescaled (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin n) ℂ :=
  scaled d Closing.scale (fun _ _ => z) n () (M.A n ω)

/-- Its singular values are those of the model in units of n^(-3/4). -/
lemma rescaled_singular {n : ℕ} (hn : 0 < n) (ω : Ω) (j : Fin n) :
    singularValues (rescaled M z n ω) j = M.singular z n ω j / edgeWidth n := by
  have width : Closing.scale n = edgeWidth n := by
    rw [Closing.scale, ite_eq_right hn.ne', edgeWidth, polyWidth,
      ← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    norm_num
  have pos : 0 < edgeWidth n := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  rw [rescaled, scaled, ← Complex.ofReal_inv, width, singularValues_smul (inv_pos.2 pos),
    inv_mul_eq_div]
  rfl

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  [HasOuterApproxClosed E] {X : ∀ n, (Fin n → Fin n → Bool) → E} {ν : ProbabilityMeasure E}
  (h : Tendsto (fun n => sparseLaw d n (X n)) atTop (𝓝 ν)) {f : E → ℝ} (hf : Continuous f)
  {ε : ℝ} (hε : 0 < ε)
include h hf hε

/-- If X_n converges in law and f > 0 almost surely in the limit, then f(X_n) is rarely close to
zero, uniformly in n. -/
lemma near_zero (pos : ∀ᵐ x ∂(ν : Measure E), 0 < f x) :
    ∃ c, 0 < c ∧ ∀ᶠ n in atTop, P.real {ω | f (X n (M.A n ω)) ≤ c} ≤ ε := by
  let F (i : ℕ) : Set E := {x | f x ≤ 1/((i:ℝ)+1)}
  have closed (i) : IsClosed (F i) := isClosed_le hf continuous_const
  have null : (ν : Measure E) (⋂ i, F i) = 0 := by
    refine measure_mono_null (fun x hx => ?_) (ae_iff.1 pos)
    intro (p : 0 < f x)
    obtain ⟨i, hi⟩ := exists_nat_one_div_lt p
    exact (Set.mem_iInter.1 hx i).not_gt hi
  have lim := tendsto_measure_iInter_atTop (μ := (ν : Measure E))
    (fun i => (closed i).nullMeasurableSet)
    (fun i j ij x (hx : f x ≤ _) => hx.trans (Nat.one_div_le_one_div ij)) ⟨0, measure_ne_top _ _⟩
  rw [null] at lim
  obtain ⟨i, hi⟩ := (lim.eventually_lt_const (ENNReal.ofReal_pos.2 hε)).exists
  refine ⟨1/((i:ℝ)+1), by positivity, ?_⟩
  filter_upwards [eventually_lt_of_limsup_lt
    ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h (closed i)).trans_lt hi)] with n hn
  refine ENNReal.toReal_le_of_le_ofReal hε.le (le_of_eq_of_le ?_ hn.le)
  change _ = (bernoulliMatrix n (edgeProb (d:ℝ).toNNReal n)).map (X n) (F i)
  rw [Measure.map_apply .of_discrete (closed i).measurableSet, Real.toNNReal_coe, ← M.law n,
    Measure.map_apply (M.measurable n) (Set.toFinite _).measurableSet]
  rfl

/-- If X_n converges in law, then f(X_n) is rarely large, uniformly in n. -/
lemma near_infinity [IsFiniteMeasure P] :
    ∃ K, 0 < K ∧ ∀ᶠ n in atTop, P.real {ω | K < f (X n (M.A n ω))} ≤ ε := by
  obtain ⟨c, hc, small⟩ := near_zero M h (f := fun x => Real.exp (-f x)) (by fun_prop) hε
    (.of_forall fun _ => Real.exp_pos _)
  refine ⟨max 1 (-Real.log c), by positivity, small.mono fun n hn => ?_⟩
  refine (measureReal_mono fun ω hω => ?_).trans hn
  have := (le_max_right 1 (-Real.log c)).trans_lt hω
  exact (Real.exp_lt_exp.2 (neg_lt.1 this)).le.trans_eq (Real.exp_log hc)

end

variable [IsProbabilityMeasure P] {d : ℝ≥0} (M : BernoulliModel P d) (z : ℂ)
  (hd : 1 < (d:ℝ)) (hz : ‖z‖ = 1)
include hd hz

/-- The regularized count at width n^(-3/4) is tight. -/
theorem trace_tight {ε : ℝ} (hε : 0 < ε) : ∃ K, 0 < K ∧ ∀ᶠ n in atTop,
    P.real {ω | K < ∑ j, edgeWidth n^2/(M.singular z n ω j^2 + edgeWidth n^2)} ≤ ε := by
  have lim := (microscopic_process_fixed hd (fun _ : Unit => z) (fun _ => hz) fun _ _ ne => (ne rfl).elim).1
  obtain ⟨K, hK, h⟩ := near_infinity M lim (f := fun y => (y.1 ()).mass)
    (Cloud.continuous_mass.comp ((continuous_apply ()).comp continuous_fst)) hε
  refine ⟨K, hK, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0, ppos (3/4)] with n hn np (w : 0 < edgeWidth n)
  have mass (ω : Ω) : (cloud (rescaled M z n ω)).mass =
      ∑ j, edgeWidth n^2/(M.singular z n ω j^2 + edgeWidth n^2) := by
    rw [cloud, config_mass]
    refine sum_congr rfl fun j _ => ?_
    rw [Process.comp, rescaled_singular M z np]
    field_simp
    ring
  simpa only [sparseState, mass] using hn

/-- **The least singular value has size n^(-3/4).** Strict inequalities describe both tails
without taking a reciprocal at zero. -/
theorem least_singular_order : UpperTight M z ∧ LowerTight M z := by
  have lim := (microscopic_process_fixed hd (fun _ : Unit => z) (fun _ => hz) fun _ _ ne => (ne rfl).elim).2
  have cont : Continuous fun x : (Unit → ℝ) × ℝ => x.1 () :=
    (continuous_apply ()).comp continuous_fst
  constructor <;> intro ε hε
  · obtain ⟨K, hK, h⟩ := near_infinity M lim cont hε
    refine ⟨K, hK, ?_⟩
    filter_upwards [h, eventually_gt_atTop 0, ppos (3/4)] with n hn np (w : 0 < edgeWidth n)
    simp only [rescaled_singular M z np] at hn
    refine (measureReal_mono ?_).trans hn
    intro ω hω
    have : Nonempty (Fin n) := ⟨⟨0, np⟩⟩
    obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite (f := fun j => M.singular z n ω j / edgeWidth n)
    exact ((lt_div_iff₀ w).2 (hω j)).trans_eq hj
  · have first : Measurable Cloud.first :=
      ((Cloud.continuous_pt 0).measurable.inv.sub_const 1).sqrt
    have pos := (sparseLimit_ae (fun _ : Unit => symmetry_kind z) hd (o := fun _ => 0)).mono
      fun y hy => (hy ()).2.2.1
    obtain ⟨c, hc, h⟩ := near_zero M lim cont hε ((ae_map_iff
      (by fun_prop) (measurableSet_lt measurable_const cont.measurable)).2 pos)
    refine ⟨c, hc, ?_⟩
    filter_upwards [h, eventually_gt_atTop 0, ppos (3/4)] with n hn np (w : 0 < edgeWidth n)
    simp only [rescaled_singular M z np] at hn
    refine (measureReal_mono ?_).trans hn
    rintro ω ⟨j, hj⟩
    exact (ciInf_le (Set.finite_range fun j => M.singular z n ω j / edgeWidth n).bddBelow j).trans
      ((div_lt_iff₀ w).2 hj).le

omit [IsProbabilityMeasure P] hd hz in
private lemma vanishes {A : ℕ → Set Ω} (h : ∀ ε, 0 < ε → ∀ᶠ n in atTop, P.real (A n) ≤ ε) :
    Tendsto (fun n => P.real (A n)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => (h (ε/2) (half_pos hε)).mono fun n hn => ?_
  rw [Real.dist_0_eq_abs, abs_of_nonneg measureReal_nonneg]
  linarith

/-- The least singular value has exponent 3/4: both power bounds fail with probability tending to
zero. The first event includes an exact zero. -/
theorem least_singular_exponent {δ : ℝ} (hp : 0 < δ) :
    Tendsto (fun n => P.real {ω | (∃ j, M.singular z n ω j < polyWidth (3/4+δ) n) ∨
      ∀ j, polyWidth (3/4-δ) n < M.singular z n ω j}) atTop (𝓝 0) := by
  refine vanishes fun ε hε => ?_
  obtain ⟨K, -, upper⟩ := (least_singular_order M z hd hz).1 (ε/2) (half_pos hε)
  obtain ⟨c, hc, lower⟩ := (least_singular_order M z hd hz).2 (ε/2) (half_pos hε)
  filter_upwards [upper, lower, poly_gap (sub_lt_self (3/4) hp) K,
    poly_gap (lt_add_of_pos_right (3/4) hp) c⁻¹] with n hu hl above below
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hl hu).trans_eq (add_halves ε)))
  rintro ω (⟨j, hj⟩ | h)
  · exact .inl ⟨j, hj.trans_le ((inv_mul_le_iff₀ hc).1 below)⟩
  · exact .inr fun j => above.trans_lt (h j)

/-- The matrix is nonsingular with probability tending to one. -/
theorem nonsingular_whp : Tendsto (fun n => P.real {ω | ∃ j, M.singular z n ω j = 0}) atTop (𝓝 0) := by
  refine vanishes fun ε hε => ?_
  obtain ⟨c, hc, lower⟩ := (least_singular_order M z hd hz).2 ε hε
  filter_upwards [lower, ppos (3/4)] with n hl w
  refine (measureReal_mono ?_).trans hl
  exact fun ω => Exists.imp fun j hj => hj.trans_lt (mul_pos hc w)

/-- The number of singular values below t n^(-3/4) is tight. -/
theorem count_tight (t : ℝ) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
      P.real {ω | K < ∑ j, if M.singular z n ω j ≤ t*edgeWidth n then (1 : ℝ) else 0} ≤ ε := by
  intro ε hε
  obtain ⟨K, hK, h⟩ := trace_tight M z hd hz hε
  refine ⟨(1+t^2)*K, by positivity, ?_⟩
  filter_upwards [h, ppos (3/4)] with n hn (w : 0 < edgeWidth n)
  refine (measureReal_mono ?_).trans hn
  intro ω hω
  rw [Set.mem_ofPred_eq] at hω ⊢
  refine lt_of_mul_lt_mul_left (hω.trans_le ?_) (by positivity : 0 ≤ 1+t^2)
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  split_ifs with low
  · rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith [pow_le_pow_left₀ (M.singular_nonneg z n ω j) low 2]
  · positivity

end SparseEdge.Green
