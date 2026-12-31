module

public import SparseEdge.Perron.WalkMoments
public import SparseEdge.Perron.Limit

@[expose] public section


/-! # The Perron fluctuation is the sum of the centered walks

The finite-dimensional approximation in probability passes to a joint limit
by open sets. Take an almost surely convergent subsequence of partial sums.
Fatou transfers the geometric bound for their squared differences to the
distance from the Perron fluctuation itself. -/
open MeasureTheory ProbabilityTheory Filter Topology Finset
noncomputable section
namespace SparseEdge.Perron.WalkLimit
open Walks SingularValues MicroLaw.Process

variable {d : ℝ} {φ : ℕ → ℕ} {μ : ProbabilityMeasure WalkVector}

/-- The first k walk coordinates added together. -/
def S (k : ℕ) (x : WalkVector) := ∑ i ∈ range k, X i x

@[fun_prop] lemma continuous_S (k) : Continuous (S k) := continuous_finsetSum _ fun i _ => continuous_X i

lemma S_eq (d : ℝ) (k n : ℕ) (A : Sample n) : S k (walkVector d n A) = walkStat d (d/n) k A := by
  simp only [S, X, walkVector, walkTerm, walkStat, mul_sum]

/-- Partial sums approach the Perron coordinate in probability under the limiting law. -/
theorem in_measure (h : WalkLimit d φ μ) : TendstoInMeasure (μ : Measure WalkVector) S atTop Prod.fst := by
  refine tendstoInMeasure_iff_measureReal_norm.2 fun ε he => tendsto_order.2 ⟨fun a ha =>
    .of_forall fun k => ha.trans_le measureReal_nonneg, fun η hp => ?_⟩
  obtain ⟨k₀,hk⟩ := perron_near_walks h.degree (half_pos he) (half_pos hp)
  filter_upwards [eventually_ge_atTop k₀] with k k0
  let U := {x : WalkVector | ε/2 < |x.1-S k x|}
  have op : IsOpen U := isOpen_lt continuous_const (continuous_fst.sub (continuous_S k)).abs
  have le : (μ : Measure WalkVector) U ≤ ENNReal.ofReal (η/2) := by
    refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.conv op).trans (liminf_le_of_frequently_le'
      (h.mono.tendsto_atTop.eventually (hk k k0) |>.mono ?_).frequently)
    intro i hi
    change ((graph d (φ i)).map (walkVector d (φ i))) U ≤ _
    rw [Measure.map_apply Measurable.of_discrete op.measurableSet, ← ofReal_measureReal]
    apply ENNReal.ofReal_le_ofReal
    simp only [Set.preimage_ofPred_eq, U, S_eq]; exact hi
  refine lt_of_le_of_lt ((measureReal_mono (μ := (μ : Measure WalkVector)) (s₂ := U) ?_).trans
    (ENNReal.toReal_le_of_le_ofReal (half_pos hp).le le)) (half_lt_self hp)
  intro x hx
  change ε ≤ ‖S k x - x.1‖ at hx
  rw [Real.norm_eq_abs, abs_sub_comm] at hx
  exact (half_lt_self he).trans_le hx

/-- The tail estimate in the actual joint law, with no choice of coupling. -/
theorem tail (h : WalkLimit d φ μ) (k : ℕ) :
    Integrable (fun x => (x.1-S k x)^2) (μ : Measure WalkVector) ∧
    ∫ x, (x.1-S k x)^2 ∂(μ : Measure WalkVector) ≤ (1/d)^k/(d-1) := by
  obtain ⟨ψ,m,t⟩ := h.in_measure.exists_seq_tendsto_ae
  let f (l : ℕ) (x : WalkVector) := (S (ψ l) x-S k x)^2
  let g (x : WalkVector) := (x.1-S k x)^2
  have c (l) : Continuous (f l) := by unfold f; fun_prop
  have lim : ∀ᵐ x ∂(μ : Measure WalkVector), ENNReal.ofReal (g x) =
      liminf (fun l => ENNReal.ofReal (f l x)) atTop :=
    t.mono fun x hx => (ENNReal.tendsto_ofReal ((hx.sub_const (S k x)).pow 2)).liminf_eq.symm
  have b : ∫⁻ x, .ofReal (g x) ∂(μ : Measure WalkVector) ≤ .ofReal ((1/d)^k/(d-1)) := by
    have a := lintegral_liminf_le (u := atTop) (μ := (μ : Measure WalkVector))
      (f := fun l x => ENNReal.ofReal (f l x)) fun l => (c l).measurable.ennreal_ofReal
    refine (lintegral_congr_ae lim).trans_le (a.trans (liminf_le_of_frequently_le' ?_))
    refine ((m.tendsto_atTop.eventually (eventually_ge_atTop k)).mono fun l hl => ?_).frequently
    obtain ⟨V,v,tv⟩ := walkStat_gap h.degree hl
    have q := h.lower (c l) (fun x => sq_nonneg _) tv (.of_forall fun n => by simp only [f, S_eq, graph, le_refl])
    rw [← ofReal_integral_eq_lintegral_ofReal q.1 (.of_forall fun x => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (q.2.trans v)
  have ms : AEStronglyMeasurable g (μ : Measure WalkVector) := by unfold g; fun_prop
  have nn : 0 ≤ᵐ[(μ : Measure WalkVector)] g := .of_forall fun _ => sq_nonneg _
  have it : Integrable g (μ : Measure WalkVector) :=
    ⟨ms, (hasFiniteIntegral_iff_ofReal nn).2 (b.trans_lt ENNReal.ofReal_lt_top)⟩
  have hd := h.degree
  rw [← ofReal_integral_eq_lintegral_ofReal it nn] at b
  exact ⟨it, (ENNReal.ofReal_le_ofReal_iff (div_nonneg (by positivity) (by linarith))).1 b⟩

/-- P is the L² sum of the individual centered walk terms. -/
theorem sum_L2 (h : WalkLimit d φ μ) :
    Tendsto (fun k => ∫ x, (x.1-S k x)^2 ∂(μ : Measure WalkVector)) atTop (𝓝 0) := by
  have hd := h.degree
  refine squeeze_zero (fun k => integral_nonneg fun _ => sq_nonneg _) (fun k => (h.tail k).2) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1/d) (by positivity)
    ((div_lt_one (by linarith)).2 hd)).div_const (d-1)

/-- The covariance with P is exactly the variance of the walk coordinate. -/
theorem perron_cov (h : WalkLimit d φ μ) (i : ℕ) :
    covariance Prod.fst (X i) (μ : Measure WalkVector) = (1/d)^(i+1) := by
  let ν := (μ : Measure WalkVector)
  have p : MemLp Prod.fst 2 ν := by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
    simpa [S] using (h.tail 0).1
  have xi := (h.centered i).1
  have m (k) : MemLp (S k) 2 ν := memLp_finsetSum _ fun j _ => (h.centered j).1
  let b := (1/d)^(i+1)
  let a := covariance Prod.fst (X i) ν - b
  have bound (t : ℝ) : 2*t*a ≤ b := by
    have z := ((h.sum_L2.const_mul (t^2)).const_add b)
    rw [mul_zero, add_zero] at z
    refine ge_of_tendsto z ?_
    filter_upwards [eventually_gt_atTop i] with k hk
    let Y (x : WalkVector) := x.1-S k x
    have y : MemLp Y 2 ν := p.sub (m k)
    have cross : ∫ x, Y x*X i x ∂ν = a := by
      have q := covariance_eq_sub y xi
      rw [(h.centered i).2, mul_zero, sub_zero] at q
      refine q.symm.trans ?_
      unfold Y
      rw [covariance_fun_sub_left p (m k) xi]
      congr 1
      unfold S
      rw [covariance_fun_sum_left' (fun j _ => (h.centered j).1) xi]
      simp only [h.cov, sum_ite_eq', ite_eq_left (mem_range.2 hk)]
      rfl
    have xx : ∫ x, X i x^2 ∂ν = b := by simpa only [sq, ite_true] using h.products i i
    have yy : Integrable (fun x => Y x^2) ν := (h.tail k).1
    have ii : Integrable (fun x => X i x^2) ν := xi.integrable_sq
    have u := integral_mono ((y.integrable_mul xi).const_mul (2*t)) (ii.add (yy.const_mul (t^2)))
      (show ∀ x, 2*t*(Y x*X i x) ≤ X i x^2+t^2*Y x^2 from fun x => by nlinarith [sq_nonneg (X i x-t*Y x)])
    simp only [Pi.add_apply, Pi.mul_apply, integral_const_mul, integral_add ii (yy.const_mul _), cross, xx] at u
    exact u
  by_contra ne
  have nz : a ≠ 0 := sub_ne_zero.2 ne
  have q := bound ((b+1)/a)
  rw [mul_assoc, div_mul_cancel₀ _ nz] at q
  linarith [bound 0]

private lemma perron_law (hd : 1 < d) :
    Tendsto (fun n => sparseLaw d n (perron d)) atTop
      (𝓝 (⟨radiusLaw d, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun g => ?_
  have e := Real.coe_toNNReal d (by linarith : 0 ≤ d)
  have t := perron_gaussian (d := d.toNNReal) (by rwa [e]) g
  simp only [e] at t
  refine t.congr fun n => ?_
  exact (integral_map Measurable.of_discrete.aemeasurable g.continuous.aestronglyMeasurable).symm

/-- The Perron marginal of any such limit is the Gaussian of the main theorem. -/
theorem gaussian (h : WalkLimit d φ μ) : (μ : Measure WalkVector).map Prod.fst = radiusLaw d := by
  have t := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h.conv continuous_fst
  have u : Tendsto (fun i => sparseLaw d (φ i) (perron d)) atTop (𝓝 (μ.map Prod.fst)) :=
    t.congr fun i => Subtype.ext (Measure.map_map measurable_fst .of_discrete)
  exact congrArg (fun ν : ProbabilityMeasure ℝ => (ν : Measure ℝ)) (tendsto_nhds_unique u ((perron_law h.degree).comp h.mono.tendsto_atTop))

/-- Every sequence of sizes has a further subsequence with a joint limit of
the Perron fluctuation and all the walk coordinates. -/
theorem subseq (hd : 1 < d) (m : StrictMono φ) :
    ∃ (ν : ProbabilityMeasure WalkVector) (ψ : ℕ → ℕ), StrictMono ψ ∧ WalkLimit d (φ ∘ ψ) ν := by
  have tight (j : ℕ) : IsTightMeasureSet (Set.range fun n =>
      (graph d n).map (fun A => walkTerm d j ⟨n,A⟩)) := by
    obtain ⟨C,hC⟩ := (walkTerm_moment (by linarith : 0 < d) j).bddAbove_range
    exact tight_of_square (C := C) fun n => hC ⟨n, rfl⟩
  let law := fun i => sparseLaw d (φ i) (walkVector d (φ i))
  have all : IsTightMeasureSet (Set.range fun i => (law i : Measure WalkVector)) := by
    refine .prodMk ?_ ?_
    · refine (tight_of_tendsto (perron_law hd)).subset ?_
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨φ i, (Measure.map_map (g := Prod.fst) (f := walkVector d (φ i)) measurable_fst .of_discrete).symm⟩
    · refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun ε hε => ?_
      obtain ⟨δ, δ0, hδ⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
      choose K cK hK using fun j => isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
        (tight j) (δ j) (δ0 j)
      refine ⟨Set.pi Set.univ K, isCompact_univ_pi cK, ?_⟩
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      change (((graph d (φ i)).map (walkVector d (φ i))).map Prod.snd) _ ≤ _
      rw [Measure.map_map measurable_snd .of_discrete, Measure.map_apply .of_discrete
        (isCompact_univ_pi cK).measurableSet.compl]
      let B := fun j => {A : Sample (φ i) | walkTerm d j ⟨φ i,A⟩ ∉ K j}
      refine le_trans (b := graph d (φ i) (⋃ j, B j)) (measure_mono ?_)
        ((measure_iUnion_le B).trans ((tsum_le_tsum ?_).trans hδ.le))
      · intro A hA
        by_contra q
        exact hA fun j _ => by_contra fun bad => q (Set.mem_iUnion.2 ⟨j,bad⟩)
      · intro j
        have e := hK j _ ⟨φ i, rfl⟩
        rw [Measure.map_apply .of_discrete (cK j).measurableSet.compl] at e
        exact e
  obtain ⟨ν,ψ,mp,t⟩ := subseq_of_tight (μ := law) all
  exact ⟨ν,ψ,mp,hd,m.comp mp,t⟩

/-- The variance left after k lengths is precisely the geometric tail. -/
theorem remainder_variance (h : WalkLimit d φ μ) (k : ℕ) :
    variance (fun x => x.1-S k x) (μ : Measure WalkVector) = (1/d)^k/(d-1) := by
  have p : MemLp Prod.fst 2 (μ : Measure WalkVector) := by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
    simpa [S] using (h.tail 0).1
  have m (i) (_ : i ∈ range k) := (h.centered i).1
  have vp : variance Prod.fst (μ : Measure WalkVector) = 1/(d-1) := by
    rw [← variance_id_map measurable_fst.aemeasurable, h.gaussian, radiusLaw, variance_id_gaussianReal,
      Real.coe_toNNReal _ (by have := h.degree; positivity)]
  unfold S
  rw [variance_fun_sub p (memLp_finsetSum _ m), vp, covariance_fun_sum_right' m p, variance_fun_sum' m]
  have e (i) (hi : i ∈ range k) : ∑ j ∈ range k, covariance (X i) (X j) (μ : Measure WalkVector) =
      (1/d)^(i+1) := by simp only [h.cov, sum_ite_eq, ite_eq_left hi]
  rw [sum_congr rfl e]
  simp only [h.perron_cov]
  rw [← walkVar]
  linarith [walkVar_gap h.degree k]

end SparseEdge.Perron.WalkLimit
