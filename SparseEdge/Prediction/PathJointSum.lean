module

public import SparseEdge.Prediction.PathJointPair

@[expose] public section


/-! # Weighted path sums of a graph and its refresh

Let A' be the refresh of A with a fixed retention r. A sum over all lengths with bounded weights is approximated in L² by finitely many
lengths, uniformly in the size (`weighted_second`). So two such sums, one for A and one for A', converge jointly to a
Gaussian pair with the covariances given by the series (`refresh_sums`). -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SparseEdge.Prediction
open SingularValues MicroLaw MicroLaw.Drift Assembly
open Walks (PathCoupling.scale PathCoupling.term_bound simple_second_moment)
open Perron (WalkLimit)

variable {n : ℕ} {d : ℝ≥0} {r : unitInterval} {a b : ℕ → ℝ} {M : ℝ}

/-- The sum over all paths of A with the weight a_j at the length j + 1. -/
def weighted (d : ℝ≥0) (a : ℕ → ℝ) (n : ℕ) (A : Sample n) : ℝ := ∑ j ∈ range n, a j*pathCoord d n A j

/-- The second moment of a weighted path sum. -/
theorem weighted_second (hd : 0 < d) (hn : (d:ℝ) ≤ n) (a : ℕ → ℝ) :
    ∫ A, weighted d a n A^2 ∂graphLaw d n ≤ ∑ j ∈ range n, a j^2*((d:ℝ)⁻¹)^(j+1) := by
  have d0 : (0:ℝ) < d := hd
  have e (A : Sample n) : weighted d a n A = ∑ j ∈ range n, a j*PathCoupling.scale d n j*
      Walks.simpleTotal (edgeProb d n) (j+1) A := sum_congr rfl fun j _ => by
    rw [pathCoord, Walks.PathCoupling.coeff, mul_assoc]
  simp only [e, simple_second_moment, mul_pow]
  refine sum_le_sum fun j _ => ?_
  have t := PathCoupling.term_bound d0 (edgeProb d n) (edgeProb_value hn).le j
  simp only [one_div, mul_pow] at t
  exact (mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left t (sq_nonneg _))

private lemma geo (hd : 1 < (d:ℝ)) : Summable fun j : ℕ => ((d:ℝ)⁻¹)^(j+1) :=
  (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hd))

private def geoTail (d : ℝ≥0) (L : ℕ) : ℝ := ∑' j : ℕ, ((d:ℝ)⁻¹)^(j+L+1)

/-- The lengths above L are small in L², uniformly in the size. -/
private lemma length_tail_second (hd : 1 < (d:ℝ)) (hn : (d:ℝ) ≤ n) (ha : ∀ j, |a j| ≤ M) {L : ℕ} (hL : L ≤ n) :
    ∫ A, (weighted d a n A-∑ j ∈ range L, a j*pathCoord d n A j)^2 ∂graphLaw d n ≤ M^2*geoTail d L := by
  have e (A : Sample n) : weighted d a n A-∑ j ∈ range L, a j*pathCoord d n A j =
      weighted d (fun j => if L ≤ j then a j else 0) n A := by
    rw [weighted, ← sum_range_add_sum_Ico _ hL, add_sub_cancel_left, weighted, ← sum_range_add_sum_Ico _ hL,
      sum_eq_zero (s := range L) fun j hj => by simp [(mem_range.1 hj).not_ge], zero_add]
    exact sum_congr rfl fun j hj => by simp [(mem_Ico.1 hj).1]
  simp only [e]
  refine (weighted_second (by exact_mod_cast zero_lt_one.trans hd) hn _).trans ?_
  rw [← sum_range_add_sum_Ico _ hL, sum_eq_zero (s := range L) fun j hj => by simp [(mem_range.1 hj).not_ge], zero_add,
    sum_Ico_eq_sum_range]
  have M0 := sq_nonneg M
  refine (sum_le_sum fun j _ => ?_).trans ((mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left
    (Summable.sum_le_tsum (range (n-L)) (fun j _ => by positivity) ((summable_nat_add_iff L).2 (geo hd))) M0))
  simp only [Nat.le_add_right, ite_true]
  rw [show L+j+1 = j+L+1 by ring]
  exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 (ha _)).1 (abs_le.1 (ha _)).2) (by positivity)

private lemma covariance_summable (hd : 1 < (d:ℝ)) (ha : ∀ j, |a j| ≤ M) (hb : ∀ j, |b j| ≤ M) (r : unitInterval) :
    Summable fun j => a j*b j*(r:ℝ)^(j+1)*((d:ℝ)⁻¹)^(j+1) := by
  refine .of_norm_bounded ((geo hd).mul_left (M*M)) fun j => ?_
  have M0 := (abs_nonneg _).trans (ha 0)
  rw [norm_mul, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_of_nonneg (by have := r.2.1; positivity),
    Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (by positivity) (pow_le_one₀ r.2.1 r.2.2)).trans
    (mul_le_mul (ha j) (hb j) (abs_nonneg _) M0)) (by positivity)

private lemma square_summable (hd : 1 < (d:ℝ)) (ha : ∀ j, |a j| ≤ M) : Summable fun j => a j^2*((d:ℝ)⁻¹)^(j+1) := by
  simpa [sq] using covariance_summable hd ha ha 1

private lemma wave_near (x y : ℝ) : ‖Complex.exp ((x:ℂ)*Complex.I)-Complex.exp ((y:ℂ)*Complex.I)‖ ≤ |x-y| := by
  have e : Complex.exp ((x:ℂ)*Complex.I)-Complex.exp ((y:ℂ)*Complex.I) =
      Complex.exp ((y:ℂ)*Complex.I)*(Complex.exp (Complex.I*((x-y : ℝ):ℂ))-1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- **The characteristic function for all lengths**: one weighted path sum of the graph plus one of its refresh. -/
private lemma sums_wave (hd : 1 < (d:ℝ)) (r : unitInterval) (ha : ∀ j, |a j| ≤ M) (hb : ∀ j, |b j| ≤ M) :
    Tendsto (fun n => ∫ ω, Complex.exp (((weighted d a n ω.1+weighted d b n (refresh ω.1 ω.2.1 ω.2.2) : ℝ) : ℂ)*Complex.I)
      ∂refreshLaw d r n) atTop (𝓝 (Complex.exp (-(∑' j, a j^2*((d:ℝ)⁻¹)^(j+1)+∑' j, b j^2*((d:ℝ)⁻¹)^(j+1)+
        2*∑' j, a j*b j*(r:ℝ)^(j+1)*((d:ℝ)⁻¹)^(j+1))/2 : ℝ))) := by
  have dp : 0 < d := by exact_mod_cast zero_lt_one.trans hd
  let c (j : ℕ) := (a j^2+b j^2+2*(a j*b j*(r:ℝ)^(j+1)))*((d:ℝ)⁻¹)^(j+1)
  have sums : Tendsto (fun L => ∑ j ∈ range L, c j) atTop (𝓝 (∑' j, a j^2*((d:ℝ)⁻¹)^(j+1)+∑' j, b j^2*((d:ℝ)⁻¹)^(j+1)+
      2*∑' j, a j*b j*(r:ℝ)^(j+1)*((d:ℝ)⁻¹)^(j+1))) := by
    refine ((((square_summable hd ha).hasSum.add (square_summable hd hb).hasSum).add
      ((covariance_summable hd ha hb r).hasSum.mul_left 2)).tendsto_sum_nat).congr fun L => sum_congr rfl fun j _ => ?_
    simp only [c]; ring
  have lim := (Complex.continuous_exp.comp (Complex.continuous_ofReal.comp (continuous_neg.div_const 2))).tendsto _ |>.comp sums
  have small : Tendsto (fun L => M^2*geoTail d L) atTop (𝓝 0) := by
    simpa [geoTail, add_right_comm] using (tendsto_sum_nat_add fun j => ((d:ℝ)⁻¹)^(j+1)).const_mul (M^2)
  refine Metric.tendsto_nhds.2 fun ε he => ?_
  let e := ε/6
  have e0 : 0 < e := by positivity
  obtain ⟨L, h1, h2⟩ := ((Metric.tendsto_nhds.1 lim e e0).and (small.eventually_le_const (by positivity : 0 < e^2))).exists
  filter_upwards [Metric.tendsto_nhds.1 (pair_waves dp r a b L) e e0, eventually_ge_atTop L,
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (d:ℝ)] with n h3 hL hn
  let D (x : ℕ → ℝ) (A : Sample n) : ℝ := weighted d x n A-∑ j ∈ range L, x j*pathCoord d n A j
  have one {x : ℕ → ℝ} (hx : ∀ j, |x j| ≤ M) : ∫ A, |D x A| ∂graphLaw d n ≤ 2*e := by
    refine (FiniteMean.mono (g := fun A => e+D x A^2/e) fun A => ?_).trans ?_
    · rw [← sub_nonneg, show e+D x A^2/e-|D x A| = ((e-|D x A|/2)^2+3*|D x A|^2/4)/e by
        rw [← sq_abs (D x A)]; field_simp; ring]
      positivity
    · rw [FiniteMean.add, FiniteMean.const, integral_div, two_mul]
      refine add_le_add le_rfl ((div_le_iff₀ e0).2 ?_)
      exact (length_tail_second hd hn.le hx hL).trans (h2.trans_eq (sq e))
  have near : dist (∫ ω, Complex.exp (((weighted d a n ω.1+weighted d b n (refresh ω.1 ω.2.1 ω.2.2) : ℝ) : ℂ)*Complex.I)
      ∂refreshLaw d r n) (∫ ω, Complex.exp (((∑ j ∈ range L, (a j*pathCoord d n ω.1 j+
        b j*pathCoord d n (refresh ω.1 ω.2.1 ω.2.2) j) : ℝ) : ℂ)*Complex.I) ∂refreshLaw d r n) ≤ 2*e+2*e := by
    rw [dist_eq_norm, ← FiniteMean.sub]
    refine (FiniteMean.norm_le (g := fun ω => |D a ω.1|+|D b (refresh ω.1 ω.2.1 ω.2.2)|) fun ω =>
      (wave_near _ _).trans ?_).trans ?_
    · refine (le_of_eq ?_).trans (abs_add_le _ _)
      rw [sum_add_distrib]; congr 1; simp only [D]; ring
    · rw [FiniteMean.add]
      have u := refresh_pairing (d := d) (r := r) (n := n) (fun A => |D a A|) fun _ => 1
      have v := refresh_pairing (d := d) (r := r) (n := n) (fun _ => 1) fun A => |D b A|
      simp only [one_mul, mul_one, refresh_invariant dp hn, show ∀ A : Sample n, refreshMean d r n (fun _ => 1) A = 1 from
        fun A => by simp [refreshMean]] at u v
      rw [u, v]
      exact add_le_add (one ha) (one hb)
  refine (dist_triangle4 _ _ _ _).trans_lt ((add_lt_add (add_lt_add_of_le_of_lt near h3) h1).trans_eq ?_)
  simp only [e]; ring

/-! ### Two sums -/

/-- Three independent standard normal variables. -/
abbrev normals : Measure (ℝ × ℝ × ℝ) := (gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))

private lemma normal_wave (x : ℝ) : ∫ g, Complex.exp (((x*g : ℝ) : ℂ)*Complex.I) ∂gaussianReal 0 1 =
    Complex.exp ((-x^2/2 : ℝ) : ℂ) := by
  simp only [Complex.ofReal_mul]
  rw [← charFun_apply_real, charFun_gaussianReal]
  congr 1; push_cast; ring

private lemma normals_wave (x y z : ℝ) : ∫ g, Complex.exp (((x*g.1+y*g.2.1+z*g.2.2 : ℝ) : ℂ)*Complex.I) ∂normals =
    Complex.exp ((-(x^2+y^2+z^2)/2 : ℝ) : ℂ) := by
  have e (g : ℝ × ℝ × ℝ) : Complex.exp (((x*g.1+y*g.2.1+z*g.2.2 : ℝ) : ℂ)*Complex.I) =
      Complex.exp (((x*g.1 : ℝ) : ℂ)*Complex.I)*(Complex.exp (((y*g.2.1 : ℝ) : ℂ)*Complex.I)*
        Complex.exp (((z*g.2.2 : ℝ) : ℂ)*Complex.I)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  simp only [e]
  rw [integral_prod_mul (fun g : ℝ => Complex.exp (((x*g : ℝ) : ℂ)*Complex.I)) (fun g : ℝ × ℝ =>
      Complex.exp (((y*g.1 : ℝ) : ℂ)*Complex.I)*Complex.exp (((z*g.2 : ℝ) : ℂ)*Complex.I)),
    integral_prod_mul (fun g : ℝ => Complex.exp (((y*g : ℝ) : ℂ)*Complex.I)) (fun g : ℝ =>
      Complex.exp (((z*g : ℝ) : ℂ)*Complex.I)), normal_wave, normal_wave, normal_wave, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- **Two weighted path sums**, one of the graph and one of its refresh, converge jointly to a Gaussian pair. -/
theorem refresh_sums (hd : 1 < (d:ℝ)) (r : unitInterval) (ha : ∀ j, |a j| ≤ M) (hb : ∀ j, |b j| ≤ M) {α β α' β' : ℝ}
    (va : ∑' j, a j^2*((d:ℝ)⁻¹)^(j+1) = α^2+β^2) (vb : ∑' j, b j^2*((d:ℝ)⁻¹)^(j+1) = α'^2+β'^2)
    (cov : ∑' j, a j*b j*(r:ℝ)^(j+1)*((d:ℝ)⁻¹)^(j+1) = α*α') :
    TendstoInDistribution (fun n ω => (weighted d a n ω.1, weighted d b n (refresh ω.1 ω.2.1 ω.2.2))) atTop
      (fun g => (α*g.1+β*g.2.1, α'*g.1+β'*g.2.2)) (refreshLaw d r) normals := by
  let G (g : ℝ × ℝ × ℝ) : ℝ × ℝ := (α*g.1+β*g.2.1, α'*g.1+β'*g.2.2)
  have cG : Continuous G := by fun_prop
  have := (Measure.isProbabilityMeasure_map_iff (μ := normals) cG.aemeasurable).2 inferInstance
  have key := (diagonal_law (κ := Unit) (P := refreshLaw d r) (μ := normals.map G)
    (X := fun n ω => (fun _ => weighted d a n ω.1, weighted d b n (refresh ω.1 ω.2.1 ω.2.2))) (fun _ => .of_discrete)
    fun ξ t => ?_).continuous_comp (g := fun x => (x.1 (), x.2)) (by fun_prop)
  · refine ⟨fun _ => Measurable.of_discrete.aemeasurable, cG.aemeasurable, ?_⟩
    have e : (normals.map G).map (fun p : ℝ × ℝ => (p.1, p.2)) = normals.map G := Measure.map_id
    refine key.tendsto.trans_eq (congrArg 𝓝 (Subtype.ext e))
  · rw [integral_map cG.aemeasurable (by fun_prop)]
    simp only [univ_unique, sum_singleton, G]
    have K : ∀ j, |ξ default*a j| ≤ (|ξ default|+|t|)*M ∧ |t*b j| ≤ (|ξ default|+|t|)*M := fun j => by
      have M0 := (abs_nonneg _).trans (ha 0)
      rw [abs_mul, abs_mul]
      constructor
      · exact mul_le_mul (le_add_of_nonneg_right (abs_nonneg _)) (ha j) (abs_nonneg _) (by positivity)
      · exact mul_le_mul (le_add_of_nonneg_left (abs_nonneg _)) (hb j) (abs_nonneg _) (by positivity)
    have w := sums_wave hd r (fun j => (K j).1) (fun j => (K j).2)
    have s1 : ∑' j, (ξ default*a j)^2*((d:ℝ)⁻¹)^(j+1) = ξ default^2*(α^2+β^2) := by
      rw [← va, ← tsum_mul_left]; exact tsum_congr fun j => by ring
    have s2 : ∑' j, (t*b j)^2*((d:ℝ)⁻¹)^(j+1) = t^2*(α'^2+β'^2) := by
      rw [← vb, ← tsum_mul_left]; exact tsum_congr fun j => by ring
    have s3 : ∑' j, ξ default*a j*(t*b j)*(r:ℝ)^(j+1)*((d:ℝ)⁻¹)^(j+1) = ξ default*t*(α*α') := by
      rw [← cov, ← tsum_mul_left]; exact tsum_congr fun j => by ring
    rw [s1, s2, s3] at w
    have l := normals_wave (ξ default*α+t*α') (ξ default*β) (t*β')
    have e1 (g : ℝ × ℝ × ℝ) : ξ default*(α*g.1+β*g.2.1)+t*(α'*g.1+β'*g.2.2) =
        (ξ default*α+t*α')*g.1+ξ default*β*g.2.1+t*β'*g.2.2 := by ring
    simp only [e1]
    rw [l]
    have e2 (x : ℝ) (y : ℕ → ℝ) (n : ℕ) (A : Sample n) : weighted d (fun j => x*y j) n A = x*weighted d y n A := by
      rw [weighted, weighted, mul_sum]; exact sum_congr rfl fun j _ => mul_assoc _ _ _
    simp only [e2] at w
    refine w.trans_eq (congrArg 𝓝 (congrArg Complex.exp (congrArg Complex.ofReal ?_)))
    ring

end SparseEdge.Prediction
