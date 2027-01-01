module

public import SparseEdge.Giant.Form
public import SparseEdge.Giant.Likely

@[expose] public section


/-! # The constant direction

Let B = A - d/n be the centered matrix, M = A/√d - z, and 1 the constant vector. We show that a vector u with small
M*u is almost orthogonal to 1 (`constant_dual`). With q = 1/(z√d) put

    G_m = ∑_{j=1}^m qʲBʲ1   (`walkSeries`, `partialSum`).

Then M(1+G_m) = z(G_{m+1}-G_m) + (√d-z+√d⟨1,G_m⟩/n)1 (`shifted_series`). The sum over m < k telescopes, and the
product with u gives

    |⟨u,1⟩|·|∑_{m<k} (√d-z+√d⟨1,G_m⟩/n)| ≤ ‖M*u‖ ∑_{m<k} ‖1+G_m‖ + |z|‖u‖‖G_k‖   (`constant_pairing`).

Here ⟨1,G_m⟩/n → 0 in probability. It remains to see that ‖G_k‖ is of order √(kn), and not k√n. For p ≤ 1/2 the
product of the weights of two walks has a nonnegative mean. So E⟨Bⁱ1,Bʲ1⟩, a sum over the pairs of walks with the same
first vertex, is at most E(1ᵀBⁱ1)(1ᵀBʲ1), the sum over all pairs (`rowSum_mean`), and

    E‖∑_j c_jBʲ1‖² ≤ E(∑_j |c_j| 1ᵀBʲ1)²   (`series_mean`).

The right side is known from `combination_second_moment`. It gives E‖G_k‖² ≤ (k+1)n for large n if liminf |z| ≥ 1. -/
open Finset Matrix Real MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace SparseEdge.Giant
open SingularValues Walks
variable {n : ℕ} {d : ℝ}

/-! ### Two walks -/

/-- The sum of the row a of the j-th power of the centered matrix. -/
def rowSum (p : ℝ) (A : Sample n) (j : ℕ) (a : Fin n) : ℝ := ∑ b, (centered p A^j) a b

/-- The first step of the walks from a. -/
lemma rowSum_succ (p : ℝ) (A : Sample n) (j : ℕ) (a : Fin n) :
    rowSum p A (j+1) a = ∑ c, centered p A a c*rowSum p A j c := by
  simp only [rowSum, pow_succ', Matrix.mul_apply, mul_sum]; exact sum_comm

/-- The sum of a row is the sum over the walks from a. -/
lemma rowSum_walks (p : ℝ) (A : Sample n) (j : ℕ) : ∀ a, rowSum p A j a =
    ∑ v : Fin j → Fin n, Walks.weight (centered p A) (Fin.cons a v : Fin (j+1) → Fin n) := by
  induction j with
  | zero => intro a; simp [rowSum, Walks.weight, Matrix.one_apply]
  | succ j ih =>
    intro a
    rw [rowSum_succ, ← (Fin.consEquiv fun _ => Fin n).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun c _ => ?_
    rw [ih, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    simp only [Walks.weight, Fin.prod_univ_succ (n := j), Fin.consEquiv, Equiv.coe_fn_mk, edge_cons, edge_cons_zero,
      Fin.cons_zero]

/-- The moments of a centered Bernoulli variable with p ≤ 1/2 are nonnegative. -/
lemma entry_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1/2) (m : ℕ) : 0 ≤ entry p m := by
  rcases m with _ | m
  · simp [entry_zero]
  have a : p^m ≤ (1-p)^m := pow_le_pow_left₀ h0 (by linarith) m
  have b : -(p^(m+1)) ≤ (-p)^(m+1) := by
    have := neg_abs_le ((-p)^(m+1)); rwa [abs_pow, abs_neg, abs_of_nonneg h0] at this
  have c : 0 ≤ p*(1-p) := mul_nonneg h0 (by linarith)
  calc 0 ≤ p*(1-p)*((1-p)^m-p^m) := mul_nonneg c (by linarith)
    _ = p*(1-p)^(m+1)+(1-p)*(-(p^(m+1))) := by ring
    _ ≤ _ := by unfold entry; gcongr; linarith

/-- The walks from a and the walks from b have a nonnegative correlation. -/
lemma rowSum_nonneg (p : unitInterval) (hp : (p:ℝ) ≤ 1/2) (i j : ℕ) (a b : Fin n) :
    0 ≤ ∫ A, rowSum p A i a*rowSum p A j b ∂bernoulliMatrix n p := by
  simp only [rowSum_walks, sum_mul_sum]
  mean_simp
  refine sum_nonneg fun v _ => sum_nonneg fun w _ => ?_
  rw [mean_weight]
  exact prod_nonneg fun e _ => entry_nonneg p.2.1 hp _

/-- **Pairs of walks with the same first vertex** contribute at most as much as all pairs. -/
lemma rowSum_mean (p : unitInterval) (hp : (p:ℝ) ≤ 1/2) (i j : ℕ) :
    ∑ a : Fin n, ∫ A, rowSum p A i a*rowSum p A j a ∂bernoulliMatrix n p ≤
      ∫ A : Sample n, total (centered p A^i)*total (centered p A^j) ∂bernoulliMatrix n p := by
  change _ ≤ ∫ A : Sample n, (∑ a, rowSum p A i a)*∑ b, rowSum p A j b ∂_
  simp only [sum_mul_sum]
  mean_simp
  exact sum_le_sum fun a _ => single_le_sum (f := fun b => ∫ A, rowSum p A i a*rowSum p A j b ∂bernoulliMatrix n p)
    (fun b _ => rowSum_nonneg p hp i j a b) (mem_univ a)

/-! ### The truncated series -/

/-- The vector G_m = ∑_{j=1}^m qʲBʲ1. -/
def walkSeries (q : ℂ) (p : ℝ) (m : ℕ) (A : Sample n) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun a => ∑ j ∈ range m, q^(j+1)*rowSum p A (j+1) a

/-- The vector G_m for q = 1/(z√d) and p = d/n. -/
abbrev partialSum (d : ℝ) (z : ℂ) (m : ℕ) (A : Sample n) : EuclideanSpace ℂ (Fin n) := walkSeries (z*√d)⁻¹ (d/n) m A

/-- The constant vector. -/
def constant : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun _ => 1

/-- The norm of the constant vector. -/
lemma norm_constant : ‖(constant : EuclideanSpace ℂ (Fin n))‖ = √n := by simp [EuclideanSpace.norm_eq, constant]

/-- The product of the series with the constant vector. -/
lemma sum_series (q : ℂ) (p : ℝ) (m : ℕ) (A : Sample n) :
    ∑ a, walkSeries q p m A a = ∑ j ∈ range m, q^(j+1)*total (centered p A^(j+1)) := by
  simp only [walkSeries, total, rowSum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by push_cast; rw [mul_sum]

/-- The square of a combination of real numbers with complex coefficients. -/
lemma norm_sq_sum (c : ℕ → ℂ) (x : ℕ → ℝ) (m : ℕ) :
    ‖∑ j ∈ range m, c j*x j‖^2 = ∑ i ∈ range m, ∑ j ∈ range m, (c i*conj (c j)).re*(x i*x j) := by
  have : ((‖∑ j ∈ range m, c j*x j‖^2 : ℝ) : ℂ) = (∑ j ∈ range m, c j*x j)*conj (∑ j ∈ range m, c j*x j) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [← Complex.ofReal_re (_^2), this, map_sum, sum_mul_sum, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul, Complex.conj_ofReal, mul_mul_mul_comm, ← Complex.ofReal_mul, Complex.re_mul_ofReal]

/-- **The second moment of the series** is at most that of the sum over all walks, with the absolute coefficients. -/
lemma series_mean (p : unitInterval) (hp : (p:ℝ) ≤ 1/2) {q : ℂ} {t : ℝ} (hq : ‖q‖ ≤ t) (m : ℕ) :
    ∫ A : Sample n, ‖walkSeries q p m A‖^2 ∂bernoulliMatrix n p ≤
      ∫ A : Sample n, (∑ j ∈ range m, t^(j+1)*total (centered p A^(j+1)))^2 ∂bernoulliMatrix n p := by
  simp only [EuclideanSpace.norm_sq_eq, walkSeries, norm_sq_sum, sq (∑ j ∈ range m, _), sum_mul_sum,
    mul_mul_mul_comm (t^_)]
  mean_simp
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_sum]
  have t0 : 0 ≤ t := (norm_nonneg q).trans hq
  have c : (q^(i+1)*conj (q^(j+1))).re ≤ t^(i+1)*t^(j+1) := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj, norm_pow, norm_pow]; gcongr
  exact mul_le_mul c (rowSum_mean p hp _ _) (sum_nonneg fun a _ => rowSum_nonneg p hp _ _ a a) (by positivity)

/-- The matrix A/√d - z maps 1+G_m to a multiple of 1, up to the difference of two terms of the series. -/
lemma shifted_series (hd : 0 < d) (hn : 0 < n) {z : ℂ} (hz : z ≠ 0) (m : ℕ) (A : Sample n) :
    lift (shifted d z A) (constant+partialSum d z m A) =
      z • (partialSum d z (m+1) A-partialSum d z m A)+
        ((√d:ℂ)-z+√d/n*∑ a, partialSum d z m A a) • constant := by
  set q := (z*√d)⁻¹
  have s0 : (√d:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hd).ne'
  have n0 : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have ss : (√d:ℂ)*√d = d := by exact_mod_cast Real.mul_self_sqrt hd.le
  have zq : (√d:ℂ)⁻¹ = z*q := by simp only [q]; field_simp
  ext a
  -- the vector 1+G_m starts with the term j = 0
  let H (b : Fin n) : ℂ := ∑ j ∈ range (m+1), q^j*rowSum (d/n) A j b
  have H1 (b : Fin n) : (constant+walkSeries q (d/n) m A : EuclideanSpace ℂ (Fin n)) b = H b := by
    have : rowSum (d/n) A 0 b = 1 := by simp [rowSum, Matrix.one_apply]
    simp [H, constant, walkSeries, sum_range_succ' _ m, this, add_comm]
  have next : ∑ b, (centered (d/n) A a b:ℂ)*H b = √d*(z*walkSeries q (d/n) (m+1) A a) := by
    simp only [H, walkSeries, mul_sum, rowSum_succ _ _ _ a, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun b _ => ?_
    rw [pow_succ, show (√d:ℂ)*(z*(q^j*q*((centered (d/n) A a b:ℂ)*rowSum (d/n) A j b))) =
      √d*(z*q)*(centered (d/n) A a b*(q^j*rowSum (d/n) A j b)) by ring, ← zq, mul_inv_cancel₀ s0, one_mul]
  have split (b : Fin n) : shifted d z A a b*H b =
      (√d:ℂ)⁻¹*(centered (d/n) A a b*H b)+√d/n*H b-if a = b then z*H b else 0 := by
    have : (√d:ℂ)/n = (√d:ℂ)⁻¹*(d/n) := by rw [← ss]; field_simp
    rw [this]
    simp only [shifted, centered, of_apply]
    split_ifs <;> push_cast <;> ring
  have sumH : ∑ b, H b = n+∑ b, walkSeries q (d/n) m A b := by
    simp only [← H1, PiLp.add_apply, sum_add_distrib]; simp [constant]
  calc lift (shifted d z A) (constant+walkSeries q (d/n) m A) a = ∑ b, shifted d z A a b*H b := by simp only [← H1]; rfl
    _ = z*walkSeries q (d/n) (m+1) A a+√d/n*(n+∑ b, walkSeries q (d/n) m A b)-z*(1+walkSeries q (d/n) m A a) := by
        simp only [split, sum_sub_distrib, sum_add_distrib, ← mul_sum, next, sumH, sum_ite_eq, mem_univ, ite_true]
        rw [inv_mul_cancel_left₀ s0, ← H1]; rfl
    _ = _ := by
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, constant]
        field_simp; ring

/-- **The product with u**, summed over m < k. -/
lemma constant_pairing (hd : 0 < d) (hn : 0 < n) {z : ℂ} (hz : z ≠ 0) (k : ℕ) (A : Sample n)
    (u : EuclideanSpace ℂ (Fin n)) :
    ‖∑ i, u i‖*‖∑ m ∈ range k, ((√d:ℂ)-z+√d/n*∑ a, partialSum d z m A a)‖ ≤
      ‖lift (shifted d z A)ᴴ u‖*∑ m ∈ range k, ‖constant+partialSum d z m A‖+
        ‖z‖*(‖u‖*‖partialSum d z k A‖) := by
  set G := fun m => partialSum d z m A
  have G0 : G 0 = 0 := by ext; simp [G, walkSeries]
  have e : ⟪lift (shifted d z A)ᴴ u, ∑ m ∈ range k, (constant+G m)⟫_ℂ =
      z*⟪u, G k⟫_ℂ+(∑ m ∈ range k, ((√d:ℂ)-z+√d/n*∑ a, G m a))*⟪u, constant⟫_ℂ := by
    rw [lift_adj, map_sum, sum_congr rfl fun m _ => shifted_series hd hn hz m A, sum_add_distrib, ← smul_sum,
      ← sum_smul, sum_range_sub G, G0, sub_zero, inner_add_right, inner_smul_right, inner_smul_right]
  have o : ‖⟪u, constant⟫_ℂ‖ = ‖∑ i, u i‖ := by
    rw [← Complex.norm_conj (∑ i, u i)]; simp [PiLp.inner_apply, constant]
  rw [← o, mul_comm, ← norm_mul, ← sub_eq_of_eq_add' e]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_inner_le_norm _ _).trans ?_) ?_)
  · gcongr; exact norm_sum_le _ _
  · rw [norm_mul]; gcongr; exact norm_inner_le_norm _ _

/-! ### The limit -/

variable {z : ℕ → ℂ}

/-- **The size of the series**: E‖G_m‖² ≤ (m+1)n for large n. -/
lemma series_size (hd : 0 < d) (hz : ∀ r < 1, ∀ᶠ n in atTop, r ≤ ‖z n‖) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∫ A : Sample n, ‖partialSum d (z n) m A‖^2 ∂bernoulliMatrix n (edgeProb d.toNNReal n) ≤
      (m+1)*n := by
  have s0 := Real.sqrt_pos.2 hd
  let τ (r : ℝ) (j : ℕ) : ℝ := (r*√d)⁻¹^(j+1)*d^(j+1)
  obtain ⟨r, ⟨h, r0⟩, r1⟩ : ∃ r, (∑ j ∈ range m, τ r j^2*(1/d)^(j+1) < (m:ℝ)+1 ∧ 0 < r) ∧ r < 1 := by
    have c : ContinuousAt (fun r => ∑ j ∈ range m, τ r j^2*(1/d)^(j+1) : ℝ → ℝ) 1 := by
      have : (1:ℝ)*√d ≠ 0 := by positivity
      fun_prop (disch := assumption)
    have v : ∑ j ∈ range m, τ 1 j^2*(1/d)^(j+1) = (m:ℝ) := by
      have (j : ℕ) : τ 1 j^2*(1/d)^(j+1) = (1:ℝ) := by
        have : ((1*√d)⁻¹*d)^2*(1/d) = 1 := by rw [one_mul, mul_pow, inv_pow, Real.sq_sqrt hd.le]; field_simp
        calc _ = (((1*√d)⁻¹*d)^2*(1/d))^(j+1) := by simp only [τ, mul_pow, ← pow_mul, mul_comm 2]
          _ = 1 := by rw [this, one_pow]
      rw [sum_congr rfl fun j _ => this j]; simp
    exact ((((c.eventually_lt_const (v.trans_lt (lt_add_one _))).and (lt_mem_nhds one_pos)).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Iio 1))).exists
  filter_upwards [(combination_second_moment hd (edgeProb_degree hd) (τ r) m).eventually_le_const h, hz r r1,
    (prob_zero (edgeProb_degree hd)).eventually_le_const one_half_pos, eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop d] with n lim hr half hn dn
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  unfold partialSum
  rw [← edgeProb_eq hd dn]
  refine (series_mean _ half (t := (r*√d)⁻¹) ?_ m).trans ?_
  · rw [norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg s0.le]; gcongr
  have e (A : Sample n) : (∑ j ∈ range m, (r*√d)⁻¹^(j+1)*total (centered (edgeProb d.toNNReal n) A^(j+1)))^2 =
      n*(√n*∑ j ∈ range m, τ r j*walkMean d (edgeProb d.toNNReal n) (j+1) A)^2 := by
    rw [mul_pow, Real.sq_sqrt n0.le, ← mul_assoc, ← sq, ← mul_pow, mul_sum]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    simp only [τ, walkMean]; field_simp
  simp only [e]
  mean_simp
  rw [mul_comm]; gcongr

/-- The Markov inequality for the series. -/
lemma series_prob (hd : 0 < d) (hz : ∀ r < 1, ∀ᶠ n in atTop, r ≤ ‖z n‖) (m : ℕ) {η K : ℝ} (hK : 0 < K)
    (h : (m+1)/K ≤ η) : ∀ᶠ n : ℕ in atTop, (bernoulliMatrix n (edgeProb d.toNNReal n)).real
      {A | ¬‖partialSum d (z n) m A‖^2 ≤ K*n} ≤ η := by
  filter_upwards [series_size hd hz m, eventually_gt_atTop 0] with n b hn
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  refine (markov (fun _ => sq_nonneg _) (by positivity)).trans (le_trans ?_ h)
  rw [div_le_div_iff₀ (by positivity) hK]
  nlinarith

/-- The series is almost orthogonal to the constant vector. -/
lemma series_sum (hd : 0 < d) (hz : ∀ r < 1, ∀ᶠ n in atTop, r ≤ ‖z n‖) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in sparse d, ‖(√d:ℂ)/x.1*∑ a, partialSum d (z x.1) m x.2 a‖ ≤ ε := by
  have s0 := Real.sqrt_pos.2 hd
  let c (j : ℕ) : ℝ := √d*((1/2*√d)⁻¹^(j+1)*d^(j+1))
  have t : Tendsto (fun x : Σ n, Sample n => ∑ j ∈ range m, c j*|walkMean d (d/x.1) (j+1) x.2|) (sparse d) (𝓝 0) := by
    simpa using tendsto_finsetSum (range m) fun j _ => (walkMean_zero hd j).abs.const_mul (c j)
  filter_upwards [t.eventually_le_const hε, eventually_pos d, tendsto_index.eventually (hz (1/2) (by norm_num))]
    with x hx hn hr
  have n0 : (0:ℝ) < x.1 := by exact_mod_cast hn
  refine le_trans ?_ hx
  rw [sum_series, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  have q : ‖(z x.1*√d)⁻¹‖ ≤ (1/2*√d)⁻¹ := by
    rw [norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg s0.le]; gcongr
  have e : |walkMean d (d/x.1) (j+1) x.2| = |total (centered (d/x.1) x.2^(j+1))|/(x.1*d^(j+1)) := by
    rw [walkMean, abs_div, abs_of_pos (by positivity : 0 < (x.1:ℝ)*d^(j+1))]
  rw [norm_mul, norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Complex.norm_natCast,
    Real.norm_of_nonneg s0.le, Real.norm_eq_abs, e]
  calc _ ≤ √d/x.1*((1/2*√d)⁻¹^(j+1)*|total (centered (d/x.1) x.2^(j+1))|) := by gcongr
    _ = _ := by simp only [c]; field_simp

/-- Every fixed partial sum is o(√n ω) for ω → ∞. -/
lemma series_small (hd : 0 < d) (hz : ∀ r < 1, ∀ᶠ n in atTop, r ≤ ‖z n‖) {ω : ℕ → ℝ} (hω : Tendsto ω atTop atTop)
    {ε : ℝ} (hε : 0 < ε) (m : ℕ) : ∀ᶠ x in sparse d, ‖partialSum d (z x.1) m x.2‖ ≤ ε*ω x.1*√x.1 := by
  refine eventually_of_prob fun η hη => ⟨fun x => ‖partialSum d (z x.1) m x.2‖^2 ≤ (m+1)/η*x.1,
    series_prob hd hz m (by positivity) (by field_simp; rfl), ?_⟩
  filter_upwards [tendsto_index.eventually (hω.eventually_ge_atTop 0), tendsto_index.eventually
    (((tendsto_pow_atTop two_ne_zero).comp (hω.const_mul_atTop hε)).eventually_ge_atTop ((m+1)/η))] with x w0 w h
  refine le_of_sq_le_sq (h.trans ?_) (by positivity)
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  gcongr; exact w

/-- **A vector u with small M*u is almost orthogonal to the constant vector**, for z outside the open unit disk and
away from √d, and for every sequence ω that tends to infinity. -/
theorem constant_dual_separated {κ θ : ℝ} (hd : 0 < d) (hz : ∀ r < 1, ∀ᶠ n in atTop, r ≤ ‖z n‖) (hκ : 0 < κ)
    (hs : ∀ᶠ n in atTop, κ ≤ ‖(√d:ℂ)-z n‖) {ω : ℕ → ℝ} (hω : Tendsto ω atTop atTop) (hθ : 0 < θ) :
    ∀ᶠ x in sparse d, ∀ u : EuclideanSpace ℂ (Fin x.1),
      ‖∑ i, u i‖ ≤ √x.1*(θ*‖u‖+ω x.1*‖lift (shifted d (z x.1) x.2)ᴴ u‖) := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = √d/κ+1 := ⟨_, rfl⟩
  have ρ0 : 0 < ρ := by rw [hρ]; positivity
  refine eventually_of_prob fun η hη => ?_
  obtain ⟨k, hk⟩ := exists_nat_gt (2/((θ/(2*ρ))^2*η))
  have k0 : (0:ℝ) < k := lt_trans (by positivity) hk
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast Nat.cast_pos.1 k0
  obtain ⟨K, hK⟩ : ∃ K, K = (θ/(2*ρ)*k)^2 := ⟨_, rfl⟩
  have K0 : 0 < K := by rw [hK]; positivity
  have K1 : (k+1)/K ≤ η := by
    rw [div_lt_iff₀ (by positivity)] at hk
    rw [div_le_iff₀ K0, hK]
    calc (k:ℝ)+1 ≤ 2*k := by linarith
      _ ≤ k*((θ/(2*ρ))^2*η)*k := by gcongr
      _ = _ := by ring
  refine ⟨fun x => ‖partialSum d (z x.1) k x.2‖^2 ≤ K*x.1, series_prob hd hz k K0 K1, ?_⟩
  have small : ∀ᶠ x in sparse d, ∀ m ∈ range k, ‖partialSum d (z x.1) m x.2‖ ≤ κ/4*ω x.1*√x.1 :=
    (eventually_all_finset _).2 fun m _ => series_small hd hz hω (by positivity) m
  have sums : ∀ᶠ x in sparse d, ∀ m ∈ range k, ‖(√d:ℂ)/x.1*∑ a, partialSum d (z x.1) m x.2 a‖ ≤ κ/2 :=
    (eventually_all_finset _).2 fun m _ => series_sum hd hz m (half_pos hκ)
  filter_upwards [small, sums, eventually_pos d,
    tendsto_index.eventually (hz (1/2) (by norm_num)), tendsto_index.eventually hs,
    tendsto_index.eventually (hω.eventually_ge_atTop (4/κ))] with x h1 h2 hn hr hD hw h3 u
  have z0 : z x.1 ≠ 0 := norm_pos_iff.1 (by linarith)
  have key := constant_pairing hd hn z0 k x.2 u
  set D := ‖(√d:ℂ)-z x.1‖
  set Y := ‖lift (shifted d (z x.1) x.2)ᴴ u‖
  have D0 : 0 < D := hκ.trans_le hD
  have w0 : 0 < ω x.1 := lt_of_lt_of_le (by positivity) hw
  -- the coefficient of the constant vector
  have coeff : k*(D/2) ≤ ‖∑ m ∈ range k, ((√d:ℂ)-z x.1+√d/x.1*∑ a, partialSum d (z x.1) m x.2 a)‖ := by
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    have a := norm_sub_le_norm_add (k*((√d:ℂ)-z x.1)) (∑ m ∈ range k, √d/x.1*∑ a, partialSum d (z x.1) m x.2 a)
    have b := (norm_sum_le _ _).trans (sum_le_card_nsmul (range k) _ _ h2)
    rw [card_range, nsmul_eq_mul] at b
    rw [norm_mul, Complex.norm_natCast] at a
    nlinarith
  have first : ∑ m ∈ range k, ‖constant+partialSum d (z x.1) m x.2‖ ≤ k*(D/2*ω x.1*√x.1) := by
    refine (sum_le_card_nsmul (range k) _ _ fun m hm => ?_).trans_eq (by rw [card_range, nsmul_eq_mul])
    have a : 1 ≤ κ/4*ω x.1 := by rw [div_le_iff₀ hκ] at hw; linarith
    calc _ ≤ 1*√x.1+κ/4*ω x.1*√x.1 := (norm_add_le _ _).trans (by rw [norm_constant, one_mul]; gcongr; exact h1 m hm)
      _ ≤ κ/4*ω x.1*√x.1+κ/4*ω x.1*√x.1 := by gcongr
      _ = κ/2*ω x.1*√x.1 := by ring
      _ ≤ _ := by gcongr
  have last : ‖z x.1‖*‖partialSum d (z x.1) k x.2‖ ≤ k*(D/2*θ*√x.1) := by
    have a : ‖z x.1‖ ≤ ρ*D := by
      have b := norm_sub_norm_le (z x.1) (√d:ℂ)
      rw [norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg d)] at b
      have : √d ≤ √d/κ*D := by rw [div_mul_eq_mul_div, le_div_iff₀ hκ]; gcongr
      rw [hρ]; linarith
    have b : ‖partialSum d (z x.1) k x.2‖ ≤ θ/(2*ρ)*k*√x.1 := by
      refine le_of_sq_le_sq (h3.trans_eq ?_) (by positivity)
      rw [mul_pow _ (√_), Real.sq_sqrt (Nat.cast_nonneg _), hK]
    calc _ ≤ ρ*D*(θ/(2*ρ)*k*√x.1) := by gcongr
      _ = _ := by field_simp
  refine le_of_mul_le_mul_right ?_ (show 0 < k*(D/2) by positivity)
  calc _ ≤ _ := mul_le_mul_of_nonneg_left coeff (norm_nonneg _)
    _ ≤ _ := key
    _ = Y*∑ m ∈ range k, ‖constant+partialSum d (z x.1) m x.2‖+
          ‖u‖*(‖z x.1‖*‖partialSum d (z x.1) k x.2‖) := by ring
    _ ≤ Y*(k*(D/2*ω x.1*√x.1))+‖u‖*(k*(D/2*θ*√x.1)) := by gcongr
    _ = _ := by ring

/-- **The constant direction** at the unit circle. -/
theorem constant_dual {d θ : ℝ} (hd : 1 < d) {z : ℕ → ℂ} (hz : Tendsto (fun n => ‖z n‖) atTop (𝓝 1)) (hθ : 0 < θ) :
    ∀ᶠ x in sparse d, ∀ u : EuclideanSpace ℂ (Fin x.1),
      ‖∑ i, u i‖ ≤ √x.1*(θ*‖u‖+log x.1*‖lift (shifted d (z x.1) x.2)ᴴ u‖) := by
  have s1 : 1 < √d := Real.lt_sqrt_of_sq_lt (by simpa)
  refine constant_dual_separated (κ := (√d-1)/2) (ω := fun n => log n) (by linarith)
    (fun r hr => hz.eventually_const_le hr) (by linarith) ?_
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) hθ
  filter_upwards [hz.eventually_le_const (show 1 < (√d+1)/2 by linarith)] with n hn
  have := norm_sub_norm_le (√d:ℂ) (z n)
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg d)] at this
  linarith

end SparseEdge.Giant
