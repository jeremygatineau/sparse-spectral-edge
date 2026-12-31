module

public import SparseEdge.Perron.Exact
public import SparseEdge.Perron.Root
public import SparseEdge.Perron.Traces
public import SparseEdge.Walks.Growth
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The bounds hold with high probability

`perron_near_walks`: for ε, η > 0 and all large k, Pr(|P_n^(∞)-S_n^(k)| > ε) ≤ η for all large n. By `root_close` it
suffices to bound the sums `size` of the moduli of the coefficients at the radius R < √d (`bounds_likely`). Their means
are bounded uniformly in n and in the numbers K, k of terms (`size_mean`), because the coefficients of order j are of
order d^(-j/2). -/
open Finset Matrix MeasureTheory Filter Topology
noncomputable section
namespace SparseEdge.Perron
open SingularValues Walks

variable {n : ℕ} {d R B : ℝ} {K k : ℕ}

/-- The sum of the moduli of all coefficients at the radius R. -/
def size (S : Matrix (Fin n) (Fin n) ℝ) (R : ℝ) (K k : ℕ) : ℝ :=
  ∑ j ∈ range (n+1), R^j*|detCoeff S j|+∑ j ∈ range (n+1), R^j*(|walkCoeff S j|/√n)+
    ∑ j ∈ range K, R^(j+1)*(|(S^(j+1)).trace|/(j+1:ℕ))+∑ j ∈ range k, R^(j+1)*|wcoef S j|

lemma power_sum_le {c : ℕ → ℝ} {m : ℕ} {x : ℂ} (hx : ‖x‖ < R) :
    ‖∑ j ∈ range m, (c j:ℂ)*x^j‖ ≤ ∑ j ∈ range m, R^j*|c j| := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  gcongr

lemma size_nonneg (hR : 0 ≤ R) (S : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ size S R K k := by unfold size; positivity

/-- A bound for `size` gives the bounds on the disk. -/
lemma bounds_of_size (hn : 0 < n) (hR : 0 ≤ R) {S : Matrix (Fin n) (Fin n) ℝ} (h : size S R K k ≤ B) :
    Bounds S R B K k := by
  have s0 : 0 < √(n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have a1 : 0 ≤ ∑ j ∈ range (n+1), R^j*|detCoeff S j| := by positivity
  have a2 : 0 ≤ ∑ j ∈ range (n+1), R^j*(|walkCoeff S j|/√n) := by positivity
  have a3 : 0 ≤ ∑ j ∈ range K, R^(j+1)*(|(S^(j+1)).trace|/(j+1:ℕ)) := by positivity
  have a4 : 0 ≤ ∑ j ∈ range k, R^(j+1)*|wcoef S j| := by positivity
  rw [size] at h
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, by linarith⟩
  · rw [cdet_expand]; exact (power_sum_le hx).trans (by linarith)
  · rw [cwalk_expand]
    refine (power_sum_le hx).trans ?_
    have : ∑ j ∈ range (n+1), R^j*|walkCoeff S j| = √n*∑ j ∈ range (n+1), R^j*(|walkCoeff S j|/√n) := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by field_simp
    rw [this]; gcongr; linarith
  · refine le_trans ?_ (show ∑ j ∈ range K, R^(j+1)*(|(S^(j+1)).trace|/(j+1:ℕ)) ≤ B by linarith)
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    have t : (cx S^(j+1)).trace = ((S^(j+1)).trace : ℝ) := by
      rw [cx_pow]; exact (AddMonoidHom.map_trace Complex.ofRealHom.toAddMonoidHom (S^(j+1))).symm
    rw [t, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast, mul_div_assoc]
    gcongr

/-! ### The means -/

lemma wcoef_eq (hd : d ≠ 0) (j : ℕ) (A : Sample n) : wcoef (scaledMatrix d (d/n) A) j = walkTerm d j ⟨n, A⟩ := by
  have t (c : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) : total (c•M) = c*total M := by simp [total, mul_sum]
  rw [wcoef, walkTerm, walkMean, scaledMatrix, smul_pow, t, inv_pow]
  field_simp

/-- **The mean of `size` is bounded** uniformly in n, K and k. -/
theorem size_mean (hd : 1 < d) (hR : 0 < R) (hRd : R < √d) : ∃ C, ∀ K k : ℕ, ∀ᶠ n : ℕ in atTop,
    ∫ A : Sample n, size (scaledMatrix d (d/n) A) R K k ∂bernoulliMatrix n (edgeProb d.toNNReal n) ≤ C := by
  have d0 : 0 < d := by linarith
  let q := 1/d
  have q0 : 0 < q := one_div_pos.2 d0
  have q1 : q ≤ 1 := (div_le_one d0).2 hd.le
  let s := √q
  have s0 : 0 < s := Real.sqrt_pos.2 q0
  have ss (j : ℕ) : (s^j)^2 = q^j := by rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt q0.le]
  let θ := R*s
  have θ0 : 0 ≤ θ := by positivity
  have θ1 : θ < 1 := by
    simp only [θ, s, q, Real.sqrt_div zero_le_one, Real.sqrt_one, mul_one_div]
    exact (div_lt_one (Real.sqrt_pos.2 d0)).2 hRd
  have θj (j : ℕ) : R^j*s^j = θ^j := (mul_pow _ _ _).symm
  have sum1 := summable_geometric_of_lt_one θ0 θ1
  have sum2 : Summable fun j : ℕ => 2*((j:ℝ)+1)*θ^j := by
    have a := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := θ) (by rwa [Real.norm_of_nonneg θ0])
    simp only [pow_one] at a
    exact ((a.add sum1).mul_left 2).congr fun j => by ring
  let T := ∑' j : ℕ, θ^j
  let T' := ∑' j : ℕ, 2*((j:ℝ)+1)*θ^j
  have b1 (m : ℕ) : ∑ j ∈ range m, θ^j ≤ T := sum1.sum_le_tsum _ fun j _ => by positivity
  have b2 (m : ℕ) : ∑ j ∈ range m, 2*((j:ℝ)+1)*θ^j ≤ T' := sum2.sum_le_tsum _ fun j _ => by positivity
  have b3 (m : ℕ) : ∑ j ∈ range m, θ^(j+1) ≤ T :=
    (sum_le_sum fun j _ => pow_le_pow_of_le_one θ0 θ1.le j.le_succ).trans (b1 m)
  refine ⟨T+T'+(2*T+1)+2*T, fun K k => ?_⟩
  -- the lower order terms of the traces
  let c := ∑ j ∈ range K, R^(j+1)*(2^(j+1)*(((j+1:ℕ):ℝ)+2)^(j+1+1))
  have lc : Tendsto (fun n : ℕ => c/(n:ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat c
  have mom : ∀ᶠ n : ℕ in atTop, ∀ j ∈ range k,
      ∫ A, walkTerm d j ⟨n, A⟩^2 ∂bernoulliMatrix n (edgeProb d.toNNReal n) ≤ (2*s^(j+1))^2 :=
    (eventually_all_finset _).2 fun j _ => (walkTerm_moment d0 j).eventually_le_const (by
      rw [mul_pow, ss]; have : 0 < q^(j+1) := by positivity
      linarith)
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually_ge_atTop d,
    lc.eventually_le_const one_pos, mom] with n hn dn hc hm
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have sn : 0 < √(n:ℝ) := Real.sqrt_pos.2 n0
  let P := bernoulliMatrix n (edgeProb d.toNNReal n)
  have hp : (edgeProb d.toNNReal n : ℝ) = d/n := edgeProb_eq d0 dn
  have E := sparse_entries d0 (edgeProb d.toNNReal n) hn hp
  have E' := sparse_absolute hd.le (edgeProb d.toNNReal n) hn hp
  rw [hp] at E E'
  have m1 (j : ℕ) (hj : j ∈ range (n+1)) : ∫ A : Sample n, |detCoeff (scaledMatrix d (d/n) A) j| ∂P ≤ s^j := by
    obtain ⟨a,b,-⟩ := coefficient_moments d0 _ hn hp (Nat.le_of_lt_succ (mem_range.1 hj))
    exact mean_abs_le .of_discrete .of_finite (by positivity) ((a.trans_le b).trans_eq (ss j).symm)
  have m2 (j : ℕ) (hj : j ∈ range (n+1)) :
      ∫ A : Sample n, |walkCoeff (scaledMatrix d (d/n) A) j| ∂P ≤ √n*(2*((j:ℝ)+1)*s^j) := by
    obtain ⟨-,-,a,b⟩ := coefficient_moments d0 _ hn hp (Nat.le_of_lt_succ (mem_range.1 hj))
    have t := a.trans_le b
    simp only [div_pow _ _ 2, Real.sq_sqrt n0.le, integral_div, div_le_iff₀ n0] at t
    refine mean_abs_le .of_discrete .of_finite (by positivity) (t.trans ?_)
    rw [mul_pow, mul_pow, ss, Real.sq_sqrt n0.le, mul_comm _ (n:ℝ)]
    gcongr
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have m3 (j : ℕ) : ∫ A : Sample n, |(scaledMatrix d (d/n) A^(j+1)).trace| ∂P ≤
      2*(j+1:ℕ)*s^(j+1)+2^(j+1)*(((j+1:ℕ):ℝ)+2)^(j+1+1)/n :=
    trace_mean E q0 q1 one_le_two E' hn j.succ_pos
  have m4 (j : ℕ) (hj : j ∈ range k) : ∫ A : Sample n, |wcoef (scaledMatrix d (d/n) A) j| ∂P ≤ 2*s^(j+1) := by
    simp only [wcoef_eq d0.ne']
    exact mean_abs_le .of_discrete .of_finite (by positivity) (hm j hj)
  simp only [size]
  mean_simp
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · exact (sum_le_sum fun j hj => (mul_le_mul_of_nonneg_left (m1 j hj) (by positivity)).trans_eq (θj j)).trans (b1 _)
  · refine (sum_le_sum fun j hj => ?_).trans (b2 (n+1))
    calc _ ≤ R^j*(√n*(2*((j:ℝ)+1)*s^j)/√n) := by gcongr; exact m2 j hj
      _ = 2*((j:ℝ)+1)*(R^j*s^j) := by field_simp
      _ = _ := by rw [θj]
  · calc _ ≤ ∑ j ∈ range K, (2*θ^(j+1)+R^(j+1)*(2^(j+1)*(((j+1:ℕ):ℝ)+2)^(j+1+1))/n) := by
          refine sum_le_sum fun j _ => ?_
          have j1 : (1:ℝ) ≤ (j+1:ℕ) := by exact_mod_cast j.succ_pos
          have j0 : (0:ℝ) < (j+1:ℕ) := by linarith
          calc _ ≤ R^(j+1)*((2*(j+1:ℕ)*s^(j+1)+2^(j+1)*(((j+1:ℕ):ℝ)+2)^(j+1+1)/n)/(j+1:ℕ)) := by gcongr; exact m3 j
            _ = 2*(R^(j+1)*s^(j+1))+R^(j+1)*(2^(j+1)*(((j+1:ℕ):ℝ)+2)^(j+1+1))/n/(j+1:ℕ) := by field_simp
            _ ≤ _ := by rw [θj]; exact add_le_add le_rfl (div_le_self (by positivity) j1)
      _ = 2*∑ j ∈ range K, θ^(j+1)+c/n := by rw [sum_add_distrib, ← mul_sum, ← sum_div]
      _ ≤ _ := by gcongr; exact b3 K
  · calc _ ≤ ∑ j ∈ range k, 2*θ^(j+1) := by
          refine sum_le_sum fun j hj => ?_
          calc _ ≤ R^(j+1)*(2*s^(j+1)) := by gcongr; exact m4 j hj
            _ = 2*(R^(j+1)*s^(j+1)) := by ring
            _ = _ := by rw [θj]
      _ ≤ _ := by rw [← mul_sum]; gcongr; exact b3 k

/-- **The bounds on the disk of radius R < √d hold with high probability**, with a number B that does not depend on the
numbers K and k of terms. -/
theorem bounds_likely (hd : 1 < d) (hR : 0 < R) (hRd : R < √d) {η : ℝ} (hη : 0 < η) : ∃ B ≥ 1, ∀ K k : ℕ,
    ∀ᶠ n : ℕ in atTop, (bernoulliMatrix n (edgeProb d.toNNReal n)).real
      {A | ¬Bounds (scaledMatrix d (d/n) A) R B K k} ≤ η := by
  obtain ⟨C, hC⟩ := size_mean hd hR hRd
  let B := max (C/η) 1
  have B1 : 1 ≤ B := le_max_right _ _
  have B0 : 0 < B := by linarith
  have CB : C/B ≤ η := by rw [div_le_iff₀ B0, ← div_le_iff₀' hη]; exact le_max_left _ _
  refine ⟨B, B1, fun K k => ?_⟩
  filter_upwards [hC K k, eventually_gt_atTop 0] with n h hn
  refine le_trans ?_ ((div_le_div_of_nonneg_right h B0.le).trans CB)
  rw [le_div_iff₀' B0]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun A hA => ?_) B0.le)
    (mul_meas_ge_le_integral_of_nonneg (.of_forall fun A => size_nonneg hR.le _) .of_finite B)
  by_contra small
  exact hA (bounds_of_size hn hR.le (not_le.1 small).le)

/-- The number K of traces from the bound B. -/
lemma exists_order {r : ℝ} (hr : 0 < r) (hR : r < R) (B : ℝ) : ∃ K : ℕ, (B*Real.exp B+1)*(r/R)^(K+1) ≤ 1/2 := by
  have := (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := r/R) (div_nonneg hr.le (by linarith))
    ((div_lt_one (hr.trans hR)).2 hR)).comp (tendsto_add_atTop_nat 1)).const_mul (B*Real.exp B+1))
  rw [mul_zero] at this
  exact (this.eventually_le_const one_half_pos).exists

/-- **The Perron root is close to the walk statistic**, first n → ∞ and then k → ∞. -/
theorem perron_near_walks (hd : 1 < d) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) : ∃ k₀, ∀ k ≥ k₀, ∀ᶠ n : ℕ in atTop,
    (bernoulliMatrix n (edgeProb d.toNNReal n)).real {A | ε < |perron d A-walkStat d (d/n) k A|} ≤ η := by
  have d0 : 0 < d := by linarith
  have sd : 1 < √d := by rw [Real.lt_sqrt zero_le_one]; simpa
  obtain ⟨R, R1, Rd⟩ := exists_between sd
  obtain ⟨r, r1, rR⟩ := exists_between R1
  have R0 : 0 < R := by linarith
  obtain ⟨B, B1, likely⟩ := bounds_likely hd R0 Rd hη
  obtain ⟨K, hK⟩ := exists_order (by linarith) rR B
  obtain ⟨k₀, hk₀⟩ := root_close (K := K) d0 r1 rR (by linarith) hK hε
  refine ⟨k₀, fun k hk => ?_⟩
  filter_upwards [hk₀ k hk, likely K k] with n h1 h2
  refine (measureReal_mono fun A hA => ?_).trans h2
  exact fun h => absurd (h1 A h) (not_le.2 hA)

end SparseEdge.Perron
