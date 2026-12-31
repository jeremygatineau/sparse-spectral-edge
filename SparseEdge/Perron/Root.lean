module

public import SparseEdge.Perron.Entries
public import SparseEdge.Perron.RealZero
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The Perron root is close to the walk statistic

`root_close`: for a fixed bound B, all large k and all n large enough (depending on k), every graph on n vertices whose
centered matrix satisfies `Bounds` has |√n(λ/d-1)-S_k| ≤ ε, where λ is the largest modulus of an eigenvalue of its
adjacency matrix and S_k is the walk statistic. This statement is deterministic. -/
open Finset Matrix Filter Topology
noncomputable section
namespace SparseEdge.Perron
open SingularValues Walks

variable {n : ℕ} {d r R B : ℝ} {K k : ℕ}

/-- The adjacency matrix divided by d. -/
lemma adjacency_eq (hd : d ≠ 0) (hn : 0 < n) (A : Sample n) : (d:ℂ)⁻¹•cx (adjacency A) =
    cx (scaledMatrix d (d/n) A)+(n:ℂ)⁻¹•of fun _ _ => 1 := by
  have n0 : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have dc : (d:ℂ) ≠ 0 := by exact_mod_cast hd
  ext i j
  have a : scaledMatrix d (d/n) A i j = d⁻¹*(adjacency A i j-d/n) := rfl
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, of_apply, a, Complex.ofRealHom_eq_coe, smul_eq_mul]
  push_cast
  field_simp
  ring

lemma wsum_eq (hd : d ≠ 0) (p : ℝ) (A : Sample n) : wsum (scaledMatrix d p A) k = walkStat d p k A := by
  rw [wsum, walkStat, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have t (c : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) : total (c•M) = c*total M := by simp [total, mul_sum]
  rw [wcoef, walkMean, scaledMatrix, smul_pow, t, inv_pow]
  field_simp

lemma full_zero (S : Matrix (Fin n) (Fin n) ℝ) : full S 0 = 1 := by simp [full]

/-- The eigenvalues are the numbers d/x for the zeros x. -/
lemma eigenvalue_iff (hd : d ≠ 0) (hn : 0 < n) (A : Sample n) {x : ℂ} (hx : x ≠ 0) :
    d/x ∈ spectrum ℂ (cx (adjacency A)) ↔ full (scaledMatrix d (d/n) A) x = 0 := by
  rw [mem_spectrum_iff _ (by exact_mod_cast hd) hx, adjacency_eq hd hn, full]

/-- **The Perron root and the walks**, for every graph that satisfies the bounds. -/
theorem root_close (hd : 0 < d) (hr : 1 < r) (hR : r < R) (hB : 0 ≤ B)
    (hK : (B*Real.exp B+1)*(r/R)^(K+1) ≤ 1/2) {ε : ℝ} (hε : 0 < ε) : ∃ k₀, ∀ k ≥ k₀, ∀ᶠ n : ℕ in atTop,
      ∀ A : Sample n, Bounds (scaledMatrix d (d/n) A) R B K k → |perron d A-walkStat d (d/n) k A| ≤ ε := by
  have r0 : 0 < r := by linarith
  have q1 : r/R < 1 := (div_lt_one (by linarith)).2 hR
  have q0 : 0 ≤ r/R := div_nonneg r0.le (by linarith)
  have c0 : 0 < Real.exp (-B)/2 := by positivity
  have lk (C : ℝ) : Tendsto (fun k : ℕ => C*(r/R)^(k+1)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one q0 q1).comp (tendsto_add_atTop_nat 1)).const_mul C
  have m0 : 0 < min (ε/2) (1/2) := by positivity
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (((lk (r*(B+B*B))).eventually_le_const (half_pos c0)).and
    ((lk (2*Real.exp B*r*(B+B*B))).eventually_le_const m0))
  refine ⟨k₀, fun k hk => ?_⟩
  obtain ⟨k1, k2⟩ := hk₀ k hk
  have ln (C : ℝ) : Tendsto (fun n : ℕ => C/√(n:ℝ)) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop C
  filter_upwards [eventually_gt_atTop 0, (ln (B+1)).eventually_le_const (show 0 < min (1/2) (r-1) by
      rw [lt_min_iff]; constructor <;> linarith),
    (ln (B*((k+1)*B*(B+1)))).eventually_le_const (half_pos c0),
    (ln ((k+1)*B*(2*Real.exp B*r*B)+2*(B+1)^2)).eventually_le_const m0] with n hn n1 n2 n3 A h
  have s0 : 0 < √(n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have half := n1.trans (min_le_left _ _)
  have room := n1.trans (min_le_right _ _)
  -- the real zero
  obtain ⟨t, t0, t1, ht⟩ := h.exists_zero hn hr hR hK one_pos (half.trans (by norm_num)) (by linarith) (by
    have a : B*((k+1)*B*((B+1)/√n)) = B*((k+1)*B*(B+1))/√n := by ring
    rw [a, mul_one, ← mul_assoc]; linarith)
  have tne : t ≠ 0 := by rintro rfl; rw [Complex.ofReal_zero, full_zero] at ht; exact one_ne_zero ht
  have tp : 0 < t := lt_of_le_of_ne t0 tne.symm
  -- the largest eigenvalue
  obtain ⟨l, hl, root, max⟩ := exists_perronRoot hn A
  have big : d/t ≤ ‖l‖ := by
    have := max _ ((eigenvalue_iff hd.ne' hn A (by exact_mod_cast tne)).2 ht)
    rwa [← Complex.ofReal_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at this
  have lp : 0 < ‖l‖ := (div_pos hd tp).trans_le big
  have l0 : l ≠ 0 := norm_pos_iff.1 lp
  have dc : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have xn : ‖(d:ℂ)/l‖ = d/‖l‖ := by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hd.le]
  have zero : full (scaledMatrix d (d/n) A) (d/l) = 0 := by
    refine (eigenvalue_iff hd.ne' hn A (div_ne_zero dc l0)).1 ?_
    rwa [div_div_cancel₀ dc]
  have xr : ‖(d:ℂ)/l‖ ≤ r := by
    rw [xn, div_le_iff₀ lp]
    rw [div_le_iff₀ tp] at big
    have : ‖l‖*t ≤ ‖l‖*r := by gcongr; linarith
    linarith
  -- both are close to the walk statistic
  have close := h.zero_close hn hr.le hR hK xr zero
  have B1 := h.wsum_le (hr.trans hR)
  have p1 : (k+1)*B*(2*Real.exp B*r*B)/√n+2*(B+1)^2/√n ≤ min (ε/2) (1/2) := by rwa [← add_div]
  have p2 : 0 ≤ 2*(B+1)^2/√(n:ℝ) := by positivity
  have := inverse_close s0 B1 (by linarith [min_le_right (ε/2) (1/2:ℝ)]) half close
  rw [xn, one_div_div, wsum_eq hd.ne', ← root] at this
  exact this.trans (by linarith [min_le_left (ε/2) (1/2:ℝ)])

end SparseEdge.Perron
