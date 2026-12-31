module

public import SparseEdge.Exploration.Search
public import SparseEdge.Resolvent.Rows
public import SparseEdge.Exploration.Depth

@[expose] public section


/-! # Diagonal resolvent entries of a sparse matrix with a perturbation

Let Q = A/√d - z + τ/N + W with a Bernoulli matrix A of mean degree at most d > 1, |z| ≈ 1, and any W for
which the rows of W√(η²(Q*Q+η²)⁻¹) are small (`RowControl`). The main theorem `adaptive_perturbed` bounds
all diagonal entries of η²(Q*Q+η²)⁻¹ by their mean size (1+T)/N+η², up to a subpolynomial factor and with
probability 1-N^(-1+o(1)). Here T is the trace.

Proof. The rows D_i of the square root satisfy z D_i ≈ d^(-1/2) Σ_{j : i→j} D_j (`row_error`). Explore the graph
from the vertex with the longest row, of length H, to depth k ≈ √(log N). If at most one edge leads to a
known vertex, then H ≤ d^(-1/2) H + d^(-(k+1)/2) |noise of the front| + small terms. The rows of the front are
unread, so their noise obeys `FreshBits.noise_tail` (`front_noise`), and since d^(-k/2) beats log N the
coefficient of H is less than one (`rows_short`). -/
noncomputable section
open MeasureTheory Finset Matrix Filter Topology
open scoped NNReal
namespace SparseEdge.Green.Micro
open SingularValues Exploration Resolvent

variable {n k : ℕ} {η d N M : ℝ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

/-- The matrix A/√d - z with the constant τ/N added to every entry. -/
def exploreShift (d N : ℝ) (z τ : ℂ) (A : Sample n) : Mat :=
  Matrix.of fun i j => shifted d z A i j + τ/N

/-- The natural size of a row of √W: the square root of (1+T)/N + η², with T = tr W. -/
def rowScale (Q : Mat) (η N : ℝ) := Real.sqrt ((1+reg η Q)/N+η^2)

/-- The rows of W√(...) for a perturbation W of Q have the natural size. -/
def RowControl (W Q : Mat) (η N : ℝ) : Prop := ∀ i, ‖weightedRow η W Q i‖ ≤ rowScale Q η N

private lemma row_equation (d N η : ℝ) (z τ : ℂ) (A : Sample n) (W : Mat) (i : Fin n) :
    let Q := exploreShift d N z τ A + W
    z • weightRow η Q i = (√d : ℂ)⁻¹ • ∑ j with A i j, weightRow η Q j +
      (τ/N) • ∑ j, weightRow η Q j + weightedRow η W Q i - weightedRow η Q Q i := by
  intro Q
  have entry (j) : Q i j = (√d : ℂ)⁻¹*(if A i j then 1 else 0) - (if i = j then z else 0) + τ/N + W i j := by
    simp only [Q, exploreShift, shifted, Matrix.add_apply, of_apply]
    split <;> simp
  rw [weightedRow, weightedRow]
  simp only [entry, add_smul, sub_smul, mul_smul, sum_add_distrib, sum_sub_distrib, ← smul_sum, ite_smul,
    one_smul, zero_smul, sum_ite_eq, mem_univ, ite_true, sum_filter]
  abel

/-- The sum of all rows of √W, by Cauchy–Schwarz. -/
private lemma row_sum (Q : Mat) (he : 0 < η) (hN : 0 < N) (hn : n ≤ N) :
    ‖∑ i, weightRow η Q i‖ ≤ N*rowScale Q η N := by
  have cs : (∑ i, ‖weightRow η Q i‖)^2 ≤ n*reg η Q := by
    rw [← sum_weightRow_sq he Q]
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) fun i => ‖weightRow η Q i‖
  refine (norm_sum_le _ _).trans (le_of_sq_le_sq (cs.trans ?_) (by unfold rowScale; positivity))
  rw [mul_pow, rowScale, Real.sq_sqrt (by positivity)]
  calc n*reg η Q ≤ N*(1+reg η Q) := by gcongr; linarith
    _ = N^2*((1+reg η Q)/N) := by field_simp
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (sq_nonneg η)

private lemma row_error (hN : 0 < N) (hn : n ≤ N) (he : 0 < η) {z v τ : ℂ} (hv : ‖v‖ = 1)
    {b T : ℝ} (hz : ‖z-v‖ ≤ b) (hτ : ‖τ‖ ≤ T) (A : Sample n) (W : Mat) {H : ℝ}
    (hW : RowControl W (exploreShift d N z τ A + W) η N)
    (hH : ∀ j, ‖weightRow η (exploreShift d N z τ A + W) j‖ ≤ H) (i : Fin n) :
    let Q := exploreShift d N z τ A + W
    ‖weightRow η Q i - (v*√d)⁻¹ • ∑ j with A i j, weightRow η Q j‖ ≤ (T+2)*rowScale Q η N + b*H := by
  intro Q
  have v0 : v ≠ 0 := norm_ne_zero_iff.mp (by simp [hv])
  have e : v • (weightRow η Q i - (v*√d)⁻¹ • ∑ j with A i j, weightRow η Q j) =
      (τ/N) • ∑ j, weightRow η Q j + weightedRow η W Q i - weightedRow η Q Q i - (z-v) • weightRow η Q i := by
    have h := row_equation d N η z τ A W i
    dsimp only at h
    rw [sub_smul, h, smul_sub, smul_smul, mul_inv, mul_inv_cancel_left₀ v0]
    abel
  have mean : ‖(τ/N) • ∑ j, weightRow η Q j‖ ≤ T*rowScale Q η N := by
    rw [norm_smul, norm_div, Complex.norm_real, Real.norm_of_nonneg hN.le, div_mul_eq_mul_div, div_le_iff₀ hN,
      mul_assoc, mul_comm _ N]
    exact mul_le_mul hτ (row_sum Q he hN hn) (norm_nonneg _) ((norm_nonneg _).trans hτ)
  have own : ‖weightedRow η Q Q i‖ ≤ rowScale Q η N := (weightedRow_self he Q i).trans
    (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (by positivity)))
  have shift : ‖(z-v) • weightRow η Q i‖ ≤ b*H := (norm_smul_le _ _).trans
    (mul_le_mul hz (hH i) (norm_nonneg _) ((norm_nonneg _).trans hz))
  rw [← one_mul ‖_ - _‖, ← hv, ← norm_smul, e]
  refine (norm_sub_le _ _).trans (((add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add mean (hW i))) own)) shift)).trans_eq (by ring))

/-- Fresh noise of the unread rows. -/
private lemma front_noise (q : unitInterval) (Q : Sample n → Mat) (rows : ∀ A B i, A i = B i → Q A i = Q B i)
    {L : Sample n → Finset (Fin n)} (hL : Unread L) (he : 0 < η) (hN : 0 < N) (hM : 0 < M) (hd : 1 ≤ d)
    (hq : N*q.val ≤ d) {t : ℝ} (ht : 0 ≤ t) :
    (bernoulliMatrix n q).real {A | #(L A) ≤ M ∧ ∃ H, 0 ≤ H ∧ (∀ j, ‖weightRow η (Q A) j‖ ≤ H) ∧
      t*√(M*d*((1+reg η (Q A)+M)/N)) + (Real.exp 1*d+t)*H <
        ‖∑ i ∈ L A, ∑ j, ((if A i j then 1 else 0)-q.val) • weightRow η (Q A) j‖} ≤ 7*Real.exp (-t) := by
  refine fresh_tail _ hL _ fun A => ?_
  by_cases hA : (#(L A) : ℝ) ≤ M
  swap
  · refine (measureReal_mono (s₂ := ∅) ?_).trans (by simp; positivity)
    rintro B ⟨h, -⟩
    exact hA (by rwa [hL A B] at h)
  refine (measureReal_mono ?_).trans ((freshBits_matrix q).noise_tail (L A)
    (weightRow η (clearRows (L A) (Q A))) hM hA hd hq
    (B := (1+reg η (clearRows (L A) (Q A)))/N) (by positivity) (by
      rw [sum_weightRow_sq he, mul_div_cancel₀ _ hN.ne']; linarith) t)
  rintro B ⟨-, H, H0, hH, h⟩
  set A' := (L A).piecewise B A with hA'
  have same : L A' = L A := hL A B
  have clear : clearRows (L A) (Q A') = clearRows (L A) (Q A) := by
    ext i j
    by_cases hi : i ∈ L A
    · simp [clearRows, hi]
    · simp [clearRows, hi, rows A' A i (by simp [hA', hi])]
  have sum : ∑ i ∈ L A', ∑ j, ((if A' i j then (1:ℝ) else 0)-q.val) • weightRow η (Q A') j =
      ∑ i ∈ L A, ∑ j, ((if B i j then 1 else 0)-q.val) • weightRow η (Q A') j := by
    rw [same]
    exact sum_congr rfl fun i hi => by simp only [hA', piecewise_eq_of_mem _ _ _ hi]
  refine ⟨weightRow η (Q A'), H, H0, hH, fun a => ?_, sum ▸ lt_of_le_of_lt ?_ h⟩
  · have := weightRow_clear he (Q A') (L A) fun j => (a j : ℂ)
    simpa only [clear, Complex.coe_smul] using this
  · have := (reg_clear he (L A) (Q A')).2
    rw [clear] at this
    gcongr t*√(M*d*(?_/N)) + _
    linarith

/-- Outside the exceptional events all rows of √W are short: explore from the longest one. -/
private lemma rows_short (hn : n ≤ N) (hN : 0 < N) (he : 0 < η) (hd : 0 < d) {q b p T δ : ℝ} (hq : 0 ≤ q)
    (hq' : N*q ≤ d) {z v τ : ℂ} (hv : ‖v‖ = 1) (hz : ‖z-v‖ ≤ b) (hτ : ‖τ‖ ≤ T) (hM : 0 ≤ M) (hp : 0 ≤ p)
    (A : Sample n) (W : Mat) (hW : RowControl W (exploreShift d N z τ A + W) η N) (hδ : 0 < δ)
    (small : (√d)⁻¹ + M*b + (√d)⁻¹^(k+1)*(Real.exp 1*d+p) ≤ 1-δ) (one : (√d)⁻¹ ≤ 1)
    (good : ∀ r, #(run k M r A n).known ≤ M ∧ (run k M r A n).hits ≤ 1 ∧ ∀ H, 0 ≤ H →
      (∀ j, ‖weightRow η (exploreShift d N z τ A + W) j‖ ≤ H) →
      ‖∑ i ∈ (run k M r A n).front, ∑ j, ((if A i j then 1 else 0)-q) •
        weightRow η (exploreShift d N z τ A + W) j‖ ≤
      p*√(M*d*((1+reg η (exploreShift d N z τ A + W)+M)/N)) + (Real.exp 1*d+p)*H) (i : Fin n) :
    ‖weightRow η (exploreShift d N z τ A + W) i‖ ≤
      (M*(T+2+d)+p*(1+M))/δ*rowScale (exploreShift d N z τ A + W) η N := by
  set Q := exploreShift d N z τ A + W with hQ
  set u := rowScale Q η N with hu
  have T0 := reg_nonneg he Q
  have u0 : 0 ≤ u := Real.sqrt_nonneg _
  obtain ⟨r, -, hr⟩ := exists_max_image univ (fun j => ‖weightRow η Q j‖) ⟨i, mem_univ i⟩
  set H := ‖weightRow η Q r‖ with hH
  have top (j) : ‖weightRow η Q j‖ ≤ H := hr j (mem_univ j)
  have H0 : 0 ≤ H := norm_nonneg _
  obtain ⟨known, hits, noise⟩ := good r
  have nc : ‖(v*√d)⁻¹‖ = (√d)⁻¹ := by
    rw [norm_inv, norm_mul, hv, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have mean : ‖q • ∑ j, weightRow η Q j‖ ≤ d*u := by
    rw [norm_smul, Real.norm_of_nonneg hq]
    calc _ ≤ q*(N*u) := mul_le_mul_of_nonneg_left (row_sum Q he hN hn) hq
      _ = N*q*u := by ring
      _ ≤ d*u := mul_le_mul_of_nonneg_right hq' u0
  have bound := explored_bound (weightRow η Q) A (nc.trans_le one) top
    (row_error hN hn he hv hz hτ A W hW top) mean known hits
  rw [nc] at bound
  have size : √(M*d*((1+reg η Q+M)/N)) ≤ √d*((1+M)*u) := by
    rw [mul_comm M, mul_assoc, Real.sqrt_mul hd.le]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩) (Real.sqrt_nonneg _)
    rw [mul_pow, hu, rowScale, Real.sq_sqrt (by positivity), mul_add, ← mul_div_assoc, ← mul_div_assoc]
    refine le_add_of_le_of_nonneg (div_le_div_of_nonneg_right ?_ hN.le) (by positivity)
    nlinarith [mul_nonneg hM T0, mul_nonneg (sq_nonneg M) T0]
  have weight : (√d)⁻¹^(k+1)*√d ≤ 1 := by
    rw [pow_succ, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
    exact pow_le_one₀ (by positivity) one
  have last : (√d)⁻¹^(k+1)*‖∑ i ∈ (run k M r A n).front, ∑ j, ((if A i j then 1 else 0)-q) • weightRow η Q j‖ ≤
      p*((1+M)*u) + (√d)⁻¹^(k+1)*(Real.exp 1*d+p)*H := by
    refine (mul_le_mul_of_nonneg_left ((noise H H0 top).trans (add_le_add_left
      (mul_le_mul_of_nonneg_left size hp) _)) (by positivity)).trans ?_
    have := mul_le_mul_of_nonneg_right weight (by positivity : 0 ≤ p*((1+M)*u))
    linarith
  have := mul_le_mul_of_nonneg_right small H0
  refine (top i).trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
  linarith

/-- The exploration failures are common to all parameter choices. Outside them the
remaining probability for each fixed choice can beat any prescribed polynomial mesh. -/
theorem adaptive_perturbed_depth_common {d : ℝ≥0} (hd : 1 < (d:ℝ)) (T : ℝ) (α : ℝ) (hα : 0 < α)
    (j : ℕ) (hj : 2 ≤ j) :
    ∃ c : ℕ → ℝ, Subpower c ∧ DepthBound c ∧ ∀ᶠ N in atTop, 0 ≤ c N ∧
    ∀ (n : ℕ), n ≤ N → ∀ (q : unitInterval), (N:ℝ)*q.val ≤ d →
    ∃ Bad : Set (Sample n), (bernoulliMatrix n q).real Bad ≤ c N / N ∧
    ∀ (z v τ : ℂ), ‖v‖ = 1 → ‖z-v‖ ≤ 1/(N:ℝ)^α → ‖τ‖ ≤ T → ∀ η : ℝ, 0 < η →
    ∀ W : Matrix (Fin n) (Fin n) ℂ,
    (bernoulliMatrix n q).real
      {A | A ∉ Bad ∧ RowControl W (exploreShift d N z τ A + W) η N ∧
        HighRow (exploreShift d N z τ A + W) η N (c N)} ≤ 1/(N:ℝ)^j := by
  have d0 := zero_lt_one.trans hd
  set ρ := (√(d:ℝ))⁻¹
  have ρ0 : 0 < ρ := by positivity
  have ρ1 : ρ < 1 := inv_lt_one_of_one_lt₀ (Real.lt_sqrt_of_sq_lt (by simpa using hd))
  set δ := (1-ρ)/2
  have δ0 : 0 < δ := by unfold δ; linarith
  let p := fun N : ℕ => ((j+5:ℕ):ℝ)*Real.log N
  let B := fun N : ℕ => (2*(d:ℝ)+2)^depth N
  let M := fun N : ℕ => p N*B N
  let F := fun N : ℕ => M N*(T+2+d)+p N*(1+M N)
  let G := fun N : ℕ => 10+3*(d*M N*B N)^2
  have sp : Subpower p := (sp_const _).mul sp_log
  have sB : Subpower B := sp_pow_depth (by linarith)
  have sM : Subpower M := sp.mul sB
  have sF : Subpower F := (sM.mul (sp_const (T+2+d))).add (sp.mul ((sp_const 1).add sM))
  have sG : Subpower G := (sp_const 10).add ((sp_const 3).mul ((((sp_const d).mul sM).mul sB).pow 2))
  have dp : DepthBound p := (DepthBound.const _).mul DepthBound.logarithm
  have db : DepthBound B := DepthBound.geometric (by linarith)
  have dm : DepthBound M := dp.mul db
  have df : DepthBound F := (dm.mul (.const _)).add (dp.mul ((DepthBound.const 1).add dm))
  have dg : DepthBound G := (DepthBound.const 10).add ((DepthBound.const 3).mul
    ((((DepthBound.const d).mul dm).mul db).sq))
  refine ⟨fun N => (F N/δ)^2+G N, ((sF.mul (sp_const δ⁻¹)).pow 2).add sG,
    (df.mul (.const δ⁻¹)).sq.add dg, ?_⟩
  filter_upwards [(sM α hα).eventually_le_const (half_pos δ0), eventually_ge_atTop 7,
    (depth_absorb ρ0 ρ1 (Real.exp 1*d) (j+5:ℕ)).eventually_le_const (half_pos δ0)] with N small N2 absorb
  have G0 : 0 ≤ G N := by positivity
  have N7 : (7:ℝ) ≤ N := by exact_mod_cast N2
  have N1 : (1:ℝ) < N := by linarith
  have N0 := zero_lt_one.trans N1
  have p0 : 0 < p N := mul_pos (by positivity) (Real.log_pos N1)
  have M0 : 0 < M N := mul_pos p0 (by positivity)
  have tail : Real.exp (-p N) = 1/(N:ℝ)^(j+5) := by
    rw [Real.exp_neg, show p N = ((j+5:ℕ):ℝ)*Real.log N from rfl, Real.exp_nat_mul,
      Real.exp_log N0, one_div]
  refine ⟨by positivity, fun n hn q hq => ?_⟩
  have hn' : (n:ℝ) ≤ N := by exact_mod_cast hn
  let σ := fun (r : Fin n) A => run (depth N) (M N) r A n
  let lost := fun r : Fin n => {A | M N < #(σ r A).known ∨ 2 ≤ (σ r A).hits}
  refine ⟨⋃ r, lost r, ?_, fun z v τ hv hz hτ η he W => ?_⟩
  · have one (r) : (bernoulliMatrix n q).real (lost r) ≤ G N/(N:ℝ)^2 := by
      refine (explore_tail (k := depth N) (r := r) q N0 hn' d0 hq M0 n).trans ?_
      rw [show M N/(2*(d:ℝ)+2)^depth N = p N from mul_div_cancel_right₀ _ (by positivity), tail]
      have t := one_div_le_one_div_of_le (by positivity : 0 < (N:ℝ)^2)
        (pow_le_pow_right₀ N1.le (hj.trans (Nat.le_add_right j 5)))
      refine (mul_le_mul_of_nonneg_left (add_le_add_left t _) (Real.exp_pos 1).le).trans ?_
      set X := d*M N*B N
      have e : Real.exp 1*(1/(N:ℝ)^2+(X/N)^2) = Real.exp 1*(1+X^2)/(N:ℝ)^2 := by ring
      refine e.trans_le (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
      have := mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (by positivity : 0 ≤ 1+X^2)
      change _ ≤ 10+3*X^2
      linarith
    refine (measureReal_iUnion_fintype_le _).trans ((sum_le_sum fun r _ => one r).trans ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc _ ≤ N*(G N/(N:ℝ)^2) := by gcongr
      _ = G N/N := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) N0.le
  let Q := fun A => exploreShift d N z τ A + W
  let loud := fun r : Fin n => {A | #(σ r A).front ≤ M N ∧ ∃ H, 0 ≤ H ∧
    (∀ j, ‖weightRow η (Q A) j‖ ≤ H) ∧
    p N*√(M N*d*((1+reg η (Q A)+M N)/N)) + (Real.exp 1*d+p N)*H <
      ‖∑ i ∈ (σ r A).front, ∑ j, ((if A i j then 1 else 0)-q.val) • weightRow η (Q A) j‖}
  have hloud (r) := front_noise q Q (fun A B i h => by funext j; simp [Q, exploreShift, shifted, h])
    (L := fun A => (σ r A).front) (fun A B => by simp only [σ]; rw [run_piecewise A B n subset_rfl]) he N0
    M0 hd.le hq p0.le
  refine (measureReal_mono (s₂ := ⋃ r, loud r) ?_).trans ((measureReal_iUnion_fintype_le _).trans
    ((sum_le_sum fun r _ => hloud r).trans ?_))
  · rintro A ⟨safe, control, i, high⟩
    by_contra good
    simp only [Set.mem_iUnion, not_exists] at safe good
    refine high.not_ge ?_
    have F0 : 0 ≤ F N := by have := (norm_nonneg _).trans hτ; positivity
    have short := rows_short (k := depth N) (b := 1/(N:ℝ)^α) hn' N0 he d0 q.2.1 hq hv hz hτ M0.le p0.le A W
      control δ0 (by
        have a : M N*(1/(N:ℝ)^α) ≤ δ/2 := by rwa [mul_one_div]
        have b : ρ^(depth N+1)*(Real.exp 1*d+p N) ≤ δ/2 := absorb
        change ρ+_+_ ≤ 1-δ
        unfold δ at *
        linarith) ρ1.le (fun r => ?_) i
    · refine le_of_mul_le_mul_left ?_ he
      rw [← weightRow_sq he]
      refine (pow_le_pow_left₀ (norm_nonneg _) short 2).trans ?_
      rw [mul_pow, rowScale, Real.sq_sqrt (by positivity), mul_left_comm,
        show ∀ x : ℝ, η*(x/(N*η)+η) = x/N+η^2 by intro x; field_simp]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right G0) (by positivity)
    · have h := safe r
      have quiet := good r
      simp only [lost, loud, Set.mem_ofPred_eq, not_or, not_and, not_exists, not_lt] at h quiet
      exact ⟨h.1, Nat.lt_succ_iff.mp (not_le.mp h.2),
        quiet ((Nat.cast_le.mpr (card_le_card subset_union_right)).trans h.1)⟩
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, tail, pow_add]
    have h : (n:ℝ)*7 ≤ (N:ℝ)^5 := calc
      _ ≤ (N:ℝ)*N := mul_le_mul hn' N7 (by norm_num) N0.le
      _ = (N:ℝ)^2 := (sq _).symm
      _ ≤ _ := pow_le_pow_right₀ N1.le (by decide)
    field_simp
    exact h

/-- **Diagonal bound for a Bernoulli matrix plus a perturbation.** With probability 1-c(N)/N every diagonal
entry of W is at most c(N)((1+T)/N+η²), or the row control fails. Uniform in the size n ≤ N, the
intensity up to d/N, shifts polynomially near the unit circle, all widths and all perturbations. -/
theorem adaptive_perturbed_depth {d : ℝ≥0} (hd : 1 < (d:ℝ)) (T : ℝ) (α : ℝ) (hα : 0 < α) :
    ∃ c : ℕ → ℝ, Subpower c ∧ DepthBound c ∧ ∀ᶠ N in atTop, 0 ≤ c N ∧
    ∀ (n : ℕ), n ≤ N → ∀ (q : unitInterval), (N:ℝ)*q.val ≤ d →
    ∀ (z v τ : ℂ), ‖v‖ = 1 → ‖z-v‖ ≤ 1/(N:ℝ)^α → ‖τ‖ ≤ T → ∀ η : ℝ, 0 < η →
    ∀ W : Matrix (Fin n) (Fin n) ℂ,
    (bernoulliMatrix n q).real
      {A | RowControl W (exploreShift d N z τ A + W) η N ∧
        HighRow (exploreShift d N z τ A + W) η N (c N)} ≤ c N / N := by
  obtain ⟨c, hc, dc, h⟩ := adaptive_perturbed_depth_common hd T α hα 2 le_rfl
  refine ⟨fun N => c N + 1, hc.add (sp_const 1), dc.add (.const 1), ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with N hN h1
  have N1 : (1:ℝ) ≤ N := by exact_mod_cast h1
  have N0 := zero_lt_one.trans_le N1
  refine ⟨add_nonneg hN.1 zero_le_one, fun n hn q hq z v τ hv hz ht η he W => ?_⟩
  obtain ⟨Bad, hb, hr⟩ := hN.2 n hn q hq
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hb (hr z v τ hv hz ht η he W)).trans ?_))
  · rintro A ⟨control, i, high⟩
    by_cases hA : A ∈ Bad
    · exact Or.inl hA
    exact Or.inr ⟨hA, control, i, lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)) high⟩
  · rw [add_div]
    exact add_le_add le_rfl (one_div_le_one_div_of_le N0 (by nlinarith))

/-- The subpower formulation used by the trace and noise estimates. -/
theorem adaptive_perturbed {d : ℝ≥0} (hd : 1 < (d:ℝ)) (T : ℝ) (α : ℝ) (hα : 0 < α) :
    ∃ c : ℕ → ℝ, Subpower c ∧ ∀ᶠ N in atTop, 0 ≤ c N ∧
    ∀ (n : ℕ), n ≤ N → ∀ (q : unitInterval), (N:ℝ)*q.val ≤ d →
    ∀ (z v τ : ℂ), ‖v‖ = 1 → ‖z-v‖ ≤ 1/(N:ℝ)^α → ‖τ‖ ≤ T → ∀ η : ℝ, 0 < η →
    ∀ W : Matrix (Fin n) (Fin n) ℂ,
    (bernoulliMatrix n q).real
      {A | RowControl W (exploreShift d N z τ A + W) η N ∧
        HighRow (exploreShift d N z τ A + W) η N (c N)} ≤ c N / N := by
  obtain ⟨c,hc,_,h⟩ := adaptive_perturbed_depth hd T α hα
  exact ⟨c,hc,h⟩

end SparseEdge.Green.Micro
