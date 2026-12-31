module

public import SparseEdge.Noise.Joint
public import SparseEdge.Noise.Sums

@[expose] public section


/-! # The second-order terms of coins and Gaussian noise

The second-order term of the test is a quadratic form in the slopes of the coordinates plus a linear form in
their curvatures. So for a finite family of increments its sum depends only on the covariances of the slopes and
on the total curvatures, and `quad_compare` compares two families through these.

For the coins the increment is the same at all shifts. For a Gaussian noise with entry basis `e` put `κ = ∑ e²`,
which is 1 for real noise and 0 for circular noise. If `W_a` denotes the lower half of the rows of the resolvent
at the slot `a`, then the difference of the covariances is bounded by `cross`, that is by

* `‖1-κ‖ ‖W_aᵀ W_b‖` for equal shifts, which vanishes for real noise,
* `‖W_aᴴ W_b‖+‖W_aᵀ W_b‖` for different shifts.

This is `hess_contract`. The function `skew` is the sum of all `cross`, with weights that make it bounded. -/
open Matrix Finset
open scoped Matrix.Norms.Frobenius ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.MicroLaw.Replace
open Resolvent

/-! ### Contractions over the entries -/

section contraction
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The lower half of the rows. -/
def lower (η : ℝ) (Q : Matrix n n ℂ) : Matrix n (n ⊕ n) ℂ := of fun j p => res η Q (.inr j) p
/-- The left half of the columns. -/
def left (η : ℝ) (Q : Matrix n n ℂ) : Matrix (n ⊕ n) n ℂ := of fun p i => res η Q p (.inl i)

/-- The coefficient of an entry in the first derivative. -/
def coefA (η : ℝ) (Q : Matrix n n ℂ) (k : n × n) : ℂ := η*(res η Q*res η Q) (.inr k.2) (.inl k.1)
/-- The coefficient of an entry in the holomorphic second derivative. -/
def coefB (η : ℝ) (Q : Matrix n n ℂ) (k : n × n) : ℂ :=
  η*(res η Q (.inr k.2) (.inl k.1)*(res η Q*res η Q) (.inr k.2) (.inl k.1))
/-- The coefficient of an entry in the mixed second derivative. -/
def coefC (η : ℝ) (Q : Matrix n n ℂ) (k : n × n) : ℝ :=
  η/2*(res η Q (.inr k.2) (.inr k.2)*(res η Q*res η Q) (.inl k.1) (.inl k.1)
    +res η Q (.inl k.1) (.inl k.1)*(res η Q*res η Q) (.inr k.2) (.inr k.2)).im

variable {η θ ρ : ℝ} (Q P : Matrix n n ℂ)

/-- The left columns times the width have a norm bounded by the count. -/
lemma left_norm (he : 0 < η) (h : reg η Q ≤ ρ) : ‖(η:ℂ) • left η Q‖ ≤ 1+2*ρ := by
  have r := reg_nonneg he Q
  have : ‖left η Q‖^2 ≤ 2*reg η Q/η^2 := by
    rw [← res_sq he Q, frobenius_sq, sum_comm, Fintype.sum_sum_type (fun i => ∑ j, ‖res η Q j i‖^2)]
    exact le_add_of_nonneg_right (by positivity)
  rw [le_div_iff₀' (by positivity), ← mul_pow] at this
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg he.le]
  exact abs_le_of_sq_le_sq' (this.trans (by nlinarith)) (by linarith) |>.2

variable (η) in
/-- The first coefficient is a product of the lower rows and the left columns. -/
lemma coefA_mul (k : n × n) : coefA η Q k = η*(lower η Q*left η Q) k.2 k.1 := by
  simp [coefA, lower, left, Matrix.mul_apply]

/-- Contraction of two products over the common pair of indices. -/
lemma contract {p : Type*} [Fintype p] (W W' : Matrix n p ℂ) (U U' : Matrix p n ℂ) :
    ‖∑ k : n × n, (W*U) k.2 k.1*(W'*U') k.2 k.1‖ ≤ ‖U‖*(‖Wᵀ*W'‖*‖U'‖) := by
  have e : ∑ k : n × n, (W*U) k.2 k.1*(W'*U') k.2 k.1 = ∑ i, ∑ j, Uᵀ i j*((Wᵀ*W'*U')ᵀ) i j := by
    have := congrArg trace (show (W*U)ᵀ*(W'*U') = Uᵀ*(Wᵀ*W'*U') by simp only [transpose_mul, Matrix.mul_assoc])
    simpa only [trace, diag_apply, Matrix.mul_apply (M := (W*U)ᵀ), Matrix.mul_apply (M := Uᵀ), transpose_apply,
      Fintype.sum_prod_type] using this
  rw [e]
  refine (pair_le _ _).trans ?_
  rw [frobenius_norm_transpose, frobenius_norm_transpose]
  gcongr; exact frobenius_norm_mul _ _

/-- **The covariances of the slopes** are products of the lower rows. -/
lemma sum_AA (he : 0 < η) (ht : 0 < θ) (h : reg η Q ≤ ρ) (h' : reg θ P ≤ ρ) :
    ‖∑ k, coefA η Q k*coefA θ P k‖ ≤ (1+2*ρ)^2*‖(lower η Q)ᵀ*lower θ P‖ ∧
      ‖∑ k, coefA η Q k*conj (coefA θ P k)‖ ≤ (1+2*ρ)^2*‖(lower η Q)ᴴ*lower θ P‖ := by
  have a := left_norm Q he h
  have b := left_norm P ht h'
  have r := (norm_nonneg _).trans a
  have e {η : ℝ} {Q : Matrix n n ℂ} k : coefA η Q k = (lower η Q*(η:ℂ) • left η Q) k.2 k.1 := by
    rw [coefA_mul, Matrix.mul_smul]; rfl
  have nc {ι κ : Type _} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) : ‖A.map conj‖ = ‖A‖ :=
    frobenius_norm_map_eq A _ fun _ => RCLike.norm_conj _
  constructor
  · simp only [e]
    refine (contract _ _ _ _).trans ?_
    calc _ ≤ (1+2*ρ)*(‖(lower η Q)ᵀ*lower θ P‖*(1+2*ρ)) := by gcongr
      _ = _ := by ring
  · have e' k : conj (coefA θ P k) = ((lower θ P).map conj*((θ:ℂ) • left θ P).map conj) k.2 k.1 := by
      rw [e, ← Matrix.map_mul]; rfl
    have c : (lower η Q)ᵀ*(lower θ P).map conj = ((lower η Q)ᴴ*lower θ P).map conj := by
      rw [Matrix.map_mul]; congr 1; ext; simp
    simp only [e', e (η := η)]
    refine (contract _ _ _ _).trans ?_
    rw [c, nc, nc]
    calc _ ≤ (1+2*ρ)*(‖(lower η Q)ᴴ*lower θ P‖*(1+2*ρ)) := by gcongr
      _ = _ := by ring

/-- The holomorphic part of the total curvature. -/
lemma sum_B (he : 0 < η) (h : reg η Q ≤ ρ) : ‖∑ k, coefB η Q k‖ ≤ (1+2*ρ)*‖(lower η Q)ᵀ*lower η Q‖ := by
  have e : ∑ k, coefB η Q k = ∑ i, ∑ p, ((lower η Q)ᵀ*lower η Q).submatrix .inl id i p*((η:ℂ) • left η Q)ᵀ i p := by
    simp only [coefB, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    have : ∑ p, ((lower η Q)ᵀ*lower η Q).submatrix .inl id i p*((η:ℂ) • left η Q)ᵀ i p =
        ((lower η Q)ᵀ*(lower η Q*(η:ℂ) • left η Q)) (.inl i) i := by rw [← Matrix.mul_assoc]; rfl
    rw [this, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun j _ => by simp [lower, left, Matrix.mul_apply]
  have s : ‖((lower η Q)ᵀ*lower η Q).submatrix (.inl : n → n ⊕ n) id‖ ≤ ‖(lower η Q)ᵀ*lower η Q‖ := by
    rw [frobenius_norm_def, frobenius_norm_def, Fintype.sum_sum_type]
    refine Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_right (by positivity)) (by norm_num)
  have a := left_norm Q he h
  rw [e]
  refine (pair_le _ _).trans ?_
  rw [frobenius_norm_transpose, mul_comm]
  exact mul_le_mul a s (norm_nonneg _) ((norm_nonneg _).trans a)

end contraction

section compare
variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {J : Γ → Type*} [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)]
  {n : Type*} [Fintype n] [DecidableEq n] {η : ∀ r, J r → ℝ} {F : (Slot J → ℝ) → ℝ} {L ρ : ℝ}

/-! ### Two families of increments -/

lemma form_sum {κ : Type*} [Fintype κ] [DecidableEq κ] (B : (κ → ℝ) →ₗ[ℝ] (κ → ℝ) →ₗ[ℝ] ℝ) (x y : κ → ℝ) :
    B x y = ∑ a, ∑ b, B (Pi.single a 1) (Pi.single b 1)*(x a*y b) := by
  have e (x : κ → ℝ) : ∑ a, x a • Pi.single a (1:ℝ) = x := by simpa using (Pi.basisFun ℝ κ).sum_repr x
  conv_lhs => rw [← e x, ← e y]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

/-- The sum of the second-order terms in terms of the covariances of the slopes and the total curvatures. -/
lemma quad_sum {P : Type*} [Fintype P] (Q : Space Γ n) (X : P → Space Γ n) : ∑ p, quadJ η F Q (X p) (X p) =
    ∑ a, ∑ b, hess F (coords η Q) (Pi.single a 1) (Pi.single b 1)*
        ∑ p, slopeJ η Q (X p) a*slopeJ η Q (X p) b
      +∑ a, fderiv ℝ F (coords η Q) (Pi.single a 1)*∑ p, curveJ η Q (X p) (X p) a := by
  rw [sum_congr rfl fun p _ => by rw [quadJ_apply, form_sum, fderiv_sum], sum_add_distrib]
  simp only [mul_sum]
  congr 1
  · rw [sum_comm]; exact sum_congr rfl fun a _ => sum_comm
  · exact sum_comm

/-- **Two families of increments** with similar covariances have similar second-order terms. -/
lemma quad_compare (hF : Tame F L ρ) {P P' : Type*} [Fintype P] [Fintype P'] (Q : Space Γ n) (X : P → Space Γ n)
    (Y : P' → Space Γ n) : |∑ p, quadJ η F Q (X p) (X p)-∑ p, quadJ η F Q (Y p) (Y p)| ≤
      L*(∑ a, ∑ b, |∑ p, slopeJ η Q (X p) a*slopeJ η Q (X p) b-∑ p, slopeJ η Q (Y p) a*slopeJ η Q (Y p) b|
        +∑ a, |∑ p, curveJ η Q (X p) (X p) a-∑ p, curveJ η Q (Y p) (Y p) a|) := by
  have one (a : Slot J) : ‖(Pi.single a (1:ℝ) : Slot J → ℝ)‖ = 1 := by rw [Pi.norm_single, norm_one]
  rw [quad_sum, quad_sum, add_sub_add_comm, ← sum_sub_distrib, ← sum_sub_distrib, mul_add, mul_sum, mul_sum]
  refine (abs_add_le _ _).trans (add_le_add ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_))
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)))
  · rw [← sum_sub_distrib, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
    rw [← mul_sub, abs_mul]; gcongr
    simpa [one] using hF.second (coords η Q) (Pi.single a 1) (Pi.single b 1)
  · rw [← mul_sub, abs_mul]; gcongr
    simpa [one] using hF.first (coords η Q) (Pi.single a 1)

/-! ### Coins and Gaussian noise -/

/-- The index of all Gaussian coordinates. -/
abbrev Coord (Γ n : Type*) (Z : Γ → Noise) := Σ r : Γ, n × n × Fin (Z r).c

/-- The directions of the Gaussian coordinates. The score has no noise. -/
def basis (n : Type*) [DecidableEq n] (Z : Γ → Noise) (p : Coord Γ n Z) : Space Γ n :=
  (Pi.single p.1 (single p.2.1 p.2.2.1 ((Z p.1).e p.2.2.2)), 0)

/-- κ = Σ e². -/
def twist (N : Noise) : ℂ := ∑ a, N.e a^2

lemma twist_real : twist realNoise = 1 := by
  change ∑ _a : Fin 1, (1:ℂ)^2 = 1
  simp
lemma twist_complex : twist complexNoise = 0 := by
  change ∑ a : Fin 2, complexNoise.e a^2 = 0
  rw [Fin.sum_univ_two]
  simp [complexNoise, mul_pow]

/-- The products of the lower rows at two slots which are not matched by the noise. For equal
shifts this vanishes for real noise. -/
def cross (η : ∀ r, J r → ℝ) (Z : Γ → Noise) (Q : Space Γ n) (a b : Σ r, J r) : ℝ :=
  if a.1 = b.1 then ‖1-twist (Z a.1)‖*‖(lower (η a.1 a.2) (Q.1 a.1))ᵀ*lower (η b.1 b.2) (Q.1 b.1)‖
  else ‖(lower (η a.1 a.2) (Q.1 a.1))ᴴ*lower (η b.1 b.2) (Q.1 b.1)‖
    +‖(lower (η a.1 a.2) (Q.1 a.1))ᵀ*lower (η b.1 b.2) (Q.1 b.1)‖

lemma cross_nonneg (Z : Γ → Noise) (Q : Space Γ n) (a b : Σ r, J r) : 0 ≤ cross η Z Q a b := by
  unfold cross; split_ifs <;> positivity
positivity_lemma cross_nonneg

/-- The increments at the shifts for one Gaussian coordinate of an entry. -/
def ray (Z : Γ → Noise) (q : Σ r, Fin (Z r).c) : Γ → ℂ := Pi.single q.1 ((Z q.1).e q.2)

/-- The covariances of the increments at two shifts, for `h = conj` and for `h = id`. -/
lemma ray_sum (Z : Γ → Noise) (r s : Γ) (h : ℂ →+* ℂ) :
    ∑ q, ray Z q r*h (ray Z q s) = if r = s then ∑ α, (Z r).e α*h ((Z r).e α) else 0 := by
  rw [Fintype.sum_sigma, Fintype.sum_eq_single r fun t h => by simp [ray, Pi.single_eq_of_ne h.symm]]
  split_ifs with e
  · subst e; simp [ray]
  · simp [ray, Pi.single_eq_of_ne (Ne.symm e)]

lemma ray_conj (Z : Γ → Noise) (r s : Γ) : ∑ q, ray Z q r*conj (ray Z q s) = if r = s then 1 else 0 := by
  rw [ray_sum]
  simp only [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_sum, (Z r).unit, Complex.ofReal_one]

lemma ray_square (Z : Γ → Noise) (r s : Γ) : ∑ q, ray Z q r*ray Z q s = if r = s then twist (Z r) else 0 := by
  simpa [twist, pow_two] using ray_sum Z r s (RingHom.id ℂ)

variable (he : ∀ r j, 0 < η r j)
include he

lemma slope_at (Q X : Space Γ n) (a : Σ r, J r) {k : n × n} {z : ℂ} (h : X.1 a.1 = single k.1 k.2 z) :
    slopeJ η Q X (.inl a) = -(z*coefA (η a.1 a.2) (Q.1 a.1) k).im := by
  change d₁ _ _ (X.1 a.1) = _
  rw [h, slope_entry _ _ _ (he a.1 a.2), coefA, mul_left_comm, Complex.im_ofReal_mul]; ring

/-- **The covariance of two slopes** for the increments `z p` at one entry. -/
lemma slope_cov {P : Type*} [Fintype P] (z : P → Γ → ℂ) (Q : Space Γ n) (X : P → Space Γ n) (k : n × n)
    (hX : ∀ p r, (X p).1 r = single k.1 k.2 (z p r)) (a b : Σ r, J r) :
    ∑ p, slopeJ η Q (X p) (.inl a)*slopeJ η Q (X p) (.inl b) =
      ((∑ p, z p a.1*conj (z p b.1))*(coefA (η a.1 a.2) (Q.1 a.1) k*conj (coefA (η b.1 b.2) (Q.1 b.1) k))
        -(∑ p, z p a.1*z p b.1)*(coefA (η a.1 a.2) (Q.1 a.1) k*coefA (η b.1 b.2) (Q.1 b.1) k)).re/2 := by
  rw [sum_mul, sum_mul, ← sum_sub_distrib, Complex.re_sum, sum_div]
  refine sum_congr rfl fun p _ => ?_
  rw [slope_at he Q _ a (hX p _), slope_at he Q _ b (hX p _)]; simp; ring

/-- The total curvature for the increments `z p` at one entry. -/
lemma curve_total {P : Type*} [Fintype P] (z : P → Γ → ℂ) (Q : Space Γ n) (X : P → Space Γ n) (k : n × n)
    (hX : ∀ p r, (X p).1 r = single k.1 k.2 (z p r)) (a : Σ r, J r) :
    ∑ p, curveJ η Q (X p) (X p) (.inl a) = ((∑ p, z p a.1*z p a.1)*coefB (η a.1 a.2) (Q.1 a.1) k).im
      +(∑ p, z p a.1*conj (z p a.1)).re*coefC (η a.1 a.2) (Q.1 a.1) k := by
  rw [sum_mul, Complex.im_sum, Complex.re_sum, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  change d₂ _ _ ((X p).1 a.1) ((X p).1 a.1) = _
  rw [hX, curve_entry _ _ _ (he a.1 a.2), coefB, coefC, mul_left_comm _ (_:ℂ) (_*_), Complex.im_ofReal_mul,
    Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re, pow_two (z p a.1)]

omit he in
lemma coord_sum (Z : Γ → Noise) (f : Coord Γ n Z → ℝ) :
    ∑ p, f p = ∑ k : n × n, ∑ q : Σ r, Fin (Z r).c, f ⟨q.1, k.1, k.2, q.2⟩ := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun p => ((p.2.1, p.2.2.1), ⟨p.1, p.2.2.2⟩), fun x => ⟨x.2.1, x.1.1, x.1.2, x.2.2⟩,
    fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl

omit he in
lemma coin_at (σ : ℝ) (k : n × n) (r : Γ) : (dir Γ 1 σ k).1 r = single k.1 k.2 1 := by simp [dir]

omit he in
lemma basis_at (Z : Γ → Noise) (k : n × n) (q : Σ r, Fin (Z r).c) (r : Γ) :
    (basis n Z ⟨q.1, k.1, k.2, q.2⟩).1 r = single k.1 k.2 (ray Z q r) := by
  rcases eq_or_ne r q.1 with h | h
  · subst h; simp [basis, ray]
  · simp [basis, ray, h]

section compare
variable (Z : Γ → Noise) (σ : ℝ) (Q : Space Γ n) (sup : ∀ l : Σ r, J r, reg (η l.1 l.2) (Q.1 l.1) ≤ ρ)
include sup

/-- The covariances of the slopes of coins and noise. -/
lemma slope_compare (a b : Σ r, J r) : |∑ k, slopeJ η Q (dir Γ 1 σ k) (.inl a)*slopeJ η Q (dir Γ 1 σ k) (.inl b)
    -∑ p, slopeJ η Q (basis n Z p) (.inl a)*slopeJ η Q (basis n Z p) (.inl b)| ≤ (1+2*ρ)^2*cross η Z Q a b := by
  let κ := if a.1 = b.1 then twist (Z a.1) else 0
  let δ : ℂ := if a.1 = b.1 then 1 else 0
  let A (a : Σ r, J r) := coefA (η a.1 a.2) (Q.1 a.1)
  let W (a : Σ r, J r) := lower (η a.1 a.2) (Q.1 a.1)
  have cr : cross η Z Q a b = ‖1-δ‖*‖(W a)ᴴ*W b‖+‖1-κ‖*‖(W a)ᵀ*W b‖ := by
    simp only [cross, δ, κ, W]; split_ifs <;> simp
  have h k := slope_cov he _ Q _ k (fun _ : Unit => coin_at σ k) a b
  simp only [univ_unique, sum_singleton, map_one, one_mul] at h
  rw [coord_sum, sum_congr rfl fun k _ => h k, sum_congr rfl fun k _ => slope_cov he _ Q _ k (basis_at Z k) a b]
  simp only [ray_conj, ray_square]
  have e : ∑ k, (A a k*conj (A b k)-A a k*A b k).re/2-∑ k, (δ*(A a k*conj (A b k))-κ*(A a k*A b k)).re/2
      = ((1-δ)*∑ k, A a k*conj (A b k)-(1-κ)*∑ k, A a k*A b k).re/2 := by
    rw [← sum_sub_distrib, mul_sum, mul_sum, ← sum_sub_distrib, Complex.re_sum, sum_div]
    exact sum_congr rfl fun k _ => by simp; ring
  refine (congrArg abs e).trans_le ?_
  obtain ⟨h1, h2⟩ := sum_AA (Q.1 a.1) (Q.1 b.1) (he a.1 a.2) (he b.1 b.2) (sup a) (sup b)
  rw [abs_div, abs_two, div_le_iff₀ two_pos, cr]
  refine (Complex.abs_re_le_norm _).trans ((norm_sub_le _ _).trans ?_)
  rw [norm_mul, norm_mul]
  have h1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg (1-κ))
  have h2 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (1-δ))
  have : 0 ≤ (1+2*ρ)^2*(‖1-δ‖*‖(W a)ᴴ*W b‖+‖1-κ‖*‖(W a)ᵀ*W b‖) := by positivity
  linarith

/-- The total curvatures of coins and noise. -/
lemma curve_compare (a : Σ r, J r) : |∑ k, curveJ η Q (dir Γ 1 σ k) (dir Γ 1 σ k) (.inl a)
    -∑ p, curveJ η Q (basis n Z p) (basis n Z p) (.inl a)| ≤ (1+2*ρ)*cross η Z Q a a := by
  have h k := curve_total he _ Q _ k (fun _ : Unit => coin_at σ k) a
  simp only [univ_unique, sum_singleton, map_one, one_mul, Complex.one_re] at h
  rw [coord_sum, sum_congr rfl fun k _ => h k, sum_congr rfl fun k _ => curve_total he _ Q _ k (basis_at Z k) a]
  simp only [ray_conj, ray_square, ite_true, Complex.one_re, one_mul, sum_add_distrib, add_sub_add_right_eq_sub]
  rw [← Complex.im_sum, ← Complex.im_sum, ← mul_sum, ← Complex.sub_im, ← one_sub_mul]
  refine (Complex.abs_im_le_norm _).trans ?_
  rw [norm_mul, cross, ite_eq_left rfl, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (sum_B _ (he a.1 a.2) (sup a)) (norm_nonneg _)

/-- The covariance of a slope with the score. -/
lemma score_slope (hρ : 0 ≤ ρ) {ν : ℝ} (hσ : 0 ≤ σ) (hν : σ*Fintype.card n ≤ ν) (a : Σ r, J r) :
    |∑ k : n × n, slopeJ η Q (dir Γ 1 σ k) (.inl a)*σ| ≤ 2*ρ/η a.1 a.2*ν := by
  have e := he a.1 a.2
  have r0 := reg_nonneg e (Q.1 a.1)
  have h (k : n × n) : |slopeJ η Q (dir Γ 1 σ k) (.inl a)| ≤ sizeX (η a.1 a.2) (Q.1 a.1) k.1 k.2 := by
    have := (entry_terms (Q.1 a.1) k.1 k.2 e 1).1
    rwa [abs_one, mul_one] at this
  rw [← sum_mul, abs_mul, abs_of_nonneg hσ]
  calc _ ≤ Fintype.card n*(2*ρ/η a.1 a.2)*σ := by
        gcongr
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => h k).trans
          (abs_le_of_sq_le_sq' (sq_sum_le_card_mul_sum_sq.trans ?_) (by positivity)).2)
        rw [card_univ, Fintype.card_prod, mul_pow, Nat.cast_mul, ← pow_two]
        gcongr
        exact (sum_X (Q.1 a.1) e).trans (by gcongr; exact sup a)
    _ = 2*ρ/η a.1 a.2*(σ*Fintype.card n) := by ring
    _ ≤ _ := by gcongr

end compare

/-- **Contraction of the second-order terms** for the coins and the Gaussian noise. -/
theorem hess_contract (hF : Tame F L ρ) (Z : Γ → Noise) (hρ : 0 ≤ ρ) {σ ν : ℝ} (hσ : 0 ≤ σ)
    (hν : σ*Fintype.card n ≤ ν) (ν1 : ν ≤ 1) (Q : Space Γ n) (sup : ∀ l : Σ r, J r, reg (η l.1 l.2) (Q.1 l.1) ≤ ρ) :
    |∑ k, quadJ η F Q (dir Γ 1 σ k) (dir Γ 1 σ k)-∑ p, quadJ η F Q (basis n Z p) (basis n Z p)| ≤
      L*(2*(1+2*ρ)^2*(∑ a, ∑ b, cross η Z Q a b)+(1+∑ l : Σ r, J r, 2*(2*ρ/η l.1 l.2))*ν) := by
  have c2 := score_slope he σ Q sup hρ hσ hν
  have c4 : |∑ _k : n × n, σ*σ| ≤ ν := by
    have : 0 ≤ σ*Fintype.card n := by positivity
    simp only [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
    rw [abs_of_nonneg (by positivity)]; nlinarith
  refine (quad_compare hF Q _ _).trans (mul_le_mul_of_nonneg_left ?_ hF.nonneg)
  simp only [Fintype.sum_sum_type, univ_unique, sum_singleton, sum_add_distrib, sum_const_zero, sub_zero, abs_zero,
    add_zero, mul_zero, zero_mul, show ∀ (X : Space Γ n) u, slopeJ η Q X (.inr u) = X.2 from fun _ _ => rfl,
    show ∀ (X : Space Γ n) u, curveJ η Q X X (.inr u) = 0 from fun _ _ => rfl,
    show ∀ k, (dir (n := n) Γ 1 σ k).2 = σ from fun _ => rfl, show ∀ p, (basis n Z p).2 = 0 from fun _ => rfl]
  calc _ ≤ ∑ a, ∑ b, (1+2*ρ)^2*cross η Z Q a b+∑ a : Σ r, J r, 2*ρ/η a.1 a.2*ν
        +(∑ a : Σ r, J r, 2*ρ/η a.1 a.2*ν+ν)+∑ a, (1+2*ρ)^2*∑ b, cross η Z Q a b := by
        refine add_le_add (add_le_add (add_le_add ?_ ?_) (add_le_add ?_ c4)) ?_ <;> refine sum_le_sum fun a _ => ?_
        · exact sum_le_sum fun b _ => slope_compare he Z σ Q sup a b
        · exact (congrArg abs (sum_congr rfl fun k _ => mul_comm _ _)).trans_le (c2 a)
        · exact c2 a
        · refine (curve_compare he Z σ Q sup a).trans ?_
          have := single_le_sum (f := cross η Z Q a) (fun b _ => cross_nonneg Z Q a b) (mem_univ a)
          have : 1+2*ρ ≤ (1+2*ρ)^2 := by nlinarith
          gcongr
    _ = _ := by simp only [← mul_sum, ← sum_mul]; ring

end compare

end SparseEdge.MicroLaw.Replace
