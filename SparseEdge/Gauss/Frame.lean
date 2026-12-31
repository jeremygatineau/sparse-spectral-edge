module

public import SparseEdge.Gauss.Limit
public import SparseEdge.Gauss.MatrixWeights

@[expose] public section


/-! # Gaussian smoothing in the singular frame

`smoothMean` is the mean of a test of the counts of a⁻¹Q+√T G for a fixed matrix Q. If LQR is the diagonal matrix of the
singular values, with L and R unitary, then LGR has the law of G, and the mean is `mean` for the list of weights which
belongs to the singular values (`frame_mean`). The invariance of the law of G holds because G ↦ LGR is an orthogonal
map of the real coordinates (`rotate_noise`). For complex noise it needs no condition on L and R, for real noise they
have to be real. Such L and R exist if Q has positive singular values (`exists_frame`), and are real if Q is real.
A singular matrix is treated by a crude bound, since its list has a large weight (`frame_mean_error`). -/
open Matrix MeasureTheory ProbabilityTheory Filter WithLp
noncomputable section
namespace SparseEdge.MicroLaw
open SingularValues Resolvent

/-! ### Rotations of the noise -/

section rotation
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The noise is invariant under G ↦ LGR** for unitary L and R, if the entries of LGR are values of the entry law. The
coordinates of an entry have to be orthogonal, with a common factor c. -/
theorem rotate_noise (N : Noise) {L R : Matrix n n ℂ} (hl : Lᴴ*L = 1) (hr : R*Rᴴ = 1) {c : ℝ} (hc : c ≠ 0)
    (iso : ∀ x : Fin N.c → ℝ, ‖∑ a, (x a : ℂ)*N.e a‖^2 = c*∑ a, x a^2)
    (closed : ∀ (g : n × n × Fin N.c → ℝ) i j, ∃ x : Fin N.c → ℝ, ∑ a, (x a : ℂ)*N.e a = (L*N.mat g*R) i j) :
    ∃ ρ, MeasurePreserving ρ (std (n × n × Fin N.c)) (std _) ∧ ∀ g, N.mat (ρ g) = L*N.mat g*R := by
  let V (Q : Matrix n n ℂ) := (Qᴴ*Q).trace.re
  have rot : ∀ Q, V (L*Q*R) = V Q := fun Q => by
    simp only [V]
    rw [conjTranspose_mul, conjTranspose_mul, ← Matrix.mul_assoc, trace_mul_comm _ R, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc R, hr, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc Lᴴ, hl, Matrix.one_mul]
  let E := Fintype.linearCombination ℝ fun p : n × n × Fin N.c => (single p.1 p.2.1 (N.e p.2.2) : Matrix n n ℂ)
  have hE : ∀ g, E g = N.mat g := fun g => (mat_basis N g).symm
  have norm : ∀ g, V (E g) = c*∑ p, g p^2 := fun g => by
    rw [hE]; simp only [V, ← trace_frobenius, frobenius_sq, Noise.mat, of_apply, iso,
      Fintype.sum_prod_type, Finset.mul_sum]
  have inj : Function.Injective E := (injective_iff_map_eq_zero E).2 fun g hg => by
    have h := norm g
    rw [hg] at h
    have : ∑ p, g p^2 = 0 := by simpa [V, hc] using h.symm
    exact funext fun p => by simpa using (Finset.sum_eq_zero_iff_of_nonneg fun p _ => sq_nonneg (g p)).1 this p
  choose x hx using closed
  let f (g : n × n × Fin N.c → ℝ) (p : n × n × Fin N.c) : ℝ := x g p.1 p.2.1 p.2.2
  have hf : ∀ g, E (f g) = L*E g*R := fun g => by rw [hE, hE]; ext i j; exact hx g i j
  let l : (n × n × Fin N.c → ℝ) →ₗ[ℝ] (n × n × Fin N.c → ℝ) := {
    toFun := f
    map_add' := fun g h => inj (by rw [map_add, hf, hf, hf, map_add, Matrix.mul_add, Matrix.add_mul])
    map_smul' := fun t g => inj (by
      rw [RingHom.id_apply, map_smul, hf, hf, map_smul, Matrix.mul_smul, Matrix.smul_mul]) }
  let w := WithLp.linearEquiv 2 ℝ (n × n × Fin N.c → ℝ)
  let li : EuclideanSpace ℝ (n × n × Fin N.c) →ₗᵢ[ℝ] EuclideanSpace ℝ (n × n × Fin N.c) := {
    toLinearMap := w.symm.toLinearMap ∘ₗ l ∘ₗ w.toLinearMap
    norm_map' := fun g => by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      refine mul_left_cancel₀ hc ?_
      have h := rot (E g.ofLp)
      rw [← hf, norm, norm] at h
      exact h }
  refine ⟨f, ⟨(LinearMap.continuous_of_finiteDimensional l).measurable, ?_⟩, fun g => by rw [← hE, hf, hE]⟩
  let e := li.toLinearIsometryEquiv rfl
  change (std _).map (ofLp ∘ ⇑e ∘ toLp 2) = _
  rw [← Measure.map_map, ← Measure.map_map, std, map_pi_eq_stdGaussian, stdGaussian_map,
    ← map_pi_eq_stdGaussian, Measure.map_map]
  · exact Measure.map_id
  all_goals fun_prop

end rotation

/-! ### Singular frames -/

section frames
variable {n : ℕ}

/-- Unitary matrices L and R such that LQR is diagonal, for a real or complex matrix Q. -/
lemma exists_frame {𝕜 : Type*} [RCLike 𝕜] (Q : Matrix (Fin n) (Fin n) 𝕜) {s : Fin n → ℝ} (pos : ∀ i, 0 < s i)
    (hs : ∀ i, s i^2 = (isHermitian_conjTranspose_mul_self Q).eigenvalues i) :
    ∃ L R : Matrix (Fin n) (Fin n) 𝕜, Lᴴ*L = 1 ∧ R*Rᴴ = 1 ∧ L*Q*R = diagonal fun i => (s i : 𝕜) := by
  let H := isHermitian_conjTranspose_mul_self Q
  let R : Matrix (Fin n) (Fin n) 𝕜 := H.eigenvectorUnitary
  have hr : R*Rᴴ = 1 := mem_unitaryGroup_iff.1 H.eigenvectorUnitary.2
  have hr' : Rᴴ*R = 1 := mem_unitaryGroup_iff'.1 H.eigenvectorUnitary.2
  have s0 : ∀ i, (s i : 𝕜) ≠ 0 := fun i => by exact_mod_cast (pos i).ne'
  have sp : Rᴴ*(Qᴴ*Q)*R = diagonal fun i => (s i : 𝕜)^2 := by
    have : Qᴴ*Q = R*diagonal (fun i => (s i : 𝕜)^2)*Rᴴ := by
      simp only [← RCLike.ofReal_pow, hs]; exact H.spectral_theorem
    rw [this, Matrix.mul_assoc R, ← Matrix.mul_assoc Rᴴ R, hr', Matrix.one_mul, Matrix.mul_assoc, hr', Matrix.mul_one]
  let D : Matrix (Fin n) (Fin n) 𝕜 := diagonal fun i => (s i : 𝕜)⁻¹
  have hd : Dᴴ = D := by simp [D, diagonal_conjTranspose, Pi.star_def]
  have sv : D*Rᴴ*Qᴴ*Q*R = diagonal fun i => (s i : 𝕜) := by
    rw [show D*Rᴴ*Qᴴ*Q*R = D*(Rᴴ*(Qᴴ*Q)*R) by simp only [Matrix.mul_assoc], sp, diagonal_mul_diagonal]
    congr 1; funext i; have := s0 i; field_simp
  refine ⟨D*Rᴴ*Qᴴ, R, mul_eq_one_comm.1 ?_, hr, sv⟩
  rw [show (D*Rᴴ*Qᴴ)ᴴ = Q*R*D by simp [hd, Matrix.mul_assoc], ← Matrix.mul_assoc, ← Matrix.mul_assoc, sv,
    diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext i; exact mul_inv_cancel₀ (s0 i)

/-- The entries are real. -/
def realEntries {n : Type*} (Q : Matrix n n ℂ) := ∀ i j, (Q i j).im = 0

/-- Products of real matrices are real. -/
lemma realEntries.mul {n : Type*} [Fintype n] {A B : Matrix n n ℂ} (ha : realEntries A) (hb : realEntries B) :
    realEntries (A*B) := fun i j => by simp [Matrix.mul_apply, Complex.im_sum, Complex.mul_im, ha _ _, hb _ _]

/-- A real matrix has a real frame for its singular values as a complex matrix. -/
lemma exists_real_frame {Q : Matrix (Fin n) (Fin n) ℂ} (hq : realEntries Q) (pos : ∀ i, 0 < singularValues Q i) :
    ∃ L R : Matrix (Fin n) (Fin n) ℂ, Lᴴ*L = 1 ∧ R*Rᴴ = 1 ∧ realEntries L ∧ realEntries R ∧
      L*Q*R = diagonal fun i => (singularValues Q i : ℂ) := by
  let φ (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℂ := A.map Complex.ofRealHom
  have adj : ∀ A, φ Aᴴ = (φ A)ᴴ := fun A => by ext i j; simp [φ]
  have mul : ∀ A B, φ (A*B) = φ A*φ B := fun A B => Matrix.map_mul
  have one : φ 1 = 1 := Matrix.map_one _ (map_zero _) (map_one _)
  obtain ⟨M, rfl⟩ : ∃ M, φ M = Q := ⟨Q.map Complex.re, by ext i j; exact Complex.ext rfl (hq i j).symm⟩
  let h := isHermitian_conjTranspose_mul_self M
  let g := isHermitian_conjTranspose_mul_self (φ M)
  have e : g.eigenvalues₀ = h.eigenvalues₀ := by
    rw [← List.ofFn_inj, ← g.sort_roots_charpoly_eq_eigenvalues₀, ← h.sort_roots_charpoly_eq_eigenvalues₀, ← adj,
      ← mul, Matrix.charpoly_map, h.splits_charpoly.roots_map, Multiset.map_map]
    rfl
  obtain ⟨L, R, hl, hr, sv⟩ := exists_frame M pos fun i => (singularValues_sq (φ M) i).trans (congrFun e _)
  refine ⟨φ L, φ R, by rw [← adj, ← mul, hl, one], by rw [← adj, ← mul, hr, one], fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  rw [← mul, ← mul, sv]
  exact diagonal_map (map_zero Complex.ofRealHom)

end frames

/-! ### The smoothed mean -/

variable {n : ℕ} {J : Type*} {k : J → ℝ} {F : (J → ℝ) → ℝ} {a T : ℝ}

/-- The mean of a test of the counts of a⁻¹Q+√T G. -/
def smoothMean (N : Noise) (k : J → ℝ) (F : (J → ℝ) → ℝ) (Q : Matrix (Fin n) (Fin n) ℂ) (a T : ℝ) :=
  ∫ g, F (fun j => reg (k j) (((a : ℂ)⁻¹) • Q + (√T:ℂ) • N.mat g)) ∂std _

/-- The count is invariant under unitary factors on both sides. -/
lemma reg_frame {ι : Type*} [Fintype ι] [DecidableEq ι] {η : ℝ} (he : 0 < η) {L R : Matrix ι ι ℂ} (hl : Lᴴ*L = 1)
    (hr : R*Rᴴ = 1) (Q : Matrix ι ι ℂ) : reg η (L*Q*R) = reg η Q := by
  have star : ∀ Q : Matrix ι ι ℂ, reg η Qᴴ = reg η Q := fun Q => Resolvent.reg_star he Q
  rw [← star, conjTranspose_mul, reg_unitary he (by simpa using hr), star, reg_unitary he hl]

variable [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
/-- **The smoothed mean in a frame** which leaves the noise invariant. -/
theorem frame_mean (N : Noise) (hk : ∀ j, 0 < k j) (hF : Continuous F) {Q L R : Matrix (Fin n) (Fin n) ℂ}
    (hl : Lᴴ*L = 1) (hr : R*Rᴴ = 1) (sv : L*Q*R = diagonal fun i => (singularValues Q i : ℂ)) (ha : 0 < a) (ht : 0 < T)
    (rot : ∃ ρ, MeasurePreserving ρ (std (Fin n × Fin n × Fin N.c)) (std _) ∧ ∀ g, N.mat (ρ g) = L*N.mat g*R) :
    smoothMean N k F Q a T = mean N k F (inverseList Q a T) T := by
  obtain ⟨ρ, hρ, h⟩ := rot
  have mf : Measurable fun g => F fun j => reg (k j) (model N (inverseList Q a T) T g) :=
    hF.measurable.comp (measurable_regs (measurable_model N _ _))
  rw [mean, ← hρ.map_eq, integral_map hρ.measurable.aemeasurable (by exact mf.aestronglyMeasurable)]
  refine integral_congr_ae (ae_of_all _ fun g => congrArg F (funext fun j => ?_))
  have d : ∀ i, T/√(inverseList Q a T i) = singularValues Q i/a := fun i => by
    have h : 0 ≤ singularValues Q i := Real.sqrt_nonneg _
    rw [inverseList, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_sq h, div_div_eq_mul_div]
    field_simp
  have e : model N (inverseList Q a T) T (ρ g) = L*(((a : ℂ)⁻¹) • Q + (√T:ℂ) • N.mat g)*R := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, sv,
      model, h]
    congr 1
    ext i j
    by_cases h : i = j
    · subst j; simp [d, div_eq_mul_inv, mul_comm]
    · simp [h]
  rw [e, reg_frame (hk j) hl hr]

/-- Singular matrices are charged to the bend, without choosing a basis of the null space. -/
lemma frame_mean_error (N : Noise) (Q : Matrix (Fin n) (Fin n) ℂ) (hframe : (∀ i, 0 < singularValues Q i) →
    smoothMean N k F Q a T = mean N k F (inverseList Q a T) T) (ha : 0 < a) (ht : 0 < T) {A : ℝ}
    (hA : ∀ r, ‖F r‖ ≤ A) : |smoothMean N k F Q a T - mean N k F (inverseList Q a T) T| ≤
      24*A*min 1 (matrixBend Q a T) := by
  have a0 := (norm_nonneg _).trans (hA 0)
  by_cases h : ∀ i, 0 < singularValues Q i
  · rw [hframe h, sub_self, abs_zero]
    exact mul_nonneg (by positivity) (le_min zero_le_one (matrixBend_nonneg Q ha ht))
  push Not at h
  obtain ⟨j, hj⟩ := h
  have z : singularValues Q j = 0 := le_antisymm hj (Real.sqrt_nonneg _)
  have b : 1/12 ≤ min 1 (matrixBend Q a T) :=
    le_min (by norm_num) (matrixBend_zero Q ha ht (j := j) (by simp [inverseList, z]))
  have q : |smoothMean N k F Q a T| ≤ A := by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const (Eventually.of_forall fun g => hA _)).trans (le_of_eq (by simp))
  refine (abs_sub _ _).trans ((add_le_add q (mean_bound hA _ _)).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left b a0]

/-- **Complex smoothing** of any matrix is the mean for its singular values, up to the bend. -/
lemma circular_mean_error (Q : Matrix (Fin n) (Fin n) ℂ) (hk : ∀ j, 0 < k j)
    (hF : Continuous F) (ha : 0 < a) (ht : 0 < T) {A : ℝ} (hA : ∀ r, ‖F r‖ ≤ A) :
    |smoothMean complexNoise k F Q a T - mean complexNoise k F (inverseList Q a T) T| ≤
      24*A*min 1 (matrixBend Q a T) := by
  refine frame_mean_error complexNoise Q (fun pos => ?_) ha ht hA
  obtain ⟨L, R, hl, hr, sv⟩ := exists_frame Q pos (singularValues_sq Q)
  have s : ∀ x : Fin 2 → ℝ, ∑ a, (x a : ℂ)*complexNoise.e a = ((√2)⁻¹ : ℝ)*(x 0+x 1*Complex.I) := fun x => by
    rw [Fin.sum_univ_two]; simp [complexNoise]; ring
  refine frame_mean _ hk hF hl hr sv ha ht (rotate_noise _ hl hr (c := 1/2) (by norm_num) (fun x => ?_) fun g i j => ?_)
  · refine (congrArg (‖·‖^2) (s x)).trans ?_
    change _ = 1/2*∑ a : Fin 2, x a^2
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt zero_le_two,
      Complex.sq_norm, Complex.normSq_apply, Fin.sum_univ_two]
    simp; ring
  · set z := (L*complexNoise.mat g*R) i j
    refine ⟨![√2*z.re, √2*z.im], (s _).trans ?_⟩
    have r : √2*√2 = 2 := Real.mul_self_sqrt zero_le_two
    apply Complex.ext <;> simp
    exacts [by linear_combination z.re/2*r, by linear_combination z.im/2*r]

/-- **Real smoothing** of a real matrix is the mean for its singular values, up to the bend. -/
lemma real_mean_error (Q : Matrix (Fin n) (Fin n) ℂ) (hq : realEntries Q)
    (hk : ∀ j, 0 < k j) (hF : Continuous F) (ha : 0 < a) (ht : 0 < T) {A : ℝ} (hA : ∀ r, ‖F r‖ ≤ A) :
    |smoothMean realNoise k F Q a T - mean realNoise k F (inverseList Q a T) T| ≤
      24*A*min 1 (matrixBend Q a T) := by
  refine frame_mean_error realNoise Q (fun pos => ?_) ha ht hA
  obtain ⟨L, R, hl, hr, l, r, sv⟩ := exists_real_frame hq pos
  have s : ∀ x : Fin 1 → ℝ, ∑ a, (x a : ℂ)*realNoise.e a = x 0 := fun x => by simp [realNoise]
  refine frame_mean _ hk hF hl hr sv ha ht (rotate_noise _ hl hr (c := 1) one_ne_zero (fun x => ?_) fun g i j => ?_)
  · refine (congrArg (‖·‖^2) (s x)).trans ?_
    change _ = 1*∑ a : Fin 1, x a^2
    simp
  · refine ⟨fun _ => ((L*realNoise.mat g*R) i j).re, (s _).trans (Complex.ext rfl ?_)⟩
    exact (((l.mul fun i j => by simp [realNoise, Noise.mat]).mul r) i j).symm

end SparseEdge.MicroLaw
