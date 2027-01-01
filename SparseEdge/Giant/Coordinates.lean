module

public import SparseEdge.Giant.Part
public import SparseEdge.Giant.Surplus

@[expose] public section


/-! # Small singular values of a block, for all shifts at once

`SmallOn J M a k` says that the block M[J,J] has at least k singular values which are at most a. Let R ∪ K be a partition
of J such that M[R,K] = 0. Then

* M[J,J] has at least as many such singular values as M[K,K] (`SmallOn.extend`),
* if ‖u‖ ≤ σ‖M[R,R]u‖ and ‖M‖ ≤ β, then M[K,K] has at least as many singular values below 2(1+βσ)a as M[J,J] has below a,
  provided that 2σa ≤ 1 (`SmallOn.restrict`): for an approximate null vector v of M[J,J] the part v_R is small, so v_K is
  an approximate null vector of M[K,K].

No inverse occurs, so all this holds also for singular matrices. -/
open Finset Matrix Module
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace SparseEdge.Giant
open SingularValues
variable {n : ℕ} {J K R : Finset (Fin n)} {M : Matrix (Fin n) (Fin n) ℂ} {a σ β : ℝ} {k : ℕ}

/-- The adjoint has the same singular values. -/
lemma singularValues_adj (Q : Matrix (Fin n) (Fin n) ℂ) : singularValues Qᴴ = singularValues Q := by
  funext j
  have : gramEigenvalues Qᴴ = gramEigenvalues Q := by
    unfold gramEigenvalues
    funext j
    refine congrFun ((IsHermitian.eigenvalues_eq_eigenvalues_iff _ _).2 ?_) j
    rw [conjTranspose_conjTranspose]; exact charpoly_mul_comm _ _
  rw [singularValues, singularValues, this]

lemma small_adjoint (ha : 0 ≤ a) : Small (lift Mᴴ) a k ↔ Small (lift M) a k := by
  rw [lift, lift, small_iff _ ha, small_iff _ ha, count, count, singularValues_adj]

/-- The block M[J,J] has at least k singular values which are at most a. -/
def SmallOn (J : Finset (Fin n)) (M : Matrix (Fin n) (Fin n) ℂ) (a : ℝ) (k : ℕ) : Prop :=
  ∃ V : Submodule ℂ (EuclideanSpace ℂ (Fin n)), k ≤ finrank ℂ V ∧ ∀ v ∈ V, lift (ind J) v = v ∧ ‖lift (ind J*M) v‖ ≤ a*‖v‖

lemma lift_ind (J : Finset (Fin n)) (v : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    lift (ind J) v i = if i ∈ J then v i else 0 := by
  simp [lift, ind, toLpLin_apply, mulVec_diagonal]

lemma lift_ind_mul (J : Finset (Fin n)) (M : Matrix (Fin n) (Fin n) ℂ) (v : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    lift (ind J*M) v i = if i ∈ J then lift M v i else 0 := by rw [lift_mul, lift_ind]

lemma ind_idem (v : EuclideanSpace ℂ (Fin n)) : lift (ind J) (lift (ind J) v) = lift (ind J) v := by
  rw [← lift_mul, ind_mul_ind]

/-- The two parts of a vector are orthogonal. -/
lemma ind_pyth (J : Finset (Fin n)) (v : EuclideanSpace ℂ (Fin n)) :
    ‖v‖^2 = ‖lift (ind J) v‖^2+‖lift (ind Jᶜ) v‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq, ← sum_add_distrib, lift_ind]
  exact sum_congr rfl fun i _ => by by_cases h : i ∈ J <;> simp [h]

lemma smallOn_univ : SmallOn univ M a k ↔ Small (lift M) a k := by
  have : ind (univ : Finset (Fin n)) = 1 := by simp [ind]
  unfold SmallOn Small
  simp only [this, Matrix.one_mul]
  exact exists_congr fun V => and_congr Iff.rfl (forall₂_congr fun v _ => by simp [lift])

/-- An injective image of the subspace. -/
lemma finrank_image {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] {V : Submodule ℂ E} (π : E →ₗ[ℂ] F) (h : ∀ v ∈ V, π v = 0 → v = 0) :
    finrank ℂ (V.map π) = finrank ℂ V := by
  have inj : Function.Injective (π.domRestrict V) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun v hv => Subtype.ext (h v v.2 hv)
  rw [← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj inj]

/-- **The adjoint of a block.** Complete the block by a large multiple of the identity. -/
theorem SmallOn.adj (h : SmallOn J M a k) (ha : 0 ≤ a) : SmallOn J Mᴴ a k := by
  let N := ind J*M*ind J+(((a+1:ℝ)) : ℂ) • ind Jᶜ
  have eN : Nᴴ = ind J*Mᴴ*ind J+(((a+1:ℝ)) : ℂ) • ind Jᶜ := by
    simp only [N, conjTranspose_add, conjTranspose_mul, conjTranspose_smul, ind_conj, Matrix.mul_assoc]
    congr 2
    exact Complex.conj_ofReal _
  have app (Q : Matrix (Fin n) (Fin n) ℂ) (v) :
      lift (ind J*Q*ind J+(((a+1:ℝ)) : ℂ) • ind Jᶜ) v = lift (ind J*Q) (lift (ind J) v)+((a+1:ℝ):ℂ) • lift (ind Jᶜ) v := by
    rw [← lift_mul]; simp only [lift, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  have small : Small (lift N) a k := by
    obtain ⟨V, hk, hV⟩ := h
    refine ⟨V, hk, fun v hv => ?_⟩
    have z : lift (ind Jᶜ) v = 0 := by
      have := ind_pyth J v
      rw [(hV v hv).1] at this
      exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (by linarith))
    rw [app, z, smul_zero, add_zero, (hV v hv).1]; exact (hV v hv).2
  obtain ⟨V, hk, hV⟩ := (small_adjoint ha).2 small
  -- the part of v outside J is small
  have key (v) (hv : v ∈ V) : ‖lift (ind J*Mᴴ) (lift (ind J) v)‖^2+(a+1)^2*‖lift (ind Jᶜ) v‖^2 ≤ a^2*‖v‖^2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hV v hv) 2
    rw [eN, app, mul_pow, ind_pyth J] at h1
    have e1 : lift (ind J) (lift (ind J*Mᴴ) (lift (ind J) v)+((a+1:ℝ):ℂ) • lift (ind Jᶜ) v) =
        lift (ind J*Mᴴ) (lift (ind J) v) := by
      ext i; by_cases h : i ∈ J <;> simp [lift_ind, h]
    have e2 : lift (ind Jᶜ) (lift (ind J*Mᴴ) (lift (ind J) v)+((a+1:ℝ):ℂ) • lift (ind Jᶜ) v) =
        ((a+1:ℝ):ℂ) • lift (ind Jᶜ) v := by
      ext i; by_cases h : i ∈ J <;> simp [lift_ind, h]
    rwa [e1, e2, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow] at h1
  refine ⟨V.map (lift (ind J)), hk.trans_eq (finrank_image _ ?_).symm, ?_⟩
  · intro v hv z
    have h1 := key v hv
    have h2 := ind_pyth J v
    rw [z, map_zero, norm_zero] at h1
    rw [z, norm_zero] at h2
    have : ‖v‖^2 = 0 := by nlinarith [sq_nonneg ‖v‖]
    exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 this)
  · rintro _ ⟨v, hv, rfl⟩
    refine ⟨ind_idem v, le_of_sq_le_sq ?_ (by positivity)⟩
    have h1 := key v hv
    have h2 := ind_pyth J v
    rw [mul_pow]
    nlinarith [sq_nonneg ‖lift (ind Jᶜ) v‖, mul_nonneg ha (sq_nonneg ‖lift (ind Jᶜ) v‖)]

lemma smallOn_adj (ha : 0 ≤ a) : SmallOn J Mᴴ a k ↔ SmallOn J M a k :=
  ⟨fun h => by simpa using h.adj ha, fun h => h.adj ha⟩

/-- **From a block to a larger one.** -/
theorem SmallOn.extend (h : SmallOn K M a k) (sub : K ⊆ J) (z : ∀ i ∈ J \ K, ∀ j ∈ K, M i j = 0) : SmallOn J M a k := by
  obtain ⟨V, hk, hV⟩ := h
  refine ⟨V, hk, fun v hv => ?_⟩
  obtain ⟨e, le⟩ := hV v hv
  have off {i} (hi : i ∉ K) : v i = 0 := by rw [← e, lift_ind]; simp [hi]
  constructor
  · ext i; rw [lift_ind]; split_ifs with hi
    · rfl
    · exact (off fun h => hi (sub h)).symm
  · convert le using 2
    ext i; rw [lift_ind_mul, lift_ind_mul]
    by_cases hK : i ∈ K
    · simp [hK, sub hK]
    by_cases hJ : i ∈ J
    · simp only [hJ, hK, ite_true, ite_false]
      change ∑ j, M i j*v j = 0
      refine sum_eq_zero fun j _ => ?_
      by_cases hj : j ∈ K
      · rw [z i (mem_sdiff.2 ⟨hJ, hK⟩) j hj, zero_mul]
      · rw [off hj, mul_zero]
    · simp [hJ, hK]

/-- **From a block to a smaller one.** -/
theorem SmallOn.restrict (h : SmallOn J M a k) (sub : K ⊆ J) (z : ∀ i ∈ J \ K, ∀ j ∈ K, M i j = 0) (ha : 0 ≤ a)
    (σ0 : 0 ≤ σ) (inv : ∀ u, lift (ind (J \ K)) u = u → ‖u‖ ≤ σ*‖lift (ind (J \ K)*M) u‖) (β0 : 0 ≤ β)
    (hβ : ∀ u, ‖lift M u‖ ≤ β*‖u‖) (small : 2*σ*a ≤ 1) : SmallOn K M (2*(1+β*σ)*a) k := by
  obtain ⟨V, hk, hV⟩ := h
  let R := J \ K
  have split (v) (hv : v ∈ V) : v = lift (ind K) v+lift (ind R) v := by
    conv_lhs => rw [← (hV v hv).1]
    ext i
    change lift (ind J) v i = lift (ind K) v i+lift (ind R) v i
    rw [lift_ind, lift_ind, lift_ind]
    by_cases hK : i ∈ K
    · simp [hK, sub hK, R]
    · simp [hK, R]
  have sm (S : Finset (Fin n)) (hS : S ⊆ J) (v) (hv : v ∈ V) : ‖lift (ind S*M) v‖ ≤ a*‖v‖ := by
    refine le_trans (le_of_sq_le_sq ?_ (norm_nonneg _)) (hV v hv).2
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine sum_le_sum fun i _ => ?_
    rw [lift_ind_mul, lift_ind_mul]
    by_cases h1 : i ∈ S
    · simp [h1, hS h1]
    · simp only [h1, ite_false, norm_zero]; rw [zero_pow two_ne_zero]; exact sq_nonneg _
  have partR (v) (hv : v ∈ V) : ‖lift (ind R) v‖ ≤ σ*(a*‖v‖) := by
    refine (inv _ (ind_idem v)).trans (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (sm R sdiff_subset v hv)) σ0)
    congr 1
    conv_rhs => rw [split v hv, map_add]
    have : lift (ind R*M) (lift (ind K) v) = 0 := by
      ext i; rw [lift_ind_mul]
      split_ifs with hi
      · change ∑ j, M i j*lift (ind K) v j = 0
        refine sum_eq_zero fun j _ => ?_
        rw [lift_ind]; split_ifs with hj
        · rw [z i hi j hj, zero_mul]
        · rw [mul_zero]
      · rfl
    rw [this, zero_add]
  have partK (v) (hv : v ∈ V) : ‖v‖ ≤ 2*‖lift (ind K) v‖ := by
    have h1 := norm_add_le (lift (ind K) v) (lift (ind R) v)
    rw [← split v hv] at h1
    have h2 := partR v hv
    have h3 := mul_le_mul_of_nonneg_right small (norm_nonneg v)
    linarith
  refine ⟨V.map (lift (ind K)), hk.trans_eq (finrank_image _ ?_).symm, ?_⟩
  · intro v hv h0
    have := partK v hv
    rw [h0, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.1 this
  · rintro _ ⟨v, hv, rfl⟩
    refine ⟨ind_idem v, ?_⟩
    have e : lift (ind K*M) (lift (ind K) v) = lift (ind K*M) v-lift (ind K*M) (lift (ind R) v) := by
      conv_rhs => rw [split v hv, map_add]
      rw [map_add, map_add]
      have : lift (ind R) (lift (ind K) v) = 0 := by
        rw [← lift_mul, ind_disjoint sdiff_disjoint]; simp
      rw [this, map_zero, zero_add, ind_idem, add_sub_cancel_right]
    rw [e]
    have h1 := sm K sub v hv
    have h2 : ‖lift (ind K*M) (lift (ind R) v)‖ ≤ β*(σ*(a*‖v‖)) := by
      rw [lift_mul]
      exact (ind_norm K _).trans ((hβ _).trans (mul_le_mul_of_nonneg_left (partR v hv) β0))
    have h3 : a*‖v‖ ≤ a*(2*‖lift (ind K) v‖) := mul_le_mul_of_nonneg_left (partK v hv) ha
    calc _ ≤ a*‖v‖+β*(σ*(a*‖v‖)) := (norm_sub_le _ _).trans (add_le_add h1 h2)
      _ = (1+β*σ)*(a*‖v‖) := by ring
      _ ≤ (1+β*σ)*(a*(2*‖lift (ind K) v‖)) := by gcongr
      _ = _ := by ring

/-! ### The block as a matrix of size |H| -/
section incl
variable (H : Finset (Fin n))

lemma lin_mul {a b c : ℕ} (U : Matrix (Fin a) (Fin b) ℂ) (V : Matrix (Fin b) (Fin c) ℂ) (v) :
    toEuclideanLin (U*V) v = toEuclideanLin U (toEuclideanLin V v) := WithLp.ofLp_injective _ (by simp [mulVec_mulVec])

lemma incl_norm (v : EuclideanSpace ℂ (Fin #H)) : ‖toEuclideanLin (incl H) v‖ = ‖v‖ := by
  have : ⟪toEuclideanLin (incl H) v, toEuclideanLin (incl H) v⟫_ℂ = ⟪v, v⟫_ℂ := by
    rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint, ← lin_mul, incl_isometry]
    congr 1; exact WithLp.ofLp_injective _ (by simp)
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ), this, inner_self_eq_norm_sq]

lemma incl_image (v : EuclideanSpace ℂ (Fin #H)) :
    lift (ind H) (toEuclideanLin (incl H) v) = toEuclideanLin (incl H) v := by
  rw [lift, ← lin_mul, ← incl_ind, Matrix.mul_assoc, incl_isometry, Matrix.mul_one]

lemma incl_block (v : EuclideanSpace ℂ (Fin #H)) :
    ‖toEuclideanLin ((incl H)ᴴ*M*incl H) v‖ = ‖lift (ind H*M) (toEuclideanLin (incl H) v)‖ := by
  rw [← incl_norm H, ← lin_mul, lift, ← lin_mul, ← incl_ind]; simp only [Matrix.mul_assoc]

lemma incl_apply (v : EuclideanSpace ℂ (Fin #H)) (j : Fin #H) :
    toEuclideanLin (incl H) v (H.orderEmbOfFin rfl j) = v j := by
  simp [toLpLin_apply, mulVec, dotProduct, incl, (H.orderEmbOfFin rfl).injective.eq_iff]

end incl

/-- The small singular values of the block. -/
theorem smallOn_part {H : Finset (Fin n)} {d : ℝ} {z : ℂ} {A : Sample n} (ha : 0 ≤ a) :
    SmallOn H (shifted d z A) a k ↔ k ≤ count (shifted d z (part A H)) a := by
  rw [← small_iff _ ha, ← part_shifted]
  constructor
  · rintro ⟨V, hk, hV⟩
    have back (v) (hv : v ∈ V) : toEuclideanLin (incl H) (toEuclideanLin (incl H)ᴴ v) = v := by
      rw [← lin_mul, incl_ind]; exact (hV v hv).1
    refine ⟨V.map (toEuclideanLin (incl H)ᴴ), hk.trans_eq (finrank_image _ ?_).symm, ?_⟩
    · intro v hv h; rw [← back v hv, h, map_zero]
    · rintro _ ⟨v, hv, rfl⟩
      have := (hV v hv).2
      rw [incl_block, ← incl_norm H (toEuclideanLin (incl H)ᴴ v), back v hv]; exact this
  · rintro ⟨V, hk, hV⟩
    refine ⟨V.map (toEuclideanLin (incl H)), hk.trans_eq (finrank_image _ ?_).symm, ?_⟩
    · intro v _ h
      have := incl_norm H v
      rw [h, norm_zero] at this
      exact norm_eq_zero.1 this.symm
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨incl_image H v, by rw [incl_norm, ← incl_block]; exact hV v hv⟩

/-! ### Lower bounds for a block -/
section lower
variable {N : Matrix (Fin n) (Fin n) ℂ} {s : ℝ}

/-- The block of N as a map of the vectors supported on R. -/
def corner (N : Matrix (Fin n) (Fin n) ℂ) (R : Finset (Fin n)) :
    LinearMap.eqLocus (lift (ind R)) LinearMap.id →ₗ[ℂ] LinearMap.eqLocus (lift (ind R)) LinearMap.id :=
  ((lift (ind R*N)).comp (Submodule.subtype _)).codRestrict _ fun u => by
    rw [LinearMap.mem_eqLocus, LinearMap.comp_apply, lift_mul, ind_idem]; rfl

lemma corner_onto (h : ∀ u, lift (ind R) u = u → ‖u‖ ≤ s*‖lift (ind R*N) u‖) {f : EuclideanSpace ℂ (Fin n)}
    (hf : lift (ind R) f = f) : ∃ u, lift (ind R) u = u ∧ lift (ind R*N) u = f := by
  have inj : Function.Injective (corner N R) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have := h u u.2
    rw [show lift (ind R*N) (u : EuclideanSpace ℂ (Fin n)) = 0 from congrArg Subtype.val hu, norm_zero, mul_zero] at this
    exact Subtype.ext (norm_le_zero_iff.1 this)
  obtain ⟨u, hu⟩ := LinearMap.injective_iff_surjective.1 inj ⟨f, hf⟩
  exact ⟨u, u.2, congrArg Subtype.val hu⟩

/-- **A lower bound for a block passes to the adjoint.** -/
lemma apriori_adj (h : ∀ u, lift (ind R) u = u → ‖u‖ ≤ s*‖lift (ind R*N) u‖) :
    ∀ u, lift (ind R) u = u → ‖u‖ ≤ s*‖lift (ind R*Nᴴ) u‖ := by
  intro u hu
  obtain ⟨x, hx, hxu⟩ := corner_onto h hu
  have a := h x hx
  rw [hxu] at a
  rcases eq_or_ne u 0 with rfl | u0
  · rw [norm_zero, map_zero, norm_zero, mul_zero]
  have b : ‖u‖^2 ≤ ‖x‖*‖lift (ind R*Nᴴ) u‖ := by
    have e : ⟪x, lift (ind R*Nᴴ) u⟫_ℂ = ⟪u, u⟫_ℂ := by
      rw [lift_mul, ← lift_adj, ind_conj, hx, ← lift_adj, conjTranspose_conjTranspose]
      nth_rw 1 [← hu]
      rw [← lift_adj, ind_conj, ← lift_mul, hxu]
    have := norm_inner_le_norm (𝕜 := ℂ) x (lift (ind R*Nᴴ) u)
    rwa [e, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at this
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.2 u0)
  calc _ = ‖u‖^2 := (sq _).symm
    _ ≤ _ := b
    _ ≤ s*‖u‖*‖lift (ind R*Nᴴ) u‖ := by gcongr
    _ = _ := by ring

end lower

end SparseEdge.Giant
