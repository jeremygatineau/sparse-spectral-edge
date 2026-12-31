module

public import SparseEdge.Eigen.LogDet
public import SparseEdge.Gauss.Frame
public import SparseEdge.Pencil.Traces

@[expose] public section


/-! # Norms of the inverse matrix and singular values

Let J = Δ⁻¹ and let λ_i be the eigenvalues of Δ*Δ. In the Hilbert–Schmidt norm ‖J‖² = ∑ 1/λ_i and ‖JJ*‖² =
∑ 1/λ_i² (`inv_norm`, `inv_gram`), and the operator norm is the maximum of 1/√λ_i (`inv_op`). All bounds that
the analysis of a pencil needs follow from the Cauchy–Schwarz inequality for traces: a factor J costs √‖JJ*‖
(`cost_left`, `cost_right`), the diagonal numbers `gramT` and `quartT` are the squares of ‖TJ‖ and T²‖JJ*‖
(`gramT_self`, `quartT_self`). The trace Tr(X₁X₂) of the regularized eigenvalue density is bounded below by
T²‖J²‖², if T²‖JJ*‖ is bounded (`square_le_pairTrace`). -/

open Matrix Finset
noncomputable section
namespace SparseEdge.Nearby
open Resolvent Pencil

section operator
open scoped Matrix.Norms.L2Operator
variable {n : Type} [Fintype n] [DecidableEq n]

/-- The operator norm from a singular frame. -/
lemma op_diagonal {L R : Matrix n n ℂ} (hL : L*Lᴴ = 1) (hR : Rᴴ*R = 1) {d : n → ℂ} {y : ℝ} (y0 : 0 ≤ y)
    (hd : ∀ i, ‖d i‖ ≤ y) : opNorm (R*diagonal d*L) ≤ y := by
  have u {V : Matrix n n ℂ} (hV : Vᴴ*V = 1) : ‖V‖ ≤ 1 := by
    have := l2_opNorm_conjTranspose_mul_self V
    rw [hV] at this
    have one : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
      rw [← diagonal_one, l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simp
    nlinarith [norm_nonneg V]
  have l : ‖L‖ ≤ 1 := by
    rw [← l2_opNorm_conjTranspose]; exact u (by rwa [conjTranspose_conjTranspose])
  have D : ‖(diagonal d : Matrix n n ℂ)‖ ≤ y := by
    rw [l2_opNorm_diagonal]; exact (pi_norm_le_iff_of_nonneg y0).2 hd
  calc opNorm (R*diagonal d*L) ≤ ‖R‖*‖(diagonal d : Matrix n n ℂ)‖*‖L‖ :=
        (l2_opNorm_mul _ _).trans (by gcongr; exact l2_opNorm_mul _ _)
    _ ≤ 1*y*1 := by gcongr; exact u hR
    _ = _ := by ring

lemma opNorm_smul (c : ℂ) (A : Matrix n n ℂ) : opNorm (c • A) = ‖c‖*opNorm A := norm_smul c A

end operator

open scoped Matrix.Norms.Frobenius

section general
variable {n : Type} [Fintype n] [DecidableEq n]

/-- The Cauchy–Schwarz inequality for the trace of a product. -/
lemma trace_le (A B : Matrix n n ℂ) : ‖(A*Bᴴ).trace‖ ≤ ‖A‖*‖B‖ := by
  have := pair_le A Bᴴᵀ
  rwa [frobenius_norm_transpose, frobenius_norm_conjTranspose] at this

lemma trace_self (A : Matrix n n ℂ) : (A*Aᴴ).trace = ((‖A‖^2 : ℝ) : ℂ) := by
  have h : (A*Aᴴ).trace.im = 0 := by
    have := congrArg Complex.im (trace_conjTranspose (A*Aᴴ))
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Complex.star_def, Complex.conj_im] at this
    linarith
  rw [← frobenius_norm_conjTranspose, trace_frobenius, conjTranspose_conjTranspose]
  exact Complex.ext rfl h

omit [DecidableEq n] in
lemma trace_star (A B : Matrix n n ℂ) : (B*Aᴴ).trace = star (A*Bᴴ).trace := by
  rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]

/-- The two Gram matrices of J have the same norm. -/
lemma gram_norm (J : Matrix n n ℂ) : ‖Jᴴ*J‖ = ‖J*Jᴴ‖ := by
  have : ‖Jᴴ*J‖^2 = ‖J*Jᴴ‖^2 := by
    rw [trace_frobenius, trace_frobenius]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

/-- A factor on the left costs the square root of the norm of its Gram matrix. -/
lemma cost_left (J X : Matrix n n ℂ) : ‖J*X‖^2 ≤ ‖J*Jᴴ‖*‖X‖^2 := by
  have h : (J*X*(J*X)ᴴ).trace = ((Jᴴ*J)*(X*Xᴴ)ᴴ).trace := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, trace_mul_comm]
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
  have t := trace_le (Jᴴ*J) (X*Xᴴ)
  rw [← h, trace_self, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), gram_norm] at t
  refine t.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (norm_mul_le _ _).trans_eq (by rw [frobenius_norm_conjTranspose, sq])

/-- A factor on the right. -/
lemma cost_right (J X : Matrix n n ℂ) : ‖X*J‖^2 ≤ ‖J*Jᴴ‖*‖X‖^2 := by
  have := cost_left Jᴴ Xᴴ
  rwa [← conjTranspose_mul, frobenius_norm_conjTranspose, frobenius_norm_conjTranspose, conjTranspose_conjTranspose,
    gram_norm] at this

/-! ### The numbers of a family -/

section family
variable {ι : Type} (T : ℝ) (Δ : ι → Matrix n n ℂ)

lemma gramT_self (q : ι) : gramT T Δ q q = ((T^2*‖(Δ q)⁻¹‖^2 : ℝ) : ℂ) := by
  rw [gramT, trace_self]; push_cast; ring

lemma quartT_self (q : ι) : quartT T Δ q q q q = ((T^4*‖(Δ q)⁻¹*((Δ q)⁻¹)ᴴ‖^2 : ℝ) : ℂ) := by
  have := trace_self ((Δ q)⁻¹*((Δ q)⁻¹)ᴴ)
  rw [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc] at this
  rw [quartT, this]; push_cast; ring

/-- The square of a mixed product J_q J_{q'}*. -/
lemma mixed_le (J J' : Matrix n n ℂ) : ‖J*J'ᴴ‖^2 ≤ ‖J*Jᴴ‖*‖J'*J'ᴴ‖ := by
  have h : (J*J'ᴴ*(J*J'ᴴ)ᴴ).trace = ((Jᴴ*J)*(J'ᴴ*J')ᴴ).trace := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose]
    rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
    rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
  have t := trace_le (Jᴴ*J) (J'ᴴ*J')
  rwa [← h, trace_self, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), gram_norm, gram_norm] at t

end family

/-! ### The density of the smoothed zeros -/

/-- **The density of the smoothed zeros controls J².** -/
lemma square_le_pairTrace {T B : ℝ} (hT : 0 < T) (B0 : 0 ≤ B) {Δ : Matrix n n ℂ} (h : IsUnit Δ.det)
    (hB : T^2*‖Δ⁻¹*(Δ⁻¹)ᴴ‖ ≤ B^2) : T^2*‖Δ⁻¹*Δ⁻¹‖^2 ≤ (1+B)^4*Eigen.pairTrace T Δ := by
  set J := Δ⁻¹
  set Z := K T Δᴴ*K T Δ
  have g1 : Resolvent.gram T Δᴴ*K T Δᴴ = 1 := gram_K hT _
  have g2 : K T Δ*Resolvent.gram T Δ = 1 := K_gram hT _
  have j1 : J*Δ = 1 := nonsing_inv_mul _ h
  have j2 : Δ*J = 1 := mul_nonsing_inv _ h
  have e1 : J*Resolvent.gram T Δᴴ = Δᴴ+((T^2:ℝ):ℂ) • J := by
    rw [Resolvent.gram, conjTranspose_conjTranspose, mul_add, ← Matrix.mul_assoc, j1]; simp
  have e2 : Resolvent.gram T Δ*J = Δᴴ+((T^2:ℝ):ℂ) • J := by
    rw [Resolvent.gram, add_mul, Matrix.mul_assoc, j2]; simp
  have e : J*J = (Δᴴ+((T^2:ℝ):ℂ) • J)*Z*(Δᴴ+((T^2:ℝ):ℂ) • J) := by
    calc J*J = J*(Resolvent.gram T Δᴴ*K T Δᴴ)*(K T Δ*Resolvent.gram T Δ)*J := by rw [g1, g2]; simp
      _ = (J*Resolvent.gram T Δᴴ)*(K T Δᴴ*K T Δ)*(Resolvent.gram T Δ*J) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [e1, e2]
  -- the trace is a sum of four squares
  have split (Q : Matrix n n ℂ) : K T Q = (Q*K T Q)ᴴ*(Q*K T Q)+((T^2:ℝ):ℂ) • ((K T Q)ᴴ*K T Q) := by
    rw [conjTranspose_mul, K_star, Matrix.mul_assoc, gram_split hT, mul_sub, mul_one, Matrix.mul_smul, sub_add_cancel]
  have sq (A C : Matrix n n ℂ) : ((Aᴴ*A)*(Cᴴ*C)).trace.re = ‖A*Cᴴ‖^2 := by
    rw [← frobenius_norm_conjTranspose, trace_frobenius]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
  have tr : (K T Δᴴ*K T Δ).trace.re = ‖Δᴴ*Z*Δᴴ‖^2+T^2*‖Δᴴ*Z‖^2+T^2*‖Z*Δᴴ‖^2+T^4*‖Z‖^2 := by
    have a := split Δᴴ
    have b := split Δ
    have : K T Δᴴ*K T Δ = (Δᴴ*K T Δᴴ)ᴴ*(Δᴴ*K T Δᴴ)*((Δ*K T Δ)ᴴ*(Δ*K T Δ))
        +((T^2:ℝ):ℂ) • ((Δᴴ*K T Δᴴ)ᴴ*(Δᴴ*K T Δᴴ)*((K T Δ)ᴴ*K T Δ))
        +((T^2:ℝ):ℂ) • ((K T Δᴴ)ᴴ*K T Δᴴ*((Δ*K T Δ)ᴴ*(Δ*K T Δ)))
        +((T^4:ℝ):ℂ) • ((K T Δᴴ)ᴴ*K T Δᴴ*((K T Δ)ᴴ*K T Δ)) := by
      nth_rw 1 [a]; nth_rw 1 [b]
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [show ((T^4:ℝ):ℂ) = ((T^2:ℝ):ℂ)*((T^2:ℝ):ℂ) by push_cast; ring]
      abel
    have r (x : ℝ) (A : Matrix n n ℂ) : ((x:ℂ) • A).trace.re = x*A.trace.re := by rw [trace_smul]; simp
    rw [this]
    simp only [trace_add, Complex.add_re, r, sq]
    simp only [conjTranspose_mul, K_star, Z, Matrix.mul_assoc]
  set β := √‖J*Jᴴ‖
  have Tβ : T*β ≤ B := by
    refine le_of_sq_le_sq ?_ B0
    rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]; exact hB
  have cl (X : Matrix n n ℂ) : ‖J*X‖ ≤ β*‖X‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]; exact cost_left J X
  have cr (X : Matrix n n ℂ) : ‖X*J‖ ≤ β*‖X‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]; exact cost_right J X
  set x := √((K T Δᴴ*K T Δ).trace.re)
  have x2 : x^2 = (K T Δᴴ*K T Δ).trace.re := Real.sq_sqrt (by rw [tr]; positivity)
  have n1 := sq_nonneg ‖Δᴴ*Z*Δᴴ‖
  have n2 := sq_nonneg (T*‖Δᴴ*Z‖)
  have n3 := sq_nonneg (T*‖Z*Δᴴ‖)
  have n4 := sq_nonneg (T^2*‖Z‖)
  have x0 : 0 ≤ x := Real.sqrt_nonneg _
  have b1 : ‖Δᴴ*Z*Δᴴ‖ ≤ x := le_of_sq_le_sq (by rw [x2, tr]; linarith) x0
  have b2 : T*‖Δᴴ*Z‖ ≤ x := le_of_sq_le_sq (by rw [x2, tr]; linarith) x0
  have b3 : T*‖Z*Δᴴ‖ ≤ x := le_of_sq_le_sq (by rw [x2, tr]; linarith) x0
  have b4 : T^2*‖Z‖ ≤ x := le_of_sq_le_sq (by rw [x2, tr]; linarith) x0
  have ns (r : ℝ) (r0 : 0 ≤ r) (A : Matrix n n ℂ) : ‖(r:ℂ) • A‖ = r*‖A‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg r0]
  have bound : ‖J*J‖ ≤ (1+B)^2*x := by
    have e' : J*J = Δᴴ*Z*Δᴴ+((T^2:ℝ):ℂ) • (Δᴴ*Z*J)+((T^2:ℝ):ℂ) • (J*(Z*Δᴴ))+
        ((T^2:ℝ):ℂ) • ((T^2:ℝ):ℂ) • (J*(Z*J)) := by
      rw [e]; simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]; abel
    have c2 : T^2*‖Δᴴ*Z*J‖ ≤ B*x := by
      calc _ ≤ T^2*(β*‖Δᴴ*Z‖) := by gcongr; exact cr _
        _ = (T*β)*(T*‖Δᴴ*Z‖) := by ring
        _ ≤ _ := by gcongr
    have c3 : T^2*‖J*(Z*Δᴴ)‖ ≤ B*x := by
      calc _ ≤ T^2*(β*‖Z*Δᴴ‖) := by gcongr; exact cl _
        _ = (T*β)*(T*‖Z*Δᴴ‖) := by ring
        _ ≤ _ := by gcongr
    have c4 : T^2*(T^2*‖J*(Z*J)‖) ≤ B^2*x := by
      calc _ ≤ T^2*(T^2*(β*(β*‖Z‖))) := by gcongr; exact (cl _).trans (by gcongr; exact cr _)
        _ = (T*β)^2*(T^2*‖Z‖) := by ring
        _ ≤ _ := by gcongr
    rw [e']
    refine (norm_add_le _ _).trans ((add_le_add_left ((norm_add_le _ _).trans
      (add_le_add_left (norm_add_le _ _) _)) _).trans ?_)
    rw [ns _ (sq_nonneg T), ns _ (sq_nonneg T), ns _ (sq_nonneg T), ns _ (sq_nonneg T)]
    linarith
  calc T^2*‖J*J‖^2 ≤ T^2*((1+B)^2*x)^2 := by gcongr
    _ = _ := by rw [mul_pow, x2, Eigen.pairTrace]; ring

/-- Unitary factors do not change the norm. -/
lemma unitary_norm {L R : Matrix n n ℂ} (hL : L*Lᴴ = 1) (hR : Rᴴ*R = 1) (X : Matrix n n ℂ) : ‖R*X*L‖ = ‖X‖ := by
  have : ‖R*X*L‖^2 = ‖X‖^2 := by
    rw [trace_frobenius, trace_frobenius]
    congr 1
    calc ((R*X*L)ᴴ*(R*X*L)).trace = (Lᴴ*(Xᴴ*(Rᴴ*R)*X*L)).trace := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = (Xᴴ*X*(L*Lᴴ)).trace := by rw [trace_mul_comm, hR]; simp only [Matrix.mul_assoc, Matrix.mul_one]
      _ = _ := by rw [hL, Matrix.mul_one]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

lemma diagonal_sq (d : n → ℂ) : ‖(diagonal d : Matrix n n ℂ)‖^2 = ∑ i, ‖d i‖^2 := by
  rw [frobenius_sq]
  exact sum_congr rfl fun i _ => (sum_eq_single i (fun j _ h => by simp [diagonal_apply_ne' _ h]) (by simp)).trans
    (by simp)

end general

/-! ### The singular values -/

section list
variable {n : ℕ} {Δ : Matrix (Fin n) (Fin n) ℂ}

local notation "σ²" => IsHermitian.eigenvalues (isHermitian_conjTranspose_mul_self Δ)

lemma eigen_pos (h : Δ.det ≠ 0) (i : Fin n) : 0 < σ² i := by
  have e := (isHermitian_conjTranspose_mul_self Δ).det_eq_prod_eigenvalues
  rw [Matrix.det_mul, Matrix.det_conjTranspose] at e
  refine (eigenvalues_conjTranspose_mul_self_nonneg Δ i).lt_of_ne' fun c => ?_
  have : ∏ i, ((σ² i : ℝ) : ℂ) = 0 := prod_eq_zero (mem_univ i) (by rw [c]; simp)
  exact mul_ne_zero (star_ne_zero.2 h) h (e.trans this)

/-- A singular frame of the inverse. -/
lemma inv_frame (h : Δ.det ≠ 0) : ∃ L R : Matrix (Fin n) (Fin n) ℂ, Lᴴ*L = 1 ∧ L*Lᴴ = 1 ∧ Rᴴ*R = 1 ∧ R*Rᴴ = 1 ∧
    Δ⁻¹ = R*diagonal (fun i => ((√(σ² i))⁻¹ : ℂ))*L := by
  have p := eigen_pos h
  obtain ⟨L, R, hL, hR, e⟩ := MicroLaw.exists_frame Δ (s := fun i => √(σ² i)) (fun i => Real.sqrt_pos.2 (p i))
    fun i => Real.sq_sqrt (p i).le
  have hL' := mul_eq_one_comm.1 hL
  have hR' := mul_eq_one_comm.1 hR
  refine ⟨L, R, hL, hL', hR', hR, inv_eq_left_inv ?_⟩
  have e' : Δ = Lᴴ*diagonal (fun i => ((√(σ² i) : ℝ) : ℂ))*Rᴴ := by
    calc Δ = (Lᴴ*L)*Δ*(R*Rᴴ) := by rw [hL, hR]; simp
      _ = Lᴴ*(L*Δ*R)*Rᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [e]; rfl
  calc _ = R*diagonal (fun i => ((√(σ² i))⁻¹ : ℂ))*L*(Lᴴ*diagonal (fun i => ((√(σ² i) : ℝ) : ℂ))*Rᴴ) :=
        congrArg (R*diagonal (fun i => ((√(σ² i))⁻¹ : ℂ))*L*·) e'
    _ = R*diagonal (fun i => ((√(σ² i))⁻¹ : ℂ))*(L*Lᴴ)*diagonal (fun i => ((√(σ² i) : ℝ) : ℂ))*Rᴴ := by
        simp only [Matrix.mul_assoc]
    _ = R*(diagonal (fun i => ((√(σ² i))⁻¹ : ℂ))*diagonal (fun i => ((√(σ² i) : ℝ) : ℂ)))*Rᴴ := by
        rw [hL']; simp only [Matrix.mul_assoc, Matrix.one_mul]
    _ = 1 := by
        rw [diagonal_mul_diagonal, show (fun i => ((√(σ² i))⁻¹ : ℂ)*((√(σ² i) : ℝ) : ℂ)) = fun _ => 1 from
          funext fun i => inv_mul_cancel₀ (by exact_mod_cast (Real.sqrt_pos.2 (p i)).ne'), diagonal_one,
          Matrix.mul_one, hR]

lemma root_sq (h : Δ.det ≠ 0) (i : Fin n) : ‖((√(σ² i))⁻¹ : ℂ)‖^2 = (σ² i)⁻¹ := by
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (eigen_pos h i).le]

/-- The Hilbert–Schmidt norm of the inverse. -/
theorem inv_norm (h : Δ.det ≠ 0) : ‖Δ⁻¹‖^2 = ∑ i, (σ² i)⁻¹ := by
  obtain ⟨L, R, -, hL, hR, -, e⟩ := inv_frame h
  rw [e, unitary_norm hL hR, diagonal_sq]
  exact sum_congr rfl fun i _ => root_sq h i

/-- The Hilbert–Schmidt norm of JJ*. -/
theorem inv_gram (h : Δ.det ≠ 0) : ‖Δ⁻¹*(Δ⁻¹)ᴴ‖^2 = ∑ i, (σ² i)⁻¹^2 := by
  obtain ⟨L, R, -, hL, hR, -, e⟩ := inv_frame h
  have : Δ⁻¹*(Δ⁻¹)ᴴ = R*diagonal (fun i => ((√(σ² i))⁻¹ : ℂ)*star ((√(σ² i))⁻¹ : ℂ))*Rᴴ := by
    rw [e]
    calc _ = R*diagonal (fun i => ((√(σ² i))⁻¹ : ℂ))*(L*Lᴴ)*(diagonal (fun i => ((√(σ² i))⁻¹ : ℂ)))ᴴ*Rᴴ := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hL, Matrix.mul_one, diagonal_conjTranspose, Matrix.mul_assoc R, diagonal_mul_diagonal]; rfl
  rw [this, unitary_norm (by rwa [conjTranspose_conjTranspose]) hR, diagonal_sq]
  exact sum_congr rfl fun i _ => by rw [norm_mul, norm_star, ← sq, root_sq h]

/-- The operator norm of the inverse. -/
theorem inv_op (h : Δ.det ≠ 0) {x : ℝ} (x0 : 0 ≤ x) (hx : ∀ i, (σ² i)⁻¹ ≤ x) : opNorm Δ⁻¹^2 ≤ x := by
  obtain ⟨L, R, -, hL, hR, -, e⟩ := inv_frame h
  have t : opNorm Δ⁻¹ ≤ √x := by
    rw [e]
    exact op_diagonal hL hR (Real.sqrt_nonneg _) fun i => Real.le_sqrt_of_sq_le ((root_sq h i).trans_le (hx i))
  exact (pow_le_pow_left₀ (opNorm_nonneg _) t 2).trans_eq (Real.sq_sqrt x0)

end list

end SparseEdge.Nearby
