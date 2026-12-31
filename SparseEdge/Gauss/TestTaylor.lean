module

public import SparseEdge.Gauss.CountTaylor
public import SparseEdge.Gauss.Expand
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section


/-! # Second-order terms of a test of the counts

`test_matrix` expands the test in the matrix to second order: the first-order term is F'(`slope` X), the second one is
the bilinear form `quadForm`. `coef_two` gives the coefficient of β² in the expansion in one added weight. It is the
second derivative of F along the curve t ↦ r + `incs` (tv). -/
open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
open scoped Matrix.Norms.Frobenius ContDiff Nat
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.MicroLaw
open Resolvent

universe u₁
variable {n : Type u₁} {m J : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype J] [DecidableEq J] {N : Noise} {η : J → ℝ} {F : (J → ℝ) → ℝ}

/-- Half of the second derivative of F. -/
def hess (F : (J → ℝ) → ℝ) (r : J → ℝ) : (J → ℝ) →ₗ[ℝ] (J → ℝ) →ₗ[ℝ] ℝ :=
  (1/2:ℝ) • (ContinuousLinearMap.coeLM ℝ).comp (fderiv ℝ (fderiv ℝ F) r).toLinearMap

/-- The values of `hess`. -/
lemma hess_apply (r a b : J → ℝ) : hess F r a b = 1/2*fderiv ℝ (fderiv ℝ F) r a b := rfl

/-- The derivative of a smooth function with compact support is bounded. -/
lemma fderiv_bound {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → G} (hF : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖fderiv ℝ f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hF.continuous_fderiv (by simp)).bounded_above_of_compact_support (hs.fderiv (𝕜 := ℝ))
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

/-- A bound of `hess` by the second derivative. -/
lemma hess_bound {L : ℝ} (r : J → ℝ) (hB : ‖fderiv ℝ (fderiv ℝ F) r‖ ≤ L) (a b : J → ℝ) :
    |hess F r a b| ≤ L*‖a‖*‖b‖ := by
  have t := (fderiv ℝ (fderiv ℝ F) r).le_opNorm₂ a b
  rw [Real.norm_eq_abs] at t
  have t' : ‖fderiv ℝ (fderiv ℝ F) r‖*‖a‖*‖b‖ ≤ L*‖a‖*‖b‖ := by gcongr
  rw [hess_apply, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  linarith [abs_nonneg (fderiv ℝ (fderiv ℝ F) r a b)]

/-- Taylor's theorem of second order. -/
lemma taylor_two (hF : ContDiff ℝ ∞ F) {C : ℝ} (hC : ∀ x, ‖iteratedFDeriv ℝ 3 F x‖ ≤ C) (r d : J → ℝ) :
    |F (r+d)-F r-fderiv ℝ F r d-hess F r d d| ≤ C*‖d‖^3 := by
  have t := taylor_line hF 2 hC r d
  have e : ∑ i ∈ range (2+1), term F i r d = F r+fderiv ℝ F r d+hess F r d d := by
    rw [sum_range_succ, sum_range_succ, sum_range_succ, range_zero, sum_empty, zero_add, hess_apply]
    simp [term, iteratedFDeriv_two_apply]
  rw [e] at t
  convert t using 2
  ring

/-- The difference of a quadratic form at two points. -/
lemma form_split (B : (J → ℝ) →ₗ[ℝ] (J → ℝ) →ₗ[ℝ] ℝ) {L : ℝ} (hB : ∀ a b, |B a b| ≤ L*‖a‖*‖b‖) (d l : J → ℝ) :
    |B d d-B l l| ≤ L*(‖d-l‖*(‖d‖+‖l‖)) := by
  have e : B d d-B l l = B (d-l) d+B l (d-l) := by
    simp only [map_sub, LinearMap.sub_apply]; ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (hB _ _) (hB _ _)).trans (le_of_eq ?_))
  ring

/-- **Taylor's theorem with approximate arguments.** The increment d is l to first and l+q to second order. -/
lemma chain_bounds (hF : ContDiff ℝ ∞ F) (hs : HasCompactSupport F) : ∃ L : ℝ, 0 ≤ L ∧ ∀ r d l q,
    |fderiv ℝ F r l| ≤ L*‖l‖ ∧ |hess F r l l+fderiv ℝ F r q| ≤ L*(‖l‖^2+‖q‖) ∧
    |F (r+d)-F r-fderiv ℝ F r l| ≤ L*(‖d‖^2+‖d-l‖) ∧
    |F (r+d)-F r-fderiv ℝ F r l-(hess F r l l+fderiv ℝ F r q)|
      ≤ L*(‖d‖^3+‖d-l‖*(‖d‖+‖l‖)+‖d-l-q‖) := by
  obtain ⟨A, A0, hA⟩ := fderiv_bound hF hs
  obtain ⟨B, B0, hB⟩ := fderiv_bound (hF.fderiv_right (m := ∞) (by simp)) (hs.fderiv (𝕜 := ℝ))
  obtain ⟨C₂, C20, h2⟩ := iter_bound hF hs 2
  obtain ⟨C₃, C30, h3⟩ := iter_bound hF hs 3
  have op : ∀ r a, |fderiv ℝ F r a| ≤ A*‖a‖ := fun r a => ((fderiv ℝ F r).le_opNorm a).trans (by gcongr; exact hA r)
  refine ⟨A+B+C₂+C₃, by positivity, fun r d l q => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact (op r l).trans (by gcongr; linarith)
  · refine (abs_add_le _ _).trans ((add_le_add (hess_bound r (hB r) l l) (op r q)).trans ?_)
    termwise
  · have t := taylor_line hF 1 h2 r d
    have e : ∑ i ∈ range (1+1), term F i r d = F r+fderiv ℝ F r d := by simp [sum_range_succ, term]
    rw [e] at t
    rw [show F (r+d)-F r-fderiv ℝ F r l = (F (r+d)-(F r+fderiv ℝ F r d))+fderiv ℝ F r (d-l) by rw [map_sub]; ring]
    exact (abs_add_le _ _).trans ((add_le_add t (op r _)).trans (by termwise))
  · rw [show F (r+d)-F r-fderiv ℝ F r l-(hess F r l l+fderiv ℝ F r q) = (F (r+d)-F r-fderiv ℝ F r d-hess F r d d)
      +(hess F r d d-hess F r l l)+fderiv ℝ F r (d-l-q) by rw [map_sub, map_sub]; ring]
    refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add (taylor_two hF h3 r d)
      (form_split _ (hess_bound r (hB r)) d l)) (op r _)).trans ?_)
    termwise

/-- The first-order term of the counts. -/
def slope (η : J → ℝ) (Q : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℝ] J → ℝ := LinearMap.pi fun j => d₁L (η j) Q

/-- The quadratic term of the test as a function of the matrix. -/
def quadForm (η : J → ℝ) (F : (J → ℝ) → ℝ) (Q : Matrix n n ℂ) :
    Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ →ₗ[ℝ] ℝ :=
  (hess F (regs η Q)).compl₁₂ (slope η Q) (slope η Q)
    +∑ j, (fderiv ℝ F (regs η Q) (Pi.single j 1)) • d₂L (η j) Q

/-- The derivative as a sum over the coordinates. -/
lemma fderiv_sum (r a : J → ℝ) : fderiv ℝ F r a = ∑ j, fderiv ℝ F r (Pi.single j 1)*a j := by
  conv_lhs => rw [← Finset.univ_sum_single a]
  rw [map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_comm, ← smul_eq_mul, ← map_smul]; congr 1; ext i; simp [Pi.single_apply]

/-- The values of `quadForm`. -/
lemma quadForm_apply (Q X Y : Matrix n n ℂ) : quadForm η F Q X Y
    = hess F (regs η Q) (slope η Q X) (slope η Q Y)+fderiv ℝ F (regs η Q) (fun j => d₂ (η j) Q X Y) := by
  rw [fderiv_sum]
  simp only [quadForm, LinearMap.add_apply, LinearMap.compl₁₂_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]
  rfl

/-- The second-order expansion of the test in the matrix. The constant may depend on n. -/
lemma test_matrix (he : ∀ j, 0 < η j) (hF : ContDiff ℝ ∞ F) (hs : HasCompactSupport F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q X : Matrix n n ℂ,
      |fderiv ℝ F (regs η Q) (slope η Q X)| ≤ C*‖X‖ ∧ |quadForm η F Q X X| ≤ C*‖X‖^2 ∧
      |F (regs η (Q+X))-F (regs η Q)-fderiv ℝ F (regs η Q) (slope η Q X)-quadForm η F Q X X| ≤ C*‖X‖^3 := by
  obtain ⟨L, L0, hL⟩ := chain_bounds hF hs
  choose c c0 hc using fun j => reg_bounds (n := n) (he j)
  let A := ∑ j, c j
  have A0 : 0 ≤ A := sum_nonneg fun j _ => c0 j
  have pn : ∀ (a : J → ℝ) (t : ℝ), 0 ≤ t → (∀ j, |a j| ≤ c j*t) → ‖a‖ ≤ A*t := fun a t t0 h =>
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => (h j).trans (by
      gcongr; exact single_le_sum (f := c) (fun j _ => c0 j) (mem_univ j))
  refine ⟨L*(2*A+3*A^2+A^3), by positivity, fun Q X => ?_⟩
  have x0 := norm_nonneg X
  let q : J → ℝ := fun j => d₂ (η j) Q X X
  let d := regs η (Q+X)-regs η Q
  have nl : ‖slope η Q X‖ ≤ A*‖X‖ := pn _ _ x0 fun j => (hc j Q X).1
  have nq : ‖q‖ ≤ A*‖X‖^2 := pn q _ (by positivity) fun j => (hc j Q X).2.1
  have nd : ‖d‖ ≤ A*‖X‖ := pn d _ x0 fun j => (hc j Q X).2.2.1
  have n1 : ‖d-slope η Q X‖ ≤ A*‖X‖^2 := pn _ _ (by positivity) fun j => (hc j Q X).2.2.2.1
  have n2 : ‖d-slope η Q X-q‖ ≤ A*‖X‖^3 := pn _ _ (by positivity) fun j => (hc j Q X).2.2.2.2
  obtain ⟨h1, h2, -, h3⟩ := hL (regs η Q) d (slope η Q X) q
  rw [show regs η Q+d = regs η (Q+X) by simp [d]] at h3
  rw [quadForm_apply]
  refine ⟨h1.trans ?_, h2.trans ?_, h3.trans ?_⟩
  · calc _ ≤ L*(A*‖X‖) := by gcongr
      _ ≤ _ := by termwise
  · calc _ ≤ L*((A*‖X‖)^2+A*‖X‖^2) := by gcongr
      _ ≤ _ := by termwise
  · calc _ ≤ L*((A*‖X‖)^3+A*‖X‖^2*(A*‖X‖+A*‖X‖)+A*‖X‖^3) := by gcongr
      _ ≤ _ := by termwise

/-! ### The quadratic term in the weight -/

/-- The second derivative of a function along a curve. -/
lemma curve_second (hF : ContDiff ℝ ∞ F) {G G' : ℝ → J → ℝ} {G'' : J → ℝ} (h1 : ∀ᶠ t in 𝓝 0, HasDerivAt G (G' t) t)
    (h2 : HasDerivAt G' G'' 0) : iteratedDeriv 2 (fun t => F (G t)) 0
      = fderiv ℝ (fderiv ℝ F) (G 0) (G' 0) (G' 0)+fderiv ℝ F (G 0) G'' := by
  have e : deriv (fun t => F (G t)) =ᶠ[𝓝 0] fun t => fderiv ℝ F (G t) (G' t) := h1.mono fun t ht =>
    ((hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t ht).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, e.deriv_eq]
  have d := (((hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (G 0)).hasFDerivAt.comp_hasDerivAt 0
    h1.self_of_nhds).clm_apply h2
  exact d.deriv

/-- The first two derivatives of (swap + tv)⁻¹tw at zero. -/
lemma inverse_line (v w : Matrix (m ⊕ m) (m ⊕ m) ℂ) : ∃ P : ℝ → Matrix (m ⊕ m) (m ⊕ m) ℂ,
    (∀ᶠ t : ℝ in 𝓝 0, HasDerivAt (fun t : ℝ => (swap m+t • v)⁻¹*(t • w)) (P t) t) ∧ P 0 = swap m*w ∧
    HasDerivAt P (-(2:ℝ) • (swap m*v*swap m*w)) 0 := by
  let X : ℝ → Matrix (m ⊕ m) (m ⊕ m) ℂ := fun t => (swap m+t • v)⁻¹
  have X0 : X 0 = swap m := by simpa [X] using inv_eq_right_inv (swap_mul (m := m))
  have u : ∀ᶠ t : ℝ in 𝓝 0, IsUnit (swap m+t • v) := by
    have c : Continuous fun t : ℝ => swap m+t • v := by fun_prop
    exact c.continuousAt.eventually (Units.isOpen.mem_nhds (by simpa using IsUnit.of_mul_eq_one (swap m) swap_mul))
  have eX : X = Ring.inverse ∘ fun t : ℝ => swap m+t • v := funext fun t => nonsing_inv_eq_ringInverse _
  have dX : ∀ᶠ t in 𝓝 0, HasDerivAt X (-(X t*v*X t)) t := u.mono fun t ⟨x, hx⟩ => by
    have r := hasFDerivAt_ringInverse (𝕜 := ℝ) x
    have l := (((hasDerivAt_id t).smul_const v).const_add (swap m)).congr_deriv (one_smul ℝ v)
    rw [hx] at r
    rw [eX]
    refine (r.comp_hasDerivAt t l).congr_deriv ?_
    simp [← hx]
  have d0 := dX.self_of_nhds
  refine ⟨fun t => X t*w-t • (X t*v*X t*w), dX.mono fun t h => ?_, by simp [X0], ?_⟩
  · refine (h.mul ((hasDerivAt_id t).smul_const w)).congr_deriv ?_
    simp only [id, one_smul, mul_smul_comm, neg_mul, smul_neg]; abel
  · have a := ((d0.mul_const v).mul d0).mul_const w
    refine ((d0.mul_const w).sub ((hasDerivAt_id (0:ℝ)).smul a)).congr_deriv ?_
    simp only [id, X0, zero_smul, one_smul, zero_add, neg_mul, Pi.mul_apply]; module

/-- The first-order term of the increment, for unit weight. -/
def lin (η : ℝ) (w : Matrix (m ⊕ m) (m ⊕ m) ℂ) : ℝ := η/2*((swap m*w).trace).im

/-- The quadratic term in the weight. -/
def quadInc (η : ℝ) (v w : Matrix (m ⊕ m) (m ⊕ m) ℂ) : ℝ := -(η/2)*((swap m*v*swap m*w).trace).im

/-- The quadratic Taylor coefficient of the local test in the weight. -/
lemma coef_two (hF : ContDiff ℝ ∞ F) {Φ : (J → ℝ) × Forms m J → ℝ} (hΦ : ContDiff ℝ ∞ Φ) {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ r v, ‖v‖ ≤ ρ → Φ (r, v) = F (r+incs η v)-F r) (r : J → ℝ) (v : Forms m J) :
    formCoef Φ 2 r v = hess F r (fun j => lin (η j) (v j).2) (fun j => lin (η j) (v j).2)
      +fderiv ℝ F r (fun j => quadInc (η j) (v j).1 (v j).2) := by
  choose P h1 P0 h2 using fun j => inverse_line (v j).1 (v j).2
  let T : ℝ → Matrix (m ⊕ m) (m ⊕ m) ℂ →L[ℝ] ℝ := fun e => (e/2) • LinearMap.toContinuousLinearMap
    (Complex.imLm.comp ((Matrix.traceLinearMap (m ⊕ m) ℂ ℂ).restrictScalars ℝ))
  have Te : ∀ e A, T e A = e/2*(A.trace).im := fun e A => rfl
  have near : (fun t : ℝ => Φ ((r, 0)+t • (0, v))) =ᶠ[𝓝 0] fun t => F (r+incs η (t • v))-F r := by
    have c : Continuous fun t : ℝ => ‖t • v‖ := by fun_prop
    filter_upwards [c.continuousAt.eventually (gt_mem_nhds (by simpa using hρ))] with t ht
    rw [← h r _ (le_of_lt ht)]; simp
  have c := curve_second (F := fun x => F x-F r) (hF.sub contDiff_const) (G := fun t => r+incs η (t • v))
    (G' := fun t j => T (η j) (P j t)) (G'' := fun j => T (η j) (-(2:ℝ) • (swap m*(v j).1*swap m*(v j).2)))
    ((eventually_all.2 h1).mono fun t ht => (hasDerivAt_pi.2 fun j =>
      (T (η j)).hasFDerivAt.comp_hasDerivAt t (ht j)).const_add r)
    (hasDerivAt_pi.2 fun j => (T (η j)).hasFDerivAt.comp_hasDerivAt 0 (h2 j))
  have k := iterated_line hΦ 2 (r, 0) (0, v) 0
  rw [zero_smul, add_zero, near.iteratedDeriv_eq, c] at k
  have q : (fun j => T (η j) (-(2:ℝ) • (swap m*(v j).1*swap m*(v j).2)))
      = (2:ℝ) • fun j => quadInc (η j) (v j).1 (v j).2 := by
    ext j; rw [map_smul, Te]; simp only [quadInc, Pi.smul_apply, smul_eq_mul]; ring
  have f : (fderiv ℝ fun x => F x-F r) = fderiv ℝ F := funext fun x => fderiv_sub_const _
  rw [q, map_smul] at k
  simp only [f, zero_smul, incs_zero, add_zero, P0, smul_eq_mul] at k
  rw [formCoef, term, ← k, hess_apply]
  simp only [Te, lin, Nat.factorial_two]; push_cast; ring

end SparseEdge.MicroLaw
