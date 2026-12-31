module

public import SparseEdge.Pencil.Flow
public import SparseEdge.Pencil.Sums
public import SparseEdge.Pencil.Traces

@[expose] public section


/-! # Three pencils in one matrix

Three families A, B, C of matrices are placed on the diagonal of a block matrix, with the factors 1/a, 1/b, 1/c. The
inverse matrices then have the factors a, b, c. If a, b, c move, then the trace of a word of degree l contributes
a' a^(l-1) times its trace for A, and so on. For l = 2 and l = 4 the sum of the three terms is the derivative of the
numbers `gramT` and `quartT` of the block matrix. So `blocks_flow_sym` bounds the derivative of the mean by the
derivatives of these numbers and by small terms. -/

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ContDiff Matrix.Norms.Frobenius
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.Pencil
open Resolvent MicroLaw

variable {ι : Type} [Fintype ι] [DecidableEq ι]

section
variable {k m n : Type} [Fintype k] [DecidableEq k] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The block matrix with the diagonal blocks a A_q, b B_q, c C_q. -/
def three (A : ι → Matrix m m ℂ) (B : ι → Matrix k k ℂ) (C : ι → Matrix n n ℂ) (a b c : ℝ) (q : ι) :
    Matrix ((m ⊕ k) ⊕ n) ((m ⊕ k) ⊕ n) ℂ :=
  fromBlocks (fromBlocks (a • A q) 0 0 (b • B q)) 0 0 (c • C q)

variable (A : ι → Matrix m m ℂ) (B : ι → Matrix k k ℂ) (C : ι → Matrix n n ℂ)

lemma three_herm (a b c : ℝ) (q : ι) : herm (three A B C a b c q)
    = dsum (dsum ((a:ℂ) • herm (A q)) ((b:ℂ) • herm (B q))) ((c:ℂ) • herm (C q)) := by
  simp only [three, dsum_herm, herm_smul, Complex.coe_smul]

lemma three_deriv {a b c : ℝ → ℝ} {a' b' c' t : ℝ} (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t)
    (hc : HasDerivAt c c' t) (q : ι) :
    HasDerivAt (fun x => three A B C (a x) (b x) (c x) q) (three A B C a' b' c' q) t := by
  have lin (a b c : ℝ) : three A B C a b c q
      = a • three A B C 1 0 0 q+b • three A B C 0 1 0 q+c • three A B C 0 0 1 q := by
    ext ((i | i) | i) ((j | j) | j) <;> simp [three]
  rw [lin a' b' c', show (fun x => three A B C (a x) (b x) (c x) q) = _ from funext fun x => lin (a x) (b x) (c x)]
  exact ((ha.smul_const _).add (hb.smul_const _)).add (hc.smul_const _)

lemma three_closed {t : ℝ} {σ : ι → ι} (hA : Closed t σ A) (hB : Closed t σ B) (hC : Closed t σ C) (a b c : ℝ) :
    Closed t σ (three A B C a b c) := fun ht q => by
  ext ((i | i) | i) ((j | j) | j) <;> simp [three, hA ht, hB ht, hC ht]

/-- The inverse of the Hermitized block matrix. -/
def threeInv (a b c : ℝ) (q : ι) : Big ((m ⊕ k) ⊕ n) :=
  dsum (dsum ((a:ℂ) • inv A q) ((b:ℂ) • inv B q)) ((c:ℂ) • inv C q)

/-- A block scalar matrix. -/
def scalars (k m n : Type) [Fintype k] [DecidableEq k] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (a b c : ℝ) : Big ((m ⊕ k) ⊕ n) := dsum (dsum ((a:ℂ) • 1) ((b:ℂ) • 1)) ((c:ℂ) • 1)

variable {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (a' b' c' : ℝ)
include ha hb hc

lemma three_word {y : Word ι} (hy : 0 < deg y) :
    scalars k m n (a'/a) (b'/b) (c'/c)*ev (threeInv A B C a b c) y
      = dsum (dsum (((a'*a^(deg y-1) : ℝ) : ℂ) • ev (inv A) y) (((b'*b^(deg y-1) : ℝ) : ℂ) • ev (inv B) y))
        (((c'*c^(deg y-1) : ℝ) : ℂ) • ev (inv C) y) := by
  have p (x x' : ℝ) (hx : 0 < x) : ((x'/x : ℝ) : ℂ)*(x:ℂ)^deg y = ((x'*x^(deg y-1) : ℝ) : ℂ) := by
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le' hy
    have : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    rw [hl, Nat.add_sub_cancel]; push_cast; field_simp; ring
  have e : ev (threeInv A B C a b c) y = dsum (dsum ((a:ℂ)^deg y • ev (inv A) y) ((b:ℂ)^deg y • ev (inv B) y))
      ((c:ℂ)^deg y • ev (inv C) y) := by
    rw [← ev_smul, ← ev_smul, ← ev_smul, ← ev_dsum, ← ev_dsum]; rfl
  rw [e, scalars, dsum_mul, dsum_mul]
  simp only [Matrix.smul_mul, one_mul, smul_smul, p _ _ ha, p _ _ hb, p _ _ hc]

end

/-- **The derivative of the mean for three moving blocks.** -/
theorem blocks_flow_sym {N : Noise} {t₀ : ℝ} {σ : ι → ι} {κ : ι → ℝ} (h : Symmetry N t₀ σ κ) (hκ : ∀ q, 0 < κ q)
    {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) (hs : HasCompactSupport F) (K : ℕ) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (k m n : Type) [Fintype k] [DecidableEq k] [Fintype m] [DecidableEq m] [Fintype n]
      [DecidableEq n] (A : ι → Matrix m m ℂ) (B : ι → Matrix k k ℂ) (C : ι → Matrix n n ℂ) (T β g Q S e t : ℝ)
      (a b c : ℝ → ℝ) (a' b' c' : ℝ), Closed t₀ σ A → Closed t₀ σ B → Closed t₀ σ C →
      (∀ q, IsUnit (A q).det) → (∀ q, IsUnit (B q).det) →
      (∀ q, IsUnit (C q).det) → 1 ≤ T → Small T β g Q A → Small T β g Q B → Small T β g Q C → 0 ≤ β → β ≤ 1 → 0 ≤ Q →
      HasDerivAt a a' t → HasDerivAt b b' t → HasDerivAt c c' t →
      (0 < a t ∧ a t ≤ 1) → (0 < b t ∧ b t ≤ 1) → (0 < c t ∧ c t ≤ 1) → |a'| ≤ S → |b'| ≤ S → |c'| ≤ S →
      (∀ q q', ‖((a'*a t : ℝ) : ℂ)*gramT T A q q'+((b'*b t : ℝ) : ℂ)*gramT T B q q'
        +((c'*c t : ℝ) : ℂ)*gramT T C q q'‖ ≤ e/2) →
      (∀ q₁ q₂ q₃ q₄, ‖((a'*a t^3 : ℝ) : ℂ)*quartT T A q₁ q₂ q₃ q₄+((b'*b t^3 : ℝ) : ℂ)*quartT T B q₁ q₂ q₃ q₄
        +((c'*c t^3 : ℝ) : ℂ)*quartT T C q₁ q₂ q₃ q₄‖ ≤ e/2) →
      3*S*(2*Q*β) ≤ e → 3*S*(T*(β^(K-1)*√(2*g))) ≤ e → 0 < K →
      ∃ d, HasDerivAt (fun x => pencilMean N κ F T (three A B C (a x)⁻¹ (b x)⁻¹ (c x)⁻¹)) d t ∧ |d| ≤ E*e := by
  obtain ⟨E, E0, hE⟩ := mean_flow_sym h hκ hF hs K
  refine ⟨E, E0, fun k m n _ _ _ _ _ _ A B C T β g Q S e t a b c a' b' c' kA kB kC uA uB uC hT sA sB sC β0 β1 Q0 da
    db dc ⟨a0, a1⟩ ⟨b0, b1⟩ ⟨c0, c1⟩ ha' hb' hc' two four long last hK => ?_⟩
  have T0 : 0 ≤ T := zero_le_one.trans hT
  have S0 : 0 ≤ S := (abs_nonneg _).trans ha'
  have e0 : 0 ≤ e := le_trans (by positivity) long
  -- three terms with small factors
  have sum3 {x y z M : ℝ} (hx : x ≤ M) (hy : y ≤ M) (hz : z ≤ M) (hM : 3*M ≤ e) : x+y+z ≤ e := by linarith
  have fac {x x' : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) (h' : |x'| ≤ S) (l : ℕ) : ‖((x'*x^l : ℝ) : ℂ)‖ ≤ S := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ x^l)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ h0.le h1)).trans h'
  let D : Setup ι K :=
    { n := (m ⊕ k) ⊕ n
      Δ := three A B C (a t)⁻¹ (b t)⁻¹ (c t)⁻¹
      J := threeInv A B C (a t) (b t) (c t)
      Θ := scalars k m n (a'/a t) (b'/b t) (c'/c t)
      T := T
      e := e
      inv := fun q => by
        have i (x : ℝ) (hx : 0 < x) : (x:ℂ)*((x⁻¹ : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, mul_inv_cancel₀ hx.ne', Complex.ofReal_one]
        rw [three_herm, threeInv, dsum_mul, dsum_mul]
        simp only [smul_mul_smul_comm, i _ a0, i _ b0, i _ c0, inv_mul _ (uA q), inv_mul _ (uB q), inv_mul _ (uC q),
          one_smul, dsum_one]
      one_le := hT
      traces := fun y hy => by
        rw [three_word A B C a0 b0 c0 a' b' c' hy, dsum_trace, dsum_trace, trace_smul, trace_smul, trace_smul]
        simp only [smul_eq_mul]
        rcases Nat.even_or_odd (deg y) with ev' | od
        swap
        · rw [odd_trace od, odd_trace od, odd_trace od]; simpa using e0
        have cases : deg y = 2 ∨ deg y = 4 ∨ 5 ≤ deg y := by grind
        rcases cases with h2 | h4 | h5
        · obtain ⟨u, v, q, q', hu, hv, hy⟩ := two_trace h2
          have z : (T:ℂ)^2*(((a'*a t^(deg y-1) : ℝ) : ℂ)*(ev (inv A) y).trace
              +((b'*b t^(deg y-1) : ℝ) : ℂ)*(ev (inv B) y).trace+((c'*c t^(deg y-1) : ℝ) : ℂ)*(ev (inv C) y).trace)
              = u*(((a'*a t : ℝ) : ℂ)*gramT T A q' q+((b'*b t : ℝ) : ℂ)*gramT T B q' q
                  +((c'*c t : ℝ) : ℂ)*gramT T C q' q)
                +v*(((a'*a t : ℝ) : ℂ)*gramT T A q q'+((b'*b t : ℝ) : ℂ)*gramT T B q q'
                  +((c'*c t : ℝ) : ℂ)*gramT T C q q') := by
            rw [h2, show 2-1 = 1 from rfl, pow_one, pow_one, pow_one]
            linear_combination ((a'*a t : ℝ) : ℂ)*hy m A T+((b'*b t : ℝ) : ℂ)*hy k B T+((c'*c t : ℝ) : ℂ)*hy n C T
          have nn := congrArg norm z
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg T0] at nn
          rw [h2] at nn ⊢
          rw [nn]
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
          have x := mul_le_mul hu (two q' q) (norm_nonneg _) zero_le_one
          have y := mul_le_mul hv (two q q') (norm_nonneg _) zero_le_one
          linarith
        · obtain ⟨u, v, q₁, q₂, q₃, q₄, hu, hv, hy⟩ := four_trace h4
          have z : (T:ℂ)^4*(((a'*a t^(deg y-1) : ℝ) : ℂ)*(ev (inv A) y).trace
              +((b'*b t^(deg y-1) : ℝ) : ℂ)*(ev (inv B) y).trace+((c'*c t^(deg y-1) : ℝ) : ℂ)*(ev (inv C) y).trace)
              = u*(((a'*a t^3 : ℝ) : ℂ)*quartT T A q₂ q₃ q₄ q₁+((b'*b t^3 : ℝ) : ℂ)*quartT T B q₂ q₃ q₄ q₁
                  +((c'*c t^3 : ℝ) : ℂ)*quartT T C q₂ q₃ q₄ q₁)
                +v*(((a'*a t^3 : ℝ) : ℂ)*quartT T A q₁ q₂ q₃ q₄+((b'*b t^3 : ℝ) : ℂ)*quartT T B q₁ q₂ q₃ q₄
                  +((c'*c t^3 : ℝ) : ℂ)*quartT T C q₁ q₂ q₃ q₄) := by
            rw [h4, show 4-1 = 3 from rfl]
            linear_combination ((a'*a t^3 : ℝ) : ℂ)*hy m A T+((b'*b t^3 : ℝ) : ℂ)*hy k B T
              +((c'*c t^3 : ℝ) : ℂ)*hy n C T
          have nn := congrArg norm z
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg T0] at nn
          rw [h4] at nn ⊢
          rw [nn]
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
          have x := mul_le_mul hu (four q₂ q₃ q₄ q₁) (norm_nonneg _) zero_le_one
          have y := mul_le_mul hv (four q₁ q₂ q₃ q₄) (norm_nonneg _) zero_le_one
          linarith
        · have tA := long_trace sA T0 β0 β1 Q0 h5
          have tB := long_trace sB T0 β0 β1 Q0 h5
          have tC := long_trace sC T0 β0 β1 Q0 h5
          have one {x x' : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) (h' : |x'| ≤ S) (z : ℂ) (hz : T^deg y*‖z‖ ≤ 2*Q*β) :
              T^deg y*‖((x'*x^(deg y-1) : ℝ) : ℂ)*z‖ ≤ S*(2*Q*β) := by
            rw [norm_mul]
            calc _ = ‖((x'*x^(deg y-1) : ℝ) : ℂ)‖*(T^deg y*‖z‖) := by ring
              _ ≤ _ := mul_le_mul (fac h0 h1 h' _) hz (by positivity) S0
          refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
            (by positivity)).trans ?_
          rw [mul_add, mul_add]
          exact sum3 (one a0 a1 ha' _ tA) (one b0 b1 hb' _ tB) (one c0 c1 hc' _ tC) (by linarith)
      last := fun y hy => by
        have hy0 : 0 < deg y := hy ▸ hK
        rw [three_word A B C a0 b0 c0 a' b' c' hy0]
        have tA := word_norm sA T0 β0 hy0
        have tB := word_norm sB T0 β0 hy0
        have tC := word_norm sC T0 β0 hy0
        rw [hy] at tA tB tC
        have one {x x' : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) (h' : |x'| ≤ S) {p : Type} [Fintype p] [DecidableEq p] (z : Big p)
            (hz : T^K*‖z‖ ≤ β^(K-1)*√(2*g)) :
            T^(K+1)*‖((x'*x^(deg y-1) : ℝ) : ℂ) • z‖ ≤ S*(T*(β^(K-1)*√(2*g))) := by
          rw [norm_smul]
          calc _ = ‖((x'*x^(deg y-1) : ℝ) : ℂ)‖*(T*(T^K*‖z‖)) := by ring
            _ ≤ _ := mul_le_mul (fac h0 h1 h' _) (by gcongr) (by positivity) S0
        refine (mul_le_mul_of_nonneg_left ((dsum_norm _ _).trans (add_le_add (dsum_norm _ _) le_rfl))
          (by positivity)).trans ?_
        rw [mul_add, mul_add]
        exact sum3 (one a0 a1 ha' _ tA) (one b0 b1 hb' _ tB) (one c0 c1 hc' _ tC) (by linarith) }
  refine hE D (three_closed A B C kA kB kC _ _ _) (fun x => three A B C (a x)⁻¹ (b x)⁻¹ (c x)⁻¹)
    (three A B C (-a'/a t^2) (-b'/b t^2) (-c'/c t^2)) t rfl
    (fun q => three_deriv A B C (da.fun_inv a0.ne') (db.fun_inv b0.ne') (dc.fun_inv c0.ne') q) fun q => ?_
  have s (x x' : ℝ) (hx : 0 < x) : ((-x'/x^2 : ℝ) : ℂ) = -(((x'/x : ℝ) : ℂ)*((x⁻¹ : ℝ) : ℂ)) := by
    have : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    push_cast; field_simp
  change _ = -(scalars k m n (a'/a t) (b'/b t) (c'/c t)*herm (three A B C (a t)⁻¹ (b t)⁻¹ (c t)⁻¹ q))
  rw [three_herm, three_herm, scalars, dsum_mul, dsum_mul, dsum_neg, dsum_neg]
  simp only [smul_mul_smul_comm, one_mul, s _ _ a0, s _ _ b0, s _ _ c0, neg_smul]

/-- The derivative of the mean for three moving blocks, for circular noise. -/
theorem blocks_flow {N : Noise} (h : ∑ a, N.e a^2 = 0) {κ : ι → ℝ} (hκ : ∀ q, 0 < κ q) {F : (ι → ℝ) → ℝ}
    (hF : ContDiff ℝ ∞ F) (hs : HasCompactSupport F) (K : ℕ) : ∃ E : ℝ, 0 ≤ E ∧ ∀ (k m n : Type) [Fintype k]
      [DecidableEq k] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (A : ι → Matrix m m ℂ)
      (B : ι → Matrix k k ℂ) (C : ι → Matrix n n ℂ) (T β g Q S e t : ℝ) (a b c : ℝ → ℝ) (a' b' c' : ℝ),
      (∀ q, IsUnit (A q).det) → (∀ q, IsUnit (B q).det) → (∀ q, IsUnit (C q).det) → 1 ≤ T →
      Small T β g Q A → Small T β g Q B → Small T β g Q C → 0 ≤ β → β ≤ 1 → 0 ≤ Q →
      HasDerivAt a a' t → HasDerivAt b b' t → HasDerivAt c c' t →
      (0 < a t ∧ a t ≤ 1) → (0 < b t ∧ b t ≤ 1) → (0 < c t ∧ c t ≤ 1) → |a'| ≤ S → |b'| ≤ S → |c'| ≤ S →
      (∀ q q', ‖((a'*a t : ℝ) : ℂ)*gramT T A q q'+((b'*b t : ℝ) : ℂ)*gramT T B q q'
        +((c'*c t : ℝ) : ℂ)*gramT T C q q'‖ ≤ e/2) →
      (∀ q₁ q₂ q₃ q₄, ‖((a'*a t^3 : ℝ) : ℂ)*quartT T A q₁ q₂ q₃ q₄+((b'*b t^3 : ℝ) : ℂ)*quartT T B q₁ q₂ q₃ q₄
        +((c'*c t^3 : ℝ) : ℂ)*quartT T C q₁ q₂ q₃ q₄‖ ≤ e/2) →
      3*S*(2*Q*β) ≤ e → 3*S*(T*(β^(K-1)*√(2*g))) ≤ e → 0 < K →
      ∃ d, HasDerivAt (fun x => pencilMean N κ F T (three A B C (a x)⁻¹ (b x)⁻¹ (c x)⁻¹)) d t ∧ |d| ≤ E*e :=
  (blocks_flow_sym (.circular h κ) hκ hF hs K).imp fun _ h => ⟨h.1, fun k m n _ _ _ _ _ _ A B C T β g Q S e t a b c
    a' b' c' => h.2 k m n A B C T β g Q S e t a b c a' b' c' (closed_zero _ _) (closed_zero _ _) (closed_zero _ _)⟩

end SparseEdge.Pencil
