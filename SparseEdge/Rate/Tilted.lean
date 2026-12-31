module

public import SparseEdge.Rate.Line
public import SparseEdge.Rate.Slopes
public import SparseEdge.Entrance.Sparse

@[expose] public section


/-! # The tilted matrices with a rate

Let ψ(u) = ∏ L_r(u-o_r,c), where L_r is the Gaussian functional of the test F_r at the widths tη_r. The product of the
Gaussian means of the lists of the matrices is ψ(U) plus linear terms, up to an error t⁻⁸ ∑ rest_r (`product_point`).
Here U is any one of the entrance coordinates. By the equation for tests the mean of the error is O(t⁻⁸δ) (`rest_mean`),
and so are the means of the linear terms (`linear_mean`). Together with `line_rate` this gives `tilted_rate`: the mean of
exp(iτS) times the product differs from E exp(iτS) times the Gaussian mean of ψ by a multiple of t⁻⁸δ. -/
open MeasureTheory ProbabilityTheory Finset
open scoped ContDiff
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.MicroLaw.Rate
open Resolvent Drift

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {J : Γ → Type*} [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)]
  {η : ∀ r, J r → ℝ} {F : ∀ r, (J r → ℝ) → ℝ}

/-- The product of the Gaussian functionals at the widths tη, as a function of the common variable. -/
def product (N : Γ → Noise) (η : ∀ r, J r → ℝ) (F : ∀ r, (J r → ℝ) → ℝ) (t c : ℝ) (o : Γ → ℝ) (u : ℝ) : ℝ :=
  ∏ r, limitA (N r) (fun j => t*η r j) (F r) (u-o r) c

section
variable (he : ∀ r j, 0 < η r j) (hF : ∀ r, ContDiff ℝ ∞ (F r)) (hs : ∀ r, HasCompactSupport (F r)) (N : Γ → Noise)
include he hF hs

/-- One bound for all tests. -/
lemma common_bound : ∃ B : ℝ, 1 ≤ B ∧ ∀ r x, ‖F r x‖ ≤ B := by
  choose A hA using fun r => (hF r).continuous.bounded_above_of_compact_support (hs r)
  obtain ⟨B, hB⟩ := Finite.bddAbove_range A
  exact ⟨max 1 B, le_max_left _ _, fun r x => (hA r x).trans ((hB ⟨r, rfl⟩).trans (le_max_right _ _))⟩

/-- The product has bounded derivatives, with a factor 1/t² for each. -/
lemma product_jet {c : ℝ} (hc : 0 ≤ c) (m : ℕ) : ∃ E : ℝ, 0 ≤ E ∧ ∀ {t : ℝ}, 0 < t → ∀ o : Γ → ℝ,
    Jet m E (1/t^2) (product N η F t c o) := by
  choose K K0 h using fun r => functional_jets (he r) (hF r) (hs r) (N r) m
  have K1 : 0 ≤ ∑ r, K r := sum_nonneg fun r _ => K0 r
  refine ⟨(2^m*∑ r, K r)^(univ : Finset Γ).card, by positivity, fun {t} ht o => ?_⟩
  exact jet_prod univ (by positivity) fun r _ => (h r ht hc (o r)).1.mono (by positivity)
    (single_le_sum (f := K) (fun r _ => K0 r) (mem_univ r))

/-- The product is bounded. -/
lemma product_regular {c : ℝ} (hc : 0 ≤ c) : ∃ E : ℝ, 0 ≤ E ∧ ∀ {t : ℝ}, 0 < t → ∀ o : Γ → ℝ, ∀ u,
    |product N η F t c o u| ≤ E := by
  obtain ⟨E, E0, h⟩ := product_jet he hF hs N hc 0
  exact ⟨E, E0, fun ht o => (h ht o).val⟩

/-- The functionals of all other tests. -/
def others (N : Γ → Noise) (η : ∀ r, J r → ℝ) (F : ∀ r, (J r → ℝ) → ℝ) (t c : ℝ) (o : Γ → ℝ) (r : Γ) (u : ℝ) : ℝ :=
  ∏ l ∈ univ.erase r, limitA (N l) (fun j => t*η l j) (F l) (u-o l) c

/-- The coefficients of the linear terms have bounded derivatives. -/
lemma coefficient_jet {c : ℝ} (hc : 0 ≤ c) (m : ℕ) : ∃ E : ℝ, 0 ≤ E ∧ ∀ {t : ℝ}, 0 < t → t ≤ 1 → ∀ (o : Γ → ℝ) (r : Γ),
    Jet m (1/t^4*E) (1/t^2) (fun u => slopeP (N r) (η r) (F r) t c (u-o r)*others N η F t c o r u) ∧
    Jet m (1/t^4*E) (1/t^2) (fun u => slopeC (N r) (η r) (F r) t c (u-o r)*others N η F t c o r u) := by
  choose K K0 h using fun r => functional_jets (he r) (hF r) (hs r) (N r) m
  have K1 : 0 ≤ ∑ r, K r := sum_nonneg fun r _ => K0 r
  have le r : K r ≤ ∑ r, K r := single_le_sum (f := K) (fun r _ => K0 r) (mem_univ r)
  set A := ∑ r, K r
  refine ⟨2^m*(A*(1+2^m*A)^Fintype.card Γ), by positivity, fun {t} ht t1 o r => ?_⟩
  have s0 : 0 ≤ 1/t^2 := by positivity
  have R : Jet m ((1+2^m*A)^Fintype.card Γ) (1/t^2) (others N η F t c o r) := by
    refine (jet_prod (univ.erase r) s0 fun l _ => (h l ht hc (o l)).1.mono s0 (le l)).mono s0 ?_
    have a0 : 0 ≤ 2^m*A := by positivity
    exact (pow_le_pow_left₀ a0 (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (card_le_univ _))
  constructor
  · refine (((h r ht hc (o r)).2.1.mono s0 (?_ : _ ≤ 1/t^4*A)).mul R s0).mono s0 (by ring_nf; rfl)
    exact mul_le_mul (inv_pow_le ht t1 (by norm_num)) (le r) (K0 r) (by positivity)
  · refine (((h r ht hc (o r)).2.2.mono s0 (?_ : _ ≤ 1/t^4*A)).mul R s0).mono s0 (by ring_nf; rfl)
    exact mul_le_mul_of_nonneg_left (le r) (by positivity)

omit he hF hs in
lemma rest_nonneg {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) {a T : ℝ} (ha : 0 < a) (hT : 0 < T) (c p : ℝ) :
    0 ≤ rest Q a T c p := by
  have := matrixBend_nonneg Q ha hT
  have := frac₂_nonneg (matrixTest Q a T 2-matrixTest Q a T 1+c)
  have := frac₂_nonneg (matrixTest Q a T 1+c-p)
  unfold rest; positivity

omit he hF hs in
/-- The square of the linear term is of second order. -/
lemma linear_sq {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) {a T k P R : ℝ} (ha : 0 < a) (hT : 0 < T) (c p : ℝ)
    (hP : |P| ≤ k) (hR : |R| ≤ k) : linear Q a T c p P R^2 ≤ 8*k^2*rest Q a T c p := by
  have m0 : 0 ≤ min 1 (matrixBend Q a T) := le_min zero_le_one (matrixBend_nonneg Q ha hT)
  have T1 : 0 < 1/T := by positivity
  unfold linear rest
  set D := matrixTest Q a T 2-matrixTest Q a T 1+c
  set G := matrixTest Q a T 1+c-p
  have d := frac_sq D
  have g := frac_sq G
  have d0 := frac₂_nonneg D
  have g0 := frac₂_nonneg G
  have k0 : 0 ≤ k := (abs_nonneg _).trans hP
  have p1 : P^2 ≤ k^2 := by rw [← sq_abs]; gcongr
  have p2 : (P+R)^2 ≤ 4*k^2 := by
    rw [← sq_abs, show 4*k^2 = (k+k)^2 by ring]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le _ _).trans (add_le_add hP hR)) 2
  calc _ = (frac G*P-frac D*(P+R))^2 := by ring
    _ ≤ 2*(frac G^2*P^2)+2*(frac D^2*(P+R)^2) := by nlinarith only [sq_nonneg (frac G*P+frac D*(P+R))]
    _ ≤ 2*(frac₂ G*k^2)+2*(frac₂ D*(4*k^2)) := by gcongr
    _ = 8*k^2*(frac₂ D+frac₂ G)-6*(k^2*frac₂ G) := by ring
    _ ≤ 8*k^2*(frac₂ D+frac₂ G) := by linarith [mul_nonneg (sq_nonneg k) g0]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **The product of the list means at one point**, with its linear terms. -/
theorem product_point {c : ℝ} (hc : 0 ≤ c) : ∃ E : ℝ, 0 ≤ E ∧ ∀ {n : ℕ} (Q : Γ → Matrix (Fin n) (Fin n) ℂ)
      {a T t : ℝ} (o : Γ → ℝ) (u : ℝ), 0 < a → 1 ≤ T → 0 < t → t ≤ 1 →
      |∏ r, mean (N r) (fun j => t*η r j) (F r) (inverseList (Q r) a T) T-product N η F t c o u-
        ∑ r, linear (Q r) a T c (u-o r) (slopeP (N r) (η r) (F r) t c (u-o r)) (slopeC (N r) (η r) (F r) t c (u-o r))
          *others N η F t c o r u| ≤ E/t^8*∑ r, rest (Q r) a T c (u-o r) := by
  obtain ⟨B, B1, hB⟩ := common_bound he hF hs
  choose K K0 hK using fun r => functional_jets (he r) (hF r) (hs r) (N r) 0
  choose E E0 h using fun r => matrix_point (he r) (hF r) (hs r) (N r)
  have B0 : 0 ≤ B := by linarith
  have A0 : 0 ≤ ∑ r, E r := sum_nonneg fun r _ => E0 r
  have L0 : 0 ≤ ∑ r, K r := sum_nonneg fun r _ => K0 r
  have leE r : E r ≤ ∑ r, E r := single_le_sum (f := E) (fun r _ => E0 r) (mem_univ r)
  have leK r : K r ≤ ∑ r, K r := single_le_sum (f := K) (fun r _ => K0 r) (mem_univ r)
  set A := ∑ r, E r
  set L := ∑ r, K r
  let I := Fintype.card Γ
  refine ⟨B^I*(I*(4*B*A+8*L^2))+A*B^I, by positivity, fun {n} Q {a T t} o u ha hT ht t1 => ?_⟩
  have T0 : 0 < T := by linarith
  let M r := mean (N r) (fun j => t*η r j) (F r) (inverseList (Q r) a T) T
  let Z r := limitA (N r) (fun j => t*η r j) (F r) (u-o r) c
  let ℓ r := linear (Q r) a T c (u-o r) (slopeP (N r) (η r) (F r) t c (u-o r)) (slopeC (N r) (η r) (F r) t c (u-o r))
  let R r := rest (Q r) a T c (u-o r)
  have R0 r : 0 ≤ R r := rest_nonneg (Q r) ha T0 c _
  have bM r : |M r| ≤ B := mean_bound (hB r) _ _
  have bZ r : |Z r| ≤ B := limitA_bound (fun j => mul_pos ht (he r j)) (hF r) (hs r) (hB r) hc
  have e r : |M r-Z r-ℓ r| ≤ A/t^8*R r := by
    refine (h r (Q r) (u-o r) hc ha hT ht t1).trans ?_
    have := R0 r; gcongr; exact leE r
  have l r : ℓ r^2 ≤ 8*L^2/t^8*R r := by
    have b1 := (hK r ht hc (o r)).2.1.val u
    have b2 := (hK r ht hc (o r)).2.2.val u
    refine (linear_sq (Q r) ha T0 c (u-o r) (k := 1/t^4*L) (b1.trans ?_) (b2.trans ?_)).trans_eq (by
      simp only [R]; ring)
    · exact mul_le_mul (inv_pow_le ht t1 (by norm_num)) (leK r) (K0 r) (by positivity)
    · exact mul_le_mul_of_nonneg_left (leK r) (by positivity)
  have q r : |M r-Z r|^2 ≤ (4*B*A+8*L^2)/t^8*R r := by
    have d : |M r-Z r| ≤ 2*B := (abs_sub _ _).trans (by linarith [bM r, bZ r])
    have s1 : |M r-Z r|^2 ≤ 2*(|M r-Z r| *|M r-Z r-ℓ r|)+ℓ r^2 := by
      have a1 : |M r-Z r| ≤ |M r-Z r-ℓ r|+|ℓ r| := by
        simpa using abs_add_le (M r-Z r-ℓ r) (ℓ r)
      have a2 := mul_le_mul_of_nonneg_left a1 (abs_nonneg (M r-Z r))
      rw [← sq_abs (ℓ r)]
      nlinarith only [a2, sq_nonneg (|M r-Z r|-|ℓ r|)]
    have s2 : |M r-Z r| *|M r-Z r-ℓ r| ≤ 2*B*(A/t^8*R r) := mul_le_mul d (e r) (abs_nonneg _) (by positivity)
    calc _ ≤ 2*(2*B*(A/t^8*R r))+8*L^2/t^8*R r := by linarith [l r]
      _ = _ := by ring
  have key := product_second univ (M := M) (A := Z) B1 bM bZ
  rw [card_univ] at key
  have s : ∑ r, (M r-Z r)*∏ l ∈ univ.erase r, Z l-∑ r, ℓ r*others N η F t c o r u =
      ∑ r, (M r-Z r-ℓ r)*others N η F t c o r u := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun r _ => by simp only [others, Z]; ring
  have t2 : |∑ r, (M r-Z r-ℓ r)*others N η F t c o r u| ≤ A*B^I/t^8*∑ r, R r := by
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
    rw [abs_mul]
    have o1 : |others N η F t c o r u| ≤ B^I := by
      rw [others, abs_prod]
      refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun l _ => bZ l).trans ?_
      rw [prod_const]; exact pow_le_pow_right₀ B1 (card_le_univ _)
    exact (mul_le_mul (e r) o1 (abs_nonneg _) (mul_nonneg (by positivity) (R0 r))).trans_eq (by ring)
  have t1' : B^I*(∑ r, |M r-Z r|)^2 ≤ B^I*(I*(4*B*A+8*L^2))/t^8*∑ r, R r := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset Γ)) (f := fun r => |M r-Z r|)
    rw [card_univ] at this
    calc _ ≤ B^I*(I*∑ r, |M r-Z r|^2) := by gcongr
      _ ≤ B^I*(I*∑ r, (4*B*A+8*L^2)/t^8*R r) := by gcongr with r; exact q r
      _ = _ := by rw [← mul_sum]; ring
  change |∏ r, M r-∏ r, Z r-∑ r, ℓ r*others N η F t c o r u| ≤ _
  rw [← sub_add_sub_cancel _ (∑ r, (M r-Z r)*∏ l ∈ univ.erase r, Z l), s]
  refine (abs_add_le _ _).trans ((add_le_add (key.trans t1') t2).trans_eq ?_)
  simp only [R]; ring

end

section
variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {m : ℕ} {Q : Γ → Ω → Matrix (Fin m) (Fin m) ℂ} {s : Ω → ℝ} {o : Γ → ℝ}
  {a T c v ρ δ : ℝ}

/-- All traces at one sample, with a statistic. -/
def traces (Q : Γ → Ω → Matrix (Fin m) (Fin m) ℂ) (a T : ℝ) (s : Ω → ℝ) (w : Ω) : Pt (Idx Γ) :=
  (fun α => matrixTest (Q α.1 w) a T (wd α), s w)

/-- The entrance coordinates are U_{r,k} = V_k+o_r+ck. The first one gives the common variable. -/
def common (Q : Γ → Ω → Matrix (Fin m) (Fin m) ℂ) (a T c : ℝ) (o : Γ → ℝ) (r₀ : Γ) (w : Ω) : ℝ :=
  matrixTest (Q r₀ w) a T 1+c+o r₀

/-- **The error of second order has a small mean.** -/
theorem rest_mean (hT : 1 ≤ T) (h : Tested P (traces Q a T s) (fun α => o α.1+c*wd α) prim T v ρ δ)
    (Tδ : 1/T ≤ δ) (r₀ : Γ) :
    ∫ w, cut T (traces Q a T s w)*∑ r, rest (Q r w) a T c (common Q a T c o r₀ w-o r) ∂P ≤
      Fintype.card Γ*(133*δ) := by
  have wk (r : Γ) (k : Fin 3) : wd (r, k, false) = k+1 := by simp [wd]
  let χ w := cut T (traces Q a T s w)
  have χ0 w : 0 ≤ χ w := (cut_mem _ _).1
  have χ1 w : χ w ≤ 1 := (cut_mem _ _).2
  have T0 : 0 < 1/T := by positivity
  let U r (k : Fin 3) w := matrixTest (Q r w) a T (k+1)+(o r+c*(k+1))
  have mean r k : |∫ w, U r k w*χ w ∂P| ≤ δ := by
    have := h.mean (α := (r, k, false)) rfl
    simp only [traces, wk] at this; exact this
  have close r k r' k' : ∫ w, χ w*frac₂ (U r k w-U r' k' w) ∂P ≤ 64*δ := by
    have := h.close (α := (r, k, false)) (β := (r', k', false)) rfl rfl
    simp only [traces, wk] at this; exact this
  simp only [mul_sum]
  rw [FiniteMean.sum]
  refine (sum_le_sum fun r _ => ?_).trans_eq (by rw [sum_const, card_univ, nsmul_eq_mul])
  have p w : χ w*rest (Q r w) a T c (common Q a T c o r₀ w-o r) ≤
      (U r 0 w*χ w-2*(U r 1 w*χ w)+U r 2 w*χ w)+χ w*frac₂ (U r 1 w-U r 0 w)+χ w*frac₂ (U r 0 w-U r₀ 0 w)+δ := by
    have e1 : matrixTest (Q r w) a T 2-matrixTest (Q r w) a T 1+c = U r 1 w-U r 0 w := by simp [U]; ring_nf
    have e2 : matrixTest (Q r w) a T 1+c-(common Q a T c o r₀ w-o r) = U r 0 w-U r₀ 0 w := by simp [U, common]; ring
    have e3 : matrixBend (Q r w) a T = U r 0 w-2*U r 1 w+U r 2 w := by simp [U, matrixBend]; ring_nf
    rw [rest, e1, e2]
    have q1 : χ w*min 1 (matrixBend (Q r w) a T) ≤ χ w*(U r 0 w-2*U r 1 w+U r 2 w) := by
      rw [← e3]; have := χ0 w; gcongr; exact min_le_right _ _
    have q2 : χ w*(1/T) ≤ 1*δ := by have := χ1 w; gcongr
    linarith
  integrate p
  linarith [close r 1 r 0, close r 0 r₀ 0, abs_le.1 (mean r 0), abs_le.1 (mean r 1), abs_le.1 (mean r 2)]

/-- **The linear terms have small means.** -/
theorem linear_mean (h : Tested P (traces Q a T s) (fun α => o α.1+c*wd α) prim T v ρ δ) (r₀ r : Γ) (τ : ℝ)
    {p q f : ℝ → ℝ} {B l : ℝ} (hl : 1 ≤ l) (hp : Jet 2 B l fun u => p u*f u) (hq : Jet 2 B l fun u => q u*f u) :
    ‖∫ w, (cut T (traces Q a T s w) : ℂ)*(Complex.exp ((τ*s w : ℝ)*Complex.I)*
      ((linear (Q r w) a T c (common Q a T c o r₀ w-o r) (p (common Q a T c o r₀ w)) (q (common Q a T c o r₀ w))
        *f (common Q a T c o r₀ w) : ℝ) : ℂ)) ∂P‖ ≤ 3072*(1+|τ|)^2*(B*l^2)*δ := by
  have wk (r : Γ) (k : Fin 3) : wd (r, k, false) = k+1 := by simp [wd]
  let U r (k : Fin 3) w := matrixTest (Q r w) a T (k+1)+(o r+c*(k+1))
  have e0 w : common Q a T c o r₀ w = U r₀ 0 w := by simp [U, common]; ring
  have key r' k' {ψ : ℝ → ℝ} (hψ : Jet 2 B l ψ) := h.slope (α := (r, k', false)) (β := (r', 0, false))
    (γ := (r₀, 0, false)) rfl rfl rfl τ hl hψ
  simp only [traces, wk] at key
  have a1 := key r₀ 0 hp
  have a2 := key r 1 hp
  have a3 := key r 1 hq
  have pt w : (cut T (traces Q a T s w) : ℂ)*(Complex.exp ((τ*s w : ℝ)*Complex.I)*
      ((linear (Q r w) a T c (common Q a T c o r₀ w-o r) (p (common Q a T c o r₀ w)) (q (common Q a T c o r₀ w))
        *f (common Q a T c o r₀ w) : ℝ) : ℂ)) =
      (cut T (traces Q a T s w) : ℂ)*(Complex.exp ((τ*s w : ℝ)*Complex.I)*
        ((frac (U r 0 w-U r₀ 0 w)*(p (U r₀ 0 w)*f (U r₀ 0 w)) : ℝ) : ℂ))
      -(cut T (traces Q a T s w) : ℂ)*(Complex.exp ((τ*s w : ℝ)*Complex.I)*
        ((frac (U r 1 w-U r 0 w)*(p (U r₀ 0 w)*f (U r₀ 0 w)) : ℝ) : ℂ))
      -(cut T (traces Q a T s w) : ℂ)*(Complex.exp ((τ*s w : ℝ)*Complex.I)*
        ((frac (U r 1 w-U r 0 w)*(q (U r₀ 0 w)*f (U r₀ 0 w)) : ℝ) : ℂ)) := by
    have e1 : matrixTest (Q r w) a T 2-matrixTest (Q r w) a T 1+c = U r 1 w-U r 0 w := by simp [U]; ring_nf
    have e2 : matrixTest (Q r w) a T 1+c-(U r₀ 0 w-o r) = U r 0 w-U r₀ 0 w := by simp [U]; ring
    rw [linear, e0, e1, e2]; push_cast; ring
  simp only [pt]
  rw [FiniteMean.sub, FiniteMean.sub]
  exact (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add a1 a2)) a3).trans_eq (by ring))

end

/-- **The mixture for the tilted matrices with a rate.** The law of the statistic s enters through E exp(iτs). -/
theorem tilted_rate (he : ∀ r j, 0 < η r j) (hF : ∀ r, ContDiff ℝ ∞ (F r)) (hs : ∀ r, HasCompactSupport (F r))
    (N : Γ → Noise) {c v ρ : ℝ} (hc : 0 ≤ c) (hv : 0 < v) (τ : ℝ) (r₀ : Γ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {m : ℕ} {Q : Γ → Ω → Matrix (Fin m) (Fin m) ℂ} {s : Ω → ℝ} {o : Γ → ℝ} {a T δ t : ℝ}, 0 < a → 1 ≤ T →
      Tested P (traces Q a T s) (fun α => o α.1+c*wd α) prim T v ρ δ → ∫ w, 1-cut T (traces Q a T s w) ∂P ≤ δ →
      1/T ≤ δ → 0 < t → t ≤ 1 →
      ‖∫ w, Complex.exp ((τ*s w : ℝ)*Complex.I)*
          ((∏ r, mean (N r) (fun j => t*η r j) (F r) (inverseList (Q r w) a T) T : ℝ) : ℂ) ∂P-
        (∫ w, Complex.exp ((τ*s w : ℝ)*Complex.I) ∂P)*
          (Real.exp ((ρ*τ/v)^2*v/2)*tiltedMean v (ρ*τ/v) (product N η F t c o))‖ ≤ C/t^8*δ := by
  obtain ⟨B, B1, hB⟩ := common_bound he hF hs
  obtain ⟨L, L0, hL⟩ := product_jet he hF hs N hc 3
  obtain ⟨K, K0, hK⟩ := coefficient_jet he hF hs N hc 2
  obtain ⟨E, E0, hE⟩ := product_point he hF hs N hc
  have B0 : 0 ≤ B := by linarith
  let b := ρ*τ/v
  let A := Real.exp (b^2*v/2)
  have A0 : 0 ≤ A := (Real.exp_pos _).le
  let I := Fintype.card Γ
  let C₁ := B^I+E*(I*133)
  let C₂ := I*(3072*(1+|τ|)^2*K)
  let C₃ := 256*((1+|b|)^5*(1+|τ|)^2)*A*L
  refine ⟨C₁+C₂+C₃+A*L, by positivity, fun {Ω _ _ _ P _ m Q s o a T δ t} ha hT h loss Tδ ht t1 => ?_⟩
  have T0 : 0 < T := by linarith
  have δ0 : 0 < δ := (by positivity : 0 < 1/T).trans_le Tδ
  have l1 : 1 ≤ 1/t^2 := by simpa using inv_pow_le ht t1 (k := 0) (l := 2) (by norm_num)
  have z1 : 1 ≤ 1/t^8 := by simpa using inv_pow_le ht t1 (k := 0) (l := 8) (by norm_num)
  have ψJ := hL ht o
  set ψ := product N η F t c o
  let χ w := cut T (traces Q a T s w)
  have χ0 w : 0 ≤ χ w := (cut_mem _ _).1
  have χ1 w : χ w ≤ 1 := (cut_mem _ _).2
  let g w := Complex.exp ((τ*s w : ℝ)*Complex.I)
  have ng w : ‖g w‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  let M w := ∏ r, mean (N r) (fun j => t*η r j) (F r) (inverseList (Q r w) a T) T
  have MB w : |M w| ≤ B^I := by
    simp only [M]
    rw [abs_prod]
    exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun r _ => mean_bound (hB r) _ _).trans_eq (by simp [I])
  let U w := common Q a T c o r₀ w
  let Λ r w := linear (Q r w) a T c (U w-o r) (slopeP (N r) (η r) (F r) t c (U w-o r))
    (slopeC (N r) (η r) (F r) t c (U w-o r))*others N η F t c o r (U w)
  let Z w := ∑ r, rest (Q r w) a T c (U w-o r)
  have e1 : ‖∫ w, g w*(M w : ℂ) ∂P-∫ w, (χ w : ℂ)*(g w*(ψ (U w) : ℂ)) ∂P-
      ∑ r, ∫ w, (χ w : ℂ)*(g w*(Λ r w : ℂ)) ∂P‖ ≤ C₁/t^8*δ := by
    rw [← FiniteMean.sub, ← FiniteMean.sum, ← FiniteMean.sub]
    have p w : ‖g w*(M w : ℂ)-(χ w : ℂ)*(g w*(ψ (U w) : ℂ))-∑ r, (χ w : ℂ)*(g w*(Λ r w : ℂ))‖ ≤
        B^I*(1-χ w)+E/t^8*(χ w*Z w) := by
      have e : g w*(M w : ℂ)-(χ w : ℂ)*(g w*(ψ (U w) : ℂ))-∑ r, (χ w : ℂ)*(g w*(Λ r w : ℂ)) =
          g w*(((1-χ w)*M w+χ w*(M w-ψ (U w)-∑ r, Λ r w) : ℝ) : ℂ) := by
        simp only [← mul_sum]; push_cast; ring
      rw [e, norm_mul, ng, one_mul, Complex.norm_real, Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (χ1 w)), mul_comm]
        exact mul_le_mul_of_nonneg_right (MB w) (sub_nonneg.2 (χ1 w))
      · rw [abs_mul, abs_of_nonneg (χ0 w), mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hE (fun r => Q r w) o (U w) ha hT ht t1) (χ0 w)
    integrate p
    have m := rest_mean hT h Tδ r₀
    change ∫ w, χ w*Z w ∂P ≤ _ at m
    mean_simp at loss
    calc _ ≤ B^I*δ+E/t^8*(I*(133*δ)) := by gcongr
      _ ≤ (1/t^8)*(B^I*δ)+E/t^8*(I*(133*δ)) :=
        add_le_add (le_mul_of_one_le_left (by positivity) z1) le_rfl
      _ = _ := by simp only [C₁]; ring
  have e2 : ‖∑ r, ∫ w, (χ w : ℂ)*(g w*(Λ r w : ℂ)) ∂P‖ ≤ C₂/t^8*δ := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun r _ => linear_mean h r₀ r τ l1 (hK ht t1 o r).1
      (hK ht t1 o r).2).trans_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul]; simp only [C₂, I]; field_simp
  have e3 := line_rate h hv.le δ0 (α := (r₀, 0, false)) rfl (b := b) (τ := τ) (by simp only [b]; field_simp) l1 ψJ
  have eU w : (traces Q a T s w).1 (r₀, 0, false)+(o r₀+c*wd ((r₀, 0, false) : Idx Γ)) = U w := by
    simp [traces, wd, U, common]; ring
  simp only [eU] at e3
  change ‖∫ w, (χ w : ℂ)*(g w*(ψ (U w) : ℂ)) ∂P-(∫ w, (χ w : ℂ)*g w ∂P)*(A*tiltedMean v b ψ)‖ ≤
    256*((1+|b|)^5*(1+|τ|)^2)*A*(L*(1/t^2)^3)*δ at e3
  have e3' : 256*((1+|b|)^5*(1+|τ|)^2)*A*(L*(1/t^2)^3)*δ ≤ C₃/t^8*δ := by
    have r1 : (1/t^2)^3 ≤ 1/t^8 := by
      rw [one_div_pow, ← pow_mul]; exact inv_pow_le ht t1 (by norm_num)
    calc _ ≤ 256*((1+|b|)^5*(1+|τ|)^2)*A*(L*(1/t^8))*δ := by gcongr
      _ = _ := by simp only [C₃]; ring
  have e4 : ‖(∫ w, (χ w : ℂ)*g w ∂P)*(A*tiltedMean v b ψ)-(∫ w, g w ∂P)*(A*tiltedMean v b ψ)‖ ≤ A*L/t^8*δ := by
    rw [← sub_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg A0, ← FiniteMean.sub]
    have l : ‖∫ w, (χ w : ℂ)*g w-g w ∂P‖ ≤ δ := (FiniteMean.norm_le fun w => by
      rw [← sub_one_mul, norm_mul, ng, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (χ1 w))]).trans loss
    calc _ ≤ δ*(A*L) := by gcongr; exact tiltedMean_bound ψJ.val
      _ ≤ 1/t^8*(δ*(A*L)) := le_mul_of_one_le_left (by positivity) z1
      _ = _ := by ring
  have split (x y z u v : ℂ) : x-v = (x-y-z)+z+(y-u)+(u-v) := by ring
  rw [split _ (∫ w, (χ w : ℂ)*(g w*(ψ (U w) : ℂ)) ∂P) (∑ r, ∫ w, (χ w : ℂ)*(g w*(Λ r w : ℂ)) ∂P)
    ((∫ w, (χ w : ℂ)*g w ∂P)*(A*tiltedMean v b ψ))]
  refine (norm_add₄_le).trans ((add_le_add (add_le_add (add_le_add e1 e2) (e3.trans e3')) e4).trans_eq ?_)
  ring

end SparseEdge.MicroLaw.Rate
