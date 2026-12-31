module

public import SparseEdge.Process.Endpoint
public import SparseEdge.Rate.Replacement
public import SparseEdge.Rate.Score
public import SparseEdge.Rate.Tilted

@[expose] public section


/-! # The microscopic limit with a rate

`edgeMean` is the mean of exp(iτH) times a product of tests of the counts at the shifts z_r and the widths tη_r, for
the sparse matrix. `limitMean` is its counterpart for the limit law: the Gaussian pair (P,H), and given P the functional
of the Gaussian matrix at each shift. The theorem `eventual_rate` bounds the difference by C t⁻⁸ n^(65ζ-1/8) for each small
ζ > 0 and n^(-1/64) ≤ t ≤ 1. The time is T = n^(1/8), called `long`. The steps are the replacement of the entries, the
passage to lists, the mixture of the tilted matrices, and the law of the number of edges. Each costs at most a small power
of n times 1/T. -/
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ContDiff NNReal ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.MicroLaw.Rate
open Resolvent Drift Replace
open SingularValues hiding scale
open Closing hiding rate
open Replace.Decor hiding mass

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {J : Γ → Type*} [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)]
  {η : ∀ r, J r → ℝ} {F : ∀ r, (J r → ℝ) → ℝ}

/-- The mean of exp(iτH) times the tests of the counts, for the sparse matrix with the shifts z_r at the widths tη. -/
def edgeMean (d : ℝ) (η : ∀ r, J r → ℝ) (F : ∀ r, (J r → ℝ) → ℝ) (τ t : ℝ) (n : ℕ) (z : Γ → ℂ) : ℂ :=
  ∫ w, Complex.exp ((τ*score d (d/n) w : ℝ)*Complex.I)*
    ((∏ r, F r fun j => reg (t*η r j) (((scale n : ℂ)⁻¹) • shifted d (z r) w) : ℝ) : ℂ)
    ∂bernoulliMatrix n (edgeProb d.toNNReal n)

/-- The same mean for the limit law, with the offsets o_r. -/
def limitMean (d : ℝ) (Z : Γ → Noise) (η : ∀ r, J r → ℝ) (F : ∀ r, (J r → ℝ) → ℝ) (τ t : ℝ) (o : Γ → ℝ) : ℂ :=
  ∫ p, Complex.exp ((τ*p.2 : ℝ)*Complex.I)*(product Z η F t (d/(d-1)) o p.1 : ℂ) ∂gaussPair (1/(d-1)) (1/√d)

/-- The real and imaginary parts of a mean with a wave. -/
lemma wave_parts {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (τ : ℝ) (H X : Ω → ℝ) :
    ∫ w, Complex.exp ((τ*H w : ℝ)*Complex.I)*(X w : ℂ) ∂P =
      (∫ w, Real.cos (τ*H w)*X w ∂P : ℝ)+(∫ w, Real.sin (τ*H w)*X w ∂P : ℝ)*Complex.I := by
  rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_mul_const, ← integral_add .of_finite .of_finite]
  refine integral_congr_ae (.of_forall fun w => ?_)
  simp only [Complex.exp_ofReal_mul_I]; push_cast; ring

/-- Two means with a wave are close if their real and imaginary parts are. -/
lemma wave_close {a b a' b' E : ℝ} (h : |a-a'| ≤ E) (h' : |b-b'| ≤ E) :
    ‖((a:ℂ)+b*Complex.I)-(a'+b'*Complex.I)‖ ≤ 2*E := by
  rw [show ((a:ℂ)+b*Complex.I)-(a'+b'*Complex.I) = ((a-a' : ℝ):ℂ)+((b-b' : ℝ):ℂ)*Complex.I by push_cast; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  linarith

/-- The mean of the second differences. -/
lemma bend_mean {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {Q : Γ → Ω → Matrix (Fin m) (Fin m) ℂ} {s : Ω → ℝ} {o : Γ → ℝ}
    {a T c v ρ δ : ℝ} (h : Tested P (traces Q a T s) (fun α => o α.1+c*wd α) prim T v ρ δ)
    (loss : ∫ w, 1-cut T (traces Q a T s w) ∂P ≤ δ) :
    ∫ w, ∑ r, min 1 (matrixBend (Q r w) a T) ∂P ≤ Fintype.card Γ*(5*δ) := by
  have wk (r : Γ) (k : Fin 3) : wd (r, k, false) = k+1 := by simp [wd]
  let χ w := cut T (traces Q a T s w)
  have hχ w : χ w ∈ Set.Icc (0:ℝ) 1 := cut_mem _ _
  let U r (k : Fin 3) w := matrixTest (Q r w) a T (k+1)+(o r+c*(k+1))
  have mean r k : |∫ w, U r k w*χ w ∂P| ≤ δ := by
    have := h.mean (α := (r, k, false)) rfl
    simp only [traces, wk] at this; exact this
  rw [FiniteMean.sum]
  refine (sum_le_sum fun r _ => ?_).trans_eq (by rw [sum_const, card_univ, nsmul_eq_mul])
  have p (w) : min 1 (matrixBend (Q r w) a T) ≤ (1-χ w)+(U r 0 w*χ w-2*(U r 1 w*χ w)+U r 2 w*χ w) := by
    have e : matrixBend (Q r w) a T = U r 0 w-2*U r 1 w+U r 2 w := by simp [U, matrixBend]; ring_nf
    rw [e, show U r 0 w*χ w-2*(U r 1 w*χ w)+U r 2 w*χ w = (U r 0 w-2*U r 1 w+U r 2 w)*χ w by ring]
    generalize U r 0 w-2*U r 1 w+U r 2 w = y
    nlinarith only [mul_le_mul_of_nonneg_left (min_le_left 1 y) (sub_nonneg.2 (hχ w).2),
      mul_le_mul_of_nonneg_left (min_le_right 1 y) (hχ w).1]
  integrate p
  change ∫ w, 1-χ w ∂P ≤ δ at loss
  mean_simp at loss
  linarith [abs_le.1 (mean r 0), abs_le.1 (mean r 1), abs_le.1 (mean r 2)]

/-! ### The time and the error -/

/-- The time n^(1/8). -/
abbrev long : ℕ → ℝ := power (1/8)
/-- The error n^(65ζ)/T. -/
def loss (ζ : ℝ) (n : ℕ) : ℝ := (n:ℝ)^(65*ζ-1/8)

lemma long_eq {n : ℕ} (hn : 0 < n) : long n = (n:ℝ)^(1/8:ℝ) := power_eq (by norm_num) hn

lemma loss_nonneg (ζ : ℝ) (n : ℕ) : 0 ≤ loss ζ n := Real.rpow_nonneg (Nat.cast_nonneg n) _

/-- Smaller powers of n^ζ over the time are at most the error. -/
lemma power_loss {ζ k : ℝ} (ζ0 : 0 < ζ) (hk : k ≤ 65) {n : ℕ} (hn : 0 < n) : (n:ℝ)^(k*ζ)/long n ≤ loss ζ n := by
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [long_eq hn, ← Real.rpow_sub (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le n1 (by nlinarith)

lemma time_loss {ζ : ℝ} (ζ0 : 0 < ζ) {n : ℕ} (hn : 0 < n) : 1/long n ≤ loss ζ n := by
  simpa using power_loss ζ0 (k := 0) (by norm_num) hn

/-- The logarithmic loss D of the equation for tests. -/
def slack (ζ : ℝ) (n : ℕ) : ℝ := (n:ℝ)^(13*ζ)

/-- The refined identity at the time n^(1/8). -/
lemma sparse_long {d : ℝ≥0} (hd : 1 < (d:ℝ)) {z : Γ → ℕ → ℂ} {o : Γ → ℕ → ℝ} {O : ℝ} (ho : ∀ r n, |o r n| ≤ O)
    (rad : ∀ᶠ n : ℕ in atTop, ∀ r, ‖z r n‖^2 = 1+o r n/√n) {ζ : ℝ} (ζ0 : 0 < ζ) (ζ1 : ζ ≤ 1/1000) :
    ∀ᶠ n in atTop, Sparse d long scale z o (loss ζ) (slack ζ) n := by
  obtain ⟨C, C0, h⟩ := TraceLaw.entrance_at (x := z) hd ho rad (by norm_num : (0:ℝ) < 1/8) le_rfl
  refine sparse_balance_at ζ0 (by linarith) le_rfl ?_ (.of_forall fun n => le_rfl) hd ho rad ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact ⟨le_rfl, Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by linarith)⟩
  · filter_upwards [h, subpower_small (Green.Micro.sp_const C) ζ0, eventually_gt_atTop 0] with n h c hn
    refine h.trans ((div_le_div_of_nonneg_right ?_ (power_pos _ n).le).trans (power_loss ζ0 (k := 1) (by norm_num) hn))
    rwa [one_mul]

/-- The equation for tests at the time n^(1/8). -/
lemma sparse_tested {d : ℝ} (hd : 1 < d) (O : ℝ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ {z : Γ → ℕ → ℂ} {o : Γ → ℕ → ℝ} {n : ℕ} {ζ : ℝ},
    0 < n → 0 < ζ → (∀ r, |o r n| ≤ O) → Sparse d long scale z o (loss ζ) (slack ζ) n →
    Tested (tiltedLaw d long n) (traces (fun r => tiltedQ d (long n) (z r n)) (scale n) (long n) (S d long n))
      (fun α => o α.1 n+d/(d-1)*wd α) prim (long n) (1/(d-1)) (1/√d) (C*loss ζ n) ∧
    ∫ w, 1-cut (long n) (traces (fun r => tiltedQ d (long n) (z r n)) (scale n) (long n) (S d long n) w)
      ∂tiltedLaw d long n ≤ C*loss ζ n := by
  have c0 : 0 < d/(d-1) := div_pos (by linarith) (by linarith)
  obtain ⟨C, C0, h⟩ := identity_tests (Idx Γ) O (d/(d-1)*3) 1 zero_le_one
  refine ⟨2*C+1, by linarith, fun {z o n ζ} hn ζ0 ho i => ?_⟩
  have l0 := loss_nonneg ζ n
  obtain ⟨Om, q⟩ := i.identity
  have key := h q (power_one _ _) i.small.1 i.small.2 i.crude (fun α => ho α.1) (fun α => by
      rw [abs_of_pos (mul_pos c0 (wd_bound α).1)]; exact mul_le_mul_of_nonneg_left (wd_bound α).2 c0.le)
    (by rw [abs_of_nonneg (by positivity)]; exact (div_le_one (by positivity)).2 (Real.one_le_sqrt.2 hd.le))
  constructor
  · refine fun φ M tφ hφ α hα => (key φ M tφ hφ α hα).trans (mul_le_mul_of_nonneg_left ?_ tφ.nonneg)
    calc _ ≤ C*(loss ζ n+loss ζ n) := by gcongr; exact power_loss ζ0 (by norm_num) hn
      _ ≤ _ := by linarith
  · refine (cutoff_loss i.trace).trans ?_
    linarith [mul_nonneg C0 l0]

/-! ### The four steps -/

/-- The mean of exp(iτS) times a function of the tilted matrix, at the time n^(1/8). -/
def tiltedWave (d τ : ℝ) (n : ℕ) (M : Sample n → ℝ) : ℂ :=
  ∫ w, Complex.exp ((τ*S d long n w : ℝ)*Complex.I)*(M w : ℂ) ∂tiltedLaw d long n

/-- The product of the tests, averaged over the Gaussian matrices. -/
def smoothProduct (d : ℝ) (Z : Γ → Noise) (η : ∀ r, J r → ℝ) (F : ∀ r, (J r → ℝ) → ℝ) (t : ℝ) (n : ℕ) (z : Γ → ℂ)
    (w : Sample n) : ℝ :=
  ∏ r, smoothMean (Z r) (fun j => t*η r j) (F r) (tiltedQ d (long n) (z r) w) (scale n) (long n)

/-- The product of the means over the lists of the matrices. -/
def listProduct (d : ℝ) (Z : Γ → Noise) (η : ∀ r, J r → ℝ) (F : ∀ r, (J r → ℝ) → ℝ) (t : ℝ) (n : ℕ) (z : Γ → ℂ)
    (w : Sample n) : ℝ :=
  ∏ r, mean (Z r) (fun j => t*η r j) (F r) (inverseList (tiltedQ d (long n) (z r) w) (scale n) (long n)) (long n)

/-- The Gaussian mean which belongs to the entrance law, times the constant exp(b²v/2), where vb = ρτ. -/
def gaussFactor (d : ℝ) (Z : Γ → Noise) (η : ∀ r, J r → ℝ) (F : ∀ r, (J r → ℝ) → ℝ) (τ t : ℝ) (o : Γ → ℝ) : ℂ :=
  Real.exp ((1/√d*τ/(1/(d-1)))^2*(1/(d-1))/2)*
    tiltedMean (1/(d-1)) (1/√d*τ/(1/(d-1))) (product Z η F t (d/(d-1)) o)

/-- The error of all steps. -/
def Small (e C t : ℝ) (u v : ℂ) : Prop := ‖u-v‖ ≤ C/t^8*e

lemma Small.trans {e C C' t : ℝ} {u v w : ℂ} (h : Small e C t u v) (h' : Small e C' t v w) : Small e (C+C') t u w :=
  (norm_sub_le_norm_sub_add_norm_sub u v w).trans ((add_le_add h h').trans_eq (by ring))

/-- Smaller powers of 1/t and smaller errors are allowed. -/
lemma small_of {e e' C t : ℝ} {u v : ℂ} (hC : 0 ≤ C) (ht : 0 < t) (t1 : t ≤ 1) {k : ℕ} (hk : k ≤ 8) (e0 : 0 ≤ e')
    (he : e' ≤ e) (h : ‖u-v‖ ≤ C/t^k*e') : Small e C t u v :=
  h.trans (mul_le_mul (div_le_div_of_nonneg_left hC (by positivity) (pow_le_pow_of_le_one ht.le t1 hk)) he e0
    (by positivity))

section
variable {d : ℝ≥0} (hd : 1 < (d:ℝ)) {z : Γ → ℕ → ℂ} {o : Γ → ℕ → ℝ} {O : ℝ} (ho : ∀ r n, |o r n| ≤ O)
  (rad : ∀ᶠ n : ℕ in atTop, ∀ r, ‖z r n‖^2 = 1+o r n/√n) {Z : Γ → Noise}
  (he : ∀ r j, 0 < η r j) (hF : ∀ r, ContDiff ℝ ∞ (F r)) (hs : ∀ r, HasCompactSupport (F r)) (τ : ℝ)
  {ζ : ℝ} (ζ0 : 0 < ζ) (ζ1 : ζ ≤ 1/1000)
include hd ho rad he hF hs ζ0 ζ1

/-- Step 1, the replacement of the entries. -/
lemma step_noise {α g : ℝ} (A : Apart z Z α g) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ t, (n:ℝ)^(-(1/64):ℝ) ≤ t → t ≤ 1 →
    Small (loss ζ n) C t (edgeMean d η F τ t n fun r => z r n)
      (tiltedWave d τ n (smoothProduct d Z η F t n fun r => z r n)) := by
  obtain ⟨C₁, C₁0, h₁⟩ := replacement_rate hd ho rad A he hF hs (flat_cos τ) ζ0 ζ1
  obtain ⟨C₂, C₂0, h₂⟩ := replacement_rate hd ho rad A he hF hs (flat_sin τ) ζ0 ζ1
  refine ⟨2*(C₁+C₂), by positivity, ?_⟩
  filter_upwards [h₁, h₂, power_slow le_rfl, eventually_gt_atTop 0] with n h₁ h₂ T8 hn t t0 t1
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have tp : 0 < t := (by positivity : 0 < (n:ℝ)^(-(1/64):ℝ)).trans_le t0
  have E0 : 0 ≤ long n*unitError n t ((n:ℝ)^ζ) := by unfold unitError; have := power_pos (1/8) n; positivity
  have h₁ := (h₁ long (power_pos _ n) T8 t t0 t1).trans (b := _) (c := (C₁+C₂)/t^2*(long n*unitError n t ((n:ℝ)^ζ)))
    (by gcongr; linarith)
  have h₂ := (h₂ long (power_pos _ n) T8 t t0 t1).trans (b := _) (c := (C₁+C₂)/t^2*(long n*unitError n t ((n:ℝ)^ζ)))
    (by gcongr; linarith)
  refine small_of (k := 5) (by positivity) tp t1 (by norm_num) (e' := (n:ℝ)^(47*ζ)/long n) (by
    have := power_pos (1/8) n; positivity) (power_loss ζ0 (by norm_num) hn) ?_
  rw [edgeMean, tiltedWave, wave_parts, wave_parts]
  refine (wave_close h₁ h₂).trans_eq ?_
  have e : ((n:ℝ)^ζ)^47 = (n:ℝ)^(47*ζ) := by rw [← Real.rpow_mul_natCast n0.le]; push_cast; ring_nf
  have q : long n*(n:ℝ)^(-(1/4):ℝ) = 1/long n := by rw [long_eq hn]; scale []
  rw [unitError, e]
  calc _ = 2*(C₁+C₂)/t^5*((n:ℝ)^(47*ζ)*(long n*(n:ℝ)^(-(1/4):ℝ))) := by field_simp
    _ = _ := by rw [q, mul_one_div]

omit hd ho rad hs ζ0 ζ1 in
/-- The passage to the lists at one size, in terms of the second differences. -/
lemma lists_point {B β t : ℝ} (B1 : 1 ≤ B) (hB : ∀ r x, ‖F r x‖ ≤ B) (tp : 0 < t) {n : ℕ} {x : Γ → ℂ}
    (kind : ∀ r, Z r = complexNoise ∨ Z r = realNoise ∧ (x r).im = 0)
    (bend : ∫ w, ∑ r, min 1 (matrixBend (tiltedQ d (long n) (x r) w) (scale n) (long n)) ∂tiltedLaw d long n ≤ β) :
    ‖tiltedWave d τ n (smoothProduct d Z η F t n x)-tiltedWave d τ n (listProduct d Z η F t n x)‖ ≤
      2*(B*(B^Fintype.card Γ*(24*B*β))) := by
  have fr {f : ℝ → ℝ} (hf : ∀ y, |f y| ≤ 1) :
      |∫ w, f (τ*S d long n w)*smoothProduct d Z η F t n x w ∂tiltedLaw d long n-
        ∫ w, f (τ*S d long n w)*listProduct d Z η F t n x w ∂tiltedLaw d long n| ≤
        B*(B^Fintype.card Γ*(24*B*β)) := by
    refine (joint_frame_error (tiltedLaw d long n) (fun r => tiltedQ (d:ℝ) (long n) (x r)) Z
      (fun r => (kind r).imp_right fun h => ⟨h.1, tilted_real h.2 d (long n)⟩)
      (scale_pos n) (power_pos _ n) B1 (fun r j => mul_pos tp (he r j)) (fun r => (hF r).continuous) hB
      (fun w => (hf _).trans B1)).trans ?_
    gcongr
  rw [tiltedWave, tiltedWave, wave_parts, wave_parts]
  exact wave_close (fr Real.abs_cos_le_one) (fr Real.abs_sin_le_one)

/-- Step 2, from the matrices to their lists. -/
lemma step_lists (kind : ∀ r, Z r = complexNoise ∨ Z r = realNoise ∧ ∀ n, (z r n).im = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ t, 0 < t → t ≤ 1 →
      Small (loss ζ n) C t (tiltedWave d τ n (smoothProduct d Z η F t n fun r => z r n))
        (tiltedWave d τ n (listProduct d Z η F t n fun r => z r n)) := by
  obtain ⟨C₄, C₄1, h₄⟩ := sparse_tested (Γ := Γ) hd O
  obtain ⟨B, B1, hB⟩ := common_bound he hF hs
  have B0 : 0 ≤ B := by linarith
  refine ⟨2*(B*(B^Fintype.card Γ*(24*B*(Fintype.card Γ*(5*C₄))))), by positivity, ?_⟩
  filter_upwards [sparse_long hd ho rad ζ0 ζ1, eventually_gt_atTop 0] with n inp hn t tp t1
  obtain ⟨test, small⟩ := h₄ hn ζ0 (fun r => ho r n) inp
  have key := lists_point (Z := Z) he hF τ B1 hB tp (fun r => (kind r).imp_right fun h => ⟨h.1, h.2 n⟩)
    (bend_mean (o := fun r => o r n) test small)
  exact small_of (k := 0) (by positivity) tp t1 (by norm_num) (loss_nonneg ζ n) le_rfl (key.trans_eq (by ring))

/-- Step 3, the mixture of the tilted matrices. -/
lemma step_mixture (r₀ : Γ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ t, 0 < t → t ≤ 1 →
    Small (loss ζ n) C t (tiltedWave d τ n (listProduct d Z η F t n fun r => z r n))
      ((∫ w, Complex.exp ((τ*S d long n w : ℝ)*Complex.I) ∂tiltedLaw d long n)*
        gaussFactor d Z η F τ t fun r => o r n) := by
  have d1 : 0 < (d:ℝ)-1 := by linarith
  have c0 : 0 < (d:ℝ)/(d-1) := div_pos (by linarith) d1
  obtain ⟨C₃, C₃0, h₃⟩ := tilted_rate he hF hs Z c0.le (by positivity : 0 < 1/((d:ℝ)-1)) (ρ := 1/√(d:ℝ)) τ r₀
  obtain ⟨C₄, C₄1, h₄⟩ := sparse_tested (Γ := Γ) hd O
  refine ⟨C₃*C₄, by positivity, ?_⟩
  filter_upwards [sparse_long hd ho rad ζ0 ζ1, eventually_gt_atTop 0] with n inp hn t tp t1
  obtain ⟨test, small⟩ := h₄ hn ζ0 (fun r => ho r n) inp
  have l0 := loss_nonneg ζ n
  refine small_of (k := 8) (by positivity) tp t1 (by norm_num) l0 le_rfl ?_
  exact (h₃ (o := fun r => o r n) (scale_pos n) (power_one _ n) test small
    ((time_loss ζ0 hn).trans (le_mul_of_one_le_left l0 C₄1)) tp t1).trans_eq (by ring)

omit ho rad ζ1 in
/-- Step 4, the number of edges. -/
lemma step_score (o : Γ → ℕ → ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ t, 0 < t → t ≤ 1 →
    Small (loss ζ n) C t ((∫ w, Complex.exp ((τ*S d long n w : ℝ)*Complex.I) ∂tiltedLaw d long n)*
      gaussFactor d Z η F τ t fun r => o r n) (limitMean d Z η F τ t fun r => o r n) := by
  have d1 : 0 < (d:ℝ)-1 := by linarith
  have c0 : 0 < (d:ℝ)/(d-1) := div_pos (by linarith) d1
  have v0 : 0 < 1/((d:ℝ)-1) := by positivity
  have hr : (1/√(d:ℝ))^2 ≤ 1/((d:ℝ)-1) := by
    rw [div_pow, Real.sq_sqrt (by linarith), one_pow]; exact one_div_le_one_div_of_le d1 (by linarith)
  obtain ⟨C₅, C₅0, h₅⟩ := score_rate hd τ
  obtain ⟨L, L0, hL⟩ := product_regular he hF hs Z c0.le
  let E := Real.exp ((1/√(d:ℝ)*τ/(1/((d:ℝ)-1)))^2*(1/((d:ℝ)-1))/2)
  have E0 : 0 ≤ E := (Real.exp_pos _).le
  refine ⟨C₅*(E*L), by positivity, ?_⟩
  filter_upwards [h₅, power_slow le_rfl, eventually_gt_atTop 0] with n h₅ T8 hn t tp t1
  have h₅ := h₅ long (power_one _ n) T8
  have T0 := power_pos (1/8) n
  have cont : Continuous (product Z η F t ((d:ℝ)/(d-1)) fun r => o r n) := by
    unfold product
    exact continuous_finsetProd _ fun r _ => (limitA_continuous (fun j => mul_pos tp (he r j)) (hF r) (hs r) (Z r)
      c0.le).comp (continuous_id.sub continuous_const)
  refine small_of (k := 0) (by positivity) tp t1 (by norm_num) (e' := 1/long n) (by positivity) (time_loss ζ0 hn) ?_
  rw [limitMean, pair_line v0 hr (b := 1/√(d:ℝ)*τ/(1/((d:ℝ)-1))) (by field_simp) cont, gaussFactor, ← sub_mul, norm_mul,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg E0]
  have tm := tiltedMean_bound (v := 1/((d:ℝ)-1)) (b := 1/√(d:ℝ)*τ/(1/((d:ℝ)-1))) (hL tp fun r => o r n)
  calc _ ≤ C₅/long n*(E*L) := by gcongr
    _ = _ := by ring

/-- **The microscopic limit with a rate**, for the widths tη with n^(-1/64) ≤ t ≤ 1. -/
theorem eventual_rate (kind : ∀ r, Z r = complexNoise ∨ Z r = realNoise ∧ ∀ n, (z r n).im = 0) {α g : ℝ}
    (A : Apart z Z α g) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ t, (n:ℝ)^(-(1/64):ℝ) ≤ t → t ≤ 1 →
      ‖edgeMean d η F τ t n (fun r => z r n)-limitMean d Z η F τ t (fun r => o r n)‖ ≤ C/t^8*loss ζ n := by
  obtain ⟨C₁, c₁, h₁⟩ := step_noise hd ho rad he hF hs τ ζ0 ζ1 A
  cases isEmpty_or_nonempty Γ with
  | inl h =>
    obtain ⟨C, C0, score⟩ := score_rate hd τ
    have hr : (1/√d)^2 ≤ 1/((d:ℝ)-1) := by
      rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    have eq := gaussPair_char hr 0 τ
    simp only [zero_mul, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add, neg_div] at eq
    refine ⟨C₁+C, by positivity, ?_⟩
    filter_upwards [h₁, score, power_slow le_rfl, eventually_gt_atTop 0] with n h₁ score T8 hn t t0 t1
    have tp : 0 < t := (Real.rpow_pos_of_pos (by exact_mod_cast hn) _).trans_le t0
    have T0 := power_pos (1/8) n
    refine (h₁ t t0 t1).trans (small_of (k := 0) C0 tp t1 (by norm_num) (e' := 1/long n) (by positivity)
      (time_loss ζ0 hn) ?_)
    simp only [tiltedWave, smoothProduct, limitMean, product, Fintype.prod_empty, Complex.ofReal_one, mul_one,
      eq, ← Complex.ofReal_exp, pow_zero, div_one, mul_one_div]
    exact score long (power_one _ n) T8
  | inr h =>
    let r₀ := Classical.arbitrary Γ
    obtain ⟨C₂, c₂, h₂⟩ := step_lists hd ho rad he hF hs τ ζ0 ζ1 kind
    obtain ⟨C₃, c₃, h₃⟩ := step_mixture (Z := Z) hd ho rad he hF hs τ ζ0 ζ1 r₀
    obtain ⟨C₄, c₄, h₄⟩ := step_score (Z := Z) hd he hF hs τ ζ0 o
    refine ⟨C₁+C₂+C₃+C₄, by positivity, ?_⟩
    filter_upwards [h₁, h₂, h₃, h₄, eventually_gt_atTop 0] with n h₁ h₂ h₃ h₄ hn t t0 t1
    have n0 : (0:ℝ) < n := by exact_mod_cast hn
    have tp : 0 < t := (by positivity : 0 < (n:ℝ)^(-(1/64):ℝ)).trans_le t0
    exact (((h₁ t t0 t1).trans (h₂ t tp t1)).trans (h₃ t tp t1)).trans (h₄ t tp t1)

end

end SparseEdge.MicroLaw.Rate
