module

public import SparseEdge.Limit.Lead

@[expose] public section


/-! # The derivative of a mean when the time moves

Let the time T of the noise grow, let all blocks of Δ_q grow in proportion to T, except for one flat block a·1 with m
indices, whose Gram trace T²m/a² grows like T. The derivative of the mean of a test of the counts is then a sum of means
with the matrix Λ = 1 - a²/(Tm) D (`Lam`), where D is the projection to the block. On a word ⟨s, Λ w⟩ almost vanishes,
since the share of the block in a trace is T m/a². What remains is of order 1/T for short words (`lam`), and in the
derivative these terms cancel as well, up to order 1/T² (`balance`). -/

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ContDiff Matrix.Norms.Frobenius
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.Limit
open Resolvent MicroLaw MicroLaw.Process Pencil

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The matrix 1 - τD, where D is the projection to the block. -/
def Lam {n : Type} [Fintype n] [DecidableEq n] (S : Finset n) (τ : ℝ) : Big n :=
  1-(τ:ℂ) • (corner S false+corner S true)

section rules
variable {n : Type} [Fintype n] [DecidableEq n] {N : Noise} {κ : ι → ℝ} (hκ : ∀ q, 0 < κ q) (Δ : ι → Matrix n n ℂ)
  (T : ℝ) {s : Scal ι} (hs : s.Good)
include hκ hs

/-- All integrands are integrable. -/
lemma av_int (B : Big n) (w : Word ι) : Integrable (fun g : n × n × Fin N.c → ℝ =>
    s.ev κ (green κ Δ (√T • N.mat g))*(B*ev (green κ Δ (√T • N.mat g)) w).trace) (std (n × n × Fin N.c)) := by
  have cm : Continuous fun g : n × n × Fin N.c → ℝ => √T • N.mat g := by simp only [mat_sum]; fun_prop
  obtain ⟨c, C, hC⟩ := (term_smooth hκ Δ hs B w).nice.comp cm
  exact .of_bound c.aestronglyMeasurable C (.of_forall hC)

lemma av_sub (B B' : Big n) (w : Word ι) : av N κ Δ T s (B-B') w = av N κ Δ T s B w-av N κ Δ T s B' w := by
  rw [av, av, av, ← integral_sub (av_int hκ Δ T hs B w) (av_int hκ Δ T hs B' w)]
  simp only [sub_mul, trace_sub, mul_sub]

lemma av_add (B B' : Big n) (w : Word ι) : av N κ Δ T s (B+B') w = av N κ Δ T s B w+av N κ Δ T s B' w := by
  rw [av, av, av, ← integral_add (av_int hκ Δ T hs B w) (av_int hκ Δ T hs B' w)]
  simp only [add_mul, trace_add, mul_add]

/-- A word is the sum of its two halves. -/
lemma av_halves (B : Big n) (w : Word ι) :
    av N κ Δ T s B w = av N κ Δ T s B (.P false :: w)+av N κ Δ T s B (.P true :: w) := by
  have : half n false+half n true = 1 := by
    rw [half, half, diagonal_add, ← diagonal_one]; congr 1; ext i; cases i.isRight <;> simp
  rw [av_P, av_P, ← av_add hκ Δ T hs, ← mul_add, this, mul_one]

lemma av_Lam (S : Finset n) (τ : ℝ) (b : Bool) (w : Word ι) :
    av N κ Δ T s (Lam S τ) (.P b :: w) = av N κ Δ T s (half n b) w-τ*av N κ Δ T s (corner S b) w := by
  have : Lam S τ*half n b = half n b-(τ:ℂ) • corner S b := by
    rw [Lam, sub_mul, one_mul, Matrix.smul_mul, add_mul, corner_half, corner_half]; cases b <;> simp
  rw [av_P, this, av_sub hκ Δ T hs, av_smul]

end rules

variable {N : Noise} {κ : ι → ℝ} (hκ : ∀ q, 0 < κ q) {t : ℝ} {σ : ι → ι} (h : Symmetry N t σ κ)
include hκ h

/-- **The means with Λ are small.** The number c is iκ_q for the word M_q, one for words of degree two and zero for longer
words. -/
lemma lam {s : Scal ι} (hs : s.Good) (q : ι) (v z : Word ι) (r : ι) (hz : .M q :: v = z++[.M r]) (c : ℂ)
    (hc : ∃ C : ℝ, 0 ≤ C ∧ ∀ D : Box ι t σ, ‖av N κ D.Δ D.T s (cross D.S D.b) v
      +κ q*Complex.I*av N κ D.Δ D.T s (cross D.S D.b) (.M q :: v)-D.S.card/D.a*(c*mean N κ D.Δ D.T s)‖
        ≤ C*((1+D.T)/D.a)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D : Box ι t σ, 1 ≤ D.T → 0 < D.S.card →
      ‖av N κ D.Δ D.T s (Lam D.S (D.a^2/(D.T*D.S.card))) (.P D.b :: .M q :: v)+c/D.T*mean N κ D.Δ D.T s‖
        ≤ C*((1+D.T)/D.S.card) := by
  obtain ⟨A, A0, hA⟩ := lead hκ h hs q v z r hz
  obtain ⟨B, B0, hB⟩ := hc
  refine ⟨A+B, by positivity, fun D T1 hm => ?_⟩
  have a0 := D.a0
  have T0 : 0 < D.T := by linarith
  have m0 : (0:ℝ) < D.S.card := by exact_mod_cast hm
  have a := hA D
  have b := hB D
  set m : ℝ := (D.S.card : ℝ) with em
  set X := av N κ D.Δ D.T s (corner D.S D.b) (.M q :: v)
  set Y := av N κ D.Δ D.T s (half D.n D.b) (.M q :: v)
  set Z := av N κ D.Δ D.T s (cross D.S D.b) v+κ q*Complex.I*av N κ D.Δ D.T s (cross D.S D.b) (.M q :: v)
  set μ := mean N κ D.Δ D.T s
  have cm : ((D.S.card : ℕ) : ℂ) = (m:ℂ) := by simp [em]
  rw [cm] at a b
  have n1 : (D.a:ℂ) ≠ 0 := by exact_mod_cast a0.ne'
  have n2 : (D.T:ℂ) ≠ 0 := by exact_mod_cast T0.ne'
  have n3 : (m:ℂ) ≠ 0 := by exact_mod_cast m0.ne'
  have eq : av N κ D.Δ D.T s (Lam D.S (D.a^2/(D.T*m))) (.P D.b :: .M q :: v)+c/D.T*μ
      = -(((D.a^2/(D.T*m) : ℝ):ℂ)*(X-D.T*m/D.a^2*Y-Z/D.a)+((D.a/(D.T*m) : ℝ):ℂ)*(Z-m/D.a*(c*μ))) := by
    rw [av_Lam hκ _ _ hs]
    change Y-_*X+_ = _
    push_cast
    field_simp
    ring
  rw [eq, norm_neg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  calc _ ≤ D.a^2/(D.T*m)*(A*(D.T*(1+D.T)/D.a^2))+D.a/(D.T*m)*(B*((1+D.T)/D.a)) := by gcongr
    _ = A*((1+D.T)/m)+B*((1+D.T)/m)/D.T := by field_simp
    _ ≤ A*((1+D.T)/m)+B*((1+D.T)/m) := by gcongr; exact div_le_self (by positivity) T1
    _ = _ := by ring

/-- The word M_q. -/
lemma lam_one {s : Scal ι} (hs : s.Good) (q : ι) : ∃ C : ℝ, 0 ≤ C ∧ ∀ D : Box ι t σ, 1 ≤ D.T → 0 < D.S.card →
    ‖av N κ D.Δ D.T s (Lam D.S (D.a^2/(D.T*D.S.card))) [.P D.b, .M q]+κ q*Complex.I/D.T*mean N κ D.Δ D.T s‖
      ≤ C*((1+D.T)/D.S.card) := by
  refine lam hκ h hs q [] [] q rfl _ ?_
  obtain ⟨A, A0, hA⟩ := cross_one hκ h q hs
  have k := hκ q
  refine ⟨κ q*A, by positivity, fun D => ?_⟩
  have tr : (cross D.S D.b).trace = 0 := by
    rw [cross, corner, trace]
    refine sum_eq_zero fun i _ => ?_
    rw [Matrix.diag, diagonal_mul]; rcases i with i | i <;> simp [herm]
  rw [av_nil, tr, zero_mul, zero_add, show κ q*Complex.I*av N κ D.Δ D.T s (cross D.S D.b) [.M q]
    -D.S.card/D.a*(κ q*Complex.I*mean N κ D.Δ D.T s) = κ q*Complex.I*(av N κ D.Δ D.T s (cross D.S D.b) [.M q]
      -D.S.card/D.a*mean N κ D.Δ D.T s) by ring, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg k.le, mul_assoc]
  gcongr
  exact hA D

/-- The words M_q M_r. -/
lemma lam_two {s : Scal ι} (hs : s.Good) (q r : ι) : ∃ C : ℝ, 0 ≤ C ∧ ∀ D : Box ι t σ, 1 ≤ D.T → 0 < D.S.card →
    ‖av N κ D.Δ D.T s (Lam D.S (D.a^2/(D.T*D.S.card))) [.P D.b, .M q, .M r]+1/D.T*mean N κ D.Δ D.T s‖
      ≤ C*((1+D.T)/D.S.card) := by
  refine lam hκ h hs q [.M r] [.M q] r rfl _ ?_
  obtain ⟨A, A0, hA⟩ := cross_one hκ h r hs
  obtain ⟨B, B0, hB⟩ := cross_long hκ h (w := [.M q, .M r]) (by simp) hs
  have k := hκ q
  refine ⟨A+κ q*B, by positivity, fun D => ?_⟩
  rw [one_mul, add_sub_right_comm, add_mul, mul_assoc (κ q)]
  refine (norm_add_le _ _).trans (add_le_add (hA D) ?_)
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg k.le]
  gcongr
  exact hB D

/-- The words of degree at least three. -/
lemma lam_long {s : Scal ι} (hs : s.Good) (q : ι) (v z : Word ι) (r : ι) (hz : .M q :: v = z++[.M r])
    (hv : 1 < deg v) : ∃ C : ℝ, 0 ≤ C ∧ ∀ D : Box ι t σ, 1 ≤ D.T → 0 < D.S.card →
      ‖av N κ D.Δ D.T s (Lam D.S (D.a^2/(D.T*D.S.card))) (.P D.b :: .M q :: v)‖ ≤ C*((1+D.T)/D.S.card) := by
  obtain ⟨A, A0, hA⟩ := cross_long hκ h hv hs
  obtain ⟨B, B0, hB⟩ := cross_long hκ h (w := .M q :: v) (by simp; omega) hs
  have k := hκ q
  have := lam hκ h hs q v z r hz 0 ⟨A+κ q*B, by positivity, fun D => ?_⟩
  · simpa using this
  rw [zero_mul, mul_zero, sub_zero, add_mul, mul_assoc (κ q)]
  refine (norm_add_le _ _).trans (add_le_add (hA D) ?_)
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg k.le]
  gcongr
  exact hB D

/-- Boxes with time at least one and a nonempty block. -/
abbrev Big1 (ι : Type) (t : ℝ) (σ : ι → ι) : Type 1 := {D : Box ι t σ // 1 ≤ D.T ∧ 0 < D.S.card}

/-- The matrix Λ of a box. -/
def Box.L (D : Box ι t σ) : Big D.n := Lam D.S (D.a^2/(D.T*D.S.card))

omit [Fintype ι] [DecidableEq ι] hκ h in
/-- The size of the errors. -/
lemma Big1.pos (D : Big1 ι t σ) : 0 ≤ (1+D.1.T)/D.1.S.card := by have := D.2.1; positivity

/-- The long words, in both halves. -/
lemma long_word {s : Scal ι} (hs : s.Good) (c : Bool) (q : ι) (v z : Word ι) (r : ι) (hz : .M q :: v = z++[.M r])
    (hv : 1 < deg v) : ∃ C : ℝ, 0 ≤ C ∧ ∀ D : Big1 ι t σ,
      ‖av N κ D.1.Δ D.1.T s D.1.L (.P c :: .M q :: v)‖ ≤ C*((1+D.1.T)/D.1.S.card) := by
  obtain ⟨C, C0, hC⟩ := lam_long hκ h hs q v z r hz hv
  exact ⟨C, C0, fun ⟨D, hD⟩ => hC {D with b := c} hD.1 hD.2⟩

/-- The terms with long words in one step from [M_q, M_q]. -/
lemma long_terms {G : (ι → ℝ) → ℂ} (hG : (Scal.test G).Good) (q : ι) : ∃ C : ℝ, 0 ≤ C ∧ ∀ D : Big1 ι t σ,
    ((((Scal.test G).d κ).flatMap fun p => [(p.1, (.P false :: p.2++.P true :: [.M q, .M q] : Word ι)),
      (p.1, .P true :: p.2++.P false :: [.M q, .M q])]).map fun p => ‖av N κ D.1.Δ D.1.T p.1 D.1.L p.2‖).sum
      +|t| *((extra σ κ (.test G) [.M q, .M q]).map fun p => ‖av N κ D.1.Δ D.1.T p.1 D.1.L p.2‖).sum
      ≤ C*((1+D.1.T)/D.1.S.card) := by
  have sl (r : ι) : (Scal.test (slope κ G r)).Good := slope_good κ hG.1 hG.2 r
  obtain ⟨C, C0, hC⟩ := list_bound (D := Big1 ι t σ) (e := fun D => (1+D.1.T)/D.1.S.card)
    (f := fun p D => ‖av N κ D.1.Δ D.1.T p.1 D.1.L p.2‖)
    (((Scal.test G).d κ).flatMap fun p => [(p.1, (.P false :: p.2++.P true :: [.M q, .M q] : Word ι)),
      (p.1, .P true :: p.2++.P false :: [.M q, .M q])]) fun p hp => by
    obtain ⟨p', hp', hp⟩ := List.mem_flatMap.1 hp
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact long_word hκ h (sl r) false r _ [.M r, .M r, .P true, .M q] q rfl (by simp)
    · exact long_word hκ h (sl r) true r _ [.M r, .M r, .P false, .M q] q rfl (by simp)
  obtain ⟨C', C0', hC'⟩ := list_bound (D := Big1 ι t σ) (e := fun D => (1+D.1.T)/D.1.S.card)
    (f := fun p D => ‖av N κ D.1.Δ D.1.T p.1 D.1.L p.2‖) (extra σ κ (.test G) [.M q, .M q]) fun p hp => by
    rcases List.mem_append.1 hp with hp | hp <;> obtain ⟨p', hp', hp⟩ := List.mem_flatMap.1 hp
    · simp only [splits, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp' hp
      rcases hp' with rfl | rfl <;> rcases hp with rfl | rfl
      · exact long_word hκ h hG false (σ q) _ [.M (σ q), .P true, .M q] q rfl (by simp)
      · exact long_word hκ h hG true (σ q) _ [.M (σ q), .P false, .M q] q rfl (by simp)
      · exact long_word hκ h hG false (σ q) _ [.M (σ q), .M (σ q), .P true] q rfl (by simp)
      · exact long_word hκ h hG true (σ q) _ [.M (σ q), .M (σ q), .P false] q rfl (by simp)
    · obtain ⟨r, -, rfl⟩ := List.mem_map.1 hp'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact long_word hκ h (sl r) false (σ r) _ [.M (σ r), .M (σ r), .P true, .M q] q rfl (by simp)
      · exact long_word hκ h (sl r) true (σ r) _ [.M (σ r), .M (σ r), .P false, .M q] q rfl (by simp)
  refine ⟨C+|t| * C', by positivity, fun D => ?_⟩
  linarith [hC D, mul_le_mul_of_nonneg_left (hC' D) (abs_nonneg t)]

/-- **The terms of the derivative cancel** up to 4iκ_q⟨s⟩/T and an error that tends to zero as m → ∞. -/
theorem balance {G : (ι → ℝ) → ℂ} (hG : (Scal.test G).Good) (q : ι) : ∃ C : ℝ, 0 ≤ C ∧ ∀ D : Big1 ι t σ,
    ‖av N κ D.1.Δ D.1.T (.test G) (D.1.L*herm (D.1.Δ q)) [.M q, .M q]+av N κ D.1.Δ D.1.T (.test G) 1 [.M q]
      +κ q*Complex.I*av N κ D.1.Δ D.1.T (.test G) 1 [.M q, .M q]
      +4*(κ q*Complex.I)/D.1.T*mean N κ D.1.Δ D.1.T (.test G)‖ ≤ C*((1+D.1.T)^2/D.1.S.card) := by
  have g1 (c : Bool) : (Scal.tr (.test G) [.P c, .M q]).Good := ⟨hG, by simp⟩
  have g2 (c : Bool) : (Scal.tr (.test G) [.P c, .M q, .M q]).Good := ⟨hG, by simp⟩
  obtain ⟨A, A0, hA⟩ := lam_one hκ h hG q
  obtain ⟨B, B0, hB⟩ := lam_two hκ h hG q q
  choose A' A0' hA' using fun c => lam_one hκ h (g2 c) q
  choose B' B0' hB' using fun c => lam_two hκ h (g1 c) q q
  obtain ⟨E, E0, hE⟩ := long_terms hκ h hG q
  have k := hκ q
  refine ⟨2*A+κ q*(2*B)+(A' true+A' false)+(B' true+B' false)+E,
    by have := A0' true; have := A0' false; have := B0' true; have := B0' false; positivity, fun ⟨D, T1, hm⟩ => ?_⟩
  have T0 : 0 < D.T := by linarith
  have m0 : (0:ℝ) < D.S.card := by exact_mod_cast hm
  set e := (1+D.T)/D.S.card with he
  have e0 : 0 ≤ e := by positivity
  have l := hE ⟨D, T1, hm⟩
  let s : Scal ι := .test G
  let f (p : Scal ι × Word ι) : ℂ := av N κ D.Δ D.T p.1 D.L p.2
  let μ := mean N κ D.Δ D.T s
  let R : List (Scal ι × Word ι) := (s.d κ).flatMap fun p => [(p.1, .P false :: p.2++.P true :: [.M q, .M q]),
    (p.1, .P true :: p.2++.P false :: [.M q, .M q])]
  have step := av_step_sym h hκ D.closed D.T0 hG D.L q [.M q]
  have e₁ : ((next κ s [.M q, .M q]).map f).sum
      = f (.tr s [.P true, .M q], [.P false, .M q, .M q])+f (.tr s [.P false, .M q], [.P true, .M q, .M q])
        +f (.tr s [.P true, .M q, .M q], [.P false, .M q])+f (.tr s [.P false, .M q, .M q], [.P true, .M q])
        +(R.map f).sum := by
    simp only [next, splits, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.map_append,
      List.sum_append, List.sum_cons, List.sum_nil, R]
    ring
  have h₁ := av_halves hκ D.Δ D.T hG (N := N) D.L [.M q]
  have h₂ := av_halves hκ D.Δ D.T hG (N := N) D.L [.M q, .M q]
  have h₃ := av_halves hκ D.Δ D.T hG (N := N) 1 [.M q]
  have h₄ := av_halves hκ D.Δ D.T hG (N := N) 1 [.M q, .M q]
  have k₁ (c : Bool) := (mean_tr N κ D.Δ D.T s [.P c, .M q]).symm
  have k₂ (c : Bool) := (mean_tr N κ D.Δ D.T s [.P c, .M q, .M q]).symm
  have ne : (D.T:ℂ) ≠ 0 := by exact_mod_cast T0.ne'
  let u (c : Bool) : ℂ := f (s, [.P c, .M q])+κ q*Complex.I/D.T*μ
  let v (c : Bool) : ℂ := f (s, [.P c, .M q, .M q])+1/D.T*μ
  let x (c d : Bool) : ℂ := f (.tr s [.P d, .M q, .M q], [.P c, .M q])
    +κ q*Complex.I/D.T*mean N κ D.Δ D.T (.tr s [.P d, .M q, .M q])
  let y (c d : Bool) : ℂ := f (.tr s [.P d, .M q], [.P c, .M q, .M q])+1/D.T*mean N κ D.Δ D.T (.tr s [.P d, .M q])
  have a (c : Bool) : ‖u c‖ ≤ A*e := hA {D with b := c} T1 hm
  have b (c : Bool) : ‖v c‖ ≤ B*e := hB {D with b := c} T1 hm
  have a' (c d : Bool) : ‖x c d‖ ≤ A' d*e := hA' d {D with b := c} T1 hm
  have b' (c d : Bool) : ‖y c d‖ ≤ B' d*e := hB' d {D with b := c} T1 hm
  let z : ℂ := (R.map f).sum+t*((extra σ κ s [.M q, .M q]).map f).sum
  have eq : av N κ D.Δ D.T s (D.L*herm (D.Δ q)) [.M q, .M q]+av N κ D.Δ D.T s 1 [.M q]
      +κ q*Complex.I*av N κ D.Δ D.T s 1 [.M q, .M q]+4*(κ q*Complex.I)/D.T*μ
      = u false+u true+κ q*Complex.I*(v false+v true)+D.T*(x false true+x true false+(y false true+y true false)+z) := by
    rw [step, h₃, h₄, k₁, k₁, k₂, k₂, h₁, h₂]
    change _+D.T*(((next κ s [.M q, .M q]).map f).sum+_)+_+_+_ = _
    rw [e₁]
    simp only [u, v, x, y, z, f]
    field_simp
    ring
  refine (congrArg norm eq).trans_le ?_
  have z' : ‖z‖ ≤ E*e := by
    refine (norm_add_le _ _).trans (le_trans (add_le_add (norm_list_sum _ _) ?_) l)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_list_sum _ _) (abs_nonneg t)
  have w₁ : ‖u false+u true‖ ≤ 2*A*e := (norm_add_le _ _).trans (by linarith [a false, a true])
  have w₂ : ‖κ q*Complex.I*(v false+v true)‖ ≤ κ q*(2*B)*e := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg k.le, mul_assoc]
    gcongr
    exact (norm_add_le _ _).trans (by linarith [b false, b true])
  have w₃ : ‖x false true+x true false+(y false true+y true false)+z‖
      ≤ ((A' true+A' false)+(B' true+B' false)+E)*e := by
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _)
      (norm_add_le _ _))) z').trans ?_)
    linarith [a' false true, a' true false, b' false true, b' true false]
  have c₁ : 0 ≤ 2*A+κ q*(2*B) := by positivity
  have c₂ : 0 ≤ (A' true+A' false)+(B' true+B' false)+E := by
    have := A0' true; have := A0' false; have := B0' true; have := B0' false; positivity
  calc _ ≤ 2*A*e+κ q*(2*B)*e+D.T*((((A' true+A' false)+(B' true+B' false)+E)*e)) := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add w₁ w₂)) ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg T0.le]
        gcongr
    _ = (2*A+κ q*(2*B))*e*1+(((A' true+A' false)+(B' true+B' false)+E)*e)*D.T := by ring
    _ ≤ (2*A+κ q*(2*B))*e*(1+D.T)+(((A' true+A' false)+(B' true+B' false)+E)*e)*(1+D.T) := by
        gcongr <;> linarith
    _ = _ := by rw [he]; ring

end SparseEdge.Limit
