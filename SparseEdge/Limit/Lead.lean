module

public import SparseEdge.Limit.Block

@[expose] public section


/-! # The traces over a flat block

Let the matrices Δ_q have a common block a·1 with m indices, let D_b be the projection to this block in one half of the
Hermitization, and Z_b = D_b (herm 1). Two integrations by parts compute ⟨s, D_b w⟩ for a word w = M_q v that ends in a
resolvent (`lead`):

    ⟨s, D_b w⟩ = (T m/a²) ⟨s, P_b w⟩ + a⁻¹ (⟨s, Z_b v⟩ + iκ_q ⟨s, Z_b w⟩) + O(a⁻²).

The constant does not depend on m or on the matrices. The number m enters only through Tr D_b = m, when an integration by
parts uses up the word. So the share of the block in a trace is T m/a². The terms with Z_b are O(a⁻¹) for words of degree
at least two (`cross_long`), and ⟨s, Z_b M_q⟩ = (m/a) ⟨s⟩ + O(a⁻¹) (`cross_one`). -/

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ContDiff Matrix.Norms.Frobenius
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.Limit
open Resolvent MicroLaw MicroLaw.Process Pencil

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### Words that end in a resolvent -/

omit [Fintype ι] [DecidableEq ι] in
/-- The pairs of a word that ends in a resolvent. -/
lemma splits_end (z : Word ι) (r : ι) :
    splits (z++[.M r]) = (splits z).map (fun p => (p.1, p.2++[.M r]))++[(z++[.M r], [.M r])] := by
  induction z with
  | nil => simp [splits]
  | cons l z ih => cases l <;> simp [splits, ih]

/-- The words in the derivative of a scalar have positive degree. -/
lemma d_deg (κ : ι → ℝ) (s : Scal ι) {q : Scal ι × Word ι} (hq : q ∈ s.d κ) : 0 < deg q.2 := by
  induction s generalizing q with
  | test G => obtain ⟨q, -, rfl⟩ := List.mem_map.1 hq; simp
  | tr s w ih =>
    rcases List.mem_append.1 hq with h | h <;> obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
    · exact ih (q := p) hp
    · have := splits_deg hp; simp; omega

/-- The terms of one step for a word that ends in a resolvent: all but two contain a word of degree at least two. -/
lemma next_end (κ : ι → ℝ) (s : Scal ι) (z : Word ι) (r : ι) :
    ∃ L : List (Scal ι × Word ι), (∀ p ∈ L, p ∈ next κ s (z++[.M r]) ∧ 1 < deg p.2) ∧
      ∀ f : Scal ι × Word ι → ℂ, ((next κ s (z++[.M r])).map f).sum = (L.map f).sum
        +(f (.tr s (.P true :: (z++[.M r])), [.P false, .M r])+f (.tr s (.P false :: (z++[.M r])), [.P true, .M r])) := by
  let A := (splits z).flatMap fun p => [((.tr s (.P true :: p.1) : Scal ι), (.P false :: (p.2++[.M r]) : Word ι)),
    (.tr s (.P false :: p.1), .P true :: (p.2++[.M r]))]
  let B := (s.d κ).flatMap fun p => [(p.1, (.P false :: p.2++.P true :: (z++[.M r]) : Word ι)),
    (p.1, .P true :: p.2++.P false :: (z++[.M r]))]
  have e : next κ s (z++[.M r]) = A++[(.tr s (.P true :: (z++[.M r])), [.P false, .M r]),
      (.tr s (.P false :: (z++[.M r])), [.P true, .M r])]++B := by
    simp [next, splits_end, A, B, List.flatMap_map]
  refine ⟨A++B, fun p hp => ⟨?_, ?_⟩, fun f => ?_⟩
  · rw [e]; rcases List.mem_append.1 hp with h | h <;> simp [h]
  · rcases List.mem_append.1 hp with h | h <;> obtain ⟨q, hq, h⟩ := List.mem_flatMap.1 h
    · have := (splits_deg hq).2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simp <;> omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      have := d_deg κ s hq
      rcases h with rfl | rfl <;> simp <;> omega
  · rw [e]; simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring

/-- The additional terms for real noise contain words of degree at least two. -/
lemma extra_deg (σ : ι → ι) (κ : ι → ℝ) {s : Scal ι} (hs : s.Good) {w : Word ι} (hw : 0 < deg w)
    {p : Scal ι × Word ι} (hp : p ∈ extra σ κ s w) : 1 < deg p.2 := by
  rcases List.mem_append.1 hp with h | h <;> obtain ⟨r, hr, h⟩ := List.mem_flatMap.1 h
  · have := splits_deg hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp <;> omega
  · have := s.d_good κ hs hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp <;> omega

/-! ### Means -/

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The mean of a scalar. -/
def mean (N : Noise) (κ : ι → ℝ) (Δ : ι → Matrix n n ℂ) (T : ℝ) (s : Scal ι) : ℂ :=
  ∫ g, s.ev κ (green κ Δ (√T • N.mat g)) ∂(std (n × n × Fin N.c))

section rules
variable (N : Noise) (κ : ι → ℝ) (Δ : ι → Matrix n n ℂ) (T : ℝ) (s : Scal ι)

lemma av_smul (c : ℂ) (B : Big n) (w : Word ι) : av N κ Δ T s (c • B) w = c*av N κ Δ T s B w := by
  rw [av, av, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun g => ?_)
  simp only [Matrix.smul_mul, trace_smul, smul_eq_mul]; ring

lemma av_P (B : Big n) (b : Bool) (w : Word ι) : av N κ Δ T s B (.P b :: w) = av N κ Δ T s (B*half n b) w := by
  simp [av, Matrix.mul_assoc]

lemma av_nil (B : Big n) : av N κ Δ T s B [] = B.trace*mean N κ Δ T s := by
  rw [av, mean, ← integral_const_mul]; simp [mul_comm]

lemma av_zero (w : Word ι) : av N κ Δ T s (0 : Big n) w = 0 := by simp [av]

lemma mean_tr (w : Word ι) : mean N κ Δ T (.tr s w) = av N κ Δ T s 1 w := by simp [av, mean, Scal.ev]

end rules

/-- A pencil with a flat block. -/
structure Box (ι : Type) (t : ℝ) (σ : ι → ι) : Type 1 where
  n : Type
  [fin : Fintype n]
  [dec : DecidableEq n]
  Δ : ι → Matrix n n ℂ
  S : Finset n
  b : Bool
  T : ℝ
  a : ℝ
  closed : Closed t σ Δ
  flat : Flat S a Δ
  T0 : 0 ≤ T
  a0 : 0 < a

attribute [instance] Box.fin Box.dec

variable {N : Noise} {κ : ι → ℝ} (hκ : ∀ q, 0 < κ q) {t : ℝ} {σ : ι → ι} (h : Symmetry N t σ κ)
include hκ h

/-- One integration by parts with Z_b. -/
lemma cross_step (D : Box ι t σ) {s : Scal ι} (hs : s.Good) (q : ι) (v : Word ι) :
    D.a*av N κ D.Δ D.T s (cross D.S D.b) (.M q :: v) = av N κ D.Δ D.T s (corner D.S D.b) v
      +κ q*Complex.I*av N κ D.Δ D.T s (corner D.S D.b) (.M q :: v)
      +D.T*(((next κ s (.M q :: v)).map fun p => av N κ D.Δ D.T p.1 (corner D.S D.b) p.2).sum
        +t*((extra σ κ s (.M q :: v)).map fun p => av N κ D.Δ D.T p.1 (corner D.S D.b) p.2).sum) := by
  rw [← av_step_sym h hκ D.closed D.T0 hs, corner_herm D.flat, av_smul]

/-- One integration by parts with D_b. -/
lemma corner_step (D : Box ι t σ) {s : Scal ι} (hs : s.Good) (q : ι) (v : Word ι) :
    D.a*av N κ D.Δ D.T s (corner D.S D.b) (.M q :: v) = av N κ D.Δ D.T s (cross D.S D.b) v
      +κ q*Complex.I*av N κ D.Δ D.T s (cross D.S D.b) (.M q :: v)
      +D.T*(((next κ s (.M q :: v)).map fun p => av N κ D.Δ D.T p.1 (cross D.S D.b) p.2).sum
        +t*((extra σ κ s (.M q :: v)).map fun p => av N κ D.Δ D.T p.1 (cross D.S D.b) p.2).sum) := by
  rw [← av_step_sym h hκ D.closed D.T0 hs, cross_herm D.flat, av_smul]

/-- The terms after one step with Z_b, without the first one. -/
lemma cross_rest {s : Scal ι} (hs : s.Good) (q : ι) (v : Word ι) : ∃ C : ℝ, 0 ≤ C ∧ ∀ D : Box ι t σ,
    ‖D.a*av N κ D.Δ D.T s (cross D.S D.b) (.M q :: v)-av N κ D.Δ D.T s (corner D.S D.b) v‖ ≤ C*(1+D.T) := by
  obtain ⟨A, A0, hA⟩ := corner_bound N hκ hs (w := .M q :: v) (by simp)
  have one (r : Scal ι × Word ι) (h1 : r.1.Good) (h2 : 0 < deg r.2) : ∃ C : ℝ, 0 ≤ C ∧ ∀ D : Box ι t σ,
      ‖av N κ D.Δ D.T r.1 (corner D.S D.b) r.2‖ ≤ C*1 := by
    obtain ⟨C, C0, hC⟩ := corner_bound N hκ h1 h2
    exact ⟨C, C0, fun D => by simpa using hC _ _ _ _ _⟩
  obtain ⟨C, C0, hC⟩ := list_bound (D := Box ι t σ) (e := fun _ => 1) (next κ s (.M q :: v)) fun r hr =>
    one r (next_good κ hs hr).1 (next_good κ hs hr).2
  obtain ⟨C', C0', hC'⟩ := list_bound (D := Box ι t σ) (e := fun _ => 1) (extra σ κ s (.M q :: v)) fun r hr =>
    one r (extra_good σ κ hs hr).1 (extra_good σ κ hs hr).2
  have k := hκ q
  refine ⟨κ q*A+(C+|t| * C'), by positivity, fun D => ?_⟩
  have T0 := D.T0
  rw [cross_step hκ h D hs, add_assoc, add_sub_cancel_left]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg k.le,
    Complex.norm_real, Real.norm_of_nonneg T0]
  have x := norm_new_terms hκ h (next κ s (.M q :: v)) (extra σ κ s (.M q :: v))
    fun p => av N κ D.Δ D.T p.1 (corner D.S D.b) p.2
  have y : ‖(((next κ s (.M q :: v)).map fun p => av N κ D.Δ D.T p.1 (corner D.S D.b) p.2).sum
      +t*((extra σ κ s (.M q :: v)).map fun p => av N κ D.Δ D.T p.1 (corner D.S D.b) p.2).sum)‖ ≤ C+|t| * C' := by
    have := mul_le_mul_of_nonneg_left (hC' D) (abs_nonneg t)
    linarith [hC D]
  have z := mul_le_mul_of_nonneg_left (hA D.n D.Δ D.T D.S D.b) k.le
  have : 0 ≤ C+|t| * C' := by positivity
  nlinarith [mul_le_mul_of_nonneg_left y T0, mul_nonneg (mul_nonneg k.le A0) T0]

/-- The means with Z_b are small for words of degree at least two. -/
lemma cross_long {w : Word ι} (hw : 1 < deg w) {s : Scal ι} (hs : s.Good) : ∃ C : ℝ, 0 ≤ C ∧ ∀ D : Box ι t σ,
    ‖av N κ D.Δ D.T s (cross D.S D.b) w‖ ≤ C*((1+D.T)/D.a) := by
  induction w with
  | nil => simp at hw
  | cons l w ih =>
    cases l with
    | P c =>
      obtain ⟨C, C0, hC⟩ := ih hw
      refine ⟨C, C0, fun D => ?_⟩
      have p : 0 ≤ C*((1+D.T)/D.a) := by have := D.T0; have := D.a0; positivity
      rw [av_P, cross_half]
      split_ifs
      · rw [av_zero, norm_zero]; exact p
      · exact hC D
    | M q =>
      obtain ⟨A, A0, hA⟩ := cross_rest hκ h hs q w
      obtain ⟨B, B0, hB⟩ := corner_bound N hκ hs (w := w) (by simp at hw; omega)
      refine ⟨A+B, by positivity, fun D => ?_⟩
      have a0 := D.a0
      have T0 := D.T0
      have := norm_add_le (D.a*av N κ D.Δ D.T s (cross D.S D.b) (.M q :: w)-av N κ D.Δ D.T s (corner D.S D.b) w)
        (av N κ D.Δ D.T s (corner D.S D.b) w)
      rw [sub_add_cancel, norm_mul, Complex.norm_real, Real.norm_of_nonneg a0.le] at this
      rw [← mul_div_assoc, le_div_iff₀ a0, mul_comm]
      nlinarith [hA D, hB D.n D.Δ D.T D.S D.b, mul_nonneg B0 T0]

/-- The mean with Z_b for one resolvent. -/
lemma cross_one (q : ι) {s : Scal ι} (hs : s.Good) : ∃ C : ℝ, 0 ≤ C ∧ ∀ D : Box ι t σ,
    ‖av N κ D.Δ D.T s (cross D.S D.b) [.M q]-D.S.card/D.a*mean N κ D.Δ D.T s‖ ≤ C*((1+D.T)/D.a) := by
  obtain ⟨A, A0, hA⟩ := cross_rest hκ h hs q []
  refine ⟨A, A0, fun D => ?_⟩
  have a0 := D.a0
  have := hA D
  have e : av N κ D.Δ D.T s (cross D.S D.b) [.M q]-D.S.card/D.a*mean N κ D.Δ D.T s
      = (D.a:ℂ)⁻¹*(D.a*av N κ D.Δ D.T s (cross D.S D.b) [.M q]-av N κ D.Δ D.T s (corner D.S D.b) []) := by
    have : (D.a:ℂ) ≠ 0 := by exact_mod_cast a0.ne'
    rw [av_nil, corner_trace]; field_simp
  rw [e, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg a0.le, ← mul_div_assoc, inv_mul_eq_div]
  gcongr

/-- **The leading terms of a trace over the block.** The word M_q v has to end in a resolvent. -/
theorem lead {s : Scal ι} (hs : s.Good) (q : ι) (v z : Word ι) (r : ι) (hz : .M q :: v = z++[.M r]) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D : Box ι t σ,
      ‖av N κ D.Δ D.T s (corner D.S D.b) (.M q :: v)-D.T*D.S.card/D.a^2*av N κ D.Δ D.T s (half D.n D.b) (.M q :: v)
        -(av N κ D.Δ D.T s (cross D.S D.b) v+κ q*Complex.I*av N κ D.Δ D.T s (cross D.S D.b) (.M q :: v))/D.a‖
        ≤ C*(D.T*(1+D.T)/D.a^2) := by
  let w : Word ι := .M q :: v
  have good (b : Bool) : (Scal.tr s (.P b :: w)).Good := ⟨hs, by simp [w]⟩
  obtain ⟨L, hL, e⟩ := next_end κ s z r
  rw [← hz] at hL e
  have long (r : Scal ι × Word ι) (h1 : r.1.Good) (h2 : 1 < deg r.2) := cross_long hκ h h2 h1
  obtain ⟨C, C0, hC⟩ := list_bound (D := Box ι t σ) (e := fun D => (1+D.T)/D.a) L fun r hr =>
    long r (next_good κ hs (hL r hr).1).1 (hL r hr).2
  obtain ⟨C', C0', hC'⟩ := list_bound (D := Box ι t σ) (e := fun D => (1+D.T)/D.a) (extra σ κ s w) fun r hr =>
    long r (extra_good σ κ hs hr).1 (extra_deg σ κ hs (by simp [w]) hr)
  choose A A0 hA using fun b => cross_one hκ h r (good b)
  refine ⟨C+(A true+A false)+|t| * C', by have := A0 true; have := A0 false; positivity, fun D => ?_⟩
  have a0 := D.a0
  have T0 := D.T0
  let f (p : Scal ι × Word ι) : ℂ := av N κ D.Δ D.T p.1 (cross D.S D.b) p.2
  let R := f (.tr s (.P D.b :: w), [.M r])
  let μ := av N κ D.Δ D.T s (half D.n D.b) w
  have special : f (.tr s (.P true :: w), [.P false, .M r])+f (.tr s (.P false :: w), [.P true, .M r]) = R := by
    simp only [f, R, av_P, cross_half]
    cases D.b <;> simp [av_zero]
  have eμ : mean N κ D.Δ D.T (.tr s (.P D.b :: w)) = μ := by rw [mean_tr, av_P, one_mul]
  have b₁ : ‖(L.map f).sum‖ ≤ C*((1+D.T)/D.a) := (norm_list_sum _ _).trans (hC D)
  have b₂ : ‖((extra σ κ s w).map f).sum‖ ≤ C'*((1+D.T)/D.a) := (norm_list_sum _ _).trans (hC' D)
  have b₃ : ‖R-D.S.card/D.a*μ‖ ≤ (A true+A false)*((1+D.T)/D.a) := by
    rw [← eμ]
    refine (hA D.b D).trans ?_
    gcongr
    cases D.b
    · linarith [A0 true]
    · linarith [A0 false]
  have key := corner_step hκ h D hs q v
  rw [e, special] at key
  have ne : (D.a:ℂ) ≠ 0 := by exact_mod_cast a0.ne'
  have eq : av N κ D.Δ D.T s (corner D.S D.b) (.M q :: v)-D.T*D.S.card/D.a^2*μ
        -(av N κ D.Δ D.T s (cross D.S D.b) v+κ q*Complex.I*av N κ D.Δ D.T s (cross D.S D.b) (.M q :: v))/D.a
      = (D.T/D.a : ℝ)*((L.map f).sum+(R-D.S.card/D.a*μ)+t*((extra σ κ s w).map f).sum) := by
    push_cast
    field_simp
    linear_combination (D.a:ℂ)*key
  refine (congrArg norm eq).trans_le ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ D.T/D.a*(C*((1+D.T)/D.a)+(A true+A false)*((1+D.T)/D.a)+|t| * (C'*((1+D.T)/D.a))) := by
        gcongr
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add b₁ b₃)) ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        gcongr
    _ = _ := by field_simp

end SparseEdge.Limit
