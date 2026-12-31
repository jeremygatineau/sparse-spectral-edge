module

public import SparseEdge.Pencil.Contract
public import SparseEdge.Pencil.Flip

@[expose] public section


/-! # One integration by parts

Let K_q = Δ_q + √T N with one Gaussian matrix N, and M_q its resolvent at the width κ_q.
For a scalar s, a word w and a fixed matrix B let `av` be the mean of s Tr(B w). The equation
D_q M_q = 1 + iκ_q M_q - √T (herm N) M_q with D_q = herm Δ_q and integration by parts give the exact identity
(`av_step_sym`)

    ⟨s, B D_q M_q w⟩ = ⟨s, B w⟩ + iκ_q ⟨s, B M_q w⟩ + T (Σ ⟨s', B w'⟩ + t Σ' ⟨s', B w'⟩).

The first sum runs over the list `next s (M_q w)`, the second one over `extra s (M_q w)`. The number t is E g² for the
entries g of N, so t = 0 for circular noise (`av_step`) and t = 1 for real noise. If t ≠ 0, the family has to be closed
under conjugation. All scalars in the lists are good and all words have positive degree (`next_good`, `extra_good`). -/

open MeasureTheory ProbabilityTheory Matrix Finset Function
open scoped ContDiff Matrix.Norms.Frobenius ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.Pencil
open Resolvent MicroLaw MicroLaw.Process

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : Type*} [Fintype n] [DecidableEq n]

/-- The resolvents of the pencil at the matrix Q. -/
def green (κ : ι → ℝ) (Δ : ι → Matrix n n ℂ) (Q : Matrix n n ℂ) (q : ι) : Big n := res (κ q) (Δ q+Q)

/-- The new terms after one integration by parts. -/
def next (κ : ι → ℝ) (s : Scal ι) (w : Word ι) : List (Scal ι × Word ι) :=
  (splits w).flatMap (fun p => [(.tr s (.P true :: p.1), .P false :: p.2), (.tr s (.P false :: p.1), .P true :: p.2)])
    ++ (s.d κ).flatMap fun p => [(p.1, .P false :: p.2++.P true :: w), (p.1, .P true :: p.2++.P false :: w)]

lemma next_good (κ : ι → ℝ) {s : Scal ι} (hs : s.Good) {w : Word ι} {p : Scal ι × Word ι} (hp : p ∈ next κ s w) :
    p.1.Good ∧ 0 < deg p.2 := by
  rcases List.mem_append.1 hp with h | h <;> obtain ⟨r, hr, h⟩ := List.mem_flatMap.1 h
  · have := splits_deg hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> exact ⟨⟨hs, by simpa using this.1⟩, by simpa using this.2⟩
  · have := s.d_good κ hs hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> exact ⟨this.1, by simp; omega⟩

lemma green_smooth {κ : ι → ℝ} (hκ : ∀ q, 0 < κ q) (Δ : ι → Matrix n n ℂ) (q : ι) :
    Smooth (fun Q => green κ Δ Q q) fun Q X => -(green κ Δ Q q*herm X*green κ Δ Q q) := smooth_res (hκ q) (Δ q)

lemma green_trace {κ : ι → ℝ} (hκ : ∀ q, 0 < κ q) (Δ : ι → Matrix n n ℂ) (q : ι) (Q : Matrix n n ℂ) :
    (green κ Δ Q q).trace.re = 0 := by
  simp only [trace, Matrix.diag, Complex.re_sum]
  refine sum_eq_zero fun j _ => ?_
  rw [green, res_diag (hκ q)]; simp

/-- The transposed resolvents of a family that is closed under conjugation, at a real matrix Q. -/
lemma green_transpose {t : ℝ} {σ : ι → ι} {κ : ι → ℝ} {N : Noise} (h : Symmetry N t σ κ) {Δ : ι → Matrix n n ℂ}
    (hΔ : Closed t σ Δ) {Q : Matrix n n ℂ} (hQ : t ≠ 0 → Q.map conj = Q) (ht : t ≠ 0) (q : ι) :
    (green κ Δ Q q)ᵀ = green κ Δ Q (σ q) := by
  have : (Δ q+Q).map conj = Δ (σ q)+Q := by
    rw [hΔ ht, Matrix.map_add _ (map_add _), hQ ht]
  rw [green, green, h.width ht, ← res_conj, this]

/-- The mean of a scalar times the trace of a word with a fixed matrix B. -/
def av (N : Noise) (κ : ι → ℝ) (Δ : ι → Matrix n n ℂ) (T : ℝ) (s : Scal ι) (B : Big n) (w : Word ι) : ℂ :=
  ∫ g, s.ev κ (green κ Δ (√T • N.mat g))*(B*ev (green κ Δ (√T • N.mat g)) w).trace ∂(std (n × n × Fin N.c))

/-- The integrand is nice, so all means exist. -/
lemma term_smooth {κ : ι → ℝ} (hκ : ∀ q, 0 < κ q) (Δ : ι → Matrix n n ℂ) {s : Scal ι} (hs : s.Good) (B : Big n)
    (w : Word ι) : Smooth (fun Q => s.ev κ (green κ Δ Q)*(B*ev (green κ Δ Q) w).trace)
      fun Q X => -((s.d κ).map fun p => p.1.ev κ (green κ Δ Q)*(herm X*ev (green κ Δ Q) p.2).trace).sum
          *(B*ev (green κ Δ Q) w).trace
        +s.ev κ (green κ Δ Q)
          *(B*-((splits w).map fun p => ev (green κ Δ Q) p.1*herm X*ev (green κ Δ Q) p.2).sum).trace := by
  have const : Smooth (fun _ : Matrix n n ℂ => B) fun _ _ => 0 :=
    ⟨nice_const B, fun _ => nice_const 0, fun _ _ => hasDerivAt_const _ _⟩
  exact (smooth_scal (green_smooth hκ Δ) κ (fun q Q => green_trace hκ Δ q Q) hs).mul
    ((smooth_tr (const.mul (smooth_ev (green_smooth hκ Δ) w))).congr (fun _ => rfl) fun Q X => by simp)

variable {N : Noise}

/-- The divergence that comes from integration by parts is the sum over `next` and `extra`. -/
lemma divergence_sym {t : ℝ} (h : ∑ a, N.e a^2 = t) {σ : ι → ι} (κ : ι → ℝ) (A : ι → Big n)
    (hA : t ≠ 0 → ∀ q, (A q)ᵀ = A (σ q)) (s : Scal ι) (B : Big n) (w : Word ι) :
    ∑ p, (-((s.d κ).map fun r => r.1.ev κ A*(herm (unitDir N p)*ev A r.2).trace).sum
        *(B*herm (unitDir N p)*ev A w).trace
      +s.ev κ A*(B*herm (unitDir N p)
        *-((splits w).map fun r => ev A r.1*herm (unitDir N p)*ev A r.2).sum).trace)
      = -(((next κ s w).map fun r => r.1.ev κ A*(B*ev A r.2).trace).sum
        +t*((extra σ κ s w).map fun r => r.1.ev κ A*(B*ev A r.2).trace).sum) := by
  -- the transposed matrix in the second contraction
  have tr (y : Word ι) (b c : Bool) (V : Big n) : (t:ℂ)*(B*(half n b*((ev A y)ᵀ*(half n c*V)))).trace
      = t*(B*(half n b*(ev A (flip σ y)*(half n c*V)))).trace := by
    by_cases ht : t = 0
    · simp [ht]
    · rw [ev_flip (hA ht)]
  have one (y : Word ι) (V : Big n) :
      ∑ p, (herm (unitDir N p)*ev A y).trace*(B*herm (unitDir N p)*V).trace
      = (B*(half n false*(ev A y*(half n true*V)))).trace+(B*(half n true*(ev A y*(half n false*V)))).trace
        +t*((B*(half n false*(ev A (flip σ y)*(half n true*V)))).trace
          +(B*(half n true*(ev A (flip σ y)*(half n false*V)))).trace) := by
    have := congrArg (fun X => (B*X*V).trace) (contract_trace_sym h (ev A y))
    simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, trace_sum, trace_smul, smul_eq_mul,
      mul_add, add_mul, trace_add, Matrix.mul_assoc, tr] at this ⊢
    exact this
  have two (y : Word ι) (V : Big n) : ∑ p, (B*herm (unitDir N p)*(ev A y*herm (unitDir N p)*V)).trace
      = (half n true*ev A y).trace*(B*(half n false*V)).trace+(half n false*ev A y).trace*(B*(half n true*V)).trace
        +t*((B*(half n false*(ev A (flip σ y)*(half n true*V)))).trace
          +(B*(half n true*(ev A (flip σ y)*(half n false*V)))).trace) := by
    have := congrArg (fun X => (B*X*V).trace) (contract_mid_sym h (ev A y))
    simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, trace_sum, trace_smul, smul_eq_mul,
      mul_add, add_mul, trace_add, Matrix.mul_assoc, tr] at this ⊢
    exact this
  let f (r : Scal ι × Word ι) : ℂ := r.1.ev κ A*(B*ev A r.2).trace
  have left (L : List (Word ι × Word ι)) : ∑ p, s.ev κ A*(B*herm (unitDir N p)
      *(L.map fun r : Word ι × Word ι => ev A r.1*herm (unitDir N p)*ev A r.2).sum).trace
      = ((L.flatMap fun p => [(.tr s (.P true :: p.1), .P false :: p.2), (.tr s (.P false :: p.1), .P true :: p.2)]).map
          f).sum+t*((L.flatMap fun p => [(s, .P false :: flip σ p.1++.P true :: p.2),
            (s, .P true :: flip σ p.1++.P false :: p.2)]).map f).sum := by
    induction L with
    | nil => simp
    | cons r L ih =>
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append, trace_add,
        mul_add, sum_add_distrib, List.map_nil, List.sum_nil] at ih ⊢
      rw [ih, ← mul_sum, two]
      simp only [f, Scal.ev, ev_P, List.cons_append, ev_append]
      ring
  have right (L : List (Scal ι × Word ι)) :
      ∑ p, (L.map fun r : Scal ι × Word ι => r.1.ev κ A*(herm (unitDir N p)*ev A r.2).trace).sum
        *(B*herm (unitDir N p)*ev A w).trace
      = ((L.flatMap fun p => [(p.1, .P false :: p.2++.P true :: w), (p.1, .P true :: p.2++.P false :: w)]).map f).sum
        +t*((L.flatMap fun p => [(p.1, .P false :: flip σ p.2++.P true :: w),
          (p.1, .P true :: flip σ p.2++.P false :: w)]).map f).sum := by
    induction L with
    | nil => simp
    | cons r L ih =>
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append, add_mul,
        sum_add_distrib, List.map_nil, List.sum_nil, mul_assoc] at ih ⊢
      have o := one r.2 (ev A w)
      simp only [Matrix.mul_assoc] at o ih ⊢
      rw [ih, ← mul_sum, o]
      simp only [f, ev_P, List.cons_append, ev_append]
      ring
  simp only [trace_neg, neg_mul, mul_neg, sum_add_distrib, sum_neg_distrib, ← neg_add, left, right, next, extra,
    List.map_append, List.sum_append, f]
  ring

lemma divergence (h : ∑ a, N.e a^2 = 0) (κ : ι → ℝ) (A : ι → Big n) (s : Scal ι) (B : Big n) (w : Word ι) :
    ∑ p, (-((s.d κ).map fun r => r.1.ev κ A*(herm (unitDir N p)*ev A r.2).trace).sum
        *(B*herm (unitDir N p)*ev A w).trace
      +s.ev κ A*(B*herm (unitDir N p)
        *-((splits w).map fun r => ev A r.1*herm (unitDir N p)*ev A r.2).sum).trace)
      = -((next κ s w).map fun r => r.1.ev κ A*(B*ev A r.2).trace).sum := by
  simpa using divergence_sym (t := 0) (σ := id) (by simpa using h) κ A (fun h => (h rfl).elim) s B w

/-- **One integration by parts.** -/
theorem av_step_sym {t : ℝ} {σ : ι → ι} {κ : ι → ℝ} (h : Symmetry N t σ κ) (hκ : ∀ q, 0 < κ q)
    {Δ : ι → Matrix n n ℂ} (hΔ : Closed t σ Δ) {T : ℝ} (hT : 0 ≤ T) {s : Scal ι} (hs : s.Good) (B : Big n) (q : ι)
    (w : Word ι) :
    av N κ Δ T s (B*herm (Δ q)) (.M q :: w) = av N κ Δ T s B w+κ q*Complex.I*av N κ Δ T s B (.M q :: w)
      +T*(((next κ s (.M q :: w)).map fun p => av N κ Δ T p.1 B p.2).sum
        +t*((extra σ κ s (.M q :: w)).map fun p => av N κ Δ T p.1 B p.2).sum) := by
  have eq (Q : Matrix n n ℂ) : herm (Δ q)*green κ Δ Q q
      = 1+(κ q*Complex.I) • green κ Δ Q q-herm Q*green κ Δ Q q := by
    have := res_right (hκ q) (Δ q+Q)
    rw [shift, herm_add, sub_mul, add_mul, Matrix.smul_mul, one_mul] at this
    rw [← this, green]; abel
  let μ := std (n × n × Fin N.c)
  let X (g : n × n × Fin N.c → ℝ) : Matrix n n ℂ := √T • N.mat g
  let φ (p : n × n × Fin N.c) (Q : Matrix n n ℂ) : ℂ :=
    s.ev κ (green κ Δ Q)*(B*herm (unitDir N p)*ev (green κ Δ Q) (.M q :: w)).trace
  have cm : Continuous X := by simp only [X, mat_sum]; fun_prop
  have int {f : Matrix n n ℂ → ℂ} (h : Nice f) : Integrable (fun g => f (X g)) μ := by
    obtain ⟨c, C, hC⟩ := h.comp cm
    exact .of_bound c.aestronglyMeasurable C (.of_forall hC)
  have parts (p) := parts_dir N √T (term_smooth hκ Δ hs (B*herm (unitDir N p)) (.M q :: w)) p
  have split (g : n × n × Fin N.c → ℝ) :
      s.ev κ (green κ Δ (X g))*(B*herm (Δ q)*ev (green κ Δ (X g)) (.M q :: w)).trace
        = s.ev κ (green κ Δ (X g))*(B*ev (green κ Δ (X g)) w).trace
          +κ q*Complex.I*(s.ev κ (green κ Δ (X g))*(B*ev (green κ Δ (X g)) (.M q :: w)).trace)
          -√T*∑ p, (g p:ℂ)*φ p (X g) := by
    have noise : herm (X g) = (√T:ℂ) • ∑ p, (g p:ℂ) • herm (unitDir N p) := by
      simp only [X, mat_sum, Complex.coe_smul]
      rw [herm_smul]
      exact congrArg _ ((map_sum (hermL (n := n)) _ _).trans (sum_congr rfl fun p _ => herm_smul _ _))
    have a : B*herm (Δ q)*ev (green κ Δ (X g)) (.M q :: w) = B*ev (green κ Δ (X g)) w
        +(κ q*Complex.I) • (B*ev (green κ Δ (X g)) (.M q :: w))-B*herm (X g)*ev (green κ Δ (X g)) (.M q :: w) := by
      rw [ev_M, show B*herm (Δ q)*(green κ Δ (X g) q*ev (green κ Δ (X g)) w)
        = B*(herm (Δ q)*green κ Δ (X g) q)*ev (green κ Δ (X g)) w by simp only [Matrix.mul_assoc], eq]
      simp only [mul_sub, sub_mul, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, Matrix.mul_assoc]
    rw [a, noise]
    simp only [trace_sub, trace_add, trace_smul, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul,
      trace_sum, smul_eq_mul, φ, mul_sub, mul_add]
    congr 1
    · ring
    · exact sum_congr rfl fun p _ => by ring
  have i1 := int (term_smooth hκ Δ hs B w).nice
  have i2 := int (term_smooth hκ Δ hs B (.M q :: w)).nice
  have i3 (r) (hr : r ∈ next κ s (.M q :: w)) := int (term_smooth hκ Δ (next_good κ hs hr).1 B r.2).nice
  have i3' (r) (hr : r ∈ extra σ κ s (.M q :: w)) := int (term_smooth hκ Δ (extra_good σ κ hs hr).1 B r.2).nice
  have i4 (p) := int ((term_smooth hκ Δ hs (B*herm (unitDir N p)) (.M q :: w)).slope (unitDir N p))
  have lists (L : List (Scal ι × Word ι)) (hL : ∀ r ∈ L, Integrable (fun g => r.1.ev κ (green κ Δ (X g))
      *(B*ev (green κ Δ (X g)) r.2).trace) μ) :
      Integrable (fun g => (L.map fun r => r.1.ev κ (green κ Δ (X g))*(B*ev (green κ Δ (X g)) r.2).trace).sum) μ ∧
      ∫ g, (L.map fun r => r.1.ev κ (green κ Δ (X g))*(B*ev (green κ Δ (X g)) r.2).trace).sum ∂μ
        = (L.map fun r => av N κ Δ T r.1 B r.2).sum := by
    induction L with
    | nil => simp
    | cons r L ih =>
      obtain ⟨j, e⟩ := ih fun r hr => hL r (List.mem_cons_of_mem _ hr)
      have j' := hL r List.mem_cons_self
      simp only [List.map_cons, List.sum_cons]
      exact ⟨j'.add j, by rw [integral_add j' j, e]; rfl⟩
  have tail : ∫ g, ∑ p, (g p:ℂ)*φ p (X g) ∂μ
      = -(√T*(((next κ s (.M q :: w)).map fun r => av N κ Δ T r.1 B r.2).sum
        +t*((extra σ κ s (.M q :: w)).map fun r => av N κ Δ T r.1 B r.2).sum)) := by
    have real (g) (ht : t ≠ 0) : (X g).map conj = X g := by
      ext i j; simp [X, Noise.mat, h.entries ht]
    rw [integral_finsetSum _ fun p _ => (parts p).1, sum_congr rfl fun p _ => (parts p).2, ← mul_sum,
      ← integral_finsetSum _ fun p _ => i4 p, integral_congr_ae (.of_forall fun g =>
        divergence_sym h.square κ _ (green_transpose h hΔ (real g)) s B _),
      integral_neg, integral_add (lists _ i3).1 ((lists _ i3').1.const_mul _), integral_const_mul, (lists _ i3).2,
      (lists _ i3').2, mul_neg]
  have tt : (√T:ℂ)*√T = T := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt hT]
  have i5 : Integrable (fun g => ∑ p, (g p:ℂ)*φ p (X g)) μ := integrable_finsetSum _ fun p _ => (parts p).1
  calc _ = ∫ g, (s.ev κ (green κ Δ (X g))*(B*ev (green κ Δ (X g)) w).trace
          +κ q*Complex.I*(s.ev κ (green κ Δ (X g))*(B*ev (green κ Δ (X g)) (.M q :: w)).trace)
          -√T*∑ p, (g p:ℂ)*φ p (X g)) ∂μ := integral_congr_ae (.of_forall split)
    _ = _ := by
      refine (integral_sub (i1.add (i2.const_mul _)) (i5.const_mul _)).trans ?_
      rw [integral_const_mul, tail]
      have e := integral_add i1 (i2.const_mul (κ q*Complex.I))
      rw [integral_const_mul] at e
      refine (congrArg (· - _) e).trans ?_
      change av N κ Δ T s B w+κ q*Complex.I*av N κ Δ T s B (.M q :: w)-_ = _
      linear_combination (((next κ s (.M q :: w)).map fun r => av N κ Δ T r.1 B r.2).sum
        +t*((extra σ κ s (.M q :: w)).map fun r => av N κ Δ T r.1 B r.2).sum)*tt

/-- One integration by parts for circular noise. -/
theorem av_step (h : ∑ a, N.e a^2 = 0) {κ : ι → ℝ} (hκ : ∀ q, 0 < κ q) (Δ : ι → Matrix n n ℂ) {T : ℝ} (hT : 0 ≤ T)
    {s : Scal ι} (hs : s.Good) (B : Big n) (q : ι) (w : Word ι) :
    av N κ Δ T s (B*herm (Δ q)) (.M q :: w) = av N κ Δ T s B w+κ q*Complex.I*av N κ Δ T s B (.M q :: w)
      +T*((next κ s (.M q :: w)).map fun p => av N κ Δ T p.1 B p.2).sum := by
  simpa using av_step_sym (.circular h κ) hκ (closed_zero id Δ) hT hs B q w

end SparseEdge.Pencil
