module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import SparseEdge.Tools.Size

@[expose] public section


/-! # The coefficients of small added weights

A function m(u,S) of a time u ≥ 1 and a multiset S of weights is `Regular` if it has Taylor expansions in w after the
weights t₁w, …, t_r w are added to S, to every order and with constants which depend on r and the order only.
The coefficient `cf i m` of wⁱ for one added weight is again such a function, and these operations commute. The
reason is that a coefficient is a finite combination `pick` of the values at w, w/2, w/4, …, up to an error of any
order. So a statement about coefficients is a statement about values, where the order of the weights is irrelevant.

Main results: `Regular.coeff` and `cf_comm`. -/
open Finset Filter Topology
noncomputable section
namespace SparseEdge.MicroLaw.Added

/-! ### Coefficients from values -/

lemma exists_dual (N : ℕ) : ∃ l : ℕ → ℕ → ℝ, ∀ i < N, ∀ j < N,
    ∑ s ∈ range N, l i s*((1/2:ℝ)^s)^j = if i = j then 1 else 0 := by
  let V : Matrix (Fin N) (Fin N) ℝ := Matrix.vandermonde fun s => (1/2:ℝ)^(s:ℕ)
  have u : IsUnit V.det := isUnit_iff_ne_zero.2 (Matrix.det_vandermonde_ne_zero_iff.2 fun a b h =>
    Fin.ext (pow_right_injective₀ (by norm_num : (0:ℝ) < 1/2) (by norm_num) h))
  refine ⟨fun i s => if h : i < N ∧ s < N then V⁻¹ ⟨i, h.1⟩ ⟨s, h.2⟩ else 0, fun i hi j hj => ?_⟩
  have e := congrFun (congrFun (Matrix.nonsing_inv_mul V u) ⟨i, hi⟩) ⟨j, hj⟩
  rw [Matrix.mul_apply, Matrix.one_apply] at e
  rw [← Fin.sum_univ_eq_sum_range (fun s => _*((1/2:ℝ)^s)^j)]
  simpa [hi, V, Matrix.vandermonde_apply] using e

/-- The numbers which pick the coefficient i from the values at w, w/2, …. -/
def dual (N i s : ℕ) : ℝ := (exists_dual N).choose i s

lemma dual_sum {N i j : ℕ} (hi : i < N) (hj : j < N) :
    ∑ s ∈ range N, dual N i s*((1/2:ℝ)^s)^j = if i = j then 1 else 0 := (exists_dual N).choose_spec i hi j hj

/-- The coefficient of wⁱ, up to an error of order N-i. -/
def pick (N i : ℕ) (g : ℝ → ℝ) (w : ℝ) : ℝ := (∑ s ∈ range N, dual N i s*g ((1/2)^s*w))/w^i

/-- The size of `pick`. -/
def pickC (N i : ℕ) : ℝ := ∑ s ∈ range N, |dual N i s|

lemma pickC_nonneg (N i : ℕ) : 0 ≤ pickC N i := sum_nonneg fun _ _ => abs_nonneg _

/-- The points w/2^s stay in (0,1]. -/
lemma half_mem {w : ℝ} (h : 0 < w ∧ w ≤ 1) (s : ℕ) : 0 < (1/2)^s*w ∧ (1/2)^s*w ≤ w ∧ (1/2)^s*w ≤ 1 := by
  have := h.1
  have q : (1/2:ℝ)^s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have : (1/2)^s*w ≤ w := mul_le_of_le_one_left h.1.le q
  exact ⟨by positivity, this, this.trans h.2⟩

lemma pick_sub (N i : ℕ) (g h : ℝ → ℝ) (w : ℝ) :
    pick N i (fun x => g x-h x) w = pick N i g w-pick N i h w := by
  simp only [pick, mul_sub, sum_sub_distrib, sub_div]

lemma pick_le {N i : ℕ} {g : ℝ → ℝ} {w B : ℝ} (hw : 0 < w ∧ w ≤ 1)
    (h : ∀ x, 0 < x → x ≤ w → |g x| ≤ B) : |pick N i g w| ≤ pickC N i*B/w^i := by
  have := hw.1
  rw [pick, abs_div, abs_of_pos (by positivity : 0 < w^i)]
  gcongr
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [pickC, sum_mul]
  refine sum_le_sum fun s _ => ?_
  rw [abs_mul]
  have := half_mem hw s
  gcongr; exact h _ this.1 this.2.1

/-- g has the Taylor polynomial with the coefficients a below the order N. -/
def Taylor (N : ℕ) (C : ℝ) (g : ℝ → ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ w, 0 < w → w ≤ 1 → |g w-∑ j ∈ range N, a j*w^j| ≤ C*w^N

variable {N M : ℕ} {C A : ℝ} {g h : ℝ → ℝ} {a b : ℕ → ℝ}

/-- `pick` finds the coefficients. -/
lemma Taylor.pick (t : Taylor N C g a) (C0 : 0 ≤ C) {i : ℕ} (hi : i < N) {w : ℝ} (hw : 0 < w ∧ w ≤ 1) :
    |pick N i g w-a i| ≤ pickC N i*C*w^(N-i) := by
  have w0 := hw.1
  have e : Added.pick N i (fun w => ∑ j ∈ range N, a j*w^j) w = a i := by
    rw [Added.pick, div_eq_iff (by positivity)]
    simp only [mul_sum]
    rw [sum_comm]
    refine (sum_congr rfl fun j hj => ?_).trans ((sum_ite_eq (range N) i fun j => a j*w^j).trans (by simp [hi]))
    have := dual_sum hi (mem_range.1 hj)
    calc _ = a j*w^j*∑ s ∈ range N, dual N i s*((1/2:ℝ)^s)^j := by
          rw [mul_sum]; exact sum_congr rfl fun s _ => by ring
      _ = _ := by rw [this]; split_ifs <;> simp
  rw [← e, ← pick_sub]
  refine (pick_le hw (B := C*w^N) fun x x0 xw => (t x x0 (xw.trans hw.2)).trans (by gcongr)).trans
    (le_of_eq ?_)
  rw [show w^N = w^(N-i)*w^i by rw [← pow_add]; congr 1; omega]
  field_simp

/-- A shorter expansion. -/
lemma Taylor.trunc (t : Taylor N C g a) (C0 : 0 ≤ C) (ha : ∀ i, |a i| ≤ A) (hM : M ≤ N) :
    Taylor M (C+N*A) g a := fun w w0 w1 => by
  have A0 : 0 ≤ A := (abs_nonneg _).trans (ha 0)
  have p : ∀ j, M ≤ j → w^j ≤ w^M := fun j hj => pow_le_pow_of_le_one w0.le w1 hj
  have s : |∑ j ∈ Ico M N, a j*w^j| ≤ N*A*w^M := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (A*w^M) fun j hj => ?_).trans ?_)
    · rw [abs_mul, abs_of_pos (pow_pos w0 j)]
      have := ha j; have := p j (mem_Ico.1 hj).1; gcongr
    · rw [Nat.card_Ico, nsmul_eq_mul, mul_assoc]
      gcongr; omega
  have e := sum_range_add_sum_Ico (fun j => a j*w^j) hM
  have := t w w0 w1
  have := mul_le_mul_of_nonneg_left (p N hM) C0
  rw [show g w-∑ j ∈ range M, a j*w^j = (g w-∑ j ∈ range N, a j*w^j)+∑ j ∈ Ico M N, a j*w^j by rw [← e]; ring]
  refine (abs_add_le _ _).trans ?_
  rw [add_mul]; linarith

/-- x ≤ C w for all small w means x ≤ 0. -/
lemma zero_of_small {x C : ℝ} (h : ∀ w, 0 < w → w ≤ 1 → |x| ≤ C*w) : x = 0 := by
  have t : Tendsto (fun w : ℝ => C*w) (𝓝[>] 0) (𝓝 (C*0)) :=
    ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [mul_zero] at t
  exact abs_nonpos_iff.1 (ge_of_tendsto t (by filter_upwards [Ioc_mem_nhdsGT one_pos] with w hw using h w hw.1 hw.2))

/-- The coefficients are unique. -/
lemma Taylor.unique {C' : ℝ} (t : Taylor N C g a) (t' : Taylor N C' g b) (C0 : 0 ≤ C) (C0' : 0 ≤ C') {i : ℕ}
    (hi : i < N) : a i = b i := by
  refine sub_eq_zero.1 (zero_of_small (C := pickC N i*C+pickC N i*C') fun w w0 w1 => ?_)
  have p : w^(N-i) ≤ w := pow_le_of_le_one w0.le w1 (by omega)
  have x := t.pick C0 hi ⟨w0, w1⟩
  have y := t'.pick C0' hi ⟨w0, w1⟩
  have c := pickC_nonneg N i
  have := mul_le_mul_of_nonneg_left p (by positivity : 0 ≤ pickC N i*C+pickC N i*C')
  rw [abs_sub_comm] at x
  have := abs_sub_le (a i) (Added.pick N i g w) (b i)
  linarith

/-! ### Regular functions of a list -/

/-- A function of the time and the multiset of weights. -/
abbrev Fn := ℝ → Multiset ℝ → ℝ

/-- The ratios of the added weights. -/
def Ratios (T : Multiset ℝ) : Prop := ∀ t ∈ T, 0 < t ∧ t ≤ 1

/-- The list S with the weights t w, for t in T. -/
def grow (T : Multiset ℝ) (w : ℝ) (S : Multiset ℝ) : Multiset ℝ := T.map (·*w)+S

/-- Expansions in several added weights, to every order and uniformly over the list and the time. -/
def Regular (m : Fn) : Prop := ∀ r N : ℕ, ∃ C, 0 ≤ C ∧ ∀ u, 1 ≤ u → ∀ S T : Multiset ℝ, T.card = r → Ratios T →
  ∃ a : ℕ → ℝ, a 0 = m u S ∧ (∀ i, |a i| ≤ C) ∧ Taylor N C (fun w => m u (grow T w S)) a

/-- The coefficient of wⁱ for one added weight w. -/
def cf (i : ℕ) (m : Fn) : Fn := fun u S => limUnder (𝓝[>] 0) (pick (i+1) i fun w => m u (w ::ₘ S))

variable {m m' : Fn} {u : ℝ} {S T : Multiset ℝ}

lemma ratios_one : Ratios {1} := fun t h => by rw [Multiset.mem_singleton.1 h]; norm_num

lemma grow_one (w : ℝ) (S : Multiset ℝ) : grow {1} w S = w ::ₘ S := by simp [grow]

lemma grow_cons (t w : ℝ) (T S : Multiset ℝ) : grow (t ::ₘ T) w S = (t*w) ::ₘ grow T w S := by simp [grow]

/-- A regular function is bounded. -/
lemma Regular.bound (h : Regular m) : ∃ C, 0 ≤ C ∧ ∀ u, 1 ≤ u → ∀ S, |m u S| ≤ C := by
  obtain ⟨C, C0, h⟩ := h 0 0
  refine ⟨C, C0, fun u hu S => ?_⟩
  obtain ⟨a, a0, a1, -⟩ := h u hu S 0 rfl (by simp [Ratios])
  exact a0 ▸ a1 0

/-- Small weights do not change a regular function much. -/
lemma Regular.tendsto (h : Regular m) (hu : 1 ≤ u) (S : Multiset ℝ) (hT : Ratios T) :
    Tendsto (fun w => m u (grow T w S)) (𝓝[>] 0) (𝓝 (m u S)) := by
  obtain ⟨C, C0, h⟩ := h T.card 1
  obtain ⟨a, a0, -, t⟩ := h u hu S T rfl hT
  have l : Tendsto (fun w : ℝ => C*w) (𝓝[>] 0) (𝓝 (C*0)) :=
    ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [mul_zero] at l
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ l)
  filter_upwards [Ioc_mem_nhdsGT one_pos] with w hw
  simpa [a0] using t w hw.1 hw.2

/-- The coefficient of an expansion. -/
lemma cf_eq (C0 : 0 ≤ C) (ha : ∀ i, |a i| ≤ A) (t : Taylor N C (fun w => m u (w ::ₘ S)) a) {i : ℕ} (hi : i < N) :
    cf i m u S = a i := by
  have A0 : 0 ≤ A := (abs_nonneg _).trans (ha 0)
  have t := t.trunc C0 ha (show i+1 ≤ N by omega)
  have l : Tendsto (fun w : ℝ => pickC (i+1) i*(C+N*A)*w) (𝓝[>] 0) (𝓝 (pickC (i+1) i*(C+N*A)*0)) :=
    ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [mul_zero] at l
  refine Tendsto.limUnder_eq (tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ l))
  filter_upwards [Ioc_mem_nhdsGT one_pos] with w hw
  simpa using t.pick (by positivity) i.lt_succ_self hw

/-- **One added weight.** -/
lemma Regular.one (h : Regular m) (N : ℕ) : ∃ C, 0 ≤ C ∧ ∀ u, 1 ≤ u → ∀ S, cf 0 m u S = m u S ∧
    (∀ i < N, |cf i m u S| ≤ C) ∧ Taylor N C (fun w => m u (w ::ₘ S)) fun i => cf i m u S := by
  obtain ⟨C, C0, h⟩ := h 1 (N+1)
  refine ⟨C+(N+1:ℕ)*C, by positivity, fun u hu S => ?_⟩
  obtain ⟨a, a0, a1, t⟩ := h u hu S {1} rfl ratios_one
  simp only [grow_one] at t
  have e : ∀ i < N+1, cf i m u S = a i := fun i hi => cf_eq C0 a1 t hi
  refine ⟨(e 0 (by omega)).trans a0, fun i hi => ?_, fun w w0 w1 => ?_⟩
  · rw [e i (by omega)]; have := a1 i; have : 0 ≤ ((N+1:ℕ):ℝ)*C := by positivity
    linarith
  · rw [sum_congr rfl fun i hi => congrArg (· * w^i) (e i (by have := mem_range.1 hi; omega))]
    exact t.trunc C0 a1 N.le_succ w w0 w1

/-- The coefficient is close to a combination of values. -/
lemma Regular.pick (h : Regular m) {N i : ℕ} (hi : i < N) : ∃ C, 0 ≤ C ∧ ∀ u, 1 ≤ u → ∀ S w, 0 < w → w ≤ 1 →
    |pick N i (fun w => m u (w ::ₘ S)) w-cf i m u S| ≤ C*w^(N-i) := by
  obtain ⟨C, C0, h⟩ := h.one N
  exact ⟨pickC N i*C, mul_nonneg (pickC_nonneg _ _) C0, fun u hu S w w0 w1 => (h u hu S).2.2.pick C0 hi ⟨w0, w1⟩⟩

/-- **The coefficients of a regular function are regular.** -/
theorem Regular.coeff (h : Regular m) (i : ℕ) : Regular (cf i m) := by
  intro r N
  obtain ⟨C₁, C10, h₁⟩ := h.pick (show i < N+i+1 by omega)
  obtain ⟨C₂, C20, h₂⟩ := h (r+1) (N+i+1)
  obtain ⟨B, B0, hB⟩ := h.one (i+1)
  let c := pickC (N+i+1) i
  have c0 : 0 ≤ c := pickC_nonneg _ _
  refine ⟨C₁+c*C₂+(N+1:ℕ)*(c*C₂), by positivity, fun u hu S T hT rT => ?_⟩
  -- the expansions with the ratios 1/2^s
  have ex : ∀ s : ℕ, ∃ a : ℕ → ℝ, a 0 = m u S ∧ (∀ j, |a j| ≤ C₂) ∧
      Taylor (N+i+1) C₂ (fun w => m u (((1/2)^s*w) ::ₘ grow T w S)) a := fun s => by
    have := h₂ u hu S ((1/2)^s ::ₘ T) (by simp [hT]) fun t ht => by
      rcases Multiset.mem_cons.1 ht with e | e
      · rw [e]; exact ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
      · exact rT t e
    simpa only [grow_cons] using this
  choose a a0 a1 a2 using ex
  let A : ℕ → ℝ := fun j => ∑ s ∈ range (N+i+1), dual (N+i+1) i s*a s j
  have A1 : ∀ j, |A j| ≤ c*C₂ := fun j => by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp only [c, pickC, sum_mul]
    exact sum_le_sum fun s _ => by rw [abs_mul]; have := a1 s j; gcongr
  have main : ∀ w, 0 < w → w ≤ 1 →
      |Added.cf i m u (grow T w S)-(∑ j ∈ range (N+i+1), A j*w^j)/w^i| ≤ (C₁+c*C₂)*w^(N+1) := fun w w0 w1 => by
    have p := h₁ u hu (grow T w S) w w0 w1
    rw [show N+i+1-i = N+1 by omega, abs_sub_comm] at p
    have q : |Added.pick (N+i+1) i (fun x => m u (x ::ₘ grow T w S)) w-(∑ j ∈ range (N+i+1), A j*w^j)/w^i| ≤
        c*C₂*w^(N+1) := by
      have e : ∑ j ∈ range (N+i+1), A j*w^j =
          ∑ s ∈ range (N+i+1), dual (N+i+1) i s*∑ j ∈ range (N+i+1), a s j*w^j := by
        simp only [A, sum_mul, mul_sum]; rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      rw [Added.pick, e, ← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos (by positivity : 0 < w^i),
        div_le_iff₀ (by positivity)]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ s ∈ range (N+i+1), |dual (N+i+1) i s| * (C₂*w^(N+i+1)) := sum_le_sum fun s _ => by
            rw [← mul_sub, abs_mul]; have := a2 s w w0 w1; gcongr
        _ = _ := by rw [← sum_mul]; change c*_ = _; ring
    refine (abs_sub_le _ _ _).trans ((add_le_add p q).trans_eq (by ring))
  -- no negative powers
  have z : ∀ j < i, A j = 0 := fun j hj => by
    have t₁ : Taylor i (B+(C₁+c*C₂)) (fun w => ∑ j ∈ range (N+i+1), A j*w^j) 0 := fun w w0 w1 => by
      have p := main w w0 w1
      have q := (hB u hu (grow T w S)).2.1 i i.lt_succ_self
      have : w^(N+1) ≤ 1 := pow_le_one₀ w0.le w1
      have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ C₁+c*C₂)
      have r : |(∑ j ∈ range (N+i+1), A j*w^j)/w^i| ≤ B+(C₁+c*C₂) := by
        have := abs_sub_abs_le_abs_sub ((∑ j ∈ range (N+i+1), A j*w^j)/w^i) (Added.cf i m u (grow T w S))
        rw [abs_sub_comm] at this
        linarith
      rw [abs_div, abs_of_pos (by positivity : 0 < w^i), div_le_iff₀ (by positivity)] at r
      simpa using r
    have t₂ : Taylor (N+i+1) 0 (fun w => ∑ j ∈ range (N+i+1), A j*w^j) A := fun w _ _ => by simp
    exact ((t₁.unique (t₂.trunc le_rfl A1 (by omega)) (by positivity) (by positivity) hj)).symm
  -- the expansion
  have t : Taylor (N+1) (C₁+c*C₂) (fun w => Added.cf i m u (grow T w S)) fun j => A (i+j) := fun w w0 w1 => by
    have e : (∑ j ∈ range (N+i+1), A j*w^j)/w^i = ∑ j ∈ range (N+1), A (i+j)*w^j := by
      rw [show N+i+1 = i+(N+1) by omega, sum_range_add, sum_eq_zero fun j hj => by rw [z j (mem_range.1 hj), zero_mul],
        zero_add, sum_div]
      exact sum_congr rfl fun j _ => by rw [pow_add]; field_simp
    rw [← e]; exact main w w0 w1
  refine ⟨fun j => A (i+j), ?_, fun j => ?_, t.trunc (by positivity) (fun j => A1 _) N.le_succ⟩
  · -- the constant term
    have l : Tendsto (fun w => Added.cf i m u (grow T w S)) (𝓝[>] 0) (𝓝 (A (i+0))) := by
      have l : Tendsto (fun w : ℝ => (C₁+c*C₂+(N+1:ℕ)*(c*C₂))*w) (𝓝[>] 0) (𝓝 ((C₁+c*C₂+(N+1:ℕ)*(c*C₂))*0)) :=
        ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
      rw [mul_zero] at l
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ l)
      filter_upwards [Ioc_mem_nhdsGT one_pos] with w hw
      simpa using (t.trunc (M := 1) (by positivity) (fun j => A1 _) (by omega)) w hw.1 hw.2
    refine sub_eq_zero.1 (zero_of_small (C := 2*C₁) fun x x0 x1 => ?_)
    have p₁ : Tendsto (fun w => Added.pick (N+i+1) i (fun y => m u (y ::ₘ grow T w S)) x) (𝓝[>] 0)
        (𝓝 (Added.pick (N+i+1) i (fun y => m u (y ::ₘ S)) x)) := by
      refine (tendsto_finsetSum _ fun s _ => Tendsto.const_mul _ ?_).div_const _
      simpa [grow] using h.tendsto hu (((1/2)^s*x) ::ₘ S) rT
    have q := le_of_tendsto (p₁.sub l).abs (Eventually.of_forall fun w => h₁ u hu (grow T w S) x x0 x1)
    have q' := h₁ u hu S x x0 x1
    have : x^(N+i+1-i) ≤ x := pow_le_of_le_one x0.le x1 (by omega)
    have := mul_le_mul_of_nonneg_left this C10
    rw [abs_sub_comm] at q
    have := abs_sub_le (A (i+0)) (Added.pick (N+i+1) i (fun y => m u (y ::ₘ S)) x) (Added.cf i m u S)
    linarith
  · have := A1 (i+j); have : 0 ≤ ((N+1:ℕ):ℝ)*(c*C₂) := by positivity
    linarith

/-- **The coefficients commute.** -/
theorem cf_comm (h : Regular m) (i j : ℕ) (hu : 1 ≤ u) (S : Multiset ℝ) :
    cf i (cf j m) u S = cf j (cf i m) u S := by
  have half : ∀ i j, ∃ C, 0 ≤ C ∧ ∀ w, 0 < w → w ≤ 1 → |cf i (cf j m) u S-(∑ s ∈ range (i+j+1), ∑ t ∈ range (i+j+1),
      dual (i+j+1) i s*dual (i+j+1) j t*m u (((1/2)^t*w) ::ₘ ((1/2)^s*w) ::ₘ S))/w^(i+j)| ≤ C*w := fun i j => by
    obtain ⟨C₁, C10, h₁⟩ := (h.coeff j).pick (show i < i+j+1 by omega)
    obtain ⟨C₂, C20, h₂⟩ := h.pick (show j < i+j+1 by omega)
    let c := pickC (i+j+1) i
    have c0 : 0 ≤ c := pickC_nonneg _ _
    refine ⟨C₁+c*C₂, by positivity, fun w w0 w1 => ?_⟩
    have p := h₁ u hu S w w0 w1
    have : w^(i+j+1-i) ≤ w := pow_le_of_le_one w0.le w1 (by omega)
    have := mul_le_mul_of_nonneg_left this C10
    rw [abs_sub_comm] at p
    have e : (∑ s ∈ range (i+j+1), ∑ t ∈ range (i+j+1), dual (i+j+1) i s*dual (i+j+1) j t*
        m u (((1/2)^t*w) ::ₘ ((1/2)^s*w) ::ₘ S))/w^(i+j) = (∑ s ∈ range (i+j+1), dual (i+j+1) i s*
          pick (i+j+1) j (fun x => m u (x ::ₘ ((1/2)^s*w) ::ₘ S)) w)/w^i := by
      rw [pow_add, mul_comm (w^i), ← div_div]
      congr 1
      rw [sum_div]
      refine sum_congr rfl fun s _ => ?_
      rw [pick, mul_div_assoc', mul_sum]; simp only [mul_assoc]
    have q : |pick (i+j+1) i (fun x => cf j m u (x ::ₘ S)) w-(∑ s ∈ range (i+j+1), dual (i+j+1) i s*
          pick (i+j+1) j (fun x => m u (x ::ₘ ((1/2)^s*w) ::ₘ S)) w)/w^i| ≤ c*C₂*w := by
      rw [pick, ← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos (by positivity : 0 < w^i),
        div_le_iff₀ (by positivity)]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ s ∈ range (i+j+1), |dual (i+j+1) i s| * (C₂*w^(i+1)) := sum_le_sum fun s _ => by
            rw [← mul_sub, abs_mul, abs_sub_comm]
            have := h₂ u hu (((1/2)^s*w) ::ₘ S) w w0 w1
            rw [show i+j+1-j = i+1 by omega] at this
            gcongr
        _ = _ := by rw [← sum_mul]; change c*_ = _; ring
    rw [e]
    refine (abs_sub_le _ _ _).trans ((add_le_add p q).trans (by linarith))
  obtain ⟨C₁, _, h₁⟩ := half i j
  obtain ⟨C₂, _, h₂⟩ := half j i
  refine sub_eq_zero.1 (zero_of_small (C := C₁+C₂) fun w w0 w1 => ?_)
  have p := h₁ w w0 w1
  have q := h₂ w w0 w1
  have e : ∑ s ∈ range (j+i+1), ∑ t ∈ range (j+i+1), dual (j+i+1) j s*dual (j+i+1) i t*
      m u (((1/2)^t*w) ::ₘ ((1/2)^s*w) ::ₘ S) = ∑ s ∈ range (i+j+1), ∑ t ∈ range (i+j+1),
        dual (i+j+1) i s*dual (i+j+1) j t*m u (((1/2)^t*w) ::ₘ ((1/2)^s*w) ::ₘ S) := by
    rw [add_comm j i, sum_comm]
    exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by rw [Multiset.cons_swap]; ring
  rw [e, add_comm j i, abs_sub_comm] at q
  have := (abs_sub_le _ _ _).trans (add_le_add p q)
  linarith

end SparseEdge.MicroLaw.Added
