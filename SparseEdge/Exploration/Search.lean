module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import SparseEdge.Exploration.FreshBits
public import SparseEdge.Matrix.Model
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Exploration of a sparse directed graph, one row at a time

A row of independent bits lists the edges from one vertex. The exploration from r keeps a front of vertices
that are found but not read. In each step it reads the row of some vertex of the front below level k, which
puts the new vertices of this row into the front, one level higher. It stops when the whole front is at
level k, or when more than M vertices are known. The order of the steps plays no role.

* Rows that are not read can be replaced by an independent copy, even if their choice is random
  (`Unread`, `fresh_rows`). So every step sees a fresh row.
* If D_i is close to c Σ_{j : i→j} D_j for all i, then D_r is close to the sum of c^level D_i over the front
  (`expand`), and at the end to c^k Σ_front D_i (`explored_bound`). Every edge to a known vertex costs |c| max|D|.
* One quantity controls the size and the number of such edges: the `potential` counts a vertex of the front
  with a weight that decreases by the factor 2d+2 from level to level, and gains a factor s for each edge to a
  known vertex. It does not increase in the mean, and Markov's inequality gives `explore_tail`: outside an
  event of probability of order (M(2d+2)^k/N)² at most one edge leads to a known vertex. -/
noncomputable section
open MeasureTheory ProbabilityTheory Finset
namespace SparseEdge.Green.Micro
open SingularValues

/-! ### Fresh rows -/

section fresh
variable {ι Y : Type*} [DecidableEq ι] [Fintype ι] [Finite Y] [MeasurableSpace Y]
  [MeasurableSingletonClass Y] (ν : ι → Measure Y) [∀ i, IsProbabilityMeasure (ν i)]

/-- A random set of rows is unread if its choice does not depend on these rows. -/
def Unread (L : (ι → Y) → Finset ι) : Prop := ∀ A B, L ((L A).piecewise B A) = L A

/-- Unread rows may be replaced by an independent sample. -/
theorem fresh_rows {L : (ι → Y) → Finset ι} (hl : Unread L) :
    MeasurePreserving (fun x : (ι → Y) × (ι → Y) => (L x.1).piecewise x.2 x.1)
      ((Measure.pi ν).prod (Measure.pi ν)) (Measure.pi ν) := by
  let swap := fun x : (ι → Y) × (ι → Y) => ((L x.1).piecewise x.2 x.1, (L x.1).piecewise x.1 x.2)
  have inv : Function.Involutive swap := by
    rintro ⟨A, B⟩
    dsimp only [swap]
    rw [hl A B]
    ext i <;> by_cases h : i ∈ L A <;> simp [h]
  suffices h : MeasurePreserving swap ((Measure.pi ν).prod (Measure.pi ν)) _ from
    (measurePreserving_fst (μ := Measure.pi ν) (ν := Measure.pi ν)).comp h
  refine ⟨measurable_of_finite _, Measure.ext_of_singleton ?_⟩
  rintro ⟨A, B⟩
  have e : swap ⁻¹' {(A, B)} = {swap (A, B)} := by ext y; exact inv.eq_iff
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _), e]
  simp only [swap, ← Set.singleton_prod_singleton, Measure.prod_prod, Measure.pi_singleton,
    ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ L A <;> simp [h, mul_comm]

/-- The mean over all rows is the mean over the sample and a new copy of the unread rows. -/
theorem fresh_integral {L : (ι → Y) → Finset ι} (hl : Unread L) (f : (ι → Y) → ℝ) :
    ∫ A, f A ∂Measure.pi ν = ∫ A, ∫ B, f ((L A).piecewise B A) ∂Measure.pi ν ∂Measure.pi ν := by
  rw [← integral_prod (fun x : (ι → Y) × (ι → Y) => f ((L x.1).piecewise x.2 x.1))
    Integrable.of_finite, ← (fresh_rows ν hl).map_eq, integral_map (measurable_of_finite _).aemeasurable
    (measurable_of_finite f).aestronglyMeasurable, (fresh_rows ν hl).map_eq]

/-- A bound for every sample of the unread rows holds for the whole array. -/
theorem fresh_tail {L : (ι → Y) → Finset ι} (hl : Unread L) (U : Set (ι → Y)) {c : ℝ}
    (h : ∀ A, (Measure.pi ν).real {B | (L A).piecewise B A ∈ U} ≤ c) : (Measure.pi ν).real U ≤ c := by
  rw [← integral_indicator_one U.toFinite.measurableSet, fresh_integral ν hl]
  refine (integral_mono Integrable.of_finite (integrable_const c) fun A => ?_).trans_eq (by simp)
  exact (integral_indicator_one (Set.toFinite {B | (L A).piecewise B A ∈ U}).measurableSet).trans_le (h A)

end fresh

/-! ### The exploration -/

variable {n : ℕ}

/-- The vertices whose rows are read, the front (vertices found but not yet read), the level of every
found vertex, and the number of edges that led to a vertex already known. -/
structure Exploration (n : ℕ) where
  read : Finset (Fin n)
  front : Finset (Fin n)
  level : Fin n → ℕ
  hits : ℕ

namespace Exploration

/-- All vertices found so far. -/
def known (σ : Exploration n) : Finset (Fin n) := σ.read ∪ σ.front

/-- The new vertices in a row. -/
def found (σ : Exploration n) (a : Fin n → Bool) : Finset (Fin n) := {j | a j ∧ j ∉ σ.known}

/-- Read the row a of the vertex i. -/
def step (σ : Exploration n) (i : Fin n) (a : Fin n → Bool) : Exploration n where
  read := insert i σ.read
  front := σ.front.erase i ∪ σ.found a
  level j := if j ∈ σ.found a then σ.level i + 1 else σ.level j
  hits := σ.hits + #{j ∈ σ.known | a j}

open scoped Classical in
/-- The next vertex: any vertex of the front below level k, as long as at most M are known. -/
def pick (k : ℕ) (M : ℝ) (σ : Exploration n) : Option (Fin n) :=
  if h : ∃ i ∈ σ.front, σ.level i < k ∧ (#σ.known : ℝ) ≤ M then some h.choose else none

/-- The exploration from r after t steps. -/
def run (k : ℕ) (M : ℝ) (r : Fin n) (A : Sample n) : ℕ → Exploration n
  | 0 => ⟨∅, {r}, 0, 0⟩
  | t+1 => ((run k M r A t).pick k M).elim (run k M r A t) fun i => (run k M r A t).step i (A i)

variable {k : ℕ} {M : ℝ} {r : Fin n} {σ : Exploration n} {i : Fin n}

lemma pick_some (h : σ.pick k M = some i) : i ∈ σ.front ∧ σ.level i < k ∧ (#σ.known : ℝ) ≤ M := by
  unfold pick at h
  split at h
  next h' => exact Option.some.inj h ▸ h'.choose_spec
  next => simp at h

/-- What holds at every time: a vertex is read or in the front, not both, and levels are at most k. -/
def Valid (k : ℕ) (σ : Exploration n) : Prop :=
  Disjoint σ.read σ.front ∧ ∀ i ∈ σ.front, σ.level i ≤ k

/-- Induction along the exploration. -/
lemma run_induction {p : ℕ → Exploration n → Prop} (A : Sample n) (h0 : p 0 ⟨∅, {r}, 0, 0⟩)
    (stay : ∀ t σ, σ.pick k M = none → p t σ → p (t+1) σ)
    (next : ∀ t σ i, σ.Valid k → σ.pick k M = some i → p t σ → p (t+1) (σ.step i (A i))) (t : ℕ) :
    (run k M r A t).Valid k ∧ p t (run k M r A t) := by
  induction t with
  | zero => exact ⟨by simp [Valid, run], h0⟩
  | succ t ih =>
    rw [run]
    cases h : (run k M r A t).pick k M with
    | none => exact ⟨ih.1, stay _ _ h ih.2⟩
    | some i =>
      refine ⟨?_, next _ _ _ ih.1 h ih.2⟩
      obtain ⟨⟨disj, lev⟩, -⟩ := ih
      obtain ⟨hi, hk, -⟩ := pick_some h
      simp only [Option.elim_some, Valid, step, found, known, disjoint_left] at disj ⊢
      grind

lemma run_valid (A : Sample n) (t : ℕ) : (run k M r A t).Valid k :=
  (run_induction (p := fun _ _ => True) A trivial (fun _ _ _ h => h) (fun _ _ _ _ _ h => h) t).1

/-- The exploration depends only on the rows it has read. -/
lemma run_congr (A B : Sample n) (t : ℕ) (h : ∀ i ∈ (run k M r A t).read, A i = B i) :
    run k M r B t = run k M r A t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run] at h
    rw [run, run]
    cases e : (run k M r A t).pick k M with
    | none => rw [e] at h; rw [ih h, e]; rfl
    | some i =>
      rw [e] at h
      rw [ih fun j hj => h j (mem_insert_of_mem hj), e]
      simp only [Option.elim_some]
      rw [h i (mem_insert_self _ _)]

/-- Rows that are not read by time t can be replaced. -/
lemma run_piecewise (A B : Sample n) (t : ℕ) {L : Finset (Fin n)} (h : L ⊆ (run k M r A t).front) :
    run k M r (L.piecewise B A) t = run k M r A t :=
  run_congr _ _ _ fun _ hi => (piecewise_eq_of_notMem _ _ _ fun hL =>
    disjoint_left.mp (run_valid A t).1 hi (h hL)).symm

/-- After n steps the exploration has stopped. -/
lemma run_stops (A : Sample n) : (run k M r A n).pick k M = none := by
  obtain ⟨⟨disj, -⟩, h⟩ := run_induction (k := k) (M := M) (r := r)
    (p := fun t σ => σ.pick k M ≠ none → #σ.read = t) A (by simp) (fun _ _ h _ h' => absurd h h')
    (fun t σ _ valid h ih _ => by
      rw [step, card_insert_of_notMem (disjoint_right.mp valid.1 (pick_some h).1), ih (by simp [h])]) n
  by_contra h'
  obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp h'
  have full := (card_eq_iff_eq_univ _).mp ((h h').trans (Fintype.card_fin n).symm)
  exact disjoint_left.mp disj (full ▸ mem_univ i) (pick_some hi).1

/-- A sum over the front, with terms that depend on the level, after one step. -/
lemma sum_step {V : Type*} [AddCommGroup V] (f : Fin n → ℕ → V) (hi : i ∈ σ.front)
    (a : Fin n → Bool) :
    ∑ j ∈ (σ.step i a).front, f j ((σ.step i a).level j) =
      ∑ j ∈ σ.front, f j (σ.level j) - f i (σ.level i) + ∑ j ∈ σ.found a, f j (σ.level i + 1) := by
  have new (j) (hj : j ∈ σ.front) : j ∉ σ.found a := by simp [found, known, hj]
  simp only [step]
  rw [sum_union (disjoint_left.mpr fun j hj => new j (mem_of_mem_erase hj)), ← sum_erase_eq_sub hi]
  exact congrArg₂ _ (sum_congr rfl fun j hj => by rw [ite_eq_right (new j (mem_of_mem_erase hj))])
    (sum_congr rfl fun j hj => by rw [ite_eq_left hj])

/-- If every D i is c times the sum of D over the row of i, up to an error e, then D r is the sum over
the front with weights c^level. A repeated vertex costs |c| H and a row costs e. -/
theorem expand {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (D : Fin n → V) (A : Sample n) {c : ℂ}
    (hc : ‖c‖ ≤ 1) {H e : ℝ} (hD : ∀ j, ‖D j‖ ≤ H) (he : ∀ i, ‖D i - c • ∑ j with A i j, D j‖ ≤ e)
    (t : ℕ) : let σ := run k M r A t
    ‖D r - ∑ i ∈ σ.front, c^σ.level i • D i‖ ≤ σ.hits*(‖c‖*H) + #σ.read*e := by
  refine (run_induction (k := k) (M := M) (r := r) (p := fun _ σ => ‖D r - ∑ i ∈ σ.front, c^σ.level i • D i‖ ≤
    σ.hits*(‖c‖*H) + #σ.read*e) A (by simp) (fun _ _ _ h => h) (fun _ σ i valid h ih => ?_) t).2
  have hi := (pick_some h).1
  have H0 := (norm_nonneg _).trans (hD i)
  have split : ∑ j with A i j, D j = ∑ j ∈ σ.known with A i j, D j + ∑ j ∈ σ.found (A i), D j := by
    rw [← sum_filter_add_sum_filter_not _ (· ∈ σ.known), filter_filter, filter_filter]
    congr 2
    ext j; simp [and_comm]
  have old : ‖∑ j ∈ σ.known with A i j, D j‖ ≤ #{j ∈ σ.known | A i j}*H :=
    (norm_sum_le_of_le _ fun j _ => hD j).trans_eq (by simp)
  have small (x : V) : ‖c^σ.level i • x‖ ≤ ‖x‖ := by
    rw [norm_smul, norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hc)
  have e1 := he i
  rw [split] at e1
  rw [sum_step (fun j l => c^l • D j) hi, ← smul_sum]
  have eq : D r - (∑ j ∈ σ.front, c^σ.level j • D j - c^σ.level i • D i +
      c^(σ.level i+1) • ∑ j ∈ σ.found (A i), D j) = (D r - ∑ j ∈ σ.front, c^σ.level j • D j) +
      (c^σ.level i • (D i - c • (∑ j ∈ σ.known with A i j, D j + ∑ j ∈ σ.found (A i), D j)) +
      c^σ.level i • c • ∑ j ∈ σ.known with A i j, D j) := by
    simp only [smul_add, smul_sub, pow_succ, mul_smul]; abel
  rw [eq]
  refine (norm_add_le _ _).trans ((add_le_add ih ((norm_add_le _ _).trans (add_le_add
    ((small _).trans e1) ((small _).trans ((norm_smul_le _ _).trans
      (mul_le_mul_of_nonneg_left old (norm_nonneg _))))))).trans_eq ?_)
  simp only [step, card_insert_of_notMem (disjoint_right.mp valid.1 hi), Nat.cast_add, Nat.cast_one]
  ring

/-- **Exploration bound.** Suppose the exploration from r has stopped, knows at most M vertices and met
a known vertex at most once. If in addition q times the sum of all D has length at most g, then D r is
bounded by |c| H, an error of size M(e+g), and the centered rows of the last level. -/
theorem explored_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] (D : Fin n → V) (A : Sample n) {c : ℂ}
    (hc : ‖c‖ ≤ 1) {H e q g : ℝ} (hD : ∀ j, ‖D j‖ ≤ H) (he : ∀ i, ‖D i - c • ∑ j with A i j, D j‖ ≤ e)
    (hg : ‖q • ∑ j, D j‖ ≤ g) (known : #(run k M r A n).known ≤ M) (hits : (run k M r A n).hits ≤ 1) :
    ‖D r‖ ≤ ‖c‖*H + M*(e+g) + ‖c‖^(k+1)*
      ‖∑ i ∈ (run k M r A n).front, ∑ j, ((if A i j then 1 else 0)-q) • D j‖ := by
  have h := expand (k := k) (M := M) (r := r) D A hc hD he n
  have valid := run_valid (k := k) (M := M) (r := r) A n
  have last := run_stops (k := k) (M := M) (r := r) A
  dsimp only at h
  set σ := run k M r A n
  have level (i) (hi : i ∈ σ.front) : σ.level i = k := by
    by_contra hk
    unfold pick at last
    split at last
    · simp at last
    next no => exact no ⟨i, hi, lt_of_le_of_ne (valid.2 i hi) hk, known⟩
  set Y := ∑ i ∈ σ.front, ∑ j, ((if A i j then 1 else 0)-q) • D j
  have e0 := (norm_nonneg _).trans (he r)
  have g0 := (norm_nonneg _).trans hg
  have H0 := (norm_nonneg _).trans (hD r)
  have row (i) : D i = (D i - c • ∑ j with A i j, D j) + c • q • ∑ j, D j +
      c • ∑ j, ((if A i j then 1 else 0)-q) • D j := by
    have : ∑ j, ((if A i j then (1:ℝ) else 0)-q) • D j = ∑ j with A i j, D j - q • ∑ j, D j := by
      simp only [sub_smul, ite_smul, one_smul, zero_smul, sum_sub_distrib, smul_sum, sum_filter]
    rw [this, smul_sub]; abel
  have front : ‖∑ i ∈ σ.front, D i‖ ≤ #σ.front*(e+g) + ‖c‖*‖Y‖ := by
    rw [sum_congr rfl fun i _ => row i, sum_add_distrib, ← smul_sum]
    refine (norm_add_le _ _).trans (add_le_add ?_ (norm_smul_le _ _))
    refine (norm_sum_le_of_le _ fun i _ => (norm_add_le _ _).trans (add_le_add (he i)
      ((norm_smul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hc).trans hg)))).trans_eq (by simp [mul_add])
  have total : (#σ.read + #σ.front : ℝ) ≤ M := by
    rwa [Exploration.known, card_union_of_disjoint valid.1, Nat.cast_add] at known
  rw [sum_congr rfl fun i hi => by rw [level i hi], ← smul_sum] at h
  have pw : ‖c‖^k ≤ 1 := pow_le_one₀ (norm_nonneg _) hc
  have hit : σ.hits*(‖c‖*H) ≤ ‖c‖*H := mul_le_of_le_one_left (by positivity) (by exact_mod_cast hits)
  have front' : ‖c^k • ∑ i ∈ σ.front, D i‖ ≤ #σ.front*(e+g) + ‖c‖^(k+1)*‖Y‖ := by
    rw [norm_smul, norm_pow, pow_succ, mul_assoc]
    refine (mul_le_mul_of_nonneg_left front (by positivity)).trans ?_
    rw [mul_add]
    exact add_le_add_left (mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg _) (add_nonneg e0 g0)) pw) _
  have tri := norm_add_le (D r - c^k • ∑ i ∈ σ.front, D i) (c^k • ∑ i ∈ σ.front, D i)
  rw [sub_add_cancel] at tri
  have := mul_le_mul_of_nonneg_right total (add_nonneg e0 g0)
  have := mul_nonneg (Nat.cast_nonneg (α := ℝ) #σ.read) g0
  linarith

/-- Exponential moment of a weighted count in one row. -/
lemma row_moment (q : unitInterval) {w : Fin n → ℝ} (hw : ∀ j, 0 ≤ w j) :
    ∫ a, ∏ j, (if a j then w j else 1) ∂rowLaw (Fin n) q ≤ Real.exp (q*∑ j, (w j-1)) := by
  rw [rowLaw, integral_fintype_prod_eq_prod (fun j (b : Bool) => if b then w j else (1:ℝ)), mul_sum, Real.exp_sum]
  refine prod_le_prod₀ (fun j _ => ?_) fun j _ => ?_
  · exact integral_nonneg fun b => by cases b <;> simp [hw]
  · simp only [integral_bernoulliMeasure, ite_true, Bool.false_eq_true, ite_false, smul_eq_mul, mul_one]
    linarith [Real.add_one_le_exp (q*(w j-1))]

/-- The potential of the exploration: a vertex of the front counts with a weight that decreases by a
factor B at every level, a repeated vertex multiplies the potential by s. -/
def potential (k : ℕ) (B l s : ℝ) (σ : Exploration n) : ℝ :=
  s^σ.hits*Real.exp (l*(#σ.read+∑ i ∈ σ.front, B^(k-σ.level i)))

/-- In a row read below level k, the potential does not increase in the mean. -/
private lemma potential_step (q : unitInterval) {d l s : ℝ} (hd : 0 ≤ d) (hq : n*q.val ≤ d) (hs : 0 ≤ s)
    (hl : 0 ≤ l) (top : l*(2*d+2)^k ≤ 1) (hit : q.val*M*s ≤ l) (valid : σ.Valid k)
    (h : σ.pick k M = some i) :
    ∫ a, potential k (2*d+2) l s (σ.step i a) ∂rowLaw (Fin n) q ≤
      potential k (2*d+2) l s σ := by
  obtain ⟨hi, hk, hM⟩ := pick_some h
  set B := 2*d+2 with hB
  have B1 : 1 ≤ B := by linarith
  have q0 := q.2.1
  set u := l*B^(k-(σ.level i+1))
  have pow : l*B^(k-σ.level i) = B*u := by
    rw [show k-σ.level i = k-(σ.level i+1)+1 by omega, pow_succ]; ring
  have lu : l ≤ u := le_mul_of_one_le_right hl (one_le_pow₀ B1)
  have u1 : u ≤ 1 := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ B1 (by omega)) hl).trans top
  have u0 := hl.trans lu
  let w := fun j => if j ∈ σ.known then s else Real.exp u
  have w0 (j) : 0 ≤ w j := by unfold w; split <;> positivity
  have eq (a : Fin n → Bool) : potential k B l s (σ.step i a) =
      potential k B l s σ*Real.exp (l-B*u)*∏ j, (if a j then w j else 1) := by
    have prod : ∏ j, (if a j then w j else 1) = s^#{j ∈ σ.known | a j}*Real.exp (#(σ.found a)*u) := by
      rw [prod_ite, prod_const_one, mul_one, prod_ite, prod_const, prod_const, filter_filter,
        filter_filter, ← Real.exp_nat_mul, found]
      congr 3
      ext j; simp [and_comm]
    rw [prod]
    have ex : l*((#σ.read+1 : ℕ)+(∑ j ∈ σ.front, B^(k-σ.level j) - B^(k-σ.level i) +
        ∑ j ∈ σ.found a, B^(k-(σ.level i+1)))) =
        l*(#σ.read+∑ j ∈ σ.front, B^(k-σ.level j))+(l-B*u)+#(σ.found a)*u := by
      rw [← pow, sum_const, nsmul_eq_mul]; push_cast; ring
    rw [potential, sum_step (fun _ l => B^(k-l)) hi]
    simp only [step, card_insert_of_notMem (disjoint_right.mp valid.1 hi)]
    rw [ex, Real.exp_add, Real.exp_add, pow_add, potential]
    ring
  simp only [eq, integral_const_mul]
  have wsum : ∑ j, (w j-1) ≤ M*s+n*(2*u) := by
    have one (j) : w j-1 ≤ (if j ∈ σ.known then s else 0)+2*u := by
      have := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le ((abs_of_nonneg u0).trans_le u1))).2
      have : u^2 ≤ u := by nlinarith
      unfold w
      split <;> linarith
    refine (sum_le_sum fun j _ => one j).trans ?_
    simp only [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
    gcongr
  rw [mul_assoc]
  refine mul_le_of_le_one_right (by unfold potential; positivity) ?_
  refine (mul_le_mul_of_nonneg_left (row_moment q w0) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_one_iff]
  have := mul_le_mul_of_nonneg_left wsum q0
  have := mul_le_mul_of_nonneg_right hq u0
  rw [hB]
  linarith

/-- The potential does not increase in the mean. -/
theorem potential_mean (q : unitInterval) {d l s : ℝ} (hd : 0 ≤ d) (hq : n*q.val ≤ d) (hs : 0 ≤ s) (hl : 0 ≤ l)
    (top : l*(2*d+2)^k ≤ 1) (hit : q.val*M*s ≤ l) (t : ℕ) :
    ∫ A, potential k (2*d+2) l s (run k M r A t) ∂bernoulliMatrix n q ≤ Real.exp 1 := by
  induction t with
  | zero => simpa [run, potential] using top
  | succ t ih =>
    refine le_trans ?_ ih
    let L := fun A : Sample n => ((run k M r A t).pick k M).toFinset
    have sub (A) : L A ⊆ (run k M r A t).front := fun i hi => (pick_some (Option.mem_toFinset.mp hi)).1
    have stay (A B : Sample n) := run_piecewise A B t (sub A)
    rw [bernoulliMatrix, fresh_integral _ (L := L) fun A B => by simp only [L]; rw [stay]]
    refine integral_mono Integrable.of_finite Integrable.of_finite fun A => ?_
    simp only [run]
    simp_rw [stay]
    simp only [L]
    suffices ∀ o, (run k M r A t).pick k M = o → ∫ B, potential k (2*d+2) l s (o.elim (run k M r A t)
        fun i => (run k M r A t).step i (o.toFinset.piecewise B A i)) ∂bernoulliMatrix n q ≤
        potential k (2*d+2) l s (run k M r A t) from this _ rfl
    rintro (_ | i) h
    · simp
    have own (B : Sample n) : (some i).toFinset.piecewise B A i = B i :=
      piecewise_eq_of_mem _ _ _ (by simp)
    simp only [Option.elim_some, own]
    let f := fun a => potential k (2*d+2) l s ((run k M r A t).step i a)
    exact (integral_comp_eval (μ := fun _ : Fin n => rowLaw (Fin n) q) (i := i)
      (measurable_of_finite f).aestronglyMeasurable).trans_le
      (potential_step q hd hq hs hl top hit (run_valid A t) h)

/-- **The two failures of an exploration.** It finds more than M vertices, or meets known vertices twice. -/
theorem explore_tail (q : unitInterval) {d N : ℝ} (hN : 0 < N) (hn : n ≤ N) (hd : 0 < d) (hq : N*q.val ≤ d)
    (hM : 0 < M) (t : ℕ) :
    (bernoulliMatrix n q).real {A | M < #(run k M r A t).known ∨ 2 ≤ (run k M r A t).hits} ≤
      Real.exp 1*(Real.exp (-(M/(2*d+2)^k))+(d*M*(2*d+2)^k/N)^2) := by
  set B := 2*d+2 with hB
  have B1 : 1 ≤ B := by linarith
  set s := N/(d*M*B^k)
  have s0 : 0 < s := by positivity
  have inv : d*M*B^k/N = s⁻¹ := (inv_div _ _).symm
  rw [inv]
  rcases lt_or_ge s 1 with small | s1
  · refine measureReal_le_one.trans ?_
    have := one_le_pow₀ ((one_le_inv₀ s0).mpr small.le) (n := 2)
    nlinarith [Real.exp_pos (-(M/B^k)), Real.add_one_le_exp 1]
  have mean := potential_mean (k := k) (M := M) (r := r) q hd.le ((mul_le_mul_of_nonneg_right hn q.2.1).trans hq)
    s0.le (by positivity : 0 ≤ (B^k)⁻¹) (inv_mul_cancel₀ (by positivity)).le (by
      rw [← mul_le_mul_iff_of_pos_right (by positivity : 0 < d*B^k)]
      calc q.val*M*s*(d*B^k) = N*q.val := by unfold s; field_simp
        _ ≤ d := hq
        _ = _ := by field_simp) t
  have markov {c : ℝ} (hc : 0 < c) : (bernoulliMatrix n q).real
      {A | c ≤ potential k B (B^k)⁻¹ s (run k M r A t)} ≤ Real.exp 1*c⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀' hc]
    exact (mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => by unfold potential; positivity)
      Integrable.of_finite _).trans mean
  have large (σ : Exploration n) : Real.exp ((B^k)⁻¹*#σ.known) ≤
      Real.exp ((B^k)⁻¹*(#σ.read+∑ i ∈ σ.front, B^(k-σ.level i))) := by
    gcongr
    refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
    push_cast
    gcongr
    exact (by simp : (#σ.front : ℝ) = ∑ _i ∈ σ.front, 1).trans_le (sum_le_sum fun _ _ => one_le_pow₀ B1)
  refine (measureReal_mono (s₂ := {A | Real.exp (M/B^k) ≤ potential k B (B^k)⁻¹ s (run k M r A t)} ∪
    {A | s^2 ≤ potential k B (B^k)⁻¹ s (run k M r A t)}) ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add (markov (Real.exp_pos (M/B^k))) (markov (pow_pos s0 2))).trans_eq ?_))
  · rintro A (h | h)
    · refine .inl (le_trans ?_ ((large _).trans
        (le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ s1))))
      rw [div_eq_inv_mul]
      gcongr
    · refine .inr ((pow_le_pow_right₀ s1 h).trans (le_mul_of_one_le_right (by positivity) ?_))
      exact Real.one_le_exp (by positivity)
  · rw [Real.exp_neg, inv_pow]; ring

end Exploration
end SparseEdge.Green.Micro
