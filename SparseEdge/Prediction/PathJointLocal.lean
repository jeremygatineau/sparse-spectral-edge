module

public import SparseEdge.Walks.PathCLT

@[expose] public section


/-! # Sums over paths with independent entries of any finite type

Let the entries of an n×n array be independent with values in a finite set. For each directed path v with distinct vertices
and at most L arcs let X_v be a centered function of the entries on v, bounded by R/√n times the product of g over these
entries, where 0 ≤ g ≤ 1 has mean at most C/n. If the variance of ∑ X_v converges to σ², then the characteristic function at
one converges to exp(-σ²/2) (`path_gaussian`). For the array of a graph and its refresh this gives the joint law of the path
sums of the two graphs. For one graph it is the theorem in `Walks/PathCLT`, whose proof by local dependence is used here. -/
open MeasureTheory ProbabilityTheory Finset Topology Filter
noncomputable section
namespace SparseEdge.Prediction.LocalPaths
open Walks hiding total
open Walks.PathWave

variable {α β : Type*} [MeasurableSpace α] [Finite α] [MeasurableSingletonClass α] {n L : ℕ} {μ : Measure α}

/-- An array of entries. -/
abbrev Entries (n : ℕ) (α : Type*) := Fin n → Fin n → α

/-- Independent entries of law μ. -/
abbrev entriesLaw (n : ℕ) (μ : Measure α) : Measure (Entries n α) := Measure.pi fun _ => Measure.pi fun _ => μ

/-- A function of the entries at the positions in s. -/
def Reads (s : Finset (Fin n × Fin n)) (f : Entries n α → β) : Prop :=
  ∀ A B, (∀ e ∈ s, A e.1 e.2 = B e.1 e.2) → f A = f B

/-- The product of g over the entries at the positions in s. -/
def bulk (g : α → ℝ) (s : Finset (Fin n × Fin n)) (A : Entries n α) : ℝ := ∏ e ∈ s, g (A e.1 e.2)

/-- Centered terms, one for each path, bounded by products over the entries. -/
structure Terms (μ : Measure α) (g : α → ℝ) (R δ : ℝ) (L : ℕ) (X : Word n → Entries n α → ℝ) : Prop where
  nonneg : ∀ a, 0 ≤ g a
  le_one : ∀ a, g a ≤ 1
  small : ∫ a, g a ∂μ ≤ δ
  reads : ∀ v, Reads (E v) (X v)
  mean : ∀ v ∈ paths n L, ∫ A, X v A ∂entriesLaw n μ = 0
  bound : ∀ v ∈ paths n L, ∀ A, |X v A| ≤ R*bulk g (E v) A

variable [IsProbabilityMeasure μ]

omit [MeasurableSpace α] [Finite α] [MeasurableSingletonClass α] in
private lemma read_factor [Nonempty α] {s : Finset (Fin n × Fin n)} {f : Entries n α → β} (h : Reads s f) :
    ∃ g : (s → α) → β, f = fun A => g fun i => A i.val.1 i.val.2 := by
  let a := Classical.arbitrary α
  refine ⟨fun x => f fun i j => if e : (i,j) ∈ s then x ⟨(i,j),e⟩ else a, funext fun A => h _ _ fun e he => ?_⟩
  simp [he]

private lemma read_separate {s : Finset (Fin n × Fin n)} {f : Entries n α → ℝ} {g : Entries n α → ℂ}
    (hf : Reads s f) (hg : Reads sᶜ g) :
    (∫ A, (f A : ℂ)*g A ∂entriesLaw n μ) = (∫ A, f A ∂entriesLaw n μ : ℝ)*∫ A, g A ∂entriesLaw n μ := by
  have h : iIndepFun (fun (e : Fin n × Fin n) (A : Entries n α) => A e.1 e.2) (entriesLaw n μ) := by
    simpa only [entriesLaw, Measure.infinitePi_eq_pi] using iIndepFun_uncurry_infinitePi'
      (fun (_ : Fin n) (_ : Fin n) => μ) (X := fun _ _ b => b) fun _ _ => measurable_id
  have m := h.indepFun_finset s sᶜ disjoint_compl_right fun _ => measurable_of_finite _
  have := μ.nonempty_of_neZero
  obtain ⟨F,rfl⟩ := read_factor hf
  obtain ⟨G,rfl⟩ := read_factor hg
  rw [← integral_complex_ofReal]
  exact (m.comp (measurable_of_finite (fun x => (F x : ℂ))) (measurable_of_finite G)).integral_fun_mul_eq_mul_integral
    (measurable_of_finite _).aestronglyMeasurable (measurable_of_finite _).aestronglyMeasurable

omit [Finite α] [MeasurableSingletonClass α] in
private lemma read_bulk_mean (g : α → ℝ) (s : Finset (Fin n × Fin n)) :
    ∫ A, bulk g s A ∂entriesLaw n μ = (∫ a, g a ∂μ)^#s := by
  have e (A : Entries n α) : bulk g s A = ∏ i, ∏ j, if (i,j) ∈ s then g (A i j) else 1 := by
    rw [bulk, ← Fintype.prod_prod_type (f := fun e : Fin n × Fin n => if e ∈ s then g (A e.1 e.2) else 1)]; simp
  simp only [e]
  rw [integral_fintype_prod_eq_prod (fun i (x : Fin n → α) => ∏ j, if (i,j) ∈ s then g (x j) else 1)]
  have o (i) : ∫ x : Fin n → α, (∏ j, if (i,j) ∈ s then g (x j) else 1) ∂Measure.pi (fun _ => μ) =
      ∏ j, if (i,j) ∈ s then ∫ a, g a ∂μ else 1 := by
    rw [integral_fintype_prod_eq_prod (fun j a => if (i,j) ∈ s then g a else 1)]
    exact prod_congr rfl fun j _ => by split_ifs <;> simp
  simp only [o]
  rw [← Fintype.prod_prod_type (f := fun e : Fin n × Fin n => if e ∈ s then ∫ a, g a ∂μ else 1)]
  simp

variable {g : α → ℝ} {R δ C : ℝ} {X : Word n → Entries n α → ℝ}

namespace Terms
variable (T : Terms μ g R δ L X)
include T

omit [IsProbabilityMeasure μ] [Finite α] [MeasurableSingletonClass α] in
private lemma bulk_nonneg (s : Finset (Fin n × Fin n)) (A : Entries n α) : 0 ≤ bulk g s A :=
  prod_nonneg fun _ _ => T.nonneg _

omit [IsProbabilityMeasure μ] [Finite α] [MeasurableSingletonClass α] in
private lemma bulk_mul (s t : Finset (Fin n × Fin n)) (A : Entries n α) : bulk g s A*bulk g t A ≤ bulk g (s ∪ t) A := by
  rw [bulk, bulk, ← prod_union_inter]
  exact mul_le_of_le_one_right (T.bulk_nonneg _ A) (prod_le_one₀ (fun _ _ => T.nonneg _) fun _ _ => T.le_one _)

omit [Finite α] [MeasurableSingletonClass α] in
private lemma bulk_small (s : Finset (Fin n × Fin n)) : ∫ A, bulk g s A ∂entriesLaw n μ ≤ δ^#s := by
  rw [read_bulk_mean]; exact pow_le_pow_left₀ (integral_nonneg T.nonneg) T.small _

private lemma read_outside (y : ℝ) {s : Finset (Fin n × Fin n)} {f : Entries n α → ℝ} (hf : Reads s f) :
    (∫ A, (f A : ℂ)*wave y (total (paths n L) X A-total (near L s) X A) ∂entriesLaw n μ) =
      (∫ A, f A ∂entriesLaw n μ : ℝ)*∫ A, wave y (total (paths n L) X A-total (near L s) X A) ∂entriesLaw n μ := by
  refine read_separate hf fun A B e => congrArg (wave y) ?_
  simp only [total, ← sum_sdiff_eq_sub (near_sub _)]
  refine sum_congr rfl fun v hv => T.reads v A B fun a ha => e a (mem_compl.2 fun hs => ?_)
  obtain ⟨h,hh⟩ := mem_sdiff.1 hv
  exact hh (mem_filter.2 ⟨h,fun dis => disjoint_left.1 dis hs ha⟩)

private lemma read_variance : (∑ i ∈ paths n L, ∑ j ∈ near L (E i), ∫ A, X i A*X j A ∂entriesLaw n μ) =
    ∫ A, total (paths n L) X A^2 ∂entriesLaw n μ := by
  simp only [total, sq, sum_mul_sum, FiniteMean.sum]
  refine sum_congr rfl fun i hi => sum_subset (near_sub _) fun j hj h => ?_
  have dis : Disjoint (E i) (E j) := by_contra fun q => h (mem_filter.2 ⟨hj,q⟩)
  have m := read_separate (μ := μ) (T.reads i) (g := fun A => (X j A : ℂ))
    (fun A B e => congrArg Complex.ofReal (T.reads j A B fun a ha =>
      e a (mem_compl.2 fun hs => disjoint_left.1 dis hs ha)))
  rw [T.mean i hi, Complex.ofReal_zero, zero_mul] at m
  simpa only [← Complex.ofReal_mul, integral_complex_ofReal, Complex.ofReal_eq_zero] using m

omit [IsProbabilityMeasure μ] [Finite α] [MeasurableSingletonClass α] in
private lemma read_charge (hn : 0 < n) (hc : 1 ≤ C) (hδ : δ ≤ C/n) {u v w : Word n} (hu : u ∈ paths n L)
    (hv : v ∈ near L (E u)) (hw : w ∈ near L (E u ∪ E v)) :
    δ^#(E u ∪ E v ∪ E w) ≤ C^(3*L)*n*(n:ℝ)⁻¹^#(V u ∪ V v ∪ V w) := by
  have b : #(E u ∪ E v ∪ E w) ≤ 3*L := by
    linarith [edges_bound hu, edges_bound (near_sub _ hv), edges_bound (near_sub _ hw),
      card_union_le (E u) (E v), card_union_le (E u ∪ E v) (E w)]
  refine (pow_le_pow_left₀ ((integral_nonneg T.nonneg).trans T.small) hδ _).trans ?_
  rw [div_eq_mul_inv, mul_pow, mul_assoc]
  refine mul_le_mul (pow_le_pow_right₀ hc b) ?_ (by positivity) (by positivity)
  have q := pow_le_pow_of_le_one (by positivity : 0 ≤ (n:ℝ)⁻¹)
    (inv_le_one_of_one_le₀ (by exact_mod_cast hn)) (connected hu hv hw)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left q (Nat.cast_nonneg n))
  rw [pow_succ]
  apply le_of_eq
  field_simp

/-- **The equation of the characteristic function** with an error of order n^(-1/2). -/
theorem equation {r : ℝ} (hn : 0 < n) (hc : 1 ≤ C) (hδ : δ ≤ C/n) (hδ' : δ ≤ 1) (hr : 0 ≤ r) (hR : R = r/√n) {y : ℝ}
    (hy : y ∈ Set.Icc (0:ℝ) 1) :
    ‖(∫ A, (total (paths n L) X A : ℂ)*wave y (total (paths n L) X A) ∂entriesLaw n μ) -
      Complex.I*((∫ A, total (paths n L) X A^2 ∂entriesLaw n μ)*y : ℝ)*
        (∫ A, wave y (total (paths n L) X A) ∂entriesLaw n μ)‖ ≤ (5*r^3*C^(3*L)*cost L^3)/√n := by
  have R0 : 0 ≤ R := hR ▸ by positivity
  have δ0 : 0 ≤ δ := (integral_nonneg T.nonneg).trans T.small
  let B := fun u v w : Word n => (R^3*(C^(3*L)*n))*(n:ℝ)⁻¹^#(V u ∪ V v ∪ V w)
  have h (u : Word n) (hu : u ∈ paths n L) (v : Word n) (hv : v ∈ near L (E u))
      (w : Word n) (hw : w ∈ near L (E u ∪ E v)) : R^3*δ^#(E u ∪ E v ∪ E w) ≤ B u v w :=
    (mul_le_mul_of_nonneg_left (T.read_charge hn hc hδ hu hv hw) (by positivity)).trans_eq (by unfold B; ring)
  have two (u : Word n) (hu : u ∈ paths n L) (v : Word n) (hv : v ∈ paths n L) (A : Entries n α) :
      |X u A*X v A| ≤ R^2*bulk g (E u ∪ E v) A := by
    rw [abs_mul]
    refine (mul_le_mul (T.bound u hu A) (T.bound v hv A) (abs_nonneg _) (mul_nonneg R0 (T.bulk_nonneg _ A))).trans ?_
    rw [mul_mul_mul_comm, ← sq]
    exact mul_le_mul_of_nonneg_left (T.bulk_mul _ _ A) (by positivity)
  rw [← T.read_variance]
  refine (estimate (P := entriesLaw n μ) (s := paths n L) (X := X)
    (N := fun u => near L (E u)) (D := fun u v => near L (E u ∪ E v)) (B := B) hy ?_ ?_ ?_ ?_ ?_).trans ?_
  · intro u _ v _ w hw
    exact mem_filter.2 ⟨near_sub _ hw,fun dis => (mem_filter.1 hw).2 (dis.mono_left subset_union_left)⟩
  · intro u hu
    rw [T.read_outside y (T.reads u), T.mean u hu, Complex.ofReal_zero, zero_mul]
  · intro u _ v _
    exact T.read_outside y (fun A B e => congrArg₂ (· * ·)
      (T.reads u A B fun a ha => e a (mem_union_left _ ha)) (T.reads v A B fun a ha => e a (mem_union_right _ ha)))
  · intro u hu v hv w hw
    refine le_trans ?_ (h u hu v hv w hw)
    refine (FiniteMean.mono (g := fun A => R^3*bulk g (E u ∪ E v ∪ E w) A) fun A => ?_).trans ?_
    · refine (mul_le_mul (two u hu v (near_sub _ hv) A) (T.bound w (near_sub _ hw) A) (abs_nonneg _)
        (mul_nonneg (by positivity) (T.bulk_nonneg _ A))).trans ?_
      rw [mul_mul_mul_comm, ← pow_succ]
      exact mul_le_mul_of_nonneg_left (T.bulk_mul _ _ A) (by positivity)
    · rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (T.bulk_small _) (by positivity)
  · intro u hu v hv w hw
    refine le_trans ?_ (h u hu v hv w hw)
    have a : |∫ A, X u A*X v A ∂entriesLaw n μ| ≤ R^2*δ^#(E u ∪ E v) :=
      (FiniteMean.abs_le (two u hu v (near_sub _ hv))).trans (by
        rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (T.bulk_small _) (by positivity))
    have b : ∫ A, |X w A| ∂entriesLaw n μ ≤ R*δ^#(E w) :=
      (FiniteMean.mono (T.bound w (near_sub _ hw))).trans (by
        rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (T.bulk_small _) R0)
    refine (mul_le_mul a b (integral_nonneg fun _ => abs_nonneg _) (by positivity)).trans ?_
    rw [mul_mul_mul_comm, ← pow_succ, ← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one δ0 hδ' (card_union_le _ _)) (by positivity)
  · simp only [B, ← mul_sum]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (triples (L := L) hn)
      (by positivity : 0 ≤ R^3*(C^(3*L)*n))) (by norm_num : (0:ℝ) ≤ 5)).trans_eq ?_
    have q := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
    rw [hR]
    field_simp
    rw [q]

end Terms

/-- **The Gaussian limit of a sum over paths.** -/
theorem path_gaussian {μ : ℕ → Measure α} [∀ n, IsProbabilityMeasure (μ n)] {g : ℕ → α → ℝ} {r C v : ℝ} (hr : 0 ≤ r)
    (hc : 1 ≤ C) {X : ∀ n, Word n → Entries n α → ℝ} (T : ∀ᶠ n : ℕ in atTop, Terms (μ n) (g n) (r/√n) (C/n) L (X n))
    (lim : Tendsto (fun n => ∫ A, total (paths n L) (X n) A^2 ∂entriesLaw n (μ n)) atTop (𝓝 v)) :
    Tendsto (fun n => ∫ A, Complex.exp ((total (paths n L) (X n) A : ℂ)*Complex.I) ∂entriesLaw n (μ n)) atTop
      (𝓝 (Complex.exp (-v/2 : ℝ))) := by
  let U (n : ℕ) := total (paths n L) (X n)
  let P (n : ℕ) := entriesLaw n (μ n)
  let W := fun n => ∫ A, U n A^2 ∂P n
  let err := fun n : ℕ => (5*r^3*C^(3*L)*cost L^3)/√n + |W n-v|
  have e : Tendsto err atTop (𝓝 0) := by
    have a : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    simpa only [sub_self, abs_zero, add_zero] using
      (a.const_div_atTop (5*r^3*C^(3*L)*cost L^3)).add ((lim.sub_const v).abs)
  have m : 0 ≤ v := ge_of_tendsto' lim fun n => integral_nonneg fun _ => sq_nonneg _
  have result := MicroLaw.wave_limit (P := P) (χ := fun _ _ => 1) (S := fun _ _ => 0) (U := U)
    (b := 0) (t := 0) (z := 1) m (fun _ _ => le_rfl) (by simp) (by simp) e
  simp only [zero_mul, add_zero, mul_one, Complex.ofReal_one, one_mul] at result
  rw [neg_div]
  apply result
  filter_upwards [eventually_gt_atTop 0, T, (tendsto_const_div_atTop_nhds_zero_nat C).eventually_le_const one_pos]
    with n hn T hn' y hy
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (T.equation hn hc le_rfl hn' hr rfl hy) ?_)
  let f := fun A => wave y (U n A)
  have b1 : ‖∫ A, f A ∂P n‖ ≤ 1 := by
    simpa only [FiniteMean.const] using (FiniteMean.norm_le (P := P n) (f := f) (g := fun _ => 1)
      fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
  change ‖Complex.I*((W n*y : ℝ) : ℂ)*(∫ A, f A ∂P n) - Complex.I*((v*y : ℝ) : ℂ)*(∫ A, f A ∂P n)‖ ≤ |W n-v|
  rw [← sub_mul, ← mul_sub, ← Complex.ofReal_sub, ← sub_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hy.1]
  exact (mul_le_of_le_one_right (by have := hy.1; positivity) b1).trans (mul_le_of_le_one_right (abs_nonneg _) hy.2)

end SparseEdge.Prediction.LocalPaths
