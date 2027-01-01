module

public import SparseEdge.Prediction.SplitsDecay
public import SparseEdge.Prediction.SplitsAgreeTests

@[expose] public section


/-! # Families of copies at all distances

Let two sequences of copy families have the same limits at finite times (`Similar`), and let the dependence of two groups
decay in one of them (`Decays`), hence in both (`Decays.transfer`). Then the means of all products of tests over the copies
have the same limits for all split times with a common limit in [0,∞] (`families_agree`). For the proof divide the copies
into those at a finite limiting distance from one of them and the others. The first set is a branch for large n and separates
late, so by `branch_split` the mean of the product is close to the product of the two means. The first mean is at finite
times. The second has fewer copies. -/
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff
noncomputable section
namespace SparseEdge.Prediction
open MicroLaw

variable {N : Noise} {I : Type} [Fintype I] {P Q : ℕ → CopyFamily N I}

omit [Fintype I] in
lemma entry {ι : Type} {h : ℕ → ι → ι → ℝ≥0∞} {τ : ι → ι → ℝ≥0∞} (t : Tendsto h atTop (𝓝 τ)) (i j : ι) :
    Tendsto (fun n => h n i j) atTop (𝓝 (τ i j)) := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t i) j

omit [Fintype I] in
/-- Times with finite limits are bounded. -/
lemma times_bound {ι : Type} [Fintype ι] {h : ℕ → ι → ι → ℝ≥0∞} {τ : ι → ι → ℝ≥0∞} (t : Tendsto h atTop (𝓝 τ))
    {p : ι → ι → Prop} (fin : ∀ i j, p i j → τ i j ≠ ⊤) : ∃ R : ℝ, ∀ s, R ≤ s → ∀ᶠ n in atTop, ∀ i j, p i j →
      h n i j ≤ ENNReal.ofReal s := by
  classical
  refine ⟨1+∑ i, ∑ j, (τ i j).toReal, fun s hs => eventually_all.2 fun i => eventually_all.2 fun j => ?_⟩
  by_cases f : p i j
  swap
  · exact .of_forall fun _ a => (f a).elim
  have le : (τ i j).toReal ≤ ∑ i, ∑ j, (τ i j).toReal :=
    (Finset.single_le_sum (f := fun j => (τ i j).toReal) (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, (τ i j).toReal)
        (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i))
  exact ((entry t i j).eventually_lt_const ((ENNReal.lt_ofReal_iff_toReal_lt (fin i j f)).2 (by linarith))).mono fun n h _ => h.le

/-- **Decay passes to a similar sequence.** -/
theorem Decays.transfer (S : Similar P Q) (D : Decays Q) : Decays P := by
  intro ι _ h τ H lim fin f hf R ε hε
  obtain ⟨R', hR'⟩ := times_bound lim (p := fun _ _ => True) fun i j _ => fin i j
  obtain ⟨s, hs, small⟩ := D ι h τ H lim fin f hf (max R R') (ε/2) (half_pos hε)
  obtain ⟨hR, hs⟩ := max_le_iff.1 hs
  have le := hR' s hs
  obtain ⟨B, hB⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
  have one := (S ι h h τ H H lim lim fin f hf).abs.const_mul (2*B)
  have G : Tendsto (fun n => groupTimes (h n) (h n) (ENNReal.ofReal s)) atTop (𝓝 (groupTimes τ τ (ENNReal.ofReal s))) := by
    refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
    rcases a with a | a <;> rcases b with b | b <;> simp only [groupTimes]
    exacts [entry lim a b, tendsto_const_nhds, tendsto_const_nhds, entry lim a b]
  have HG : ∀ᶠ n in atTop, SplitTimes (groupTimes (h n) (h n) (ENNReal.ofReal s)) := by
    filter_upwards [H, le] with n H le using groupTimes_split H H (fun a b => le a b trivial) fun a b => le a b trivial
  have two := S _ _ _ _ HG HG G G (by
    rintro (a | a) (b | b)
    exacts [fin a b, ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top, fin a b]) (twice f) (twice_smooth hf)
  have total := two.abs.add one
  simp only [abs_zero, mul_zero, add_zero] at total
  refine ⟨s, hR, ?_⟩
  filter_upwards [small, total.eventually_le_const (half_pos hε)] with n small total
  have a := (abs_le.1 (sq_near ((P n).mean_bound (h := h n) hB) ((Q n).mean_bound (h := h n) hB))).1
  have b := le_abs_self ((P n).mean (groupTimes (h n) (h n) (ENNReal.ofReal s)) (twice f)-
    (Q n).mean (groupTimes (h n) (h n) (ENNReal.ofReal s)) (twice f))
  simp only [CopyFamily.gap] at small ⊢
  linarith

/-- **The means of products over the copies agree at all distances.** -/
theorem families_agree (S : Similar P Q) (D : Decays Q) (ι : Type) [Fintype ι] (h h' : ℕ → ι → ι → ℝ≥0∞) (τ : ι → ι → ℝ≥0∞)
    (H : ∀ᶠ n in atTop, SplitTimes (h n)) (H' : ∀ᶠ n in atTop, SplitTimes (h' n)) (lim : Tendsto h atTop (𝓝 τ))
    (lim' : Tendsto h' atTop (𝓝 τ)) (G : ι → (I → ℝ) → ℝ) (hG : ∀ i, ContDiff ℝ ∞ (G i) ∧ HasCompactSupport (G i)) :
    Tendsto (fun n => (P n).mean (h n) (prodTest G)-(Q n).mean (h' n) (prodTest G)) atTop (𝓝 0) := by
  classical
  induction k : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | _ k ih =>
  subst k
  by_cases fin : ∀ i j, τ i j ≠ ⊤
  · exact S ι h h' τ H H' lim lim' fin _ (prodTest_smooth hG)
  push Not at fin
  obtain ⟨i₀, j₀, far⟩ := fin
  have Hτ := split_limit H lim
  -- the copies at a finite distance from i₀
  let p (i : ι) : Prop := τ i₀ i ≠ ⊤
  have p0 : p i₀ := by simp [p, Hτ.self]
  have lo (i j) (hi : p i) (hj : p j) : τ i j ≠ ⊤ := ne_top_of_le_ne_top (max_ne_top (by rw [Hτ.symm]; exact hi) hj) (Hτ.ultra i j i₀)
  have hi (i j) (pi : p i) (pj : ¬p j) : τ i j = ⊤ := by
    by_contra e; exact pj (ne_top_of_le_ne_top (max_ne_top pi e) (Hτ.ultra i₀ j i))
  have card : Fintype.card {i // ¬p i} < Fintype.card ι := Fintype.card_subtype_lt (x := i₀) (not_not.2 p0)
  let f := prodTest fun i : {i // p i} => G i
  let g := prodTest fun i : {i // ¬p i} => G i
  have sf := prodTest_smooth (I := I) fun i : {i // p i} => hG i
  have sg := prodTest_smooth (I := I) fun i : {i // ¬p i} => hG i
  obtain ⟨Bf, hf⟩ := sf.2.exists_bound_of_continuous sf.1.continuous
  obtain ⟨Bg, hg⟩ := sg.2.exists_bound_of_continuous sg.1.continuous
  let B := max (max Bf Bg) 1
  have B0 : 0 < B := lt_of_lt_of_le one_pos (le_max_right _ _)
  have bf (x) : |f x| ≤ B := (hf x).trans ((le_max_left _ _).trans (le_max_left _ _))
  have bg (x) : |g x| ≤ B := (hg x).trans ((le_max_right _ _).trans (le_max_left _ _))
  have prod : prodTest G = fun x => f (fun q => x (q.1, q.2))*g fun q => x (q.1, q.2) := by
    funext x; exact (Fintype.prod_subtype_mul_prod_subtype p fun i => G i fun q => x (i, q)).symm
  have sub {h : ℕ → ι → ι → ℝ≥0∞} (t : Tendsto h atTop (𝓝 τ)) (r : ι → Prop) :
      Tendsto (fun n (i j : {i // r i}) => h n i j) atTop (𝓝 fun i j => τ i j) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => entry t i j
  have first := S {i // p i} (fun n i j => h n i j) (fun n i j => h' n i j) (fun i j => τ i j)
    (H.mono fun n H => H.comp Subtype.val) (H'.mono fun n H => H.comp Subtype.val) (sub lim p) (sub lim' p)
    (fun i j => lo i j i.2 j.2) f sf
  have second := ih _ card {i // ¬p i} (fun n i j => h n i j) (fun n i j => h' n i j) (fun i j => τ i j)
    (H.mono fun n H => H.comp Subtype.val) (H'.mono fun n H => H.comp Subtype.val) (sub lim _) (sub lim' _)
    (fun i => G i) (fun i => hG i) rfl
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  -- the branch is nearly independent of the other copies
  have split {P : ℕ → CopyFamily N I} (D : Decays P) {h : ℕ → ι → ι → ℝ≥0∞} (H : ∀ᶠ n in atTop, SplitTimes (h n))
      (lim : Tendsto h atTop (𝓝 τ)) : ∀ᶠ n in atTop, |(P n).mean (h n) (prodTest G)-
        (P n).mean (fun i j : {i // p i} => h n i j) f*(P n).mean (fun i j : {i // ¬p i} => h n i j) g| ≤ ε/4 := by
    obtain ⟨R, hR⟩ := times_bound lim (p := fun i j => p i ∧ p j) fun i j a => lo i j a.1 a.2
    obtain ⟨s, hs, small⟩ := D {i // p i} (fun n i j => h n i j) (fun i j => τ i j) (H.mono fun n H => H.comp Subtype.val)
      (sub lim p) (fun i j => lo i j i.2 j.2) f sf R ((ε/(4*B))^2) (by positivity)
    have late : ∀ᶠ n in atTop, ∀ i j, p i → ¬p j → ENNReal.ofReal s ≤ h n i j := by
      refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
      by_cases c : p i ∧ ¬p j
      · exact ((entry lim i j).eventually_const_lt (by rw [hi i j c.1 c.2]; exact ENNReal.ofReal_lt_top)).mono fun n h _ _ => h.le
      · exact .of_forall fun n a b => (c ⟨a, b⟩).elim
    filter_upwards [H, hR s hs, late, small] with n H early late small
    rw [prod]
    refine ((branch_split (P n) H p (fun i j a b => early i j ⟨a, b⟩) late sf.1.continuous.measurable
      sg.1.continuous.measurable bf bg).2.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt small) B0.le)).trans_eq ?_
    rw [Real.sqrt_sq (by positivity)]; field_simp
  have prods := (first.abs.add second.abs).const_mul B
  simp only [abs_zero, add_zero, mul_zero] at prods
  filter_upwards [split (D.transfer S) H lim, split D H' lim', prods.eventually_lt_const (half_pos hε)] with n a b c
  rw [dist_zero_right, Real.norm_eq_abs]
  set x := (P n).mean (fun i j : {i // p i} => h n i j) f
  set y := (P n).mean (fun i j : {i // ¬p i} => h n i j) g
  set x' := (Q n).mean (fun i j : {i // p i} => h' n i j) f
  set y' := (Q n).mean (fun i j : {i // ¬p i} => h' n i j) g
  have m : |x*y-x'*y'| ≤ B*(|x-x'|+|y-y'|) := by
    rw [show x*y-x'*y' = (x-x')*y+x'*(y-y') by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, mul_add, mul_comm |x-x'|]
    exact add_le_add (mul_le_mul_of_nonneg_right ((P n).mean_bound bg) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right ((Q n).mean_bound bf) (abs_nonneg _))
  have m := m.trans_lt c
  rw [abs_le] at a b
  rw [abs_lt] at m ⊢
  constructor <;> linarith [a.1, a.2, b.1, b.2, m.1, m.2]

end SparseEdge.Prediction
