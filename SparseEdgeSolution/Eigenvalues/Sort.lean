module

public import SparseEdgeSolution.Eigenvalues.Order
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

@[expose] public section

/-!
# Sorting a family of lists

`order κ x` sorts the points of the lists `x R` by their distance from `-κ.2`. It is a measurable function of the
lists (`measurable_order`), and it is the only window which `Ordered` allows if the distances are different
(`order_eq`). Consistent infinite lists with different distances have such a window (`exists_ordered`).
-/

noncomputable section
namespace SparseEdge.EigenvalueLimits
open MeasureTheory Filter Topology Metric Set
open Bulk.EdgePositive Bulk.EdgeIndependent Bulk.EdgeMarks Bulk.JointEdge.Disk Limit.WindowPencil

/-- The number of points of modulus at most `R` which are closer to `-b` than the point `p`. -/
def rank (b : ℂ) (R : ℕ) (x : ListSpace) (p : Fin x.1) : ℕ :=
  ∑ q, if ‖x.2.1 q‖ ≤ R ∧ ‖x.2.1 q + b‖ < ‖x.2.1 p + b‖ then 1 else 0

/-- The points of modulus at most `R` in the order of their ranks. -/
def sorted (R : ℕ) (κ : ℝ × ℂ) (x : ListSpace) : Window :=
  (fun j => ∑ p, if ‖x.2.1 p‖ ≤ R ∧ rank κ.2 R x p = j then κ.1 * (x.2.1 p + κ.2) else 0,
    fun j k => ∑ p, ∑ q, if (‖x.2.1 p‖ ≤ R ∧ rank κ.2 R x p = j) ∧ (‖x.2.1 q‖ ≤ R ∧ rank κ.2 R x q = k) then
      x.2.2 p q else 0)

/-- The points of all lists in order. -/
def order (κ : ℝ × ℂ) (x : ℕ → ListSpace) : Window := limUnder atTop fun R => sorted R κ (x R)

/-- In each list the distances from `-b` are different. -/
def Untied (b : ℂ) (x : ListSpace) : Prop := Function.Injective fun p => ‖x.2.1 p + b‖

/-! ### Measurability -/

/-- The list of length `k` with the given points and marks. -/
def put (k : ℕ) (y : (Fin k → ℂ) × (Fin k → Fin k → ℂ)) : ListSpace := ⟨k, y⟩

lemma put_embedding (k : ℕ) : IsOpenEmbedding (put k) :=
  IsOpenEmbedding.sigmaMk (σ := fun k : ℕ => (Fin k → ℂ) × (Fin k → Fin k → ℂ)) (i := k)

/-- A function of a list is measurable if it is measurable for each length. -/
lemma measurable_list {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {f : A × ListSpace → B}
    (h : ∀ k : ℕ, Measurable fun x : A × ((Fin k → ℂ) × (Fin k → Fin k → ℂ)) => f (x.1, put k x.2)) :
    Measurable f := by
  intro s hs
  have emb (k : ℕ) : MeasurableEmbedding (Prod.map (id : A → A) (put k)) :=
    MeasurableEmbedding.id.prodMap (put_embedding k).measurableEmbedding
  have e : f ⁻¹' s = ⋃ k : ℕ, Prod.map (id : A → A) (put k) '' ((fun x => f (x.1, put k x.2)) ⁻¹' s) := by
    ext ⟨a, k, x⟩
    refine ⟨fun h => mem_iUnion.2 ⟨k, (a, x), h, rfl⟩, fun h => ?_⟩
    obtain ⟨k', y, hy, e⟩ := mem_iUnion.1 h
    rw [← e]; exact hy
  rw [e]
  exact .iUnion fun k => (emb k).measurableSet_image.2 (h k hs)

lemma measurable_rank (R k : ℕ) (p : Fin k) :
    Measurable fun x : (ℝ × ℂ) × ((Fin k → ℂ) × (Fin k → Fin k → ℂ)) => rank x.1.2 R ⟨k, x.2⟩ p := by
  change Measurable fun x : (ℝ × ℂ) × ((Fin k → ℂ) × (Fin k → Fin k → ℂ)) =>
    ∑ q, if ‖x.2.1 q‖ ≤ R ∧ ‖x.2.1 q + x.1.2‖ < ‖x.2.1 p + x.1.2‖ then 1 else 0
  refine Finset.measurable_fun_sum _ fun q _ => ?_
  refine Measurable.ite ?_ measurable_const measurable_const
  have a : Measurable fun x : (ℝ × ℂ) × ((Fin k → ℂ) × (Fin k → Fin k → ℂ)) => ‖x.2.1 q‖ := by fun_prop
  have b (p : Fin k) : Measurable fun x : (ℝ × ℂ) × ((Fin k → ℂ) × (Fin k → Fin k → ℂ)) => ‖x.2.1 p + x.1.2‖ := by
    fun_prop
  exact (measurableSet_le a measurable_const).inter (measurableSet_lt (b q) (b p))

lemma measurable_sorted (R : ℕ) : Measurable fun x : (ℝ × ℂ) × ListSpace => sorted R x.1 x.2 := by
  refine measurable_list fun k => ?_
  have s (p : Fin k) (j : ℕ) : MeasurableSet {x : (ℝ × ℂ) × ((Fin k → ℂ) × (Fin k → Fin k → ℂ)) |
      ‖x.2.1 p‖ ≤ R ∧ rank x.1.2 R ⟨k, x.2⟩ p = j} := by
    have a : Measurable fun x : (ℝ × ℂ) × ((Fin k → ℂ) × (Fin k → Fin k → ℂ)) => ‖x.2.1 p‖ := by fun_prop
    exact (measurableSet_le a measurable_const).inter ((measurable_rank R k p) (measurableSet_singleton j))
  refine (measurable_pi_iff.2 fun j => ?_).prodMk (measurable_pi_iff.2 fun j => measurable_pi_iff.2 fun l => ?_)
  · change Measurable fun x : (ℝ × ℂ) × ((Fin k → ℂ) × (Fin k → Fin k → ℂ)) =>
      ∑ p, if ‖x.2.1 p‖ ≤ R ∧ rank x.1.2 R ⟨k, x.2⟩ p = j then (x.1.1 : ℂ) * (x.2.1 p + x.1.2) else 0
    refine Finset.measurable_fun_sum _ fun p _ => ?_
    refine Measurable.ite (s p j) ?_ measurable_const
    fun_prop
  · change Measurable fun x : (ℝ × ℂ) × ((Fin k → ℂ) × (Fin k → Fin k → ℂ)) =>
      ∑ p, ∑ q, if (‖x.2.1 p‖ ≤ R ∧ rank x.1.2 R ⟨k, x.2⟩ p = j) ∧ (‖x.2.1 q‖ ≤ R ∧ rank x.1.2 R ⟨k, x.2⟩ q = l) then
        x.2.2 p q else 0
    refine Finset.measurable_fun_sum _ fun p _ => ?_
    refine Finset.measurable_fun_sum _ fun q _ => ?_
    refine Measurable.ite ((s p j).inter (s q l)) ?_ measurable_const
    fun_prop

theorem measurable_order : Measurable fun x : (ℝ × ℂ) × (ℕ → ListSpace) => order x.1 x.2 := by
  refine (StronglyMeasurable.limUnder (f := fun R (x : (ℝ × ℂ) × (ℕ → ListSpace)) => sorted R x.1 (x.2 R))
    fun R => Measurable.stronglyMeasurable ?_).measurable
  exact (measurable_sorted R).comp (measurable_fst.prodMk ((measurable_pi_apply R).comp measurable_snd))

lemma measurable_order_fixed (κ : ℝ × ℂ) : Measurable (order κ) := by
  have c : Measurable fun x : ℕ → ListSpace => (κ, x) := measurable_const.prodMk measurable_id
  have h := measurable_order.comp c
  simpa only [Function.comp_def] using h

lemma measurableSet_untied (R : ℕ) :
    MeasurableSet {x : (ℝ × ℂ) × (ℕ → ListSpace) | Untied x.1.2 (x.2 R)} := by
  have m : Measurable fun x : (ℝ × ℂ) × ListSpace => Untied x.1.2 x.2 := by
    refine measurable_list fun k => measurableSet_setOfPred.1 ?_
    change MeasurableSet {x : (ℝ × ℂ) × ((Fin k → ℂ) × (Fin k → Fin k → ℂ)) |
      ∀ p q : Fin k, ‖x.2.1 p + x.1.2‖ = ‖x.2.1 q + x.1.2‖ → p = q}
    simp only [Set.ofPred_forall]
    refine .iInter fun p => .iInter fun q => ?_
    by_cases h : p = q
    · simp [h]
    simp only [h, imp_false]
    have b (p : Fin k) : Measurable fun x : (ℝ × ℂ) × ((Fin k → ℂ) × (Fin k → Fin k → ℂ)) => ‖x.2.1 p + x.1.2‖ := by
      fun_prop
    exact (measurableSet_eq_fun (b p) (b q)).compl
  exact measurableSet_setOfPred.2 (m.comp (measurable_fst.prodMk ((measurable_pi_apply R).comp measurable_snd)))

/-! ### The order is unique -/

variable {κ : ℝ × ℂ} {w : Window} {x : ℕ → ListSpace} {N : ℕ∞} {y : ℕ → ℂ}

/-- For large `R` the points of rank `j` are those with index `j`. -/
lemma Ordered.rank_iff (h : Ordered κ w x N y) (u : ∀ R, Untied κ.2 (x R)) {R : ℕ} {e : Fin (x R).1 → ℕ}
    (be : BijOn e {p | ‖(x R).2.1 p‖ ≤ R} {j | (j : ℕ∞) < N ∧ ‖y j‖ ≤ R})
    (pe : ∀ p, ‖(x R).2.1 p‖ ≤ R → (x R).2.1 p = y (e p)) (j : ℕ) (hR : ‖y j + κ.2‖ + ‖κ.2‖ ≤ R)
    {p : Fin (x R).1} (hp : ‖(x R).2.1 p‖ ≤ R) : rank κ.2 R (x R) p = j ↔ e p = j := by
  have card : rank κ.2 R (x R) p =
      ({q | ‖(x R).2.1 q‖ ≤ R ∧ ‖(x R).2.1 q + κ.2‖ < ‖(x R).2.1 p + κ.2‖} : Finset _).card := by
    rw [rank, Finset.sum_boole]; simp
  have le : rank κ.2 R (x R) p ≤ e p := by
    rw [card, ← Finset.card_range (e p)]
    refine Finset.card_le_card_of_injOn e (fun q hq => ?_) fun q hq r hr hh => ?_
    · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hq
      refine Finset.mem_coe.2 (Finset.mem_range.2 (lt_of_not_ge fun c => h2.not_ge ?_))
      rw [pe p hp, pe q h1]
      exact h.mono _ _ c (be.mapsTo h1).1
    · exact be.injOn (Finset.mem_filter.1 hq).2.1 (Finset.mem_filter.1 hr).2.1 hh
  have ge (m : ℕ) (hm : m ≤ e p) (small : ∀ i < m, ‖y i‖ ≤ R) : m ≤ rank κ.2 R (x R) p := by
    have pre (i : ℕ) (hi : i ∈ Finset.range m) : ∃ q, ‖(x R).2.1 q‖ ≤ R ∧ e q = i :=
      be.surjOn ⟨(Nat.cast_le.2 ((Finset.mem_range.1 hi).le.trans hm)).trans_lt (be.mapsTo hp).1,
        small i (Finset.mem_range.1 hi)⟩
    have : Nonempty (Fin (x R).1) := ⟨p⟩
    choose! g hg using pre
    rw [card]
    conv_lhs => rw [← Finset.card_range m]
    refine Finset.card_le_card_of_injOn g (fun i hi => ?_) fun i hi k hk hh => ?_
    · obtain ⟨g1, g2⟩ := hg i hi
      have lt : i < e p := (Finset.mem_range.1 hi).trans_le hm
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, g1, lt_of_le_of_ne ?_ fun c => ?_⟩)
      · rw [pe p hp, pe _ g1, g2]
        exact h.mono _ _ lt.le (be.mapsTo hp).1
      · have := u R c
        rw [this] at g2
        omega
    · rw [← (hg i hi).2, ← (hg k hk).2, hh]
  have small (jN : (j : ℕ∞) < N) (i : ℕ) (hi : i ≤ j) : ‖y i‖ ≤ R :=
    (norm_le_of_add (h.mono i j hi jN)).trans hR
  constructor
  · intro hj
    by_contra ne
    have lt : j < e p := lt_of_le_of_ne (hj ▸ le) (Ne.symm ne)
    have jN : (j : ℕ∞) < N := (Nat.cast_lt.2 lt).trans (be.mapsTo hp).1
    have := ge (j + 1) lt fun i hi => small jN i (Nat.lt_succ_iff.1 hi)
    omega
  · intro hj
    have jN : (j : ℕ∞) < N := hj ▸ (be.mapsTo hp).1
    exact le_antisymm (le.trans hj.le) (ge j hj.ge fun i hi => small jN i hi.le)

/-- **The order is the only window.** -/
theorem Ordered.order_eq (h : Ordered κ w x N y) (u : ∀ R, Untied κ.2 (x R)) : order κ x = w := by
  choose e be pe using h.list
  have key (j : ℕ) : ∀ᶠ R : ℕ in atTop,
      ((j : ℕ∞) < N → ∃ p₀, ‖(x R).2.1 p₀‖ ≤ R ∧ e R p₀ = j ∧
        ∀ p, (‖(x R).2.1 p‖ ≤ R ∧ rank κ.2 R (x R) p = j) ↔ p = p₀) ∧
      (N ≤ j → ∀ p, ¬(‖(x R).2.1 p‖ ≤ R ∧ rank κ.2 R (x R) p = j)) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (‖y j + κ.2‖ + ‖κ.2‖)] with R hR
    have iff {p : Fin (x R).1} (hp : ‖(x R).2.1 p‖ ≤ R) := h.rank_iff u (be R) (fun p hp => (pe R p hp).1) j hR hp
    refine ⟨fun jN => ?_, fun Nj p hp => ?_⟩
    · obtain ⟨p₀, h0, e0⟩ := (be R).surjOn (show j ∈ {j : ℕ | (j : ℕ∞) < N ∧ ‖y j‖ ≤ R} from
        ⟨jN, (norm_le_of_add le_rfl).trans hR⟩)
      refine ⟨p₀, h0, e0, fun p => ⟨fun hp => ?_, fun hp => ?_⟩⟩
      · exact (be R).injOn hp.1 h0 (((iff hp.1).1 hp.2).trans e0.symm)
      · rw [hp]; exact ⟨h0, (iff h0).2 e0⟩
    · have := (iff hp.1).1 hp.2
      exact (this ▸ ((be R).mapsTo hp.1).1).not_ge Nj
  refine Tendsto.limUnder_eq (Prod.tendsto_iff _ _ |>.2
    ⟨tendsto_pi_nhds.2 fun j => ?_, tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun k => ?_⟩)
  · refine tendsto_const_nhds.congr' ((key j).mono fun R ⟨h1, h2⟩ => ?_)
    simp only [sorted]
    rcases lt_or_ge (j : ℕ∞) N with c | c
    · obtain ⟨p₀, h0, e0, iff⟩ := h1 c
      simp only [iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [h.point j c, (pe R p₀ h0).1, e0]
    · simp only [h2 c, ite_false, Finset.sum_const_zero]
      exact (h.zero j c).1
  · refine tendsto_const_nhds.congr' (((key j).and (key k)).mono fun R ⟨⟨h1, h2⟩, h3, h4⟩ => ?_)
    simp only [sorted]
    rcases lt_or_ge (j : ℕ∞) N with c | c
    · rcases lt_or_ge (k : ℕ∞) N with c' | c'
      · obtain ⟨p₀, h0, e0, iff⟩ := h1 c
        obtain ⟨q₀, h0', e0', iff'⟩ := h3 c'
        simp only [iff, iff']
        rw [Finset.sum_eq_single p₀ (by simp +contextual) (by simp),
          Finset.sum_eq_single q₀ (by simp +contextual) (by simp)]
        simp only [and_self, ite_true]
        rw [(pe R p₀ h0).2 q₀ h0', e0, e0']
      · simp only [h4 c', and_false, ite_false, Finset.sum_const_zero]
        exact ((h.zero k c').2 j).2
    · simp only [h2 c, false_and, ite_false, Finset.sum_const_zero]
      exact ((h.zero j c).2 k).1

/-! ### Consistent lists -/

/-- The list `s` is a part of `t`, and the other points of `t` have modulus at least `r`. -/
def Extends (r : ℝ) (s t : ListSpace) : Prop :=
  ∃ e : Fin s.1 → Fin t.1, Function.Injective e ∧ (∀ p, s.2.1 p = t.2.1 (e p)) ∧
    (∀ p q, s.2.2 p q = t.2.2 (e p) (e q)) ∧ ∀ q, q ∉ range e → r ≤ ‖t.2.1 q‖

/-- **Infinite consistent lists with different distances have an ordered window.** -/
theorem exists_ordered {ρ : ℕ → ℝ} (hρ : ∀ R : ℕ, (R : ℝ) < ρ R) (c : ∀ i j, i ≤ j → Extends (ρ i) (x i) (x j))
    (u : ∀ R, Untied κ.2 (x R)) (inf : ∀ K : ℕ, ∃ R, K ≤ (x R).1) (hκ : 0 < κ.1) :
    ∃ w y, Ordered κ w x ⊤ y ∧ StrictMono (fun j => ‖y j + κ.2‖) ∧ StrictMono (fun j => ‖w.1 j‖) ∧
      Tendsto (fun j => ‖w.1 j‖) atTop atTop := by
  classical
  let S : Set ℂ := {z | ∃ R p, (x R).2.1 p = z}
  -- a point of modulus at most `R` is in the list `R`
  have mem {z : ℂ} (hz : z ∈ S) {R : ℕ} (hR : ‖z‖ ≤ R) : ∃ p, (x R).2.1 p = z := by
    obtain ⟨R', p, rfl⟩ := hz
    rcases le_total R' R with le | le
    · obtain ⟨e, -, h, -⟩ := c _ _ le
      exact ⟨e p, (h p).symm⟩
    · obtain ⟨e, -, h, -, out⟩ := c _ _ le
      by_contra bad
      refine (out p fun ⟨q, hq⟩ => bad ⟨q, ?_⟩).not_gt (hR.trans_lt (hρ R))
      rw [h q, hq]
  have inj {z z' : ℂ} (hz : z ∈ S) (hz' : z' ∈ S) (h : ‖z + κ.2‖ = ‖z' + κ.2‖) : z = z' := by
    obtain ⟨R, hR⟩ := exists_nat_ge (max ‖z‖ ‖z'‖)
    obtain ⟨p, rfl⟩ := mem hz ((le_max_left _ _).trans hR)
    obtain ⟨q, rfl⟩ := mem hz' ((le_max_right _ _).trans hR)
    rw [u R h]
  have fin (t : ℝ) : {z | z ∈ S ∧ ‖z + κ.2‖ ≤ t}.Finite := by
    obtain ⟨R, hR⟩ := exists_nat_ge (t + ‖κ.2‖)
    exact (finite_range (x R).2.1).subset fun z hz => mem hz.1 ((norm_le_of_add hz.2).trans hR)
  have infS : S.Infinite := fun f => by
    obtain ⟨R, hR⟩ := inf (f.toFinset.card + 1)
    have i : Function.Injective (x R).2.1 := fun p q h => u R (by simp only [h])
    have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin (x R).1))) (t := f.toFinset) (x R).2.1
      (fun p _ => by simpa using show (x R).2.1 p ∈ S from ⟨R, p, rfl⟩) i.injOn
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  -- the number of closer points
  let rk (z : ℂ) : ℕ := {z' | z' ∈ S ∧ ‖z' + κ.2‖ < ‖z + κ.2‖}.ncard
  have rk_lt {z z' : ℂ} (hz : z ∈ S) (h : ‖z + κ.2‖ < ‖z' + κ.2‖) : rk z < rk z' :=
    ncard_lt_ncard ⟨fun a ha => ⟨ha.1, ha.2.trans h⟩, fun s => (s ⟨hz, h⟩).2.false⟩
      ((fin ‖z' + κ.2‖).subset fun a ha => ⟨ha.1, ha.2.le⟩)
  have rk_inj : InjOn rk S := fun z hz z' hz' h => by
    rcases lt_trichotomy ‖z + κ.2‖ ‖z' + κ.2‖ with l | l | l
    · exact absurd h (rk_lt hz l).ne
    · exact inj hz hz' l
    · exact absurd h (rk_lt hz' l).ne'
  have : Infinite ↥(rk '' S) := (infS.image rk_inj).to_subtype
  let o := Nat.Subtype.orderIsoOfNat (rk '' S)
  choose y yS hy using fun j => (o j).2
  have st : StrictMono fun j => ‖y j + κ.2‖ := fun i j h => by
    by_contra bad
    have lt : rk (y i) < rk (y j) := by rw [hy, hy]; exact o.strictMono h
    rcases (not_lt.1 bad).lt_or_eq with l | l
    · exact lt.not_gt (rk_lt (yS j) l)
    · rw [inj (yS j) (yS i) l] at lt; exact lt.false
  have yinj : Function.Injective y := fun i j h => st.injective (by simp only [h])
  have surj {z : ℂ} (hz : z ∈ S) : ∃ j, y j = z := by
    obtain ⟨j, hj⟩ := o.surjective ⟨rk z, z, hz, rfl⟩
    exact ⟨j, rk_inj (yS j) hz ((hy j).trans (congrArg Subtype.val hj))⟩
  choose idx hidx using fun j => mem (yS j) (Nat.le_ceil ‖y j‖)
  -- the marks, read in the smallest list with both points
  have pick (j k : ℕ) : ∃ p q : Fin (x (max ⌈‖y j‖⌉₊ ⌈‖y k‖⌉₊)).1,
      (x (max ⌈‖y j‖⌉₊ ⌈‖y k‖⌉₊)).2.1 p = y j ∧ (x (max ⌈‖y j‖⌉₊ ⌈‖y k‖⌉₊)).2.1 q = y k := by
    obtain ⟨p, hp⟩ := mem (yS j) ((Nat.le_ceil ‖y j‖).trans (Nat.cast_le.2 (le_max_left _ ⌈‖y k‖⌉₊)))
    obtain ⟨q, hq⟩ := mem (yS k) ((Nat.le_ceil ‖y k‖).trans (Nat.cast_le.2 (le_max_right ⌈‖y j‖⌉₊ _)))
    exact ⟨p, q, hp, hq⟩
  choose P Q hP hQ using pick
  let w : Window := (fun j => κ.1 * (y j + κ.2), fun j k => (x _).2.2 (P j k) (Q j k))
  have nw (j : ℕ) : ‖w.1 j‖ = κ.1 * ‖y j + κ.2‖ := by
    change ‖(κ.1 : ℂ) * (y j + κ.2)‖ = _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ.le]
  refine ⟨w, y, ⟨fun j _ => rfl, fun i j h _ => st.monotone h, fun j h => absurd h (by simp), fun R => ?_⟩,
    st, fun i j h => ?_, ?_⟩
  · choose e he using fun p : Fin (x R).1 => surj (show (x R).2.1 p ∈ S from ⟨R, p, rfl⟩)
    have i : Function.Injective (x R).2.1 := fun p q h => u R (by simp only [h])
    refine ⟨e, ⟨fun p hp => ⟨by simp, by rw [he]; exact hp⟩, fun p _ q _ h => i (by rw [← he, ← he, h]),
      fun j hj => ?_⟩, fun p hp => ⟨(he p).symm, fun q hq => ?_⟩⟩
    · obtain ⟨p, hp⟩ := mem (yS j) hj.2
      exact ⟨p, by rw [mem_ofPred_eq, hp]; exact hj.2, yinj (by rw [he, hp])⟩
    · have le : max ⌈‖y (e p)‖⌉₊ ⌈‖y (e q)‖⌉₊ ≤ R :=
        max_le (Nat.ceil_le.2 (by rw [he]; exact hp)) (Nat.ceil_le.2 (by rw [he]; exact hq))
      obtain ⟨g, -, h1, h2, -⟩ := c _ _ le
      change _ = (x _).2.2 (P (e p) (e q)) (Q (e p) (e q))
      rw [h2, i (a₁ := g (P (e p) (e q))) (a₂ := p) (by rw [← h1, hP, he]),
        i (a₁ := g (Q (e p) (e q))) (a₂ := q) (by rw [← h1, hQ, he])]
  · simp only [nw]; exact mul_lt_mul_of_pos_left (st h) hκ
  · simp only [nw]
    refine Tendsto.const_mul_atTop hκ (tendsto_atTop.2 fun t => ?_)
    have f : {j | ‖y j + κ.2‖ ≤ t}.Finite :=
      Finite.of_finite_image (f := y) ((fin t).subset (by rintro _ ⟨j, hj, rfl⟩; exact ⟨yS j, hj⟩)) yinj.injOn
    have := f.compl_mem_cofinite
    rw [Nat.cofinite_eq_atTop] at this
    filter_upwards [this] with j hj using (not_le.1 hj).le

end SparseEdge.EigenvalueLimits
