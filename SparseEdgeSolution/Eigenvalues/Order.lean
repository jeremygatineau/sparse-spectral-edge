module

public import SparseEdgeSolution.Eigenvalues.Definitions
public import SparseEdge.Bulk.JointRecover

@[expose] public section

/-!
# Ordered windows and lists on disks

The library describes the eigenvalues near a point by lists on growing disks. A list has a finite number of points
in no particular order, and the matrix of their marks. The statements use one sequence, ordered by distance. Here
`Ordered` says that a sequence orders a family of lists. If the sums over pairs of points converge, then so do
the ordered sequences, provided that the distances in the limit are different (`tendsto_window`).
-/

noncomputable section
namespace SparseEdge.EigenvalueLimits
open MeasureTheory Filter Topology Metric Set
open Bulk.EdgePositive Bulk.EdgeIndependent Bulk.EdgeMarks Bulk.JointEdge.Disk Limit.WindowPencil

/-- The first `N` points of `w` are `κ.1 (y j + κ.2)`, by distance from zero, and the other entries of `w` vanish.
The list `x R` has all points `y j` of modulus at most `R`, with the marks of `w`. It may have more points outside. -/
structure Ordered (κ : ℝ × ℂ) (w : Window) (x : ℕ → ListSpace) (N : ℕ∞) (y : ℕ → ℂ) : Prop where
  point : ∀ j : ℕ, (j : ℕ∞) < N → w.1 j = κ.1 * (y j + κ.2)
  mono : ∀ i j : ℕ, i ≤ j → (j : ℕ∞) < N → ‖y i + κ.2‖ ≤ ‖y j + κ.2‖
  zero : ∀ j : ℕ, N ≤ j → w.1 j = 0 ∧ ∀ k, w.2 j k = 0 ∧ w.2 k j = 0
  list : ∀ R : ℕ, ∃ e : Fin (x R).1 → ℕ,
    BijOn e {p | ‖(x R).2.1 p‖ ≤ R} {j | (j : ℕ∞) < N ∧ ‖y j‖ ≤ R} ∧
    ∀ p, ‖(x R).2.1 p‖ ≤ R → (x R).2.1 p = y (e p) ∧ ∀ q, ‖(x R).2.1 q‖ ≤ R → (x R).2.2 p q = w.2 (e p) (e q)

/-- The sums over pairs of points in a disk converge for all continuous functions. -/
def Reads {α : Type*} (l : Filter α) (x : α → ℕ → ListSpace) (x₀ : ℕ → ListSpace) : Prop :=
  ∀ (R : ℕ) (f : TestFn), Continuous f → Spatial f R →
    Tendsto (fun a => readPair f 0 (x a R)) l (𝓝 (readPair f 0 (x₀ R)))

lemma norm_le_of_add {u b : ℂ} {s : ℝ} (h : ‖u + b‖ ≤ s) : ‖u‖ ≤ s + ‖b‖ := by
  have := norm_sub_norm_le u (-b)
  rw [norm_neg, sub_neg_eq_add] at this
  linarith

section Limit
variable {α : Type*} {l : Filter α} {κ : α → ℝ × ℂ} {κ₀ : ℝ × ℂ} {x : α → ℕ → ListSpace} {x₀ : ℕ → ListSpace}
  {w : α → Window} {w₀ : Window} {N : α → ℕ∞} {y : α → ℕ → ℂ} {y₀ : ℕ → ℂ}

lemma Reads.shift (h : Reads l x x₀) {R : ℕ} {ρ : ℝ} (b : ℂ) (hR : ρ + 1 + ‖b‖ ≤ R) :
    Observes l (fun a => shiftList b (x a R)) (shiftList b (x₀ R)) ρ := by
  intro f
  have c : Continuous fun p : PairParam => f.1 (p.1 + b, p.2.1 + b, p.2.2) := f.2.1.comp (by fun_prop)
  have s : Spatial (fun p : PairParam => f.1 (p.1 + b, p.2.1 + b, p.2.2)) R := fun u v m hn =>
    ⟨(norm_le_of_add (f.2.2 _ _ _ hn).1).trans hR, (norm_le_of_add (f.2.2 _ _ _ hn).2).trans hR⟩
  have e (z : ListSpace) : see (shiftList b z) f =
      readPair (fun p : PairParam => f.1 (p.1 + b, p.2.1 + b, p.2.2)) 0 z := by
    simp only [see, readPair, shiftList, add_zero]; rfl
  simpa only [e] using h R _ c s

variable (hO : ∀ a, Ordered (κ a) (w a) (x a) (N a) (y a)) (h₀ : Ordered κ₀ w₀ x₀ ⊤ y₀)
  (st : StrictMono fun j => ‖y₀ j + κ₀.2‖) (hr : Reads l x x₀) (hκ : Tendsto κ l (𝓝 κ₀))
include hO h₀ st hr hκ

/-- At most `j + 1` points are closer than the point `j + 1` of the limit. -/
lemma index_le (j : ℕ) {ρ : ℝ} (hρ : ρ < ‖y₀ (j + 1) + κ₀.2‖) :
    ∀ᶠ a in l, ∀ m : ℕ, (m : ℕ∞) < N a → ‖y a m + (κ a).2‖ ≤ ρ → m ≤ j := by
  obtain ⟨ρ', h1, h2⟩ := exists_between (max_lt hρ ((norm_nonneg _).trans_lt (st j.lt_succ_self)))
  obtain ⟨h3, h4⟩ := max_lt_iff.1 h1
  obtain ⟨R, hR⟩ := exists_nat_ge (ρ' + 1 + ‖κ₀.2‖)
  have hb : ∀ᶠ a in l, dist (κ a).2 κ₀.2 < ρ' - ρ :=
    ((continuous_snd.tendsto κ₀).comp hκ).eventually (ball_mem_nhds _ (by linarith))
  filter_upwards [upper (hr.shift κ₀.2 hR) h4, hb] with a ha hb m hm hy
  have c0 : Fintype.card ↥(keep ρ' (shiftList κ₀.2 (x₀ R)).2.1) ≤ j + 1 := by
    obtain ⟨e, be, pe⟩ := h₀.list R
    have small (p) (hp : p ∈ keep ρ' (shiftList κ₀.2 (x₀ R)).2.1) : ‖(x₀ R).2.1 p‖ ≤ R :=
      (norm_le_of_add (keep_iff.1 hp)).trans (by linarith)
    rw [Fintype.card_coe, ← Finset.card_range (j + 1)]
    refine Finset.card_le_card_of_injOn e (fun p hp => ?_) fun p hp q hq h => be.injOn (small p hp) (small q hq) h
    have k : ‖(x₀ R).2.1 p + κ₀.2‖ ≤ ρ' := keep_iff.1 hp
    rw [(pe p (small p hp)).1] at k
    exact Finset.mem_coe.2 (Finset.mem_range.2 (st.lt_iff_lt.1 (k.trans_lt h2)))
  have c1 : m + 1 ≤ Fintype.card ↥(keep ρ' (shiftList κ₀.2 (x a R)).2.1) := by
    obtain ⟨e, be, pe⟩ := (hO a).list R
    have pre (i : ℕ) (hi : i ∈ Finset.range (m + 1)) :
        ∃ p, p ∈ keep ρ' (shiftList κ₀.2 (x a R)).2.1 ∧ e p = i := by
      have im : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have k : ‖y a i + κ₀.2‖ ≤ ρ' := by
        have t : ‖y a i + κ₀.2‖ ≤ ‖y a i + (κ a).2‖ + dist (κ a).2 κ₀.2 := by
          rw [dist_eq_norm]
          have := norm_sub_le (y a i + (κ a).2) ((κ a).2 - κ₀.2)
          rwa [show y a i + (κ a).2 - ((κ a).2 - κ₀.2) = y a i + κ₀.2 by ring] at this
        linarith [(hO a).mono i m im hm]
      have s : ‖y a i‖ ≤ R := (norm_le_of_add k).trans (by linarith)
      obtain ⟨p, hp, ep⟩ := be.surjOn (show i ∈ {j : ℕ | (j : ℕ∞) < N a ∧ ‖y a j‖ ≤ R} from
        ⟨(Nat.cast_le.2 im).trans_lt hm, s⟩)
      refine ⟨p, keep_iff.2 ?_, ep⟩
      change ‖(x a R).2.1 p + κ₀.2‖ ≤ ρ'
      rwa [(pe p hp).1, ep]
    have : Nonempty (Fin (shiftList κ₀.2 (x a R)).1) := (pre 0 (by simp)).nonempty
    choose! g hg using pre
    rw [Fintype.card_coe]
    conv_lhs => rw [← Finset.card_range (m + 1)]
    refine Finset.card_le_card_of_injOn g (fun i hi => (hg i hi).1) fun i hi k hk h => ?_
    rw [← (hg i hi).2, ← (hg k hk).2, h]
  omega

/-- The points converge, one after the other. -/
lemma tendsto_raw (j : ℕ) : (∀ᶠ a in l, (j : ℕ∞) < N a) ∧ Tendsto (fun a => y a j) l (𝓝 (y₀ j)) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  suffices H : ∀ ε > 0, ∀ᶠ a in l, (j : ℕ∞) < N a ∧ dist (y a j) (y₀ j) < ε from
    ⟨(H 1 one_pos).mono fun _ h => h.1, Metric.tendsto_nhds.2 fun ε hε => (H ε hε).mono fun _ h => h.2⟩
  intro ε hε
  have inj : Function.Injective y₀ := fun a b h => st.injective (by simp only [h])
  -- a small radius
  have pos (k : ℕ) : ∀ᶠ r in 𝓝[>] (0 : ℝ), k ≠ j → 3 * r < dist (y₀ k) (y₀ j) := by
    by_cases h : k = j
    · simp [h]
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show 0 < dist (y₀ k) (y₀ j) / 3 from div_pos (dist_pos.2 (inj.ne h)) three_pos))] with r hr _
    linarith
  have g0 : 0 < ‖y₀ (j + 1) + κ₀.2‖ - ‖y₀ j + κ₀.2‖ := sub_pos.2 (st j.lt_succ_self)
  obtain ⟨r, r0, rε, rg, sep⟩ := (show ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r < ε ∧
      r < (‖y₀ (j + 1) + κ₀.2‖ - ‖y₀ j + κ₀.2‖) / 3 ∧ ∀ k ∈ Finset.range j, k ≠ j → 3 * r < dist (y₀ k) (y₀ j) from
    (show ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r from self_mem_nhdsWithin).and
      ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hε)).and
        ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by linarith))).and
          ((Finset.eventually_all _).2 fun k _ => pos k)))).exists
  obtain ⟨R, hR⟩ := exists_nat_ge (‖y₀ j‖ + 2 * r + 2)
  have obs := hr.shift (R := R) (ρ := ‖y₀ j‖ + 2 * r + 1) 0 (by rw [norm_zero]; linarith)
  obtain ⟨e₀, be₀, pe₀⟩ := h₀.list R
  obtain ⟨i, hi, ei⟩ := be₀.surjOn (show j ∈ {j : ℕ | (j : ℕ∞) < ⊤ ∧ ‖y₀ j‖ ≤ R} from
    ⟨WithTop.coe_lt_top j, by linarith⟩)
  have pi : (shiftList 0 (x₀ R)).2.1 i = y₀ j := by
    change (x₀ R).2.1 i + 0 = _
    rw [add_zero, (pe₀ i hi).1, ei]
  have near := locate obs r0 i (by rw [pi]; linarith)
  rw [pi] at near
  have hb : ∀ᶠ a in l, dist (κ a).2 κ₀.2 < r :=
    ((continuous_snd.tendsto κ₀).comp hκ).eventually (ball_mem_nhds _ r0)
  have before : ∀ᶠ a in l, ∀ k ∈ Finset.range j, dist (y a k) (y₀ k) < r := (Finset.eventually_all _).2 fun k hk =>
    Metric.tendsto_nhds.1 (ih k (Finset.mem_range.1 hk)).2 r r0
  filter_upwards [near, hb, before, index_le hO h₀ st hr hκ j
    (ρ := ‖y₀ j + κ₀.2‖ + 2 * r) (by linarith)] with a ⟨⟨p, kp⟩, hp⟩ hb hk up
  have hp : dist ((x a R).2.1 p) (y₀ j) < r := by
    change dist ((x a R).2.1 p + 0) (y₀ j) < r at hp
    rwa [add_zero] at hp
  obtain ⟨e, be, pe⟩ := (hO a).list R
  have sp : ‖(x a R).2.1 p‖ ≤ R := by
    have := norm_le_of_mem_closedBall (mem_closedBall.2 hp.le)
    linarith
  obtain ⟨m1, m2⟩ := be.mapsTo sp
  rw [(pe p sp).1] at hp
  have le : e p ≤ j := by
    refine up _ m1 ?_
    have t : ‖y a (e p) + (κ a).2‖ ≤ ‖y₀ j + κ₀.2‖ + (dist (y a (e p)) (y₀ j) + dist (κ a).2 κ₀.2) := by
      rw [dist_eq_norm, dist_eq_norm]
      have := norm_add_le (y₀ j + κ₀.2) ((y a (e p) - y₀ j) + ((κ a).2 - κ₀.2))
      rw [show y₀ j + κ₀.2 + ((y a (e p) - y₀ j) + ((κ a).2 - κ₀.2)) = y a (e p) + (κ a).2 by ring] at this
      linarith [norm_add_le (y a (e p) - y₀ j) ((κ a).2 - κ₀.2)]
    linarith
  have eq : e p = j := by
    refine le.eq_of_not_lt fun lt => ?_
    have h1 := hk _ (Finset.mem_range.2 lt)
    have h2 := sep _ (Finset.mem_range.2 lt) lt.ne
    have := dist_triangle_left (y₀ (e p)) (y₀ j) (y a (e p))
    linarith
  rw [eq] at m1 hp
  exact ⟨m1, hp.trans rε⟩

/-- **The ordered windows converge.** -/
theorem tendsto_window (inj : ∀ R, Function.Injective (x₀ R).2.1) : Tendsto w l (𝓝 w₀) := by
  have pts := tendsto_raw hO h₀ st hr hκ
  refine Prod.tendsto_iff _ _ |>.2 ⟨tendsto_pi_nhds.2 fun j => ?_, tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun k => ?_⟩
  · rw [h₀.point j (WithTop.coe_lt_top j)]
    have c1 := (Complex.continuous_ofReal.tendsto _).comp ((continuous_fst.tendsto κ₀).comp hκ)
    refine (c1.mul ((pts j).2.add ((continuous_snd.tendsto κ₀).comp hκ))).congr' ?_
    exact (pts j).1.mono fun a h => ((hO a).point j h).symm
  obtain ⟨R, hR⟩ := exists_nat_ge (max ‖y₀ j‖ ‖y₀ k‖ + 4)
  have l1 := le_max_left ‖y₀ j‖ ‖y₀ k‖
  have l2 := le_max_right ‖y₀ j‖ ‖y₀ k‖
  have obs := hr.shift (R := R) (ρ := max ‖y₀ j‖ ‖y₀ k‖ + 3) 0 (by rw [norm_zero]; linarith)
  obtain ⟨e₀, be₀, pe₀⟩ := h₀.list R
  have find (j : ℕ) (hj : ‖y₀ j‖ ≤ R) : ∃ i, ‖(x₀ R).2.1 i‖ ≤ R ∧ e₀ i = j ∧ (shiftList 0 (x₀ R)).2.1 i = y₀ j := by
    obtain ⟨i, hi, ei⟩ := be₀.surjOn (show j ∈ {j : ℕ | (j : ℕ∞) < ⊤ ∧ ‖y₀ j‖ ≤ R} from ⟨WithTop.coe_lt_top j, hj⟩)
    refine ⟨i, hi, ei, ?_⟩
    change (x₀ R).2.1 i + 0 = _
    rw [add_zero, (pe₀ i hi).1, ei]
  obtain ⟨i, hi, ei, pi⟩ := find j (by linarith)
  obtain ⟨i', hi', ei', pi'⟩ := find k (by linarith)
  have mark : (shiftList 0 (x₀ R)).2.2 i i' = w₀.2 j k := by
    rw [← ei, ← ei']; exact (pe₀ i hi).2 i' hi'
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have two (p q) : ∀ᶠ r in 𝓝[>] (0 : ℝ), p ≠ q →
      2 * r < dist ((shiftList 0 (x₀ R)).2.1 p) ((shiftList 0 (x₀ R)).2.1 q) := by
    by_cases h : p = q
    · simp [h]
    have ne : (shiftList 0 (x₀ R)).2.1 p ≠ (shiftList 0 (x₀ R)).2.1 q := fun h' => h (inj R (add_right_cancel h'))
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (half_pos (dist_pos.2 ne)))] with r hr _
    linarith
  obtain ⟨r, r0, rε, r1, sep⟩ := (show ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r < ε ∧ r < 1 ∧ ∀ p q, p ≠ q →
      2 * r < dist ((shiftList 0 (x₀ R)).2.1 p) ((shiftList 0 (x₀ R)).2.1 q) from
    (show ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r from self_mem_nhdsWithin).and
      ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hε)).and
        ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds one_pos)).and
          (eventually_all.2 fun p => eventually_all.2 (two p))))).exists
  have near := entry_near obs r0 sep i i' (by rw [pi]; linarith) (by rw [pi']; linarith)
  rw [pi, pi', mark] at near
  filter_upwards [near, (pts j).1, (pts k).1, Metric.tendsto_nhds.1 (pts j).2 r r0,
    Metric.tendsto_nhds.1 (pts k).2 r r0] with a na nj nk dj dk
  obtain ⟨e, be, pe⟩ := (hO a).list R
  have get (j : ℕ) (hj : (j : ℕ∞) < N a) (d : dist (y a j) (y₀ j) < r) (s : ‖y₀ j‖ + 1 ≤ R) :
      ∃ p, ‖(x a R).2.1 p‖ ≤ R ∧ e p = j ∧ dist ((shiftList 0 (x a R)).2.1 p) (y₀ j) < r := by
    have t := norm_le_of_mem_closedBall (mem_closedBall.2 d.le)
    obtain ⟨p, hp, ep⟩ := be.surjOn (show j ∈ {j : ℕ | (j : ℕ∞) < N a ∧ ‖y a j‖ ≤ R} from ⟨hj, by linarith⟩)
    refine ⟨p, hp, ep, ?_⟩
    change dist ((x a R).2.1 p + 0) _ < r
    rwa [add_zero, (pe p hp).1, ep]
  obtain ⟨p, hp, ep, dp⟩ := get j nj dj (by linarith)
  obtain ⟨q, hq, eq, dq⟩ := get k nk dk (by linarith)
  have h := na p q dp dq
  change dist ((x a R).2.2 p q) _ < r at h
  rw [(pe p hp).2 q hq, ep, eq] at h
  exact h.trans rε

end Limit
end SparseEdge.EigenvalueLimits
