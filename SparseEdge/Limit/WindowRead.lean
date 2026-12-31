module

public import SparseEdge.Limit.Window
public import SparseEdge.Limit.MatchedLimit

@[expose] public section


/-! # Reading a marked test from zero sums and counts

A window test is represented on every possible finite list and can be
evaluated with any simultaneous labelling of positions, rows and columns.
-/

open Filter Topology Metric Set
noncomputable section
namespace SparseEdge.Limit.WindowPencil
open Eigen Assembly

/-- A relabelling-invariant observable, continuous on simple lists inside the disk. -/
def WindowTest (R : ℝ) (f : WindowPencil → ℝ) :=
  ∀ k : ℕ, ∃ g : (Fin k → ℂ) × (Fin k → Fin k → ℂ) → ℝ,
    (∀ w H, Function.Injective w → (∀ i, ‖w i‖ < R) → ContinuousAt g (w,H)) ∧
    ∀ (A : WindowPencil) (u : Fin k → ℂ), A.inside R = Finset.univ.val.map u →
      f A = g (u, fun i j => A.mark (u i) (u j))

def offsets := TopologicalSpace.denseSeq ℂ
def width (n : ℕ) := 1/((n:ℝ)+1)

def observations (R : ℝ) (A : WindowPencil) (n : ℕ) : ℝ :=
  if n.unpair.1 = 0 then statistic (testSeq R n.unpair.2).val A.roots
  else A.count (offsets (n.unpair.1-1)) (width n.unpair.2)

variable {R r M δ : ℝ} {K k : ℕ} {x y : ℕ → WindowPencil} {f : WindowPencil → ℝ}

private def matched (g : ∀ n, x n ∈ Good R r M δ K)
    {u : ℕ → Fin k → ℂ} {w : Fin k → ℂ} (h : ∀ n, (x n).inside R = Finset.univ.val.map (u n))
    (t : Tendsto u atTop (𝓝 w)) : MatchedList k R w where
  m n := (x n).m
  Q n := (x n).Q
  l n := (x n).l
  hl n := (g n).1
  z := u
  roots := h
  lim := tendsto_pi_nhds.1 t
  M := M
  mass n := (g n).2.1

/-- Tests depending continuously on an additional real coordinate in a compact interval. -/
def ParamTest (R L : ℝ) (g : ℝ → WindowPencil → ℝ) :=
  ∀ k : ℕ, ∃ G : ℝ × (Fin k → ℂ) × (Fin k → Fin k → ℂ) → ℝ,
    (∀ p w H, Function.Injective w → (∀ i, ‖w i‖ < R) → ContinuousAt G (p,w,H)) ∧
    ∀ p, |p| ≤ L → ∀ (A : WindowPencil) (u : Fin k → ℂ), A.inside R = Finset.univ.val.map u →
      g p A = G (p,u, fun i j => A.mark (u i) (u j))

variable {L : ℝ} {g : ℝ → WindowPencil → ℝ}

private theorem matched_subseq (tf : ParamTest R L g) (hr : 0 < r) (lt : r < R)
    (gx : ∀ n, x n ∈ Good R r M δ K) (gy : ∀ n, y n ∈ Good R r M δ K)
    (obs : ∀ i, Tendsto (fun n => observations R (x n) i-observations R (y n) i) atTop (𝓝 0))
    {u v : ℕ → Fin k → ℂ} {w : Fin k → ℂ}
    (hx : ∀ n, (x n).inside R = Finset.univ.val.map (u n)) (tx : Tendsto u atTop (𝓝 w))
    (hy : ∀ n, (y n).inside R = Finset.univ.val.map (v n)) (ty : Tendsto v atTop (𝓝 w))
    {a b : ℕ → ℝ} {p : ℝ} (ha : ∀ n, |a n| ≤ L) (hb : ∀ n, |b n| ≤ L)
    (ta : Tendsto a atTop (𝓝 p)) (tb : Tendsto b atTop (𝓝 p))
    (inj : Function.Injective w) (hw : ∀ i, ‖w i‖ ≤ r) :
    ∃ t : ℕ → ℕ, Tendsto (fun n => g (a (t n)) (x (t n))-g (b (t n)) (y (t n))) atTop (𝓝 0) := by
  let A := matched gx hx tx
  let B := matched gy hy ty
  have agree : ∀ z ∈ range offsets, ∀ j,
      Tendsto (fun n => A.countAt n z (width j)-B.countAt n z (width j)) atTop (𝓝 0) := by
    rintro _ ⟨i,rfl⟩ j
    simpa only [observations, Nat.unpair_pair, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] using!
      obs (Nat.pair (i+1) j)
  obtain ⟨t,ht,H,lim⟩ := A.common_subseq B inj (by linarith : 0 < (r+R)/2) (by linarith)
    (TopologicalSpace.denseRange_denseSeq ℂ) (fun i => Nat.one_div_pos_of_nat)
    tendsto_one_div_add_atTop_nhds_zero_nat agree id tendsto_id
  have m (i) : ‖w i‖ < (r+R)/2 := by linarith [hw i]
  have left : Tendsto (fun n => A.entry (t n)) atTop (𝓝 H) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => (lim i j (m i) (m j)).1
  have right : Tendsto (fun n => B.entry (t n)) atTop (𝓝 H) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => (lim i j (m i) (m j)).2
  obtain ⟨G,c,e⟩ := tf k
  have cg := c p w H inj fun i => (hw i).trans_lt lt
  have tA := cg.tendsto.comp ((ta.comp ht.tendsto_atTop).prodMk_nhds ((tx.comp ht.tendsto_atTop).prodMk_nhds left))
  have tB := cg.tendsto.comp ((tb.comp ht.tendsto_atTop).prodMk_nhds ((ty.comp ht.tendsto_atTop).prodMk_nhds right))
  refine ⟨t, ?_⟩
  have lim := tA.sub tB
  rw [sub_self] at lim
  exact lim.congr fun n => congrArg₂ (· - ·) (e _ (ha (t n)) _ _ (hx (t n))).symm (e _ (hb (t n)) _ _ (hy (t n))).symm

/-- On separated windows with a common integrated potential bound, each marked
test is determined uniformly to any prescribed precision by finitely many observations. -/
theorem ParamTest.close (tf : ParamTest R L g) (hr : 0 < r) (lt : r < R) (hδ : 0 < δ)
    (gx : ∀ n, x n ∈ Good R r M δ K) (gy : ∀ n, y n ∈ Good R r M δ K)
    (obs : ∀ i, Tendsto (fun n => observations R (x n) i-observations R (y n) i) atTop (𝓝 0))
    {α β : ℕ → ℝ} (ha : ∀ n, |α n| ≤ L) (hb : ∀ n, |β n| ≤ L)
    (diff : Tendsto (fun n => α n-β n) atTop (𝓝 0)) :
    Tendsto (fun n => g (α n) (x n)-g (β n) (y n)) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun s hs => ?_
  obtain ⟨p,hp,k,u,w,ux,tx,iw,hw⟩ := extract_roots (x := x ∘ s) hδ fun n => gx _
  obtain ⟨q,hq,j,v,b,vy,ty,ib,hb'⟩ := extract_roots (x := y ∘ s ∘ p) hδ fun n => gy _
  let a := s ∘ p ∘ q
  have ta : Tendsto a atTop atTop := hs.comp (hp.tendsto_atTop.comp hq.tendsto_atTop)
  have obs' (i) := (obs i).comp ta
  have hx (n) : (x (a n)).inside R = Finset.univ.val.map ((u ∘ q) n) := ux (q n)
  have hy (n) : (y (a n)).inside R = Finset.univ.val.map (v n) := vy n
  have tw := tx.comp hq.tendsto_atTop
  obtain ⟨e,he⟩ := agree_roots (fun i => (hw i).trans_lt lt) (fun i => (hb' i).trans_lt lt) iw ib
    (fun n => sub_eq_zero.mp (tendsto_nhds_unique
      ((sum_limit (x := x ∘ a) hx tw (testSeq R n)).sub (sum_limit (x := y ∘ a) hy ty (testSeq R n)))
      (by simpa only [observations, Nat.unpair_pair, ↓reduceIte, Function.comp_def] using! obs' (Nat.pair 0 n))))
  have eq (n) : (y (a n)).inside R = Finset.univ.val.map (v n ∘ e) := by
    rw [hy, ← Multiset.map_map, Multiset.map_univ_val_equiv]
  have tv : Tendsto (fun n => v n ∘ e) atTop (𝓝 w) := by
    rw [← he]
    exact tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.1 ty (e i)
  obtain ⟨c,_,d,hd,tc⟩ := (isCompact_closedBall (0:ℝ) L).tendsto_subseq (x := α ∘ a)
    fun i => mem_closedBall_zero_iff.2 (ha _)
  have td : Tendsto (β ∘ a ∘ d) atTop (𝓝 c) := by
    have e := tc.sub ((diff.comp ta).comp hd.tendsto_atTop)
    simpa [Function.comp_def] using e
  obtain ⟨t,lim⟩ := matched_subseq (x := x ∘ a ∘ d) (y := y ∘ a ∘ d) tf hr lt
    (fun n => gx _) (fun n => gy _) (fun i => (obs' i).comp hd.tendsto_atTop)
    (fun n => hx (d n)) (tw.comp hd.tendsto_atTop) (fun n => eq (d n)) (tv.comp hd.tendsto_atTop)
    (fun n => ha _) (fun n => hb _) tc td iw hw
  exact ⟨p ∘ q ∘ d ∘ t, lim⟩

theorem WindowTest.reads (tf : WindowTest R f) (hr : 0 < r) (lt : r < R) (hδ : 0 < δ) :
    Reads (observations R) f (Good R r M δ K) := by
  have p : ParamTest R 0 (fun _ => f) := by
    intro k
    obtain ⟨G,c,h⟩ := tf k
    exact ⟨G ∘ Prod.snd, fun _ w H inj hw => (c w H inj hw).comp (f := Prod.snd) continuousAt_snd, fun _ _ => h⟩
  intro x y gx gy obs
  exact p.close hr lt hδ gx gy obs (α := fun _ => 0) (β := fun _ => 0)
    (by simp) (by simp) (by simp)

end SparseEdge.Limit.WindowPencil
