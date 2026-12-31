module

public import SparseEdge.Bulk.EdgeCanonicalLaw
public import SparseEdge.Bulk.EdgePositive

@[expose] public section


open MeasureTheory ProbabilityTheory Filter Topology Metric Set
noncomputable section
namespace SparseEdge.Bulk.EdgeLists
open MicroLaw Eigen Limit Limit.WindowPencil EdgeCanonical EdgePositive

def labeled (R : ℝ) (A : WindowPencil) (k : ℕ) : ListSpace :=
  let u := diskList R A k
  ⟨k,u,fun i j => A.mark (u i) (u j)⟩

def read (R : ℝ) (A : WindowPencil) := labeled R A (diskSize R A)

lemma measurable_labeled {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    {Q : Ω → Matrix (Fin n) (Fin n) ℂ} {l : Ω → ℂ} (R : ℝ) (q : Measurable Q) (ml : Measurable l) (k : ℕ) :
    Measurable (fun g => labeled R ⟨n,Q g,l g⟩ k) := by
  let put : ((Fin k → ℂ) × (Fin k → Fin k → ℂ)) → ListSpace := fun y => ⟨k,y⟩
  have c : Continuous put := continuous_sigmaMk (σ := fun j : ℕ => (Fin j → ℂ) × (Fin j → Fin j → ℂ)) (i := k)
  have a := measurable_diskList R q ml k
  have b := measurable_pi_iff.mp a
  exact c.measurable.comp (a.prodMk (measurable_pi_iff.mpr fun i =>
    measurable_pi_iff.mpr fun j => measurable_mark q ml (b i) (b j)))

lemma measurable_read_aux {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    {Q : Ω → Matrix (Fin n) (Fin n) ℂ} {l : Ω → ℂ} (R : ℝ) (q : Measurable Q) (ml : Measurable l) :
    Measurable (fun g => read R ⟨n,Q g,l g⟩) := by
  let F (p : Ω × ℕ) := labeled R ⟨n,Q p.1,l p.1⟩ p.2
  have h : Measurable F := measurable_from_prod_countable_left fun k => measurable_labeled R q ml k
  exact h.comp (measurable_id.prodMk (measurable_diskSize R q ml))

lemma measurable_read (R : ℝ) (m : ℕ) : Measurable (fun g => read R (window m g)) :=
  measurable_read_aux R (matrix_measurable m) (measurable_const (a := edgeSlope m))

lemma reorder {R : ℝ} {A : WindowPencil} {k : ℕ} {u : Fin k → ℂ}
    (h : A.inside R = Finset.univ.val.map u) :
    ∃ e : Equiv.Perm (Fin k), read R A = ⟨k,u ∘ e,fun i j => A.mark (u (e i)) (u (e j))⟩ := by
  have size : diskSize R A = k := by
    simpa using congrArg Multiset.card ((diskList_eq R A).symm.trans h)
  unfold read
  rw [size]
  have v := diskList_eq R A
  rw [size] at v
  obtain ⟨e,he⟩ := disk_permutation (v.symm.trans h)
  refine ⟨e,?_⟩
  unfold labeled; rw [← he]; rfl

local instance : WeaklyLocallyCompactSpace ListSpace := by
  constructor
  rintro ⟨k,x⟩
  obtain ⟨S,hS,hx⟩ := exists_compact_mem_nhds x
  exact ⟨_,hS.image continuous_sigmaMk,isOpenMap_sigmaMk.image_mem_nhds hx⟩

set_option maxHeartbeats 500000 in
theorem compact_good {R r M δ : ℝ} (K : ℕ) (hr : 0 < r) (lt : r < R) (hd : 0 < δ) :
    ∃ C : Set ListSpace, IsCompact C ∧ ∀ A ∈ Good R r M δ K, read R A ∈ C := by
  let C := CompactExhaustion.choice ListSpace
  by_contra! bad
  choose x gx hx using fun n => bad _ (C.isCompact n)
  obtain ⟨s,hs,k,u,w,roots,tu,inj,hw⟩ := extract_roots hd gx
  let A : MatchedList k R w := {
    m := fun n => (x (s n)).m
    Q := fun n => (x (s n)).Q
    l := fun n => (x (s n)).l
    hl := fun n => (gx _).1
    z := u
    roots := roots
    lim := tendsto_pi_nhds.mp tu
    M := M
    mass := fun n => (gx _).2.1 }
  obtain ⟨t,ht,H,hH⟩ := A.entry_subseq inj (by linarith : 0 < (r+R)/2) (by linarith) id tendsto_id
  have l (i) : ‖w i‖ < (r+R)/2 := by linarith [hw i]
  choose e he using fun n => reorder (roots (t n))
  have freq : ∃ᶠ n in atTop, ∃ p ∈ (univ : Set (Equiv.Perm (Fin k))), e n = p :=
    .of_forall fun n => ⟨_,trivial,rfl⟩
  obtain ⟨p,_,hp⟩ := (finite_univ).frequently_exists.mp freq
  let y : ListSpace := ⟨k,w ∘ p,fun i j => H (p i) (p j)⟩
  have lim : Tendsto (fun n => (⟨k,u (t n) ∘ p,fun i j => A.entry (t n) (p i) (p j)⟩ : ListSpace))
      atTop (𝓝 y) := by
    refine (continuous_sigmaMk.tendsto _).comp (Tendsto.prodMk_nhds ?_ ?_)
    · exact tendsto_pi_nhds.mpr fun i => (tendsto_pi_nhds.mp tu (p i)).comp ht.tendsto_atTop
    exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hH _ _ (l _) (l _)
  obtain ⟨N,hN⟩ := C.exists_mem_nhds y
  obtain ⟨n,hn,hc,hn'⟩ := (hp.and_eventually ((lim.eventually (eventually_mem_set.mpr hN)).and
    ((hs.comp ht).tendsto_atTop.eventually (eventually_ge_atTop N)))).exists
  apply hx (s (t n))
  rw [he n,hn]
  exact C.subset hn' hc

end SparseEdge.Bulk.EdgeLists
