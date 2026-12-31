module

public import SparseEdge.Limit.ClearedInverse
public import SparseEdge.Limit.Recover
public import SparseEdge.Eigen.Readout
public import SparseEdge.Assembly.Statistic
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section


/-! # Compact sets of simple windows

Only the test sums and values of the regularized count will enter the
comparison. Enumeration is used inside a subsequence argument.
-/
open TopologicalSpace MeasureTheory Filter Topology Metric Set Matrix
open scoped ComplexConjugate
noncomputable section
namespace SparseEdge.Limit
open Eigen Assembly Resolvent

structure WindowPencil where
  m : ℕ
  Q : Matrix (Fin m) (Fin m) ℂ
  l : ℂ

namespace WindowPencil

def roots (A : WindowPencil) := pencilZeros A.Q A.l
def inside (A : WindowPencil) (R : ℝ) := localRoots A.Q A.l R
def mark (A : WindowPencil) (x y : ℂ) := overlap A.Q A.l x y / (A.l * conj A.l)
def count (A : WindowPencil) (x : ℂ) (b : ℝ) := reg b (pencil A.Q A.l x)
def potential (A : WindowPencil) (R : ℝ) :=
  ∫ x in closedBall 0 R, pencilPot 1 A.Q A.l x

/-- Positions stay in a proper subdisk, with a gap between every two occurrences. -/
def Good (R r M δ : ℝ) (K : ℕ) : Set WindowPencil :=
  {A | A.l ≠ 0 ∧ A.potential R ≤ M ∧ ∃ k ≤ K, ∃ u : Fin k → ℂ,
    A.inside R = Finset.univ.val.map u ∧ (∀ i, ‖u i‖ ≤ r) ∧ ∀ i j, i ≠ j → δ ≤ dist (u i) (u j)}

variable {R r M δ : ℝ} {K k : ℕ} {x : ℕ → WindowPencil}

theorem extract_roots (hδ : 0 < δ) (h : ∀ n, x n ∈ Good R r M δ K) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ (k : ℕ) (u : ℕ → Fin k → ℂ) (w : Fin k → ℂ),
      (∀ n, (x (s n)).inside R = Finset.univ.val.map (u n)) ∧
      Tendsto u atTop (𝓝 w) ∧ Function.Injective w ∧ ∀ i, ‖w i‖ ≤ r := by
  let P (k n : ℕ) := ∃ u : Fin k → ℂ, (x n).inside R = Finset.univ.val.map u ∧
    (∀ i, ‖u i‖ ≤ r) ∧ ∀ i j, i ≠ j → δ ≤ dist (u i) (u j)
  have freq : ∃ᶠ n in atTop, ∃ k ∈ Iic K, P k n := .of_forall fun n => (h n).2.2
  obtain ⟨k,_,hk⟩ := (finite_Iic K).frequently_exists.mp freq
  obtain ⟨s,hs,H⟩ := extraction_of_frequently_atTop hk
  choose u roots bd sep using H
  have c : IsCompact (univ.pi fun _ : Fin k => closedBall (0:ℂ) r) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  obtain ⟨w,hw,t,ht,lim⟩ := c.tendsto_subseq (x := u) fun n i _ => mem_closedBall_zero_iff.2 (bd n i)
  refine ⟨s ∘ t, hs.comp ht, k, u ∘ t, w, fun n => roots (t n), lim, ?_,
    fun i => mem_closedBall_zero_iff.1 (hw i trivial)⟩
  intro i j e
  by_contra ne
  have d := ge_of_tendsto ((tendsto_pi_nhds.1 lim i).dist (tendsto_pi_nhds.1 lim j))
    (.of_forall fun n => sep (t n) i j ne)
  rw [e, dist_self] at d
  exact hδ.not_ge d

/-- Tests whose values are entirely determined by the roots in one disk. -/
abbrev LocalTest (R : ℝ) := {f : C(ℂ,ℝ) // Test f ∧ ∀ x, R < ‖x‖ → f x = 0}

instance (R : ℝ) : Nonempty (LocalTest R) :=
  ⟨⟨0, ⟨contDiff_const, HasCompactSupport.zero⟩, fun _ _ => rfl⟩⟩

local instance (R : ℝ) : SecondCountableTopology (LocalTest R) := by
  let : SecondCountableTopology C(ℂ,ℝ) := ContinuousMap.instSecondCountableTopology
  exact TopologicalSpace.secondCountableTopology_induced _ C(ℂ,ℝ) Subtype.val

def testSeq (R : ℝ) := TopologicalSpace.denseSeq (LocalTest R)

lemma local_sum (f : LocalTest R) (A : WindowPencil) :
    statistic f.val A.roots = statistic f.val (A.inside R) := by
  unfold inside localRoots roots statistic
  generalize pencilZeros A.Q A.l = Z
  induction Z using Multiset.induction_on with
  | empty => simp
  | @cons z Z ih =>
    by_cases h : ‖z‖ ≤ R
    · simp only [Multiset.filter_cons_of_pos (p := fun z : ℂ => ‖z‖ ≤ R) _ h, Multiset.map_cons, Multiset.sum_cons, ih]
    · simp only [Multiset.filter_cons_of_neg (p := fun z : ℂ => ‖z‖ ≤ R) _ h, Multiset.map_cons, Multiset.sum_cons, ih,
        f.property.2 z (not_le.mp h), zero_add]

lemma sum_limit {u : ℕ → Fin k → ℂ} {w : Fin k → ℂ}
    (heads : ∀ n, (x n).inside R = Finset.univ.val.map (u n)) (lim : Tendsto u atTop (𝓝 w))
    (f : LocalTest R) : Tendsto (fun n => statistic f.val (x n).roots) atTop (𝓝 (∑ i, f.val (w i))) := by
  simp only [local_sum, heads]
  simp only [statistic, Multiset.map_map]
  exact tendsto_finsetSum _ fun i _ => (f.val.continuous.tendsto _).comp (tendsto_pi_nhds.1 lim i)

lemma agree_roots {j : ℕ} {w : Fin k → ℂ} {v : Fin j → ℂ}
    (hw : ∀ i, ‖w i‖ < R) (hv : ∀ i, ‖v i‖ < R) (iw : Function.Injective w) (iv : Function.Injective v)
    (same : ∀ n, ∑ i, (testSeq R n).val (w i) = ∑ i, (testSeq R n).val (v i)) :
    ∃ e : Fin k ≃ Fin j, v ∘ e = w := by
  have eq (f : LocalTest R) : ∑ i, f.val (w i) = ∑ i, f.val (v i) := by
    have a : Continuous fun g : LocalTest R => ∑ i, g.val (w i) := by fun_prop
    have b : Continuous fun g : LocalTest R => ∑ i, g.val (v i) := by fun_prop
    exact congrFun ((TopologicalSpace.denseRange_denseSeq (LocalTest R)).equalizer a b (funext same)) f
  have sub {m n : ℕ} {a : Fin m → ℂ} {b : Fin n → ℂ} (ha : ∀ i, ‖a i‖ < R)
      (e : ∀ f : LocalTest R, ∑ i, f.val (a i) = ∑ i, f.val (b i)) : range a ⊆ range b := by
    rintro _ ⟨i,rfl⟩
    by_contra ne
    obtain ⟨ρ,hρ,small⟩ := Metric.mem_nhds_iff.mp
      ((isOpen_ball.inter (finite_range b).isClosed.isOpen_compl).mem_nhds
        (show a i ∈ ball 0 R ∩ (range b)ᶜ from ⟨mem_ball_zero_iff.2 (ha i),ne⟩))
    let χ : ContDiffBump (a i) := ⟨ρ/2,ρ,half_pos hρ,half_lt_self hρ⟩
    have one : χ (a i) = 1 := χ.one_of_mem_closedBall (mem_closedBall_self (half_pos hρ).le)
    have off (x : ℂ) (hx : x ∉ ball 0 R ∩ (range b)ᶜ) : χ x = 0 :=
      χ.zero_of_le_dist (not_lt.mp fun h => hx (small (mem_ball.mpr h)))
    let F : LocalTest R := ⟨⟨χ,χ.continuous⟩,⟨χ.contDiff,χ.hasCompactSupport⟩,
      fun x h => off x fun c => h.not_ge (mem_ball_zero_iff.1 c.1).le⟩
    have z : ∑ j, χ (b j) = 0 := Finset.sum_eq_zero fun j _ => off _ fun h => h.2 (mem_range_self j)
    have l : χ (a i) ≤ ∑ j, χ (a j) := Finset.single_le_sum (f := fun j => χ (a j))
      (fun _ _ => χ.nonneg) (Finset.mem_univ i)
    have t : ∑ j, χ (a j) = ∑ j, χ (b j) := e F
    linarith
  have e := Set.Subset.antisymm (sub hw eq) (sub hv (fun f => (eq f).symm))
  let E : range w ≃ range v :=
    ⟨fun x => ⟨x.1,e ▸ x.2⟩, fun x => ⟨x.1,e.symm ▸ x.2⟩, fun _ => rfl, fun _ => rfl⟩
  exact ⟨(Equiv.ofInjective w iw).trans (E.trans (Equiv.ofInjective v iv).symm),
    funext fun i => congrArg Subtype.val ((Equiv.ofInjective v iv).apply_symm_apply
      (E ((Equiv.ofInjective w iw) i)))⟩

end WindowPencil
end SparseEdge.Limit
