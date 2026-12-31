module

public import SparseEdge.Limit.PairSum

@[expose] public section


open MeasureTheory Set Matrix Metric Filter Topology
open scoped ComplexConjugate Real
noncomputable section
namespace SparseEdge.Limit.WindowPencil
open Eigen Assembly
variable {n k : ℕ} {R : ℝ} {f : ℂ × ℂ × ℂ → ℝ} {u b h : ℂ}

abbrev PairParam := ℂ × ℂ × ℂ

def pairMap (a x : PairParam) : PairParam :=
  (a.1*x.1+a.2.1,a.1*x.2.1+a.2.1,a.2.2*x.2.2)

/-- All nearby affine changes pull the support into one compact ball. -/
lemma pair_support (hf : HasCompactSupport f) (hu : u ≠ 0) (hh : h ≠ 0) (b : ℂ) :
    ∃ R > 0, ∀ᶠ a in 𝓝 (u,b,h), ∀ x, R < ‖x‖ → f (pairMap a x) = 0 := by
  let S := {a : PairParam | a.1 ≠ 0 ∧ a.2.2 ≠ 0}
  have o : IsOpen S := (isOpen_ne_fun continuous_fst continuous_const).inter
    (isOpen_ne_fun (continuous_snd.snd) continuous_const)
  obtain ⟨K,cK,mK,sub⟩ := exists_compact_subset o (show (u,b,h) ∈ S from ⟨hu,hh⟩)
  let inv (p : PairParam × PairParam) : PairParam :=
    ((p.2.1-p.1.2.1)/p.1.1,(p.2.2.1-p.1.2.1)/p.1.1,p.2.2.2/p.1.2.2)
  have ci : ContinuousOn inv (K ×ˢ tsupport f) := by
    intro p hp
    obtain ⟨h1,h2⟩ := sub hp.1
    apply ContinuousAt.continuousWithinAt
    unfold inv
    fun_prop (disch := assumption)
  obtain ⟨r,hr⟩ := ((cK.prod hf).image_of_continuousOn ci).isBounded.subset_closedBall 0
  refine ⟨max r 1,lt_max_of_lt_right one_pos,?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp mK] with a ha x hx
  apply image_eq_zero_of_notMem_tsupport
  intro m
  obtain ⟨h1,h2⟩ := sub ha
  have e : inv (a,pairMap a x) = x := by
    simp [inv,pairMap,mul_div_cancel_left₀ _ h1,mul_div_cancel_left₀ _ h2]
  exact hx.not_ge ((mem_closedBall_zero_iff.mp (hr ⟨(a,pairMap a x),⟨ha,m⟩,e⟩)).trans (le_max_left _ _))

set_option maxHeartbeats 500000 in
lemma pair_uniform (cf : Continuous f) (a : PairParam) (R : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ b in 𝓝 a, ∀ x : PairParam, ‖x‖ ≤ R → |f (pairMap b x)-f (pairMap a x)| < ε := by
  let g (p : PairParam × PairParam) := |f (pairMap p.1 p.2)-f (pairMap a p.2)|
  have c : Continuous g := by unfold g pairMap; fun_prop
  obtain ⟨U,V,o,_,ha,hV,h⟩ := generalized_tube_lemma (isCompact_singleton (x := a))
    (isCompact_closedBall (0:PairParam) R) (isOpen_lt c (continuous_const (y := ε)))
    (by rintro ⟨b,x⟩ ⟨hb,_⟩; change b = a at hb; simp [g,hb,he])
  filter_upwards [o.mem_nhds (ha (mem_singleton a))] with b hb x hx
  change g (b,x) < ε
  exact h (a := (b,x)) (show (b,x) ∈ U ×ˢ V from ⟨hb,hV (mem_closedBall_zero_iff.mpr hx)⟩)
end SparseEdge.Limit.WindowPencil
