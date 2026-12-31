module

public import SparseEdge.Limit.MatchedKernel

@[expose] public section


open Matrix Metric Filter Topology MeasureTheory Set
open scoped Matrix.Norms.Frobenius ComplexConjugate
noncomputable section
namespace SparseEdge.Limit
open Eigen Nearby Resolvent
variable {k : ℕ} {R r : ℝ} {w : Fin k → ℂ}

namespace MatchedList
variable {A B : MatchedList k R w} {s : ℕ → ℕ} {F G : ℂ → ℂ → ℂ} {x : ℂ}

def factorAt (w : Fin k → ℂ) (x : ℂ) := ∏ i, (x-w i)

lemma regular (A : MatchedList k R w) (hx : ‖x‖ < R) (free : x ∉ range w) :
    ∀ᶠ n in atTop, (pencil (A.Q n) (A.l n) x).det ≠ 0 := by
  have h := eventually_all.2 fun i => (A.lim i).eventually_ne (show w i ≠ x from fun e => free ⟨i,e⟩)
  filter_upwards [h] with n hn bad
  have m : x ∈ localRoots (A.Q n) (A.l n) R :=
    Multiset.mem_filter.mpr ⟨(mem_pencilZeros (A.hl n) _ _).mpr bad,hx.le⟩
  rw [A.roots] at m
  obtain ⟨i,_,e⟩ := Multiset.mem_map.mp m
  exact hn i e

lemma KernelLimit.diag (h : A.KernelLimit r s F) (hs : Tendsto s atTop atTop) (lt : r < R)
    (hx : ‖x‖ < r) (free : x ∉ range w) :
    ∃ S : ℝ, Tendsto (fun n => ‖(pencil (A.Q (s n)) (A.l (s n)) x)⁻¹‖^2) atTop (𝓝 S) ∧
      F x (conj x) = ((‖factorAt w x‖^2*S : ℝ) : ℂ) := by
  have p : Tendsto (fun n => factorAt (A.z (s n)) x) atTop (𝓝 (factorAt w x)) :=
    tendsto_finsetProd _ fun i _ => tendsto_const_nhds.sub ((A.lim i).comp hs)
  have nz : factorAt w x ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
    sub_ne_zero.mpr fun e => free ⟨i,e.symm⟩
  let J (n) := (pencil (A.Q (s n)) (A.l (s n)) x)⁻¹
  let V (n) := factorAt (A.z (s n)) x • J n
  have lim : Tendsto (fun n => (V n*(V n)ᴴ).trace) atTop (𝓝 (F x (conj x))) := by
    refine (h.eval hx hx tendsto_const_nhds tendsto_const_nhds).congr' ?_
    filter_upwards [hs.eventually (A.regular (hx.trans lt) free)] with n hn
    rw [U, clearedInverse_eq _ _ _ (A.hl _) _ hn, clearFactor, A.roots, Multiset.map_map]
    rfl
  have t := cleared_norm_limit (m := A.m ∘ s) (A := fun n => pencil (A.Q (s n)) (A.l (s n)) x) p nz lim
  refine ⟨_,t,tendsto_nhds_unique lim ?_⟩
  simp only [V,J,trace_self,norm_smul,mul_pow]
  exact (Complex.continuous_ofReal.tendsto _).comp ((p.norm.pow 2).mul t)

lemma KernelLimit.same_diag (h : A.KernelLimit r s F) (g : B.KernelLimit r s G)
    (hs : Tendsto s atTop atTop) (lt : r < R) (hx : ‖x‖ < r) (free : x ∉ range w)
    {b : ℕ → ℝ} (hb : ∀ j, 0 < b j) (b0 : Tendsto b atTop (𝓝 0))
    (agree : ∀ j, Tendsto (fun n => A.countAt n x (b j)-B.countAt n x (b j)) atTop (𝓝 0)) :
    F x (conj x) = G x (conj x) := by
  obtain ⟨S,t,e⟩ := h.diag hs lt hx free
  obtain ⟨T,u,f⟩ := g.diag hs lt hx free
  have bound (j) : |S-T| ≤ b j^2*(S^2+T^2) := by
    have c := ((agree j).comp hs).div_const (b j^2)
    rw [zero_div] at c
    have a := ((t.sub u).sub c).abs
    rw [sub_zero] at a
    refine le_of_tendsto_of_tendsto a (((t.pow 2).add (u.pow 2)).const_mul _) ?_
    filter_upwards [hs.eventually (A.regular (hx.trans lt) free), hs.eventually (B.regular (hx.trans lt) free)] with n ha hb'
    simp only [Function.comp_apply, countAt,sub_div,mul_add]
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans (add_le_add (inverse_gap ha (hb j)) (inverse_gap hb' (hb j)))
  have z : |S-T| ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds
    (show Tendsto (fun j => b j^2*(S^2+T^2)) atTop (𝓝 0) by simpa using (b0.pow 2).mul_const (S^2+T^2))
    (.of_forall bound)
  rw [e,f,sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm z (abs_nonneg _)))]
end MatchedList
end SparseEdge.Limit
