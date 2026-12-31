module

public import SparseEdge.Bulk.EdgeEntries

@[expose] public section


/-! # Reading the graph tests directly from the normalized adjacency matrix -/
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped NNReal ComplexConjugate
noncomputable section
namespace SparseEdge.Bulk.EdgeMarks
open Eigen Assembly Limit Limit.WindowPencil MicroLaw MicroLaw.Closing EdgeCompare Perron Own Nearby
open SingularValues

variable {Γ I : Type*} [Fintype Γ] [Fintype I] {d : ℝ≥0} {n : ℕ}

def position (d : ℝ) (z : ℂ) (own : Bool) (A : Sample n) (x : ℂ) :=
  (√(n/(d/(d-1))) : ℝ)*conj z*(x-(if own then (√(perronRoot A/d):ℂ) else 1)*z)

def entry (d : ℝ) (A : Sample n) (x y : ℂ) :=
  overlap (normalized d A) 1 x y / (√(d/(d-1)*n):ℂ)

omit [Fintype Γ] in
lemma raw_roots (d : ℝ≥0) (z : Γ → ℂ) (hn : 0 < n) (r : Γ) (A : Sample n) :
    (WindowPencil.mk n (graphPencil d z n r A) (graphSlope n r)).roots =
      (eigenvalues (normalized d A)).map (fun x => (√n:ℂ)*(x-z r)) := by
  have s : (√n:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast hn : (0:ℝ) < n)).ne'
  have a : (Closing.scale n:ℂ) ≠ 0 := by exact_mod_cast (Closing.scale_pos n).ne'
  have e : (graphSlope n r)⁻¹ • graphPencil d z n r A = (√n:ℂ) • normalized d A+(-(√n*z r)) • 1 := by
    have : (graphSlope n r)⁻¹*(Closing.scale n:ℂ)⁻¹ = √n := by simp only [graphSlope, Nearby.slopeOf]; field_simp
    rw [graphPencil, smul_smul, this]
    ext i j
    by_cases h : i = j <;> simp [shifted, normalized, h]; ring
  change eigenvalues _ = _
  rw [e,eigenvalues_affine s]
  congr 1
  funext x
  ring

omit [Fintype Γ] in
lemma graph_entry (hd : 1 < (d:ℝ)) (z : Γ → ℂ) (hn : 0 < n) (r : Γ) (A : Sample n) (x y : ℂ) :
    (1/(√((d:ℝ)/(d-1)):ℂ)) * (WindowPencil.mk n (graphPencil d z n r A) (graphSlope n r)).mark
      ((√n:ℂ)*(x-z r)) ((√n:ℂ)*(y-z r)) = entry d A x y := by
  have s : (√n:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast hn : (0:ℝ) < n)).ne'
  have c : 0 < (d:ℝ)/(d-1) := div_pos (by linarith) (by linarith)
  have e (x : ℂ) : z r + (√n:ℂ)*(x-z r)/√n = x := by field_simp; ring
  have h : shifted d 0 A = normalized d A := by ext; simp [shifted,normalized]
  rw [one_div,inv_mul_eq_div,graph_normalized d z r A hn _ _ c,h,e,e]
  rfl

lemma graph_position (d : ℝ) {z : ℂ} (hz : ‖z‖ = 1) (own : Bool) (A : Sample n) (x : ℂ) :
    conj z/(√(d/(d-1)):ℂ)*((√n:ℂ)*(x-z)) + (if own then -(ownShift d A:ℂ) else 0) =
      position d z own A x := by
  have one : conj z*z = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
  simp only [ownShift,position,Real.sqrt_div (Nat.cast_nonneg n)]
  push_cast
  split
  · linear_combination ((√n:ℂ)/(√(d/(d-1)):ℂ))*((√(perronRoot A/d):ℂ)-1)*one
  · ring

omit [Fintype Γ] [Fintype I] in
theorem graph_values (hd : 1 < (d:ℝ)) (z : ℕ → Γ → ℂ) (hz : ∀ n i, ‖z n i‖ = 1)
    (r : I → Γ) (f : I → PairParam → ℝ) (own : I → Bool) (hn : 0 < n) (A : Sample n) (i : I) :
    graphValues d z r f own n A i =
      statistic (fun x => statistic (fun y => f i (position d (z n (r i)) (own i) A x,
        position d (z n (r i)) (own i) A y,entry d A x y)) (eigenvalues (normalized d A)))
        (eigenvalues (normalized d A)) := by
  simp only [graphValues,pairs,graphRecord,Probe.record,raw_roots d (z n) hn,statistic_map,
    graph_position _ (hz n _),graph_entry hd _ hn]

/-- Uniform control of the whole overlap matrix, simultaneously at both
centers, on every bounded physical disk. -/
theorem graph_entries [DecidableEq Γ] (hd : 1 < (d:ℝ)) {v : Γ → ℂ} (hv : ∀ r, ‖v r‖ = 1)
    (distinct : ∀ r s, r ≠ s → v r ≠ v s ∧ v r ≠ conj (v s))
    (z : ℕ → Γ → ℂ) (hz : ∀ n r, ‖z n r‖ = 1)
    (lim : ∀ r, Tendsto (fun n => z n r) atTop (𝓝 (v r)))
    (real : ∀ r, (v r).im = 0 → ∀ n, (z n r).im = 0)
    (i : Γ) (nr : (v i).im ≠ 0) (S : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, ∀ᶠ n in atTop, (graphLaw d n).real {A |
      ∃ x ∈ eigenvalues (normalized d A), ∃ y ∈ eigenvalues (normalized d A),
      (∃ o, ‖position d (z n i) o A x‖ ≤ S) ∧ (∃ o, ‖position d (z n i) o A y‖ ≤ S) ∧
      B < ‖entry d A x y‖} ≤ ε := by
  obtain ⟨K,hK⟩ := graph_scores_tight hd hv distinct 0 _ (half_pos he)
  let s := √((d:ℝ)/(d-1))
  have s1 : 1 ≤ s := Real.one_le_sqrt.2 ((one_le_div (by linarith)).2 (by linarith))
  have s0 : 0 < s := by linarith
  obtain ⟨R,l,clear⟩ := EdgeWindow.clear_radius d v (max ((S+|K|+K^2)*s) 0)
  obtain ⟨lt,pos⟩ := max_lt_iff.mp l
  obtain ⟨B,_,hB⟩ := entries (EdgeWindow.graph_probable hd hv distinct z hz lim real i nr
    edgeLaw_simple pos (clear i)) (half_pos he)
  refine ⟨B,?_⟩
  filter_upwards [hK,hB,eventually_gt_atTop 0] with n a b hn
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans ((add_le_add a b).trans (add_halves ε).le))
  rintro A ⟨x,hx,y,hy,px,py,bad⟩
  by_cases p : K < |perron d A|
  · exact Or.inl p
  right
  have u := le_of_not_gt p
  have sn : 1 ≤ √(n:ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have o : |ownShift d A| ≤ |K|+K^2 := by
    have m := ownShift_close hd hn A
    have v : |perron d A/(2*s)| ≤ K := by
      rw [abs_div,abs_of_pos (by positivity : 0 < 2*s)]
      exact (div_le_self (abs_nonneg _) (by linarith)).trans u
    have w : perron d A^2/(2*√n) ≤ K^2 :=
      (div_le_self (sq_nonneg _) (by linarith)).trans (by rw [← sq_abs]; gcongr)
    have j := abs_sub_abs_le_abs_sub (ownShift d A) (perron d A/(2*s))
    change |ownShift d A-perron d A/(2*s)| ≤ _ at m
    linarith [le_abs_self K]
  have mem (x : ℂ) (h : x ∈ eigenvalues (normalized d A)) (p : ∃ o, ‖position d (z n i) o A x‖ ≤ S) :
      (√n:ℂ)*(x-z n i) ∈ (WindowPencil.mk n (graphPencil d (z n) n i A) (graphSlope n i)).inside R := by
    apply Multiset.mem_filter.mpr
    refine ⟨?_,?_⟩
    · change _ ∈ (WindowPencil.mk n _ _).roots
      rw [raw_roots d (z n) hn]
      exact Multiset.mem_map.mpr ⟨x,h,rfl⟩
    obtain ⟨flag,p⟩ := p
    rw [← graph_position _ (hz n i)] at p
    have q := norm_sub_norm_le (conj (z n i)/(s:ℂ)*((√n:ℂ)*(x-z n i)))
      (-(if flag then -(ownShift d A:ℂ) else 0))
    rw [sub_neg_eq_add,norm_neg,norm_mul,norm_div,Complex.norm_conj,hz,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos s0,one_div,inv_mul_eq_div] at q
    have w : ‖(if flag then -(ownShift d A:ℂ) else 0)‖ ≤ |K|+K^2 := by
      split
      · simpa [Complex.norm_real,Real.norm_eq_abs] using o
      rw [norm_zero]; positivity
    exact ((div_le_iff₀ s0).mp (by linarith [q.trans p])).trans lt.le
  refine ⟨_,mem x hx px,_,mem y hy py,?_⟩
  rw [← graph_entry hd (z n) hn i, norm_mul,norm_div,norm_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos s0] at bad
  exact bad.trans_le (mul_le_of_le_one_left (norm_nonneg _) (one_div_le_one_div_of_le one_pos s1 |>.trans (by simp)))

end SparseEdge.Bulk.EdgeMarks
