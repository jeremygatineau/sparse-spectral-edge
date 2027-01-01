module

public import SparseEdge.Giant.Even
public import SparseEdge.Giant.OuterBlock
public import SparseEdge.Giant.AllShifts

@[expose] public section


/-! # From the block to the matrix and back

If the extension multiplies the norms of all approximate null vectors by √g up to a factor 1+o(1), then the numbers of
singular values of N up to a and of the block up to √g a agree up to this factor (`Cut.up` and `Cut.down`). For the giant
component this is used twice: from M to the complement of O, and from there to H in the reversed graph (`two_up` and
`two_down`). -/
open Finset Matrix Real Module
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace SparseEdge.Giant
open SingularValues Walks
variable {n : ℕ} {N S : Matrix (Fin n) (Fin n) ℂ} {J K O : Finset (Fin n)} {s a a' τ δ θ d : ℝ} {k : ℕ}

/-- The assumptions on the blocks from a lower bound for the block on O. -/
lemma cut_of (dis : Disjoint K O) (closed : ∀ i ∈ O, ∀ j ∉ O, N i j = 0) (out : ∀ i ∈ K, ∀ j ∉ K, j ∉ O → N i j = 0)
    (s1 : 1 ≤ s) (low : ∀ u, lift (ind O) u = u → ‖u‖ ≤ s*‖lift (ind O*N) u‖) (norm : ∀ u, ‖lift Nᴴ u‖ ≤ s*‖u‖) :
    Cut N (block O N) K O s :=
  have b := block_inverse_of low closed
  ⟨dis, b.1, b.2, block_left, block_right, out, closed, s1, block_bound_adj low (by linarith), norm⟩

namespace Cut
variable (c : Cut N S K O s)
include c

/-- **From the block to a larger one.** -/
theorem up (e : Even N S K τ δ a') (hJ : ∀ y, lift (ind K) y = y → ∀ i ∉ J, i ∉ K → lift (ind K*N*S)ᴴ y i = 0)
    (sub : K ⊆ J) (ha : 0 ≤ a) (aa : a ≤ a') (g0 : 0 < 1+τ-δ) (h : SmallOn K Nᴴ a k) :
    SmallOn J Nᴴ (a/√(1+τ-δ)) k := by
  obtain ⟨V, hk, hV⟩ := h
  let T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) := LinearMap.id-lift (ind K*N*S)ᴴ
  refine ⟨V.map T, hk.trans_eq (finrank_image _ ?_).symm, ?_⟩
  · intro v hv h0
    have := (c.ext_norm (hV v hv).1).2
    rw [show v-lift (ind K*N*S)ᴴ v = 0 from h0, map_zero] at this
    exact this.symm
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨yK, ya⟩ := hV y hy
    change lift (ind J) (y-lift (ind K*N*S)ᴴ y) = y-lift (ind K*N*S)ᴴ y ∧
      ‖lift (ind J*Nᴴ) (y-lift (ind K*N*S)ᴴ y)‖ ≤ a/√(1+τ-δ)*‖y-lift (ind K*N*S)ᴴ y‖
    constructor
    · ext i; rw [lift_ind]
      split_ifs with i1
      · rfl
      · have i2 : i ∉ K := fun h => i1 (sub h)
        have : y i = 0 := by rw [← yK, lift_ind, ite_eq_right i2]
        rw [WithLp.ofLp_sub, Pi.sub_apply, this, hJ y yK i i1 i2, sub_zero]
    · have b := (abs_le.1 (e y yK (ya.trans (by gcongr)))).1
      have q := (c.ext_norm yK).1
      have low : √(1+τ-δ)*‖y‖ ≤ ‖y-lift (ind K*N*S)ᴴ y‖ := by
        refine le_of_sq_le_sq ?_ (norm_nonneg _)
        rw [mul_pow, sq_sqrt g0.le, q]; linarith
      rw [lift_mul, c.ext yK]
      refine (ind_norm _ _).trans (ya.trans ?_)
      rw [div_mul_eq_mul_div, le_div_iff₀ (sqrt_pos.2 g0)]
      calc _ = a*(√(1+τ-δ)*‖y‖) := by ring
        _ ≤ _ := by gcongr

/-- **From a larger block to the block.** -/
theorem down (e : Even N S K τ δ a') (hJ : ∀ i ∈ J, i ∉ K → i ∈ O)
    (full : ∀ v, lift (ind J) v = v → lift (ind J*Nᴴ) v = lift Nᴴ v) (ha : 0 ≤ a) (sa : s*a ≤ θ) (θ1 : θ < 1)
    (aa : a*((1+s*s)/(1-θ)) ≤ a') (g0 : 0 ≤ 1+τ+δ) (h : SmallOn J Nᴴ a k) :
    SmallOn K Nᴴ (a*(√(1+τ+δ)/(1-θ))) k := by
  obtain ⟨V, hk, hV⟩ := h
  have s0 : 0 ≤ s := by linarith [c.one_le]
  have θ0 : 0 < 1-θ := by linarith
  have data (v) (hv : v ∈ V) : (1-θ)*‖v‖ ≤ ‖lift (ind K) v-lift (ind K*N*S)ᴴ (lift (ind K) v)‖ ∧
      ‖lift (ind K*Nᴴ) (lift (ind K) v)‖ ≤ a*‖v‖ := by
    obtain ⟨vJ, va⟩ := hV v hv
    have off : ∀ i ∉ K, i ∉ O → v i = 0 := fun i i1 i2 => by
      rw [← vJ, lift_ind, ite_eq_right fun h => i2 (hJ i h i1)]
    obtain ⟨r1, r2⟩ := c.rest off
    rw [full v vJ] at va
    have r3 := r1.trans (mul_le_mul_of_nonneg_left va s0)
    have r4 := norm_sub_norm_le v (lift (ind K) v-lift (ind K*N*S)ᴴ (lift (ind K) v))
    have r5 := mul_le_mul_of_nonneg_right sa (norm_nonneg v)
    refine ⟨by linarith, ?_⟩
    rw [r2, lift_mul]; exact (ind_norm _ _).trans va
  have crude (v) (hv : v ∈ V) : ‖v‖ ≤ (1+s*s)/(1-θ)*‖lift (ind K) v‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ θ0]
    have := (norm_sub_le (lift (ind K) v) (lift (ind K*N*S)ᴴ (lift (ind K) v))).trans
      (add_le_add_right (c.part_norm (lift (ind K) v)) _)
    linarith [(data v hv).1]
  have hk' : k ≤ finrank ℂ (V.map (lift (ind K))) := hk.trans_eq (finrank_image _ fun v hv h0 => by
    have := crude v hv
    rw [h0, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.1 this).symm
  refine ⟨V.map (lift (ind K)), hk', ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have yK : lift (ind K) (lift (ind K) v) = lift (ind K) v := ind_idem v
  obtain ⟨d1, d2⟩ := data v hv
  have ya : ‖lift (ind K*Nᴴ) (lift (ind K) v)‖ ≤ a'*‖lift (ind K) v‖ := by
    refine d2.trans ((mul_le_mul_of_nonneg_left (crude v hv) ha).trans ?_)
    rw [← mul_assoc]; gcongr
  have b := (abs_le.1 (e _ yK ya)).2
  have q := (c.ext_norm yK).1
  have high : ‖lift (ind K) v-lift (ind K*N*S)ᴴ (lift (ind K) v)‖ ≤ √(1+τ+δ)*‖lift (ind K) v‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, sq_sqrt g0, q]; linarith
  refine ⟨yK, d2.trans ?_⟩
  rw [mul_assoc]; gcongr
  rw [div_mul_eq_mul_div, le_div_iff₀ θ0]; linarith

end Cut

/-! ### The two steps -/
section two
variable {A : Sample n} {H I : Finset (Fin n)} {z : ℂ}

/-- The two cuts of the giant component. -/
structure Cuts (d s : ℝ) (z : ℂ) (A : Sample n) (H O I : Finset (Fin n)) : Prop where
  first : Cut (shifted d z A) (outer O d z A) Oᶜ O s
  second : Cut (shifted d (conj z) (flip A)) (outer I d (conj z) (flip A)) H I s

lemma cuts_of (o : Outside d s A H O I) (hd : 0 < d) (hz : Annulus d z) : Cuts d s z A H O I := by
  have s0 : 0 ≤ s := by linarith [o.one_le]
  refine ⟨cut_of disjoint_compl_left (shifted_closed o.closed) (fun i _ j j1 j2 => absurd (mem_compl.2 j2) j1) o.one_le
    (o.bound.apriori hd s0 hz) (by rw [← shifted_adj]; exact o.norm' _ hz.conj.2),
    cut_of ?_ (shifted_closed o.closed') (fun i i1 j j1 j2 => ?_) o.one_le
    (o.bound'.apriori hd s0 hz.conj) (by rw [← shifted_adj, Complex.conj_conj]; exact o.norm _ hz.2)⟩
  · rw [o.heart]; exact sdiff_disjoint
  · -- an edge into H starts in H or in I
    have jO : j ∈ O := by
      by_contra c; exact j1 (by rw [o.heart, Finset.mem_sdiff, mem_compl]; exact ⟨c, j2⟩)
    have iO : i ∉ O := by rw [o.heart, Finset.mem_sdiff, mem_compl] at i1; exact i1.1
    rw [shifted_adj, conjTranspose_apply, shifted_closed o.closed j jO i iO, star_zero]

variable (o : Outside d s A H O I) (hd : 0 < d) (hz : Annulus d z) (c : Cuts d s z A H O I)
include o hd hz c

/-- The extension of a vector on H does not meet O. -/
lemma ext_off (y : EuclideanSpace ℂ (Fin n)) (hy : lift (ind H) y = y) (i : Fin n) (i1 : i ∉ Oᶜ) :
    lift (ind H*shifted d (conj z) (flip A)*outer I d (conj z) (flip A))ᴴ y i = 0 := by
  have s0 : 0 ≤ s := by linarith [o.one_le]
  have iO : i ∈ O := by simpa using i1
  have HO : ∀ j ∈ O, j ∉ H := fun j hj h => by rw [o.heart, Finset.mem_sdiff, mem_compl] at h; exact h.1 hj
  set x := lift (ind H*shifted d (conj z) (flip A)*outer I d (conj z) (flip A))ᴴ y
  have M : (shifted d (conj z) (flip A))ᴴ = shifted d z A := by rw [shifted_adj, conjTranspose_conjTranspose]
  have e : lift (shifted d (conj z) (flip A))ᴴ (y-x) = _ := c.second.ext hy
  rw [M] at e
  have v0 : lift (ind O) (y-x) = 0 := by
    have b := o.bound.apriori hd s0 hz (lift (ind O) (y-x)) (ind_idem _)
    have z0 : lift (ind O*shifted d z A) (lift (ind O) (y-x)) = 0 := by
      rw [← lift_mul, ← ind_closed (shifted_closed o.closed), lift_mul, e]
      ext j; rw [lift_ind]; split_ifs with h
      · rw [lift_ind_mul, ite_eq_right (HO j h)]; rfl
      · rfl
    rw [z0, norm_zero, mul_zero] at b
    exact norm_le_zero_iff.1 b
  have := congrArg (fun v : EuclideanSpace ℂ (Fin n) => v i) v0
  simp only at this
  rw [lift_ind, ite_eq_left iO, WithLp.ofLp_sub, Pi.sub_apply, ← hy, lift_ind, ite_eq_right (HO i iO), zero_sub] at this
  exact neg_eq_zero.1 this

variable (e1 : Even (shifted d z A) (outer O d z A) Oᶜ τ δ a')
  (e2 : Even (shifted d (conj z) (flip A)) (outer I d (conj z) (flip A)) H τ δ a')
include e1 e2

/-- **From the giant component to the matrix.** -/
theorem two_up (ha : 0 ≤ a) (aa : a ≤ a') (g1 : 1 ≤ 1+τ-δ) :
    count (shifted d z (part A H)) a ≤ count (shifted d z A) (a/(1+τ-δ)) := by
  have g0 : 0 < 1+τ-δ := by linarith
  have h := (smallOn_part (A := A) (H := H) (z := z) (d := d) ha).2 le_rfl
  have sub : H ⊆ Oᶜ := by rw [o.heart]; exact sdiff_subset
  have M : (shifted d (conj z) (flip A))ᴴ = shifted d z A := by rw [shifted_adj, conjTranspose_conjTranspose]
  have h1 := c.second.up (J := Oᶜ) e2 (fun y hy i i1 _ => ext_off o hd hz c y hy i i1) sub ha aa g0 (by rwa [M])
  rw [M] at h1
  have a1 : 0 ≤ a/√(1+τ-δ) := by positivity
  have h2 := c.first.up (J := univ) e1 (fun _ _ i i1 _ => absurd (mem_univ i) i1) (subset_univ _) a1
    ((div_le_self ha (one_le_sqrt.2 g1)).trans aa) g0 ((smallOn_adj a1).2 h1)
  rw [div_div, mul_self_sqrt g0.le] at h2
  have h3 := (small_iff _ (by positivity)).1 (smallOn_univ.1 ((smallOn_adj (by positivity)).1 h2))
  omega

omit hd hz in
/-- **From the matrix to the giant component.** -/
theorem two_down (ha : 0 ≤ a) (θ0 : 0 ≤ θ) (θ1 : θ < 1) (g1 : 1 ≤ 1+τ+δ) (sa : s*(a*(√(1+τ+δ)/(1-θ))) ≤ θ)
    (aa : a*(√(1+τ+δ)/(1-θ))*((1+s*s)/(1-θ)) ≤ a') :
    count (shifted d z A) a ≤ count (shifted d z (part A H)) (a*((1+τ+δ)/(1-θ)^2)) := by
  have s0 : 0 ≤ s := by linarith [o.one_le]
  have θ2 : 0 < 1-θ := by linarith
  have f1 : 1 ≤ √(1+τ+δ)/(1-θ) := by
    rw [le_div_iff₀ θ2]; linarith [one_le_sqrt.2 g1]
  set f := √(1+τ+δ)/(1-θ) with hf
  have af : a ≤ a*f := le_mul_of_one_le_right ha f1
  have h := smallOn_univ.2 ((small_iff (shifted d z A) ha).2 le_rfl)
  have M : (shifted d (conj z) (flip A))ᴴ = shifted d z A := by rw [shifted_adj, conjTranspose_conjTranspose]
  have h1 := c.first.down (J := univ) e1 (fun i _ i1 => by simpa using i1) (fun v _ => by
      rw [show ind (univ : Finset (Fin n)) = 1 by simp [ind], Matrix.one_mul]) ha
    ((mul_le_mul_of_nonneg_left af s0).trans sa) θ1 (le_trans (by gcongr) aa) (by linarith) ((smallOn_adj ha).2 h)
  have a1 : 0 ≤ a*f := by positivity
  have h2 := c.second.down (J := Oᶜ) e2 (fun i i1 i2 => by
      by_contra i3; exact i2 (by rw [o.heart, Finset.mem_sdiff]; exact ⟨i1, i3⟩)) (fun v hv => by
      rw [M]; ext i; rw [lift_ind_mul]
      split_ifs with i1
      · rfl
      · have : lift (shifted d z A) v i = ∑ j, shifted d z A i j*v j := by simp [lift, toLpLin_apply, mulVec, dotProduct]
        rw [this]
        refine (sum_eq_zero fun j _ => ?_).symm
        by_cases j1 : j ∈ Oᶜ
        · rw [o.row_zero (z := z) i (by simpa using i1) j j1, zero_mul]
        · rw [← hv, lift_ind, ite_eq_right j1, mul_zero]) a1 sa θ1 aa (by linarith) (by rw [M]; exact (smallOn_adj a1).1 h1)
  rw [M, ← hf, mul_assoc, show f*f = (1+τ+δ)/(1-θ)^2 by
    rw [hf, div_mul_div_comm, mul_self_sqrt (by linarith), sq]] at h2
  have := (smallOn_part (by positivity)).1 h2
  omega

end two
end SparseEdge.Giant
