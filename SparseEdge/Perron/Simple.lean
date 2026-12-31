module

public import SparseEdge.Perron.Root
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section


/-! # Only one eigenvalue outside the disk of radius (1+ε)√d

Let F(x) = det(1-xA/d) = (1-x)D(x)-(x/n)G(x) and suppose that the bounds of `Perron/Zeros` hold. All zeros of F with
|x| ≤ r are at distance O(1/√n) from one. There F' = -D(1)+O(1/√n) by Cauchy's estimate for D' and G', and |D(1)| ≥ c.
So F is injective near one and its zeros are simple: there is at most one (`Bounds.zero_unique`, `Bounds.zero_simple`).
As F is real, the zero is real. Hence the Perron root is a simple eigenvalue, and the only one of modulus at least d/r
(`root_simple`). Rouché's theorem and the Perron–Frobenius theorem are not used. -/
open Finset Matrix Filter Topology
noncomputable section
namespace SparseEdge.Perron
open SingularValues Walks

variable {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} {d r R B : ℝ} {K k : ℕ}

/-- Cauchy's estimate inside a larger disk. -/
lemma deriv_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hR : r < R) {C : ℝ} (hb : ∀ x, ‖x‖ < R → ‖f x‖ ≤ C) {x : ℂ}
    (hx : ‖x‖ ≤ r) : ‖deriv f x‖ ≤ C/((R-r)/2) := by
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith) hf.diffContOnCl fun z hz => hb z ?_
  have := norm_le_norm_add_norm_sub' z x
  rw [mem_sphere_iff_norm] at hz
  linarith

namespace Bounds

/-- **The derivative near one** is -D(1), up to a small error. -/
lemma derivative (h : Bounds S R B K k) (hn : 0 < n) (hr : 1 ≤ r) (hR : r < R)
    (hK : (B*Real.exp B+1)*(r/R)^(K+1) ≤ 1/2) {ρ : ℝ} {x : ℂ} (hx : ‖x-1‖ ≤ ρ) (hρ : 1+ρ < r) :
    ∃ F' : ℂ, HasDerivAt (full S) F' x ∧
      ‖F'+cdet S 1‖ ≤ 2*ρ*(B/((R-r)/2))+B/√n+r*(B/((R-r)/2))/√n := by
  have r0 : 0 < r := by linarith
  have s0 : 0 < √(n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have B0 := h.nonneg (r0.trans hR)
  have ρ0 : 0 ≤ ρ := (norm_nonneg _).trans hx
  have in_disk {y : ℂ} (hy : ‖y-1‖ ≤ ρ) : ‖y‖ < r := by
    have := norm_le_norm_add_norm_sub' y 1
    rw [norm_one] at this; linarith
  have c0 : 0 < Real.exp (-B)/2 := by positivity
  have e : full S =ᶠ[𝓝 x] fun y => (1-y)*cdet S y-y/n*cwalk S y := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds (in_disk hx)] with y hy
    exact rank_one hn (norm_pos_iff.1 (c0.trans_le (h.lower r0 hR hK (le_of_lt hy))))
  have d1 := (cdet_differentiable S x).hasDerivAt
  have d2 := (cwalk_differentiable S x).hasDerivAt
  have der := ((((hasDerivAt_id x).const_sub 1).mul d1).sub (((hasDerivAt_id x).div_const (n:ℂ)).mul d2))
  refine ⟨_, der.congr_of_eventuallyEq e, ?_⟩
  have b1 := deriv_bound (cdet_differentiable S) hR h.det (in_disk hx).le
  have b2 := deriv_bound (cwalk_differentiable S) hR h.walk (in_disk hx).le
  have b3 : ‖cdet S x-cdet S 1‖ ≤ B/((R-r)/2)*ρ := by
    refine ((convex_closedBall (1:ℂ) ρ).norm_image_sub_le_of_norm_deriv_le (fun y _ => cdet_differentiable S y)
      (fun y hy => deriv_bound (cdet_differentiable S) hR h.det (in_disk (mem_closedBall_iff_norm.1 hy)).le)
      (Metric.mem_closedBall_self ρ0) (mem_closedBall_iff_norm.2 hx)).trans ?_
    have : 0 ≤ B/((R-r)/2) := div_nonneg B0 (by linarith)
    gcongr
  have b4 := h.walk x ((in_disk hx).trans hR)
  have sn : (n:ℝ) = √n*√n := (Real.mul_self_sqrt n.cast_nonneg).symm
  have t1 : ‖(1-x)*deriv (cdet S) x‖ ≤ ρ*(B/((R-r)/2)) := by
    rw [norm_mul, norm_sub_rev]; gcongr
  have t2 : ‖cwalk S x/n‖ ≤ B/√n := by
    rw [norm_div, Complex.norm_natCast, div_le_div_iff₀ n0 s0]
    calc _ ≤ √n*B*√n := by gcongr
      _ = B*(√n*√n) := by ring
      _ = _ := by rw [← sn]
  have t3 : ‖x/n*deriv (cwalk S) x‖ ≤ r*(B/((R-r)/2))/√n := by
    rw [norm_mul, norm_div, Complex.norm_natCast]
    calc _ ≤ r/n*(√n*B/((R-r)/2)) := by gcongr; exact (in_disk hx).le
      _ = r*(B/((R-r)/2))*(√n/(√n*√n)) := by rw [← sn]; ring
      _ = _ := by field_simp
  calc _ = ‖-(cdet S x-cdet S 1)+(1-x)*deriv (cdet S) x-cwalk S x/n-x/n*deriv (cwalk S) x‖ := by
        congr 1; simp only [id]; ring
    _ ≤ B/((R-r)/2)*ρ+ρ*(B/((R-r)/2))+B/√n+r*(B/((R-r)/2))/√n := by
        refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add ?_ t1)) t2)) t3)
        rwa [norm_neg]
    _ = _ := by ring

variable {ρ : ℝ} (h : Bounds S R B K k) (hn : 0 < n) (hr : 1 ≤ r) (hR : r < R)
  (hK : (B*Real.exp B+1)*(r/R)^(K+1) ≤ 1/2) (hρ : 1+ρ < r)
  (small : 2*ρ*(B/((R-r)/2))+B/√n+r*(B/((R-r)/2))/√n < Real.exp (-B)/2)
include h hn hr hR hK hρ small

/-- **At most one zero** near one. -/
lemma zero_unique {x y : ℂ} (hx : ‖x-1‖ ≤ ρ) (hy : ‖y-1‖ ≤ ρ) (h0 : full S x = 0) (h1 : full S y = 0) : x = y := by
  have r0 : 0 < r := by linarith
  let κ := 2*ρ*(B/((R-r)/2))+B/√n+r*(B/((R-r)/2))/√n
  choose! F' der bd using fun (z : ℂ) (hz : z ∈ Metric.closedBall (1:ℂ) ρ) =>
    h.derivative hn hr hR hK (mem_closedBall_iff_norm.1 hz) hρ
  have := (convex_closedBall (1:ℂ) ρ).norm_image_sub_le_of_norm_hasDerivWithin_le (C := κ)
    (f := fun z => full S z+cdet S 1*z) (f' := fun z => F' z+cdet S 1)
    (fun z hz => ((der z hz).add (((hasDerivAt_id z).const_mul (cdet S 1)).congr_deriv (mul_one _))).hasDerivWithinAt)
    bd (mem_closedBall_iff_norm.2 hy) (mem_closedBall_iff_norm.2 hx)
  simp only [h0, h1, zero_add, ← mul_sub, norm_mul] at this
  have l := h.lower r0 hR hK (x := 1) (by simpa)
  by_contra ne
  have p : 0 < ‖x-y‖ := norm_pos_iff.2 (sub_ne_zero.2 ne)
  exact absurd (l.trans (le_of_mul_le_mul_right this p)) (not_le.2 small)

/-- The derivative does not vanish near one. -/
lemma zero_simple {x : ℂ} (hx : ‖x-1‖ ≤ ρ) : ∃ F' : ℂ, F' ≠ 0 ∧ HasDerivAt (full S) F' x := by
  obtain ⟨F', der, bd⟩ := h.derivative hn hr hR hK hx hρ
  refine ⟨F', ?_, der⟩
  rintro rfl
  have l := h.lower (by linarith) hR hK (x := 1) (by simpa)
  rw [zero_add] at bd
  linarith

end Bounds

/-- The function det(1-xA/d) is real. -/
lemma full_conj (x : ℂ) : full S (starRingEnd ℂ x) = starRingEnd ℂ (full S x) := by
  rw [full, full, RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.one_apply, apply_ite (starRingEnd ℂ)]

/-- A zero of the determinant at which the derivative is not zero is a simple eigenvalue. -/
lemma multiplicity_one (hd : 0 < d) (hn : 0 < n) (A : Sample n) {x F' : ℂ} (hx : x ≠ 0)
    (h0 : full (scaledMatrix d (d/n) A) x = 0) (hF : F' ≠ 0)
    (der : HasDerivAt (full (scaledMatrix d (d/n) A)) F' x) :
    (cx (adjacency A)).charpoly.rootMultiplicity (d/x) = 1 := by
  have dc : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  let p := (cx (adjacency A)).charpoly
  have p0 : p ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have root : p.IsRoot (d/x) := Matrix.mem_spectrum_iff_isRoot_charpoly.1 ((eigenvalue_iff hd.ne' hn A hx).2 h0)
  refine le_antisymm (not_lt.1 fun two => hF ?_) ((Polynomial.rootMultiplicity_pos p0).2 root)
  have e : full (scaledMatrix d (d/n) A) =ᶠ[𝓝 x] fun y => (y/d)^n*p.eval (d/y) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    have m : 1-y•((d:ℂ)⁻¹•cx (adjacency A)) = (y/d)•(Matrix.scalar (Fin n) ((d:ℂ)/y)-cx (adjacency A)) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply,
        smul_eq_mul]
      split_ifs
      · field_simp
      · field_simp; ring
    rw [full, ← adjacency_eq hd.ne' hn, m, Matrix.det_smul, Fintype.card_fin, ← Matrix.eval_charpoly]
  have z := ((Polynomial.one_lt_rootMultiplicity_iff_isRoot p0).1 two).2
  have i : HasDerivAt (fun y : ℂ => (d:ℂ)/y) (-d/x^2) x := by
    simpa [div_eq_mul_inv, neg_mul] using (hasDerivAt_inv hx).const_mul (d:ℂ)
  have q := (((hasDerivAt_id x).div_const (d:ℂ)).pow n).mul ((p.hasDerivAt (d/x)).comp x i)
  have := der.unique (q.congr_of_eventuallyEq e)
  rw [this]
  simp [root.eq_zero, z.eq_zero]

/-- **The Perron root is a simple eigenvalue and the only one of modulus at least d/r**, for every graph that satisfies
the bounds. All eigenvalues of modulus at least d/r are at distance O(1/√n) from d. -/
theorem root_simple (hd : 0 < d) (hr : 1 < r) (hR : r < R) (hB : 0 ≤ B)
    (hK : (B*Real.exp B+1)*(r/R)^(K+1) ≤ 1/2) : ∃ k, ∀ᶠ n : ℕ in atTop,
      ∀ A : Sample n, Bounds (scaledMatrix d (d/n) A) R B K k →
        (perronRoot A : ℂ) ∈ spectrum ℂ (cx (adjacency A)) ∧
        (cx (adjacency A)).charpoly.rootMultiplicity (perronRoot A : ℂ) = 1 ∧
        ∀ l ∈ spectrum ℂ (cx (adjacency A)), d/r ≤ ‖l‖ →
          l = perronRoot A ∧ ‖l-d‖ ≤ 2*d*(2*Real.exp B*r*B)/√n := by
  obtain ⟨k, hk⟩ := root_close (K := K) hd hr hR hB hK one_pos
  have r0 : 0 < r := by linarith
  have c0 : 0 < Real.exp (-B)/2 := by positivity
  let C := 2*Real.exp B*r*B
  have C0 : 0 ≤ C := by positivity
  have ln (C : ℝ) : Tendsto (fun n : ℕ => C/√(n:ℝ)) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop C
  have m0 : 0 < min (1/2) (r-1) := by rw [lt_min_iff]; constructor <;> linarith
  have m1 : 0 < 1-1/r := by rw [sub_pos, div_lt_one r0]; exact hr
  refine ⟨k, ?_⟩
  filter_upwards [hk k le_rfl, eventually_gt_atTop 0, (ln C).eventually_lt_const m0,
    (ln (2*C*(B/((R-r)/2))+B+r*(B/((R-r)/2)))).eventually_lt_const c0, (ln (B+1)).eventually_le_const m1]
    with n close hn n1 n2 n3 A h
  have s0 : 0 < √(n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have half := n1.trans_le (min_le_left _ _)
  have room := n1.trans_le (min_le_right _ _)
  have dc : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have small : 2*(C/√n)*(B/((R-r)/2))+B/√n+r*(B/((R-r)/2))/√n < Real.exp (-B)/2 := by
    refine lt_of_eq_of_lt ?_ n2
    rw [add_div, add_div]; ring
  -- eigenvalues and zeros near one
  have zero {l : ℂ} (hl : l ∈ spectrum ℂ (cx (adjacency A))) (big : d/r ≤ ‖l‖) :
      l ≠ 0 ∧ full (scaledMatrix d (d/n) A) (d/l) = 0 ∧ ‖d/l-1‖ ≤ C/√n := by
    have lp : 0 < ‖l‖ := (div_pos hd r0).trans_le big
    have l0 := norm_pos_iff.1 lp
    have z : full (scaledMatrix d (d/n) A) (d/l) = 0 := by
      refine (eigenvalue_iff hd.ne' hn A (div_ne_zero dc l0)).1 ?_
      rwa [div_div_cancel₀ dc]
    have xr : ‖(d:ℂ)/l‖ ≤ r := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hd.le, div_le_iff₀ lp]
      rwa [div_le_iff₀' r0] at big
    have near := h.zero_near hn r0 hR hK xr z
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg s0.le, norm_sub_rev] at near
    exact ⟨l0, z, by rwa [le_div_iff₀' s0]⟩
  have unique {l m : ℂ} (hl : l ∈ spectrum ℂ (cx (adjacency A))) (hm : m ∈ spectrum ℂ (cx (adjacency A)))
      (bl : d/r ≤ ‖l‖) (bm : d/r ≤ ‖m‖) : l = m := by
    obtain ⟨l0, zl, nl⟩ := zero hl bl
    obtain ⟨m0, zm, nm⟩ := zero hm bm
    have := h.zero_unique hn hr.le hR hK (by linarith) small nl nm zl zm
    rw [div_eq_div_iff l0 m0] at this
    exact (mul_left_cancel₀ dc this).symm
  -- the Perron root is large
  obtain ⟨l, hl, root, -⟩ := exists_perronRoot hn A
  have big : d/r ≤ ‖l‖ := by
    have a := (abs_le.1 (close A h)).1
    have b := (abs_le.1 (h.wsum_le (hr.trans hR))).1
    rw [wsum_eq hd.ne'] at b
    have e : -((B+1)/√n) ≤ perronRoot A/d-1 := by
      rw [← neg_div, div_le_iff₀' s0]
      change _ ≤ perron d A
      linarith
    have : 1/r ≤ perronRoot A/d := by linarith
    rw [le_div_iff₀ hd] at this
    rw [← root]; exact (by ring : d/r = 1/r*d).trans_le this
  obtain ⟨l0, zl, nl⟩ := zero hl big
  -- it is real, because the determinant is real, and positive, because it is near d
  have x0 : (d:ℂ)/l ≠ 0 := div_ne_zero dc l0
  have conj : starRingEnd ℂ (d/l) = d/l := by
    refine h.zero_unique hn hr.le hR hK (by linarith) small ?_ nl (by rw [full_conj, zl, map_zero]) zl
    rwa [← map_one (starRingEnd ℂ), ← map_sub, Complex.norm_conj]
  obtain ⟨t, ht⟩ := Complex.conj_eq_iff_real.1 conj
  have tp : 0 < t := by
    rw [ht, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real] at nl
    have := (abs_le.1 nl).1
    linarith
  have lt : l = (d/t:ℝ) := by rw [Complex.ofReal_div, ← ht, div_div_cancel₀ dc]
  have el : l = (perronRoot A : ℂ) := by
    rw [root, lt, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  obtain ⟨F', F0, der⟩ := h.zero_simple hn hr.le hR hK (by linarith) small nl
  have mult := multiplicity_one hd hn A x0 zl F0 der
  rw [div_div_cancel₀ dc] at mult
  refine ⟨el ▸ hl, el ▸ mult, fun m hm bm => ⟨(unique hm hl bm big).trans el, ?_⟩⟩
  obtain ⟨m0, -, nm⟩ := zero hm bm
  have mp : 0 < ‖m‖ := norm_pos_iff.2 m0
  have e : ‖m-d‖ = ‖m‖*‖d/m-1‖ := by
    rw [← norm_mul, ← norm_neg]; congr 1; field_simp; ring
  have up : ‖m‖ ≤ 2*d := by
    have a := norm_sub_norm_le (1:ℂ) (1-d/m)
    rw [sub_sub_cancel, norm_one, norm_sub_rev, norm_div, Complex.norm_real, Real.norm_of_nonneg hd.le] at a
    have : 1/2 ≤ d/‖m‖ := by linarith
    rw [le_div_iff₀ mp] at this; linarith
  rw [e, mul_div_assoc]
  gcongr

end SparseEdge.Perron
