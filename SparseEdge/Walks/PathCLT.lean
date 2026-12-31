module

public import SparseEdge.Walks.PathProducts
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section


/-! # The Gaussian law of the path lengths by local dependence

For an arbitrary fixed linear combination, a connected triple has one
free vertex after each edge has been charged. The three normalizations
therefore reduce the total error to O(n⁻¹ᐟ²). -/
open MeasureTheory ProbabilityTheory Finset Topology Filter
noncomputable section
namespace SparseEdge.Walks.PathWave
open SingularValues

variable {n L : ℕ} {p : unitInterval} {C R : ℝ}

def combination (p : ℝ) (t : ℕ → ℝ) (L : ℕ) (A : Sample n) :=
  ∑ j ∈ range L, t j/√n*simpleTotal p (j+1) A

lemma combination_eq (p : ℝ) (t : ℕ → ℝ) (L : ℕ) (A : Sample n) :
    combination p t L A = total (paths n L) (term p (fun j => t j/√n)) A := by
  simp only [combination, total, paths, sum_sigma, term, simpleTotal, mul_sum]

private lemma charge (hn : 0 < n) (hc : 1 ≤ C) (hp : 2*(p:ℝ) ≤ C/n)
    {u v w : Word n} (hu : u ∈ paths n L) (hv : v ∈ near L (E u)) (hw : w ∈ near L (E u ∪ E v)) :
    (2*(p:ℝ))^#(E u ∪ E v ∪ E w) ≤ C^(3*L)*n*(n:ℝ)⁻¹^#(V u ∪ V v ∪ V w) := by
  have c0 : 0 < C := by linarith
  have h := p.2.1
  have b : #(E u ∪ E v ∪ E w) ≤ 3*L := by
    linarith [edges_bound hu, edges_bound (near_sub _ hv), edges_bound (near_sub _ hw),
      card_union_le (E u) (E v), card_union_le (E u ∪ E v) (E w)]
  refine (pow_le_pow_left₀ (by positivity) hp _).trans ?_
  rw [div_eq_mul_inv, mul_pow, mul_assoc]
  refine mul_le_mul (pow_le_pow_right₀ hc b) ?_ (by positivity) (by positivity)
  have q := pow_le_pow_of_le_one (by positivity : 0 ≤ (n:ℝ)⁻¹)
    (inv_le_one_of_one_le₀ (by exact_mod_cast hn)) (connected hu hv hw)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left q (Nat.cast_nonneg n))
  rw [pow_succ]
  apply le_of_eq
  field_simp

private lemma weights {t : ℕ → ℝ} (ht : ∀ j < L, |t j| ≤ R)
    {u v w : Word n} (hu : u ∈ paths n L) (hv : v ∈ near L (E u)) (hw : w ∈ near L (E u ∪ E v)) :
    |t u.1/√n| *|t v.1/√n| *|t w.1/√n| ≤ (R/√n)^3 := by
  have h (a : Word n) (ha : a ∈ paths n L) : |t a.1/√n| ≤ R/√n := by
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right (ht _ (mem_paths.1 ha).1) (Real.sqrt_nonneg _)
  have a := h u hu
  have b := h v (near_sub _ hv)
  have c := h w (near_sub _ hw)
  rw [pow_succ, sq]
  have r := (abs_nonneg _).trans a
  gcongr

private lemma bound (hn : 0 < n) (hc : 1 ≤ C) (hp : 2*(p:ℝ) ≤ C/n) (hp' : 2*(p:ℝ) ≤ 1)
    {t : ℕ → ℝ} (hr : 0 ≤ R) (ht : ∀ j < L, |t j| ≤ R) {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1) :
    let U : Sample n → ℝ := combination p t L
    let P := bernoulliMatrix n p
    ‖(∫ A, (U A : ℂ)*wave y (U A) ∂P) -
      Complex.I*((∫ A, U A^2 ∂P)*y : ℝ)*(∫ A, wave y (U A) ∂P)‖ ≤
        (5*R^3*C^(3*L)*cost L^3)/√n := by
  let c := fun j => t j/√n
  let B := fun u v w : Word n => ((R/√n)^3*(C^(3*L)*n))*(n:ℝ)⁻¹^#(V u ∪ V v ∪ V w)
  have c0 : 0 < C := by linarith
  have h (u : Word n) (hu : u ∈ paths n L) (v : Word n) (hv : v ∈ near L (E u))
      (w : Word n) (hw : w ∈ near L (E u ∪ E v)) :
      |c u.1| *|c v.1| *|c w.1| *(2*(p:ℝ))^#(E u ∪ E v ∪ E w) ≤ B u v w := by
    have := p.2.1
    exact (mul_le_mul (weights ht hu hv hw) (charge hn hc hp hu hv hw) (by positivity)
      (by positivity)).trans_eq (by unfold B; ring)
  simp only [combination_eq, ← variance_eq]
  refine (estimate (P := bernoulliMatrix n p) (s := paths n L) (X := term p c)
    (N := fun u => near L (E u)) (D := fun u v => near L (E u ∪ E v)) (B := B) hy ?_ ?_ ?_ ?_ ?_).trans ?_
  · intro u _ v _ w hw
    exact mem_filter.2 ⟨near_sub _ hw,fun dis => (mem_filter.1 hw).2 (dis.mono_left subset_union_left)⟩
  · intro u hu
    rw [outside c y (term_reads c u), term_zero c hu, Complex.ofReal_zero, zero_mul]
  · intro u _ v _
    exact outside c y (fun A B e => congrArg₂ (· * ·)
      (term_reads c u A B fun a ha => e a (mem_union_left _ ha))
      (term_reads c v A B fun a ha => e a (mem_union_right _ ha)))
  · intro u hu v hv w hw
    have e (A : Sample n) : |term p c u A*term p c v A| *|term p c w A| =
        (|c u.1| *|c v.1| *|c w.1|)*(|weight (centered p A) u.2*weight (centered p A) v.2| *
          |weight (centered p A) w.2|) := by simp only [term, abs_mul]; ring
    simp only [e, integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (triple_abs p u v w) (by positivity)).trans (h u hu v hv w hw)
  · intro u hu v hv w hw
    have e (A : Sample n) : term p c u A*term p c v A =
        (c u.1*c v.1)*(weight (centered p A) u.2*weight (centered p A) v.2) := by unfold term; ring
    simp only [e, integral_const_mul]
    simp only [term, abs_mul, integral_const_mul]
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left (product_abs p hp' u v w)
      (by positivity : 0 ≤ |c u.1| *|c v.1| *|c w.1|)).trans (h u hu v hv w hw))
    exact le_of_eq (by ring)
  · simp only [B, ← mul_sum]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (triples (L := L) hn)
      (by positivity : 0 ≤ (R/√n)^3*(C^(3*L)*n))) (by norm_num : (0:ℝ) ≤ 5)).trans_eq ?_
    have q := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
    field_simp
    rw [q]

variable {d : ℝ} {q : ℕ → unitInterval}

lemma variance_limit (hq : Tendsto (fun n : ℕ => (n:ℝ)*q n) atTop (𝓝 d)) (t : ℕ → ℝ) (L : ℕ) :
    Tendsto (fun n => ∫ A, combination (q n) t L A^2 ∂bernoulliMatrix n (q n)) atTop
      (𝓝 (∑ j ∈ range L, t j^2*d^(j+1))) := by
  simp only [combination, simple_second_moment]
  refine tendsto_finsetSum _ fun j _ => ?_
  have a := (((hq.mul ((prob_zero hq).const_sub 1)).pow (j+1)).mul (descFactorial_limit (j+2))).const_mul
    (t j^2)
  rw [sub_zero, mul_one, mul_one] at a
  refine a.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_assoc (n:ℝ), mul_pow]
  field_simp
  ring

/-- Convergence of all finite linear combinations of the normalized
injective path sums. No restriction on the signs of the coefficients. -/
theorem char_limit (hd : 1 < d) (hq : Tendsto (fun n : ℕ => (n:ℝ)*q n) atTop (𝓝 d))
    (t : ℕ → ℝ) (L : ℕ) :
    Tendsto (fun n => ∫ A, Complex.exp ((combination (q n) t L A : ℂ)*Complex.I)
      ∂bernoulliMatrix n (q n)) atTop (𝓝 (Complex.exp (-(∑ j ∈ range L, t j^2*d^(j+1))/2 : ℝ))) := by
  let v := ∑ j ∈ range L, t j^2*d^(j+1)
  let C := 2*(d+1)
  let R := ∑ j ∈ range L, |t j|
  let U (n : ℕ) := combination (n := n) (q n) t L
  let P (n : ℕ) := bernoulliMatrix n (q n)
  let V := fun n => ∫ A, U n A^2 ∂P n
  let err := fun n : ℕ => (5*R^3*C^(3*L)*cost L^3)/√n + |V n-v|
  have r : 0 ≤ R := sum_nonneg fun _ _ => abs_nonneg _
  have e : Tendsto err atTop (𝓝 0) := by
    have a : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    simpa only [v, sub_self, abs_zero, add_zero] using (a.const_div_atTop (5*R^3*C^(3*L)*cost L^3)).add
      (((variance_limit hq t L).sub_const v).abs)
  have m : 0 ≤ v := sum_nonneg fun _ _ => by positivity
  have result := MicroLaw.wave_limit (P := P) (χ := fun _ _ => 1) (S := fun _ _ => 0) (U := U)
    (b := 0) (t := 0) (z := 1) m (fun _ _ => le_rfl) (by simp) (by simp) e
  simp only [zero_mul, add_zero, mul_one, Complex.ofReal_one, one_mul] at result
  rw [neg_div]
  apply result
  filter_upwards [eventually_gt_atTop 0, hq.eventually_le_const (lt_add_one d),
    (prob_zero hq).eventually_le_const (by norm_num : (0:ℝ) < 1/2)] with n hn b p y hy
  have a := bound hn (C := C) (p := q n) (by unfold C; linarith)
    (by rw [le_div_iff₀ (by positivity : (0:ℝ) < n)]; unfold C; linarith) (by linarith)
    r (t := t) (L := L) (fun j hj => single_le_sum (f := fun j => |t j|) (fun _ _ => abs_nonneg _) (mem_range.2 hj)) hy
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add a ?_)
  let g := fun A => wave y (U n A)
  have b1 : ‖∫ A, g A ∂P n‖ ≤ 1 := by
    simpa only [FiniteMean.const] using (FiniteMean.norm_le (P := P n) (f := g) (g := fun _ => 1)
      fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
  change ‖Complex.I*((V n*y : ℝ) : ℂ)*(∫ A, g A ∂P n) -
    Complex.I*((v*y : ℝ) : ℂ)*(∫ A, g A ∂P n)‖ ≤ |V n-v|
  rw [← sub_mul, ← mul_sub, ← Complex.ofReal_sub, ← sub_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hy.1]
  exact (mul_le_of_le_one_right (by have := hy.1; positivity) b1).trans
    (mul_le_of_le_one_right (abs_nonneg _) hy.2)

end SparseEdge.Walks.PathWave
