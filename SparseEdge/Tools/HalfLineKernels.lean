module

public import Mathlib.Topology.ContinuousMap.Ordered
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Topology.MetricSpace.UniformConvergence

@[expose] public section


/-! # Kernels which determine a measure on the half-line

A measure `ν` on `[0,∞)` is tested with the kernels `t/(x²+t²)`. In the compact variable `y = 1/(1+x²)` in
`[0,1]` (`compactify`), and with the weight `y`, the kernel at the scale `t` is `t/(1+(t²-1)y)`. The scale
`t = 1` gives the mass and the scales `scale k = 1+1/(k+1)` give the functions `test k = 1/(1+(t²-1)y)`
(`test_formula`).

These functions span a dense subspace of the continuous functions on `[0,1]` (`test_dense`): the closure `V`
of the span contains `lim test k = 1`, and it is invariant under multiplication by `y`, because
`(t²-1) y · test k = 1 - test k`. Hence `V` contains all polynomials. Consequently convergence of the
transforms at these countably many scales implies weak convergence (`transform_convergence`). -/

open Filter Topology
noncomputable section
namespace SparseEdge.SingularValues

/-- The compactified half-line. -/
abbrev Interval := Set.Icc (0 : ℝ) 1

/-- The coordinate `y`. -/
def coord : C(Interval, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The scales `t = 1+1/(n+1)`. -/
def scale (n : ℕ) : ℝ := 1 + 1 / ((n : ℝ) + 1)

/-- The transform scales used by the inversion: the mass at `t = 1` and the countable family `t = scale k`. -/
def testScales : Set ℝ := insert 1 (Set.range scale)

lemma testScales_pos {t : ℝ} (ht : t ∈ testScales) : 0 < t := by
  rcases ht with rfl | ⟨k, rfl⟩
  · exact one_pos
  · unfold scale; positivity

private lemma offset_pos (n : ℕ) : 0 < scale n^2-1 := by
  have h : 0 < 1/((n:ℝ)+1) := by positivity
  unfold scale
  nlinarith

private lemma denominator_pos (n : ℕ) (y : Interval) : 0 < 1+(scale n^2-1)*y.val :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg (offset_pos n).le y.2.1)

/-- The kernel at the scale `scale n` in the variable `y`, divided by its weight. -/
def test (n : ℕ) : C(Interval, ℝ) :=
  ⟨fun y => (1+(scale n^2-1)*y.val)⁻¹, by fun_prop (disch := exact fun y => (denominator_pos n y).ne')⟩

lemma test_limit : Tendsto test atTop (𝓝 1) := by
  have lim : Tendsto (fun n => scale n^2-1) atTop (𝓝 0) := by
    simpa [scale] using ((tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1:ℝ)).pow 2).sub_const 1
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) lim)
  refine (ContinuousMap.norm_le _ (offset_pos n).le).2 fun y => ?_
  have p := denominator_pos n y
  have o := offset_pos n
  have e : (test n-1) y = -((scale n^2-1)*y.val/(1+(scale n^2-1)*y.val)) := by
    change (1+(scale n^2-1)*y.val)⁻¹-1 = _
    field_simp
    ring
  rw [e, norm_neg, Real.norm_of_nonneg (div_nonneg (mul_nonneg o.le y.2.1) p.le), div_le_iff₀ p]
  nlinarith [mul_le_mul_of_nonneg_left y.2.2 o.le, mul_nonneg o.le (mul_nonneg o.le y.2.1)]

/-- The span of the test functions is dense in the continuous functions. -/
theorem test_dense : Dense (Submodule.span ℝ (Set.range test) : Set C(Interval, ℝ)) := by
  let V := (Submodule.span ℝ (Set.range test)).topologicalClosure
  have closed : IsClosed (V : Set C(Interval, ℝ)) := Submodule.isClosed_topologicalClosure _
  have mem (n) : test n ∈ V := Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)
  have one : (1 : C(Interval, ℝ)) ∈ V := closed.mem_of_tendsto test_limit (Eventually.of_forall mem)
  have mul : ∀ g ∈ V, coord*g ∈ V := fun g hg => by
    refine closure_minimal (fun g hg => ?_) (closed.preimage (continuous_const_mul coord)) hg
    change coord*g ∈ V
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, rfl⟩ := hx
      rw [show coord*test n = (scale n^2-1)⁻¹ • (1-test n) by
        ext y
        have y0 := y.2.1
        have o := offset_pos n
        change y.val*(1+(scale n^2-1)*y.val)⁻¹ = (scale n^2-1)⁻¹*(1-(1+(scale n^2-1)*y.val)⁻¹)
        generalize scale n^2-1 = a at o
        field_simp
        ring]
      exact V.smul_mem _ (V.sub_mem one (mem n))
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact V.add_mem hx hy
    | smul a x _ hx => rw [mul_smul_comm]; exact V.smul_mem a hx
  have power (n : ℕ) : coord^n ∈ V := by
    induction n with
    | zero => exact one
    | succ n h => rw [pow_succ']; exact mul _ h
  intro f
  refine closure_minimal ?_ closed (continuousMap_mem_polynomialFunctions_closure 0 1 f)
  rintro _ ⟨p, -, rfl⟩
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact V.add_mem hp hq
  | monomial n a =>
    have e : Polynomial.toContinuousMapOnAlgHom (Set.Icc (0:ℝ) 1) (.monomial n a) = a • coord^n := by
      ext y; simp [coord]
    exact Set.mem_of_eq_of_mem e (V.smul_mem a (power n))

/-- Compactification including the endpoint `x = 0`. -/
def compactify (x : ℝ) : Interval :=
  ⟨1 / (1 + x^2), by positivity, (div_le_one (by positivity)).2 (by nlinarith)⟩

/-- The test function with its weight and the factor `t` is exactly the kernel at the scale `t`. -/
lemma test_formula (n : ℕ) (x : ℝ) :
    scale n * (1 / (1 + x^2) * test n (compactify x)) = scale n / (x^2 + scale n ^ 2) := by
  change scale n * (1 / (1 + x^2) * (1+(scale n^2-1) * (1 / (1 + x^2)))⁻¹) = _
  have ht : 0 < scale n := by unfold scale; positivity
  rw [show 1 + (scale n^2-1) * (1 / (1 + x^2)) = (x^2 + scale n ^ 2) / (1 + x^2) by field_simp; ring]
  field_simp

/-- Weak convergence of positive functionals follows from convergence of the mass and of the transforms. -/
theorem transform_convergence (F : ℕ → C(Interval, ℝ) →L[ℝ] ℝ) (G : C(Interval, ℝ) →L[ℝ] ℝ)
    (pos : ∀ n, Monotone (F n)) (mass : Tendsto (fun n => F n 1) atTop (𝓝 (G 1)))
    (ht : ∀ k, Tendsto (fun n => F n (test k)) atTop (𝓝 (G (test k))))
    (f : C(Interval, ℝ)) : Tendsto (fun n => F n f) atTop (𝓝 (G f)) := by
  obtain ⟨M, hM⟩ := mass.bddAbove_range
  have bound (n : ℕ) (g : C(Interval, ℝ)) : F n g ≤ |M| * ‖g‖ := by
    have h := pos n (show g ≤ ‖g‖ • (1 : C(Interval, ℝ)) from fun x => by
      simpa using (le_abs_self (g x)).trans (g.norm_coe_le_norm x))
    rw [map_smul, smul_eq_mul, mul_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_right ((hM ⟨n, rfl⟩).trans (le_abs_self M)) (norm_nonneg _))
  have lip (n : ℕ) : LipschitzWith (Real.nnabs M) (F n) := LipschitzWith.of_dist_le_mul fun g h => by
    rw [Real.dist_eq, ← map_sub, dist_eq_norm]
    exact abs_le'.2 ⟨bound n _, by rw [← map_neg, ← norm_neg]; exact bound n _⟩
  refine closure_minimal (fun g hg => ?_) ((LipschitzWith.uniformEquicontinuous _ _ lip).equicontinuous
    |>.isClosed_setOfPred_tendsto G.continuous) (test_dense f)
  change Tendsto (fun n => F n g) atTop (𝓝 (G g))
  induction hg using Submodule.span_induction with
  | mem x hx => obtain ⟨k, rfl⟩ := hx; exact ht k
  | zero => simp
  | add x y _ _ hx hy => simpa using hx.add hy
  | smul a x _ hx => simpa using hx.const_smul a

end SparseEdge.SingularValues
