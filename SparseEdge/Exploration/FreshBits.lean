module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Tactic
public import SparseEdge.Tools.Mean
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Tail bounds for sums of vectors with random bits as coefficients

For independent centered vectors X_i with |X_i| ≤ 1 the mean of cosh |ΣX_i| is at most exp Σ E|X_i|²
(`cosh_moment`). The proof adds one vector at a time. The function cosh √s is convex, so cosh |x+y| lies
below the chord between its values for parallel and antiparallel y, and the chord is linear in ⟨x, y⟩.
The linear term has mean zero. This gives Bernstein's inequality in a Hilbert space (`vector_bernstein`),
with no dependence on the dimension.

For Bernoulli bits (the structure `FreshBits`) the main result is `FreshBits.noise_tail`. It bounds
Σ_{i∈L} Σ_j (X_ij-q) D_j where the vectors D_j may depend on the bits and are only dominated by fixed
vectors R_j. Columns with a short R_j are treated by the vector inequality. There are few columns with a
long R_j, they contain few edges, and there the length of D_j itself is used. -/
noncomputable section
open MeasureTheory ProbabilityTheory Finset Real
open scoped RealInnerProductSpace
namespace SparseEdge.Green.Micro

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Convexity of `cosh √s` compares `‖x+y‖` with `‖x‖ ± ‖y‖`. -/
theorem cosh_norm_add_le (x y : E) :
    cosh ‖x+y‖ ≤ cosh ‖x‖*(exp ‖y‖-‖y‖) + sinh ‖x‖/‖x‖*⟪x, y⟫ := by
  have sy : ‖y‖ ≤ sinh ‖y‖ := self_le_sinh_iff.mpr (norm_nonneg y)
  rw [← cosh_add_sinh ‖y‖]
  rcases eq_or_ne x 0 with rfl | hx
  · rw [zero_add, norm_zero, cosh_zero, inner_zero_left, mul_zero, add_zero, one_mul]
    linarith
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have a0 := norm_pos_iff.mpr hx
  have b0 := norm_pos_iff.mpr hy
  set c := ⟪x, y⟫/(‖x‖*‖y‖)
  have ce : ⟪x, y⟫ = c*(‖x‖*‖y‖) := (div_mul_cancel₀ _ (by positivity)).symm
  have hc := abs_le.mp (abs_real_inner_div_norm_mul_norm_le_one x y)
  have key : cosh ‖x+y‖ ≤ (1+c)/2*cosh (‖x‖+‖y‖) + (1-c)/2*cosh (‖x‖-‖y‖) := by
    refine hasSum_le (fun m => ?_) (hasSum_cosh ‖x+y‖)
      (((hasSum_cosh _).mul_left _).add ((hasSum_cosh _).mul_left _))
    have h := (convexOn_pow m).2 (Set.mem_Ici.mpr (sq_nonneg (‖x‖+‖y‖)))
      (Set.mem_Ici.mpr (sq_nonneg (‖x‖-‖y‖))) (by linarith : 0 ≤ (1+c)/2)
      (by linarith : 0 ≤ (1-c)/2) (by ring)
    simp only [smul_eq_mul] at h
    rw [show (1+c)/2*(‖x‖+‖y‖)^2 + (1-c)/2*(‖x‖-‖y‖)^2 = ‖x+y‖^2 by
      rw [norm_add_sq_real, ce]; ring] at h
    simp only [pow_mul, ← mul_div_assoc, ← add_div]
    gcongr
  refine key.trans ?_
  rw [cosh_add, cosh_sub, ce, show sinh ‖x‖/‖x‖*(c*(‖x‖*‖y‖)) = sinh ‖x‖*c*‖y‖ by field_simp]
  have s0 : 0 ≤ sinh ‖x‖ := sinh_nonneg_iff.mpr a0.le
  have h1 : sinh ‖x‖*c ≤ cosh ‖x‖ := (mul_le_of_le_one_right s0 hc.2).trans (sinh_lt_cosh _).le
  nlinarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr sy)]

variable {Ω ι : Type*} [MeasurableSpace Ω] [Finite Ω] [MeasurableSingletonClass Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-- Exponential moment of a sum of independent centered vectors of length at most one. -/
theorem cosh_moment {X : ι → Ω → E} (hi : iIndepFun X P) (hc : ∀ i, ∫ ω, X i ω ∂P = 0)
    (s : Finset ι) (hb : ∀ i ∈ s, ∀ ω, ‖X i ω‖ ≤ 1) :
    ∫ ω, cosh ‖∑ i ∈ s, X i ω‖ ∂P ≤ exp (∑ i ∈ s, ∫ ω, ‖X i ω‖^2 ∂P) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    have ind : IndepFun (fun ω => ∑ j ∈ s, X j ω) (X i) P := by
      simpa only [Finset.sum_fn] using
        hi.indepFun_finsetSum_of_notMem (fun _ => measurable_of_finite _) his
    let S := fun ω => ∑ j ∈ s, X j ω
    have cross : ∫ ω, sinh ‖S ω‖/‖S ω‖*⟪S ω, X i ω⟫ ∂P = 0 := by
      have h := (ind.comp (φ := fun x => (sinh ‖x‖/‖x‖) • x) (by fun_prop)
        measurable_id).integral_bilin Integrable.of_finite Integrable.of_finite (innerSL ℝ)
      change ∫ ω, ⟪(sinh ‖S ω‖/‖S ω‖) • S ω, X i ω⟫ ∂P = ⟪_, ∫ ω, X i ω ∂P⟫ at h
      simpa only [real_inner_smul_left, hc, inner_zero_right] using h
    have prod := (ind.comp (φ := fun x => cosh ‖x‖) (ψ := fun y => 1+‖y‖^2) (by fun_prop)
      (by fun_prop)).integral_fun_mul_eq_mul_integral (measurable_of_finite _).aestronglyMeasurable
      (measurable_of_finite _).aestronglyMeasurable
    simp only [Function.comp_apply] at prod
    have pt (ω : Ω) : cosh ‖∑ j ∈ insert i s, X j ω‖ ≤
        cosh ‖S ω‖*(1+‖X i ω‖^2) + sinh ‖S ω‖/‖S ω‖*⟪S ω, X i ω⟫ := by
      rw [sum_insert his, add_comm]
      refine (cosh_norm_add_le _ _).trans ?_
      gcongr
      have := abs_exp_sub_one_sub_id_le (x := ‖X i ω‖)
        (by simpa using hb i (mem_insert_self _ _) ω)
      linarith [(abs_le.mp this).2]
    refine (FiniteMean.mono pt).trans ?_
    rw [FiniteMean.add, cross, add_zero, prod, FiniteMean.add, FiniteMean.const, sum_insert his,
      add_comm (∫ _, _ ∂P) (∑ _ ∈ _, _), exp_add]
    refine mul_le_mul (ih fun j hj => hb j (mem_insert_of_mem hj)) ?_
      (by positivity) (exp_pos _).le
    rw [add_comm]
    exact add_one_le_exp _

/-- Bernstein's inequality in a Hilbert space, for vectors of length and total variance at most one. -/
theorem vector_bernstein {X : ι → Ω → E} (hi : iIndepFun X P) (hc : ∀ i, ∫ ω, X i ω ∂P = 0)
    (s : Finset ι) (hb : ∀ i ∈ s, ∀ ω, ‖X i ω‖ ≤ 1) (hv : ∑ i ∈ s, (∫ ω, ‖X i ω‖^2 ∂P) ≤ 1) (t : ℝ) :
    P.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤ 2*exp (1-t) := by
  have m := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := fun ω => cosh ‖∑ i ∈ s, X i ω‖)
    (.of_forall fun _ => (cosh_pos _).le) Integrable.of_finite (exp t/2)
  have sub : {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ⊆ {ω | exp t/2 ≤ cosh ‖∑ i ∈ s, X i ω‖} := fun ω h => by
    simp only [Set.mem_ofPred_eq] at h ⊢
    rw [cosh_eq]
    linarith [exp_le_exp.mpr h, exp_pos (-‖∑ i ∈ s, X i ω‖)]
  have := (mul_le_mul_of_nonneg_left (measureReal_mono (μ := P) sub) (by positivity)).trans
    (m.trans ((cosh_moment hi hc s hb).trans (exp_le_exp.mpr hv)))
  rw [exp_sub, ← mul_div_assoc, le_div_iff₀ (exp_pos t)]
  linarith

/-! ### Bernoulli trials -/

variable {κ : Type*} {X : ι → Ω → ℝ} {q : ℝ}

/-- Independent bits with success probability q. -/
structure FreshBits (P : Measure Ω) (X : ι → Ω → ℝ) (q : ℝ) : Prop where
  nonneg : 0 ≤ q
  le_one : q ≤ 1
  bit : ∀ i ω, X i ω = 0 ∨ X i ω = 1
  mean : ∀ i, ∫ ω, X i ω ∂P = q
  indep : iIndepFun X P

/-- The coordinates of a finite Bernoulli product. -/
theorem freshBits_pi [Fintype ι] (p : unitInterval) :
    FreshBits (Measure.pi fun _ : ι => bernoulliMeasure true false p)
      (fun i (ω : ι → Bool) => if ω i then 1 else 0) p.val := by
  let f := fun b : Bool => if b then (1:ℝ) else 0
  refine ⟨p.2.1, p.2.2, fun i ω => by split <;> simp, fun i => ?_,
    iIndepFun_pi (X := fun _ => f) fun _ => (measurable_of_finite _).aemeasurable⟩
  exact (integral_comp_eval (μ := fun _ : ι => bernoulliMeasure true false p) (i := i)
    (measurable_of_finite f).aestronglyMeasurable).trans (by simp [integral_bernoulliMeasure, f])

/-- The law of one row of independent bits. -/
def rowLaw (κ : Type*) [Fintype κ] (q : unitInterval) :=
  Measure.pi fun _ : κ => bernoulliMeasure true false q

instance [Fintype κ] (q : unitInterval) : IsProbabilityMeasure (rowLaw κ q) := by
  unfold rowLaw; infer_instance

/-- Transposition preserves the law of a square matrix of independent bits. -/
theorem transpose_law {n : ℕ} (q : unitInterval) :
    let P := Measure.pi fun _ : Fin n => rowLaw (Fin n) q
    MeasurePreserving (fun B i j => B j i) P P := by
  refine ⟨measurable_of_finite _, Measure.ext_of_singleton fun A => ?_⟩
  have e : (fun B i j => B j i) ⁻¹' {A} = {fun i j => A j i} := by
    ext B
    simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff]
    exact forall_comm
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _), e]
  simp only [rowLaw, Measure.pi_singleton]
  rw [prod_comm]

/-- The entries of a matrix with independent Bernoulli entries. -/
theorem freshBits_matrix [Fintype ι] [Fintype κ] (p : unitInterval) :
    FreshBits (Measure.pi fun _ : ι => rowLaw κ p)
      (fun (e : ι × κ) (A : ι → κ → Bool) => if A e.1 e.2 then 1 else 0) p.val := by
  let f := fun b : Bool => if b then (1:ℝ) else 0
  refine ⟨p.2.1, p.2.2, fun i ω => by split <;> simp, fun e => ?_, ?_⟩
  · exact (integral_comp_eval (μ := fun _ : ι => rowLaw κ p) (i := e.1) (f := fun a : κ → Bool => f (a e.2))
      (measurable_of_finite _).aestronglyMeasurable).trans ((freshBits_pi p).mean e.2)
  · simpa only [rowLaw, Measure.infinitePi_eq_pi] using iIndepFun_uncurry_infinitePi'
      (fun (_ : ι) (_ : κ) => bernoulliMeasure true false p) (X := fun _ _ => f)
      fun _ _ => measurable_of_finite _

namespace FreshBits

/-- A Chernoff bound at tilt one. -/
theorem count_tail (h : FreshBits P X q) (s : Finset ι) (t : ℝ) :
    P.real {ω | (exp 1-1)*(s.card*q) + t ≤ ∑ i ∈ s, X i ω} ≤ exp (-t) := by
  have one (i : ι) : mgf (X i) P 1 ≤ exp ((exp 1-1)*q) := by
    have e (ω : Ω) : exp (1*X i ω) = (exp 1-1)*X i ω + 1 := by
      rcases h.bit i ω with e | e <;> simp [e]
    simp_rw [mgf, e]
    rw [FiniteMean.add, integral_const_mul, h.mean, FiniteMean.const]
    exact add_one_le_exp _
  have c := measure_ge_le_exp_mul_mgf (X := ∑ i ∈ s, X i) (μ := P)
    ((exp 1-1)*(s.card*q)+t) zero_le_one Integrable.of_finite
  simp only [Finset.sum_apply _ s X] at c
  rw [h.indep.mgf_sum fun _ => measurable_of_finite _] at c
  refine c.trans ((mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => mgf_nonneg)
    fun i _ => one i) (exp_pos _).le).trans_eq ?_)
  rw [prod_const, ← exp_nat_mul, ← exp_add]
  congr 1
  ring

/-- The same bound for the centered trials, in absolute value. -/
theorem heavy_tail (h : FreshBits P X q) (s : Finset ι) (t : ℝ) :
    P.real {ω | exp 1*(s.card*q) + t ≤ ∑ i ∈ s, |X i ω - q|} ≤ exp (-t) := by
  refine (measureReal_mono fun ω hw => ?_).trans (h.count_tail s t)
  have u := sum_le_sum (s := s) fun i _ => show |X i ω-q| ≤ X i ω+q by
    rw [abs_le]
    rcases h.bit i ω with e | e <;> constructor <;> linarith [h.nonneg]
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at u
  simp only [Set.mem_ofPred_eq] at hw ⊢
  linarith

/-- A sum of fixed vectors with centered random bits as coefficients. -/
theorem vector_tail (h : FreshBits P X q) (s : Finset ι) (v : ι → E) {K : ℝ} (hK : 0 < K)
    (hb : ∀ i ∈ s, ‖v i‖ ≤ K) (hv : q*∑ i ∈ s, ‖v i‖^2 ≤ K^2) (t : ℝ) :
    P.real {ω | t*K ≤ ‖∑ i ∈ s, (X i ω-q) • v i‖} ≤ 2*exp (1-t) := by
  let Y := fun i ω => (K⁻¹*(X i ω-q)) • v i
  have norm (i : ι) (ω : Ω) : ‖Y i ω‖ = K⁻¹*(|X i ω-q| * ‖v i‖) := by
    rw [norm_smul, norm_mul, norm_inv, norm_of_nonneg hK.le, Real.norm_eq_abs, mul_assoc]
  have centered (i : ι) : ∫ ω, (X i ω-q) ∂P = 0 := by
    rw [FiniteMean.sub, h.mean, FiniteMean.const, sub_self]
  have second (i : ι) : ∫ ω, |X i ω-q|^2 ∂P ≤ q := by
    have e (ω : Ω) : |X i ω-q|^2 = (1-2*q)*(X i ω-q)+q*(1-q) := by
      rw [sq_abs]; rcases h.bit i ω with e | e <;> rw [e] <;> ring
    simp_rw [e]
    rw [FiniteMean.add, integral_const_mul, centered, FiniteMean.const, mul_zero, zero_add]
    exact mul_le_of_le_one_right h.nonneg (by linarith [h.nonneg])
  have b := vector_bernstein (P := P) (X := Y)
    (h.indep.comp (fun i (x : ℝ) => (K⁻¹*(x-q)) • v i) (by fun_prop))
    (fun i => by rw [integral_smul_const, integral_const_mul, centered]; simp) s
    (fun i hi ω => by
      rw [norm, inv_mul_le_iff₀ hK, mul_one]
      refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hb i hi)
      rw [abs_le]
      rcases h.bit i ω with e | e <;> rw [e] <;> constructor <;> linarith [h.nonneg, h.le_one])
    (by
      simp only [norm, mul_pow, integral_const_mul, integral_mul_const]
      rw [← mul_sum, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]
      refine le_trans ?_ hv
      rw [mul_sum]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (second i) (sq_nonneg _)) t
  refine (measureReal_mono fun ω hw => ?_).trans b
  simp only [Set.mem_ofPred_eq, Y, mul_smul, ← smul_sum] at hw ⊢
  rw [norm_smul, norm_inv, norm_of_nonneg hK.le, ← div_eq_inv_mul, le_div_iff₀ hK]
  exact hw

/-- **Fresh noise of a set of rows.** The vectors D may depend on the sample: they are only dominated by
vectors R chosen before, with total square at most N B. The columns with large R are few, so they
receive few edges, and there the bound H on the length of D is used. -/
theorem noise_tail {X : ι × κ → Ω → ℝ} [Fintype κ] (h : FreshBits P X q) (L : Finset ι) (R : κ → E)
    {N M d B : ℝ} (hM : 0 < M) (hL : #L ≤ M) (hd : 1 ≤ d) (hq : N*q ≤ d) (hB : 0 < B)
    (hR : ∑ j, ‖R j‖^2 ≤ N*B) (t : ℝ) :
    P.real {ω | ∃ (D : κ → E) (H : ℝ), 0 ≤ H ∧ (∀ j, ‖D j‖ ≤ H) ∧
      (∀ a : κ → ℝ, ‖∑ j, a j • D j‖ ≤ ‖∑ j, a j • R j‖) ∧
      t*√(M*d*B)+(exp 1*d+t)*H < ‖∑ i ∈ L, ∑ j, (X (i, j) ω-q) • D j‖} ≤ 7*exp (-t) := by
  classical
  let S : Finset κ := {j | M*B < ‖R j‖^2}
  have d0 : 0 < d := by linarith
  have few : #S*M ≤ N := by
    refine le_of_mul_le_mul_right ?_ hB
    rw [mul_assoc, ← nsmul_eq_mul, ← sum_const]
    refine ((sum_le_sum fun j hj => (mem_filter.mp hj).2.le).trans ?_).trans hR
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have heavy := h.heavy_tail (L ×ˢ S) t
  have light := h.vector_tail (L ×ˢ Sᶜ) (fun e => R e.2) (K := √(M*d*B)) (by positivity)
    (fun e he => Real.le_sqrt_of_sq_le <| by
      have : ‖R e.2‖^2 ≤ M*B := by simpa [S] using (mem_product.mp he).2
      nlinarith [mul_pos hM hB]) (by
    rw [Real.sq_sqrt (by positivity), sum_product]
    dsimp only
    rw [sum_const, nsmul_eq_mul]
    calc q*(#L*∑ j ∈ Sᶜ, ‖R j‖^2) ≤ q*(M*(N*B)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul hL (le_trans ?_ hR) (by positivity) hM.le) h.nonneg
          exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
      _ = M*(N*q)*B := by ring
      _ ≤ M*d*B := by gcongr) t
  have total : 2*exp (1-t)+exp (-t) ≤ 7*exp (-t) := by
    rw [sub_eq_add_neg, exp_add]
    nlinarith [exp_one_lt_three, exp_pos (-t)]
  refine (measureReal_mono ?_).trans (((measureReal_union_le _ _).trans (add_le_add light heavy)).trans total)
  rintro ω ⟨D, H, H0, hD, dom, hlt⟩
  by_contra hω
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hω
  refine hlt.not_ge ?_
  have split (V : κ → E) : ∑ e ∈ L ×ˢ Sᶜ, (X e ω-q) • V e.2 =
      ∑ j, (if j ∈ S then 0 else ∑ i ∈ L, (X (i, j) ω-q)) • V j := by
    rw [sum_product, sum_comm]
    simp only [← sum_smul, ite_smul, zero_smul, sum_ite, sum_const_zero, zero_add]
    exact sum_congr (by ext; simp) fun _ _ => rfl
  have e : ∑ i ∈ L, ∑ j, (X (i, j) ω-q) • D j =
      ∑ e ∈ L ×ˢ Sᶜ, (X e ω-q) • D e.2 + ∑ e ∈ L ×ˢ S, (X e ω-q) • D e.2 := by
    rw [sum_product, sum_product, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => (sum_compl_add_sum S _).symm
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [split]
    exact (dom _).trans (split R ▸ hω.1.le)
  · refine (norm_sum_le _ _).trans ((sum_le_sum fun e _ => (norm_smul_le _ _).trans
      (mul_le_mul_of_nonneg_left (hD e.2) (norm_nonneg _))).trans ?_)
    rw [← sum_mul]
    refine mul_le_mul_of_nonneg_right (hω.2.le.trans ?_) H0
    rw [card_product, Nat.cast_mul]
    have : #L*#S*q ≤ d := by
      refine le_trans ?_ hq
      refine mul_le_mul_of_nonneg_right (le_trans ?_ few) h.nonneg
      rw [mul_comm]
      gcongr
    gcongr

end FreshBits
end SparseEdge.Green.Micro
