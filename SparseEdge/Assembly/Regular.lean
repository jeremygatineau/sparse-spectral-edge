module

public import SparseEdge.Eigen.SoftCompact
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The regularized logarithm is controlled by two counts

Fix a point w and let R(κ) be the count of the pencil K_w at the width κ. We say that the singular values of K_w are
*regular* if R(κ) is tight for each κ and if R(c) is small in probability for small c, uniformly in large n (`Regular`).
In the limit there is no mass at infinity and no mass at zero. Then Λ_κ(w) is tight (`Regular.tightLog`): if R(c) < 1/2,
all s_j² exceed c², and Λ_κ ≤ ½(1+κ²/c²) R(κ), since log(1+x) ≤ x.

Regularity at a real point passes from one sequence of families of pencils to another one with the same counts
(`SameCounts.regular`). This needs only two widths, and no convergence of the configurations of singular values. -/

open MeasureTheory Matrix Filter Topology Metric Set SparseEdge.Resolvent
open scoped ComplexConjugate
noncomputable section
namespace SparseEdge.Assembly
open Eigen

section deterministic
variable {N : Type*} [Fintype N] [DecidableEq N] {A : Matrix N N ℂ} {c κ : ℝ}

/-- If R(c) < 1/2, no singular value is below c. -/
lemma count_away (hc : 0 < c) (h : reg c A < 1/2) :
    A.det ≠ 0 ∧ ∀ i, c^2 < (isHermitian_conjTranspose_mul_self A).eigenvalues i := by
  have low (i) : c^2 < (isHermitian_conjTranspose_mul_self A).eigenvalues i := by
    have p (i) := eigenvalues_conjTranspose_mul_self_nonneg A i
    rw [reg_eigen hc] at h
    have := (Finset.single_le_sum (f := fun i => c^2/((isHermitian_conjTranspose_mul_self A).eigenvalues i+c^2))
      (fun i _ => by have := p i; positivity) (Finset.mem_univ i)).trans_lt h
    have pi := p i
    rw [div_lt_div_iff₀ (by positivity) two_pos] at this
    linarith
  refine ⟨fun d => ?_, low⟩
  have e := (isHermitian_conjTranspose_mul_self A).det_eq_prod_eigenvalues
  rw [Matrix.det_mul, d, mul_zero] at e
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 e.symm
  have : (isHermitian_conjTranspose_mul_self A).eigenvalues i = 0 := by simpa using hi
  have := this ▸ low i
  exact absurd this (not_lt.2 (sq_nonneg c))

/-- The regularized logarithm is at most a multiple of the count, if no singular value is below c. -/
lemma regLog_le_count (hc : 0 < c) (hκ : 0 < κ)
    (h : ∀ i, c^2 < (isHermitian_conjTranspose_mul_self A).eigenvalues i) :
    regLog κ A ≤ (1+κ^2/c^2)/2*reg κ A := by
  rw [reg_eigen hκ, regLog, div_mul_eq_mul_div, Finset.mul_sum]
  gcongr with i
  have hi := h i
  set x := (isHermitian_conjTranspose_mul_self A).eigenvalues i
  have x0 : 0 < x := (by positivity : 0 < c^2).trans hi
  have a := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+κ^2/x)
  calc Real.log (1+κ^2/x) ≤ κ^2/x := by linarith
    _ = (1+κ^2/x)*(κ^2/(x+κ^2)) := by field_simp
    _ ≤ (1+κ^2/c^2)*(κ^2/(x+κ^2)) := by gcongr
end deterministic

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : ℕ → Type*} [∀ n, Fintype (N n)] [∀ n, DecidableEq (N n)]

/-- **Regular singular values** at the point w: no mass at infinity and at zero in the limit. -/
structure Regular (P : ∀ n, Measure (Ω n)) (Q : ∀ n, Ω n → Matrix (N n) (N n) ℂ) (l : ℕ → ℂ) (w : ℂ) : Prop where
  /-- The counts are tight. -/
  bounded : ∀ κ > 0, BoundedInLaw P fun n ω => reg κ (pencil (Q n ω) (l n) w)
  /-- The count at a small width is small. -/
  away : ∀ θ > 0, ∀ ε > 0, ∃ c > 0, ∀ᶠ n in atTop, (P n).real {ω | θ < reg c (pencil (Q n ω) (l n) w)} ≤ ε

/-- **The regularized logarithm is tight** if the singular values are regular. -/
theorem Regular.tightLog {Q : ∀ n, Ω n → Matrix (N n) (N n) ℂ} {l : ℕ → ℂ} {w : ℂ} (h : Regular P Q l w) {κ : ℝ}
    (hκ : 0 < κ) : TightLog P κ Q l w := fun ε hε => by
  obtain ⟨K, hK⟩ := h.bounded κ hκ (ε/2) (half_pos hε)
  obtain ⟨c, c0, hc⟩ := h.away (1/4) (by norm_num) (ε/2) (half_pos hε)
  refine ⟨(1+κ^2/c^2)/2*K, ?_⟩
  filter_upwards [hK, hc] with n a b
  rw [← add_halves ε]
  refine ((measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)).trans (add_le_add a b)
  by_contra o
  rw [mem_union, not_or] at o
  have o1 : reg κ (pencil (Q n ω) (l n) w) ≤ K := (le_abs_self _).trans (not_lt.1 o.1)
  have o2 : reg c (pencil (Q n ω) (l n) w) ≤ 1/4 := not_lt.1 o.2
  obtain ⟨d, low⟩ := count_away c0 (o2.trans_lt (by norm_num))
  rcases hω with z | z
  · exact d z
  · rw [pencilPot_eq κ d] at z
    refine z.not_ge ((regLog_le_count c0 hκ low).trans ?_)
    gcongr

/-! ### Transfer between two sequences -/

variable {ι : Type*} [Fintype ι] {Ω' : ℕ → Type*} [∀ n, MeasurableSpace (Ω' n)] {P' : ∀ n, Measure (Ω' n)}
  [∀ n, IsProbabilityMeasure (P' n)] {N' : ℕ → Type*} [∀ n, Fintype (N' n)] [∀ n, DecidableEq (N' n)]
  {Q : ∀ n, ι → Ω n → Matrix (N n) (N n) ℂ} {Q' : ∀ n, ι → Ω' n → Matrix (N' n) (N' n) ℂ} {l l' : ℕ → ι → ℂ}
  {H : ∀ n, Ω n → ℝ} {H' : ∀ n, Ω' n → ℝ}

attribute [local irreducible] reg pencil

omit [Fintype ι] in
/-- The counts of all directions at one point and one width are measurable. -/
lemma measurable_family {Ω N : Type*} [MeasurableSpace Ω] [Fintype N] [DecidableEq N] {Q : ι → Ω → Matrix N N ℂ}
    (mQ : ∀ r, Measurable (Q r)) (l : ι → ℂ) {κ : ℝ} (hκ : 0 < κ) (w : ℂ) :
    Measurable fun ω (q : ι × Fin 1) => reg κ (pencil (Q q.1 ω) (l q.1) w) :=
  measurable_pi_iff.2 fun q => by
    have a : Measurable fun ω => pencil (Q q.1 ω) (l q.1) w :=
      (measurable_pencil (mQ q.1) (l q.1)).comp (f := fun ω => (ω, w)) (measurable_id.prodMk measurable_const)
    exact (reg_continuous hκ).measurable.comp a

/-- **Transfer of a bound of the counts** at a real point. -/
theorem count_transfer (same : SameCounts P P' Q Q' l l' H H') (mQ : ∀ n r, Measurable (Q n r))
    (mQ' : ∀ n r, Measurable (Q' n r)) (t : ℝ) {κ a b ε η : ℝ} (hκ : 0 < κ) (ha : 0 < a) (hab : a < b) (hη : 0 < η)
    (h : ∀ r, ∀ᶠ n in atTop, (P n).real {ω | a < reg κ (pencil (Q n r ω) (l n r) t)} ≤ ε) (r : ι) :
    ∀ᶠ n in atTop, (P' n).real {ω | b < reg κ (pencil (Q' n r ω) (l' n r) t)} ≤ Fintype.card ι*ε+η := by
  let χ : ContDiffBump (0 : ι × Fin 1 → ℝ) := ⟨a, b, ha, hab⟩
  let X (n) (ω : Ω n) (q : ι × Fin 1) : ℝ := reg κ (pencil (Q n q.1 ω) (l n q.1) t)
  let X' (n) (ω : Ω' n) (q : ι × Fin 1) : ℝ := reg κ (pencil (Q' n q.1 ω) (l' n q.1) t)
  have mX (n) : Measurable (X n) := measurable_family (mQ n) (l n) hκ t
  have mX' (n) : Measurable (X' n) := measurable_family (mQ' n) (l' n) hκ t
  have cχ : Measurable χ := χ.continuous.measurable
  have i (n) : Integrable (fun ω => 1-χ (X n ω)) (P n) :=
    .of_bound ((cχ.comp (mX n)).const_sub 1).aestronglyMeasurable 1 (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (sub_nonneg.2 χ.le_one)]; linarith [χ.nonneg (x := X n ω)])
  have i' (n) : Integrable (fun ω => 1-χ (X' n ω)) (P' n) :=
    .of_bound ((cχ.comp (mX' n)).const_sub 1).aestronglyMeasurable 1 (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (sub_nonneg.2 χ.le_one)]; linarith [χ.nonneg (x := X' n ω)])
  have lim : Tendsto (fun n => ∫ ω, χ (X n ω) ∂P n-∫ ω, χ (X' n ω) ∂P' n) atTop (𝓝 0) := by
    have s := (Complex.continuous_re.tendsto _).comp
      (same 1 (fun _ => t) (fun _ => κ) (fun _ => hκ) (fun i => ⟨i, by simp⟩) χ χ.contDiff χ.hasCompactSupport 0)
    rw [Complex.zero_re] at s
    refine s.congr fun n => ?_
    have e : ∫ ω, ((χ (X n ω) : ℝ) : ℂ) ∂P n = ((∫ ω, χ (X n ω) ∂P n : ℝ) : ℂ) := integral_complex_ofReal
    have e' : ∫ ω, ((χ (X' n ω) : ℝ) : ℂ) ∂P' n = ((∫ ω, χ (X' n ω) ∂P' n : ℝ) : ℂ) := integral_complex_ofReal
    simp only [Function.comp_apply, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
    change (∫ ω, ((χ (X n ω) : ℝ) : ℂ) ∂P n-∫ ω, ((χ (X' n ω) : ℝ) : ℂ) ∂P' n).re = _
    rw [e, e', ← Complex.ofReal_sub, Complex.ofReal_re]
  filter_upwards [eventually_all.2 h, lim.eventually (gt_mem_nhds hη)] with n hn hl
  -- the graph side
  have up : ∫ ω, 1-χ (X n ω) ∂P n ≤ Fintype.card ι*ε := by
    have mS (r) : MeasurableSet {ω | a < reg κ (pencil (Q n r ω) (l n r) t)} :=
      measurableSet_lt measurable_const ((measurable_pi_apply (r, (0 : Fin 1))).comp (mX n))
    calc _ ≤ ∫ ω, ∑ r, {ω | a < reg κ (pencil (Q n r ω) (l n r) t)}.indicator (fun _ => 1) ω ∂P n := by
          refine integral_mono (i n) (integrable_finsetSum _ fun r _ =>
            (integrable_const (1:ℝ)).indicator (mS r)) fun ω => ?_
          have s0 (r) : 0 ≤ {ω | a < reg κ (pencil (Q n r ω) (l n r) t)}.indicator (fun _ => (1:ℝ)) ω :=
            indicator_nonneg (fun _ _ => zero_le_one) ω
          by_cases c : ∃ r, a < reg κ (pencil (Q n r ω) (l n r) t)
          · obtain ⟨r, hr⟩ := c
            refine (sub_le_self 1 χ.nonneg).trans (le_trans (le_of_eq ?_)
              (Finset.single_le_sum (fun r _ => s0 r) (Finset.mem_univ r)))
            rw [indicator_of_mem (by exact hr)]
          · push Not at c
            have : χ (X n ω) = 1 := χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2
              ((pi_norm_le_iff_of_nonneg ha.le).2 fun q => by
                rw [Real.norm_of_nonneg (reg_nonneg hκ _)]; exact c q.1))
            simp only [this, sub_self]
            exact Finset.sum_nonneg fun r _ => s0 r
      _ = ∑ r, (P n).real {ω | a < reg κ (pencil (Q n r ω) (l n r) t)} := by
          rw [integral_finsetSum _ fun r _ => (integrable_const (1:ℝ)).indicator (mS r)]
          exact Finset.sum_congr rfl fun r _ => integral_indicator_one (mS r)
      _ ≤ ∑ _ : ι, ε := Finset.sum_le_sum fun r _ => hn r
      _ = _ := by simp
  have down := mul_meas_ge_le_integral_of_nonneg (.of_forall fun ω => sub_nonneg.2 (χ.le_one (x := X' n ω))) (i' n) 1
  rw [one_mul] at down
  have e : ∫ ω, 1-χ (X n ω) ∂P n = 1-∫ ω, χ (X n ω) ∂P n := by
    rw [integral_sub (integrable_const _) (((integrable_const 1).sub (i n)).congr (.of_forall fun ω => by simp))]; simp
  have e' : ∫ ω, 1-χ (X' n ω) ∂P' n = 1-∫ ω, χ (X' n ω) ∂P' n := by
    rw [integral_sub (integrable_const _) (((integrable_const 1).sub (i' n)).congr (.of_forall fun ω => by simp))]; simp
  refine (measureReal_mono fun ω hω => ?_).trans (down.trans (by linarith))
  have z : χ (X' n ω) = 0 := χ.zero_of_le_dist (by
    rw [dist_zero_right]
    exact (hω : b < _).le.trans ((le_abs_self _).trans (norm_le_pi_norm (X' n ω) (r, (0 : Fin 1)))))
  change 1 ≤ 1-χ (X' n ω)
  rw [z, sub_zero]

/-- **Regularity passes to a sequence with the same counts**, at each real point. -/
theorem _root_.SparseEdge.Eigen.SameCounts.regular (same : SameCounts P P' Q Q' l l' H H')
    (mQ : ∀ n r, Measurable (Q n r)) (mQ' : ∀ n r, Measurable (Q' n r)) (t : ℝ)
    (h : ∀ r, Regular P (fun n => Q n r) (fun n => l n r) t) (r : ι) :
    Regular P' (fun n => Q' n r) (fun n => l' n r) t := by
  have split {ε : ℝ} (hε : 0 < ε) : 0 < ε/(2*(Fintype.card ι+1)) ∧
      Fintype.card ι*(ε/(2*(Fintype.card ι+1)))+ε/2 ≤ ε := by
    refine ⟨by positivity, ?_⟩
    have : Fintype.card ι*(ε/(2*(Fintype.card ι+1))) ≤ ε/2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]; nlinarith
    linarith
  constructor
  · intro κ hκ ε hε
    obtain ⟨e0, e1⟩ := split hε
    choose K hK using fun r => (h r).bounded κ hκ _ e0
    let a := 1+∑ r, |K r|
    have a0 : 0 < a := by positivity
    refine ⟨a+1, (count_transfer same mQ mQ' t hκ a0 (lt_add_one a) (half_pos hε) (fun r => (hK r).mono fun n hn =>
      (measureReal_mono fun ω hω => ?_).trans hn) r).mono fun n hn => (measureReal_mono fun ω hω => ?_).trans
        (hn.trans e1)⟩
    · have : |K r| ≤ ∑ r, |K r| := Finset.single_le_sum (f := fun r => |K r|) (fun _ _ => abs_nonneg _) (Finset.mem_univ r)
      exact (lt_of_le_of_lt (by simp only [a]; linarith [le_abs_self (K r)] : K r ≤ a) (hω : a < _)).trans_le (le_abs_self _)
    · have hω : a+1 < |reg κ (pencil (Q' n r ω) (l' n r) t)| := hω
      rwa [abs_of_nonneg (reg_nonneg hκ _)] at hω
  · intro θ hθ ε hε
    obtain ⟨e0, e1⟩ := split hε
    choose c c0 hc using fun r => (h r).away (θ/2) (half_pos hθ) _ e0
    have : Nonempty ι := ⟨r⟩
    obtain ⟨s, hs⟩ := Finite.exists_min c
    exact ⟨c s, c0 s, (count_transfer same mQ mQ' t (c0 s) (half_pos hθ) (half_lt_self hθ) (half_pos hε)
      (fun r => (hc r).mono fun n hn => (measureReal_mono fun ω hω =>
        (hω : θ/2 < _).trans_le (reg_mono (c0 s) (hs r) _)).trans hn) r).mono fun n hn => hn.trans e1⟩

end SparseEdge.Assembly
