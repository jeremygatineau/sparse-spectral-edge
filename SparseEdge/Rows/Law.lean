module

public import SparseEdge.Exploration.FreshBits
public import SparseEdge.Rows.Model
public import SparseEdge.Tools.Size

@[expose] public section


/-! # The row law for coins and Gaussian noise

One row has the entries w(1 - p) or -wp and an independent Gaussian part g V, for a matrix V of coefficients.
The centred coins and the Gaussian coordinates form one orthogonal family (`Src`), so the second moments
and the covariance of two rows (`centred_cov`) follow from one identity. For the truncated moment the sum of the
coins is a sum of independent bounded vectors with exponential moments (`coin_tail`), and the noise has high
moments. The result is `row_law`. -/
open MeasureTheory ProbabilityTheory Matrix Finset Function
open scoped Matrix.Norms.Frobenius ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.MicroLaw.Replace.Decor
open Green.Micro Resolvent

variable {n : Type} {I : Type*} [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I] (p : unitInterval)

/-- The coins and the Gaussian coordinates of one row. -/
abbrev Entry (n : Type) (I : Type*) := (n → Bool) × (I → ℝ)
/-- The law of one row: independent coins with the intensity p and independent standard Gaussian coordinates. -/
abbrev entryLaw (n : Type) (I : Type*) [Fintype n] [Fintype I] (p : unitInterval) : Measure (Entry n I) :=
  (rowLaw n p).prod (std I)

/-- A centred coin. -/
def coin (b : Bool) : ℝ := (if b then 1 else 0)-p
/-- The sources: the centred coins and the Gaussian coordinates. -/
def Src (y : Entry n I) : n ⊕ I → ℝ := Sum.elim (fun j => coin p (y.1 j)) y.2
/-- The centred row with coins of size w and the noise coefficients V. -/
def centred (w : ℝ) (V : Matrix I n ℂ) (y : Entry n I) (j : n) : ℂ := w*coin p (y.1 j)+∑ i, y.2 i*V i j
/-- The second moments of the sources. -/
def srcVar : n ⊕ I → ℝ := Sum.elim (fun _ => p*(1-p)) fun _ => 1

/-- Centred functions of independent coordinates are orthogonal. -/
lemma pi_orth {ι X : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {f : X → ℝ} (mf : Measurable f) (hf : MemLp f 2 μ) (zero : ∫ x, f x ∂μ = 0) (i j : ι) :
    Integrable (fun x : ι → X => f (x i)*f (x j)) (Measure.pi fun _ => μ) ∧
      ∫ x, f (x i)*f (x j) ∂(Measure.pi fun _ : ι => μ) = if i = j then ∫ x, f x^2 ∂μ else 0 := by
  have ev := fun i : ι => measurePreserving_eval (fun _ : ι => μ) i
  refine ⟨(hf.comp_measurePreserving (ev i)).integrable_mul (hf.comp_measurePreserving (ev j)), ?_⟩
  by_cases h : i = j
  · subst h
    simp only [← pow_two, ite_true]
    exact integral_pull (ev i) (f := fun x => f x^2) (mf.pow_const 2).aestronglyMeasurable
  · rw [ite_eq_right h]
    have ind := (iIndepFun_pi (μ := fun _ : ι => μ) (X := fun _ => f) fun _ => mf.aemeasurable).indepFun h
    refine (ind.integral_mul_eq_mul_integral ((mf.comp (measurable_pi_apply i)).aestronglyMeasurable)
      ((mf.comp (measurable_pi_apply j)).aestronglyMeasurable)).trans ?_
    rw [integral_pull (ev i) mf.aestronglyMeasurable, zero, zero_mul]

lemma coin_mem : MemLp (coin p) 2 (bernoulliMeasure true false p) :=
  (memLp_two_iff_integrable_sq (measurable_of_finite _).aestronglyMeasurable).2 Integrable.of_finite

lemma coin_mean : ∫ b, coin p b ∂bernoulliMeasure true false p = 0 := by
  simp [integral_bernoulliMeasure, coin]; ring

lemma coin_abs (b : Bool) : |coin p b| ≤ 1 := by
  have := p.2.1; have := p.2.2
  rw [abs_le]; unfold coin; split_ifs <;> constructor <;> linarith

lemma coin_sq : ∫ b, coin p b^2 ∂bernoulliMeasure true false p = p*(1-p) := by
  simp [integral_bernoulliMeasure, coin]; ring

lemma Src_mean (l : n ⊕ I) : Integrable (fun y => Src p y l) (entryLaw n I p) ∧ ∫ y, Src p y l ∂entryLaw n I p = 0 := by
  rcases l with j | i
  · have mp := (measurePreserving_eval (fun _ : n => bernoulliMeasure true false p) j).comp
      (measurePreserving_fst (μ := rowLaw n p) (ν := std I))
    exact ⟨mp.integrable_comp_of_integrable (g := coin p) Integrable.of_finite,
      (integral_pull mp (measurable_of_finite (coin p)).aestronglyMeasurable).trans (coin_mean p)⟩
  · have mp := (measurePreserving_eval (fun _ : I => gaussianReal 0 1) i).comp
      (measurePreserving_snd (μ := rowLaw n p) (ν := std I))
    exact ⟨mp.integrable_comp_of_integrable (g := id) ((memLp_id_gaussianReal 2).integrable one_le_two),
      (integral_pull mp (f := id) aestronglyMeasurable_id).trans (by simp)⟩

/-- **The sources are orthogonal.** -/
lemma Src_int (l m : n ⊕ I) : Integrable (fun y => Src p y l*Src p y m) (entryLaw n I p) ∧
    ∫ y, Src p y l*Src p y m ∂entryLaw n I p = if l = m then srcVar p l else 0 := by
  have c := pi_orth (ι := n) _ (measurable_of_finite (coin p)) (coin_mem p) (coin_mean p)
  have g := pi_orth (ι := I) (gaussianReal 0 1) measurable_id (memLp_id_gaussianReal 2) (by simp)
  have g2 : ∫ x, id x^2 ∂gaussianReal 0 1 = 1 := by
    have := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id.aemeasurable] at this
    simpa using this
  have ind : ∀ (j : n) (i : I), Integrable (fun y : Entry n I => coin p (y.1 j)*y.2 i) (entryLaw n I p) ∧
    ∫ y, coin p (y.1 j)*y.2 i ∂entryLaw n I p = 0 := fun j i => by
    have zero := (integral_pull (measurePreserving_eval (fun _ : n => bernoulliMeasure true false p) j)
      (measurable_of_finite (coin p)).aestronglyMeasurable).trans (coin_mean p)
    have gi := ((memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_eval (fun _ : I => gaussianReal 0 1) i)).integrable one_le_two
    exact ⟨Integrable.mul_prod (f := fun x : n → Bool => coin p (x j)) Integrable.of_finite gi,
      (integral_prod_mul (fun x : n → Bool => coin p (x j)) fun x : I → ℝ => x i).trans (mul_eq_zero_of_left zero _)⟩
  rcases l with j | i <;> rcases m with k | l
  · refine ⟨measurePreserving_fst.integrable_comp_of_integrable (c j k).1, ?_⟩
    refine (integral_pull measurePreserving_fst (c j k).1.aestronglyMeasurable).trans ((c j k).2.trans ?_)
    simp [srcVar, coin_sq]
  · exact ⟨(ind j l).1, (ind j l).2.trans (by simp)⟩
  · simp only [mul_comm (Src p _ (.inr i))]
    exact ⟨(ind k i).1, (ind k i).2.trans (by simp)⟩
  · refine ⟨measurePreserving_snd.integrable_comp_of_integrable (g i l).1, ?_⟩
    refine (integral_pull measurePreserving_snd (g i l).1.aestronglyMeasurable).trans ((g i l).2.trans ?_)
    simp only [srcVar, g2, Sum.elim_inr, Sum.inr.injEq]

/-- The coefficients of the row in the sources. -/
def coef (w : ℝ) (V : Matrix I n ℂ) : Matrix (n ⊕ I) n ℂ := of fun l j =>
    Sum.elim (fun k => if k = j then (w:ℂ) else 0) (fun i => V i j) l

lemma centred_src (w : ℝ) (V : Matrix I n ℂ) (y : Entry n I) (j : n) : centred p w V y j =
    ∑ l, Src p y l*coef w V l j := by
  simp [centred, Src, coef, Fintype.sum_sum_type, mul_comm]

/-- The mean of a product of two linear forms in the sources. -/
lemma src_mul (a b : n ⊕ I → ℂ) : Integrable (fun y => (∑ l, Src p y l*a l)*∑ l, Src p y l*b l) (entryLaw n I p) ∧
    ∫ y, (∑ l, Src p y l*a l)*∑ l, Src p y l*b l ∂entryLaw n I p = ∑ l, srcVar p l*(a l*b l) := by
  have e : ∀ y : Entry n I, (∑ l, Src p y l*a l)*∑ l, Src p y l*b l =
    ∑ l, ∑ m, ((Src p y l*Src p y m : ℝ) : ℂ)*(a l*b m) := fun y => by
    rw [sum_mul_sum]; exact sum_congr rfl fun l _ => sum_congr rfl fun m _ => by push_cast; ring
  have i : ∀ l m, Integrable (fun y : Entry n I => ((Src p y l*Src p y m : ℝ) : ℂ)*(a l*b m)) (entryLaw n I p) :=
    fun l m => (Src_int p l m).1.ofReal.mul_const _
  simp only [e]
  refine ⟨integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun m _ => i l m, ?_⟩
  rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun m _ => i l m]
  refine sum_congr rfl fun l _ => ?_
  rw [integral_finsetSum _ fun m _ => i l m]
  simp only [integral_mul_const, integral_complex_ofReal, (Src_int p l _).2]
  rw [sum_eq_single l (fun m _ h => by rw [ite_eq_right h.symm]; simp) (by simp)]; simp

/-- **The covariance of two rows** with the same coins. -/
theorem centred_cov (w : ℝ) (V V' : Matrix I n ℂ) (j k : n) :
    ∫ y, centred p w V y j*centred p w V' y k ∂entryLaw n I p =
    (if j = k then ((w^2*(p*(1-p)) : ℝ) : ℂ) else 0)+(Vᵀ*V') j k := by
  simp only [centred_src]
  rw [(src_mul p _ _).2, Fintype.sum_sum_type]
  congr 1
  · by_cases h : j = k
    · subst h; simp [coef, srcVar]; ring
    · rw [ite_eq_right h]; refine sum_eq_zero fun l _ => ?_
      by_cases e : l = j
      · subst e; simp [coef, h]
      · simp [coef, e]
  · simp [coef, srcVar, Matrix.mul_apply]

section law
variable {p} {D ν w s : ℝ} {V : Matrix I n ℂ}

lemma low_src (y : Entry n I) {τ : Type} [Fintype τ] (C : Matrix (n ⊕ n) τ ℂ) (u : Unit) (b : τ) :
    (low (centred p w V y)*C) u b = ∑ l, Src p y l*(coef w V*of fun j b => C (.inr j) b) l b := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [Matrix.mul_apply, low, of_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, sum_const_zero,
    zero_add, centred_src, sum_mul, mul_sum]
  rw [sum_comm]; exact sum_congr rfl fun l _ => sum_congr rfl fun j _ => by ring

/-- The entries of the centred row are measurable. -/
lemma centred_meas (j : n) : Measurable fun y : Entry n I => centred p w V y j := by
  unfold centred
  refine (((Complex.measurable_ofReal.comp (measurable_of_finite (coin p))).comp
    ((measurable_pi_apply j).comp measurable_fst)).const_mul _).add ?_
  exact Finset.measurable_sum _ fun i _ =>
    (Complex.measurable_ofReal.comp ((measurable_pi_apply i).comp measurable_snd)).mul_const _

lemma down_le {τ : Type} [Fintype τ] (C : Matrix (n ⊕ n) τ ℂ) :
    ‖(of fun j b => C (.inr j) b : Matrix n τ ℂ)‖ ≤ ‖C‖ := norm_block_le C Sum.inr_injective injective_id

/-- The second moment of a form is the sum over the sources. -/
lemma low_var (hV : ∀ (τ : Type) [Fintype τ] (X : Matrix n τ ℂ), ‖V*X‖^2 ≤ s*‖X‖^2) (s0 : 0 ≤ s) {τ : Type}
    [Fintype τ] (C : Matrix (n ⊕ n) τ ℂ) : Avg (entryLaw n I p) (fun y => ‖low (centred p w V y)*C‖^2)
    ((w^2*(p*(1-p))+s)*‖C‖^2) := by
  have conj_sum : ∀ (y : Entry n I) (a : n ⊕ I → ℂ), conj (∑ l, Src p y l*a l) = ∑ l, Src p y l*conj (a l) :=
    fun y a => by
    simp [map_sum]
  set X : Matrix n τ ℂ := of fun j b => C (.inr j) b with hX
  set A := coef w V*X with hA
  have e : ∀ y, ‖low (centred p w V y)*C‖^2 = (∑ b, (∑ l, Src p y l*A l b)*∑ l, Src p y l*conj (A l b)).re :=
    fun y => by
    rw [frobenius_sq, Fintype.sum_unique, Complex.re_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [low_src, ← conj_sum, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  have q := fun b => src_mul p (fun l => A l b) fun l => conj (A l b)
  have i := integrable_finsetSum univ fun b _ => (q b).1
  simp only [e]
  refine avg_of i.re ((integral_re i).trans_le ?_)
  rw [integral_finsetSum _ fun b _ => (q b).1]
  simp only [(q _).2]
  have n1 : ∑ b, ∑ l, (srcVar p l : ℂ)*(A l b*conj (A l b)) = ((p*(1-p)*‖((w:ℂ) • X)‖^2+‖V*X‖^2 : ℝ) : ℂ) := by
    have a1 : ∀ j b, A (.inl j) b = ((w:ℂ) • X) j b := fun j b => by simp [hA, coef, Matrix.mul_apply]
    have a2 : ∀ i b, A (.inr i) b = (V*X) i b := fun i b => by simp [hA, coef, Matrix.mul_apply]
    rw [sum_comm, Fintype.sum_sum_type, frobenius_sq, frobenius_sq]
    simp only [a1, a2, srcVar, Sum.elim_inl, Sum.elim_inr, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; simp only [mul_sum, one_mul]
  rw [n1, RCLike.re_to_complex, Complex.ofReal_re, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have x := pow_le_pow_left₀ (norm_nonneg _) (down_le C) 2
  have v := hV τ X
  have p0 : 0 ≤ (p:ℝ)*(1-p) := mul_nonneg p.2.1 (sub_nonneg.2 p.2.2)
  calc _ ≤ p*(1-p)*(w^2*‖X‖^2)+s*‖X‖^2 := by gcongr
    _ = (w^2*(p*(1-p))+s)*‖X‖^2 := by ring
    _ ≤ _ := by gcongr

/-! ### Large forms -/

/-- **The exponential moment of the coins.** The form is a sum of independent centred vectors of length at most l/ν,
so Bernstein's argument in a Hilbert space applies. -/
lemma coin_moment {E l : ℝ} (hν : 0 < ν) (w0 : 0 ≤ w) (hw : w*ν^3 ≤ 1) (hp : p ≤ E*ν^4) (l0 : 0 < l)
    {C : Matrix (n ⊕ n) (n ⊕ n) ℂ} (f : ∀ a, ‖rowAt C a‖ ≤ ν^2*l) (hC : ‖C‖ ≤ l) :
    ∫ b, Real.cosh (ν/l*‖low (fun j => (w*coin p (b j) : ℂ))*C‖) ∂rowLaw n p ≤ Real.exp E := by
  have E0 : 0 ≤ E := nonneg_of_mul_nonneg_left (p.2.1.trans hp) (by positivity)
  let v : n → EuclideanSpace ℂ (n ⊕ n) := fun j => WithLp.toLp 2 (C (.inr j))
  let X : n → (n → Bool) → EuclideanSpace ℂ (n ⊕ n) := fun j b => (ν/l*w*coin p (b j)) • v j
  have hv : ∀ j, ‖v j‖ = ‖rowAt C (.inr j)‖ := fun j => by
    rw [EuclideanSpace.norm_eq, ← rowAt_sq, Real.sqrt_sq (norm_nonneg _)]
  have ev := fun j => measurePreserving_eval (fun _ : n => bernoulliMeasure true false p) j
  have size : ∀ j b, ‖X j b‖^2 = (ν/l*w)^2*‖rowAt C (.inr j)‖^2*coin p (b j)^2 := fun j b => by
    rw [norm_smul, hv, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have sum : ∀ b, ‖∑ j, X j b‖ = ν/l*‖low (fun j => (w*coin p (b j) : ℂ))*C‖ := fun b => by
    refine (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq]
    simp only [frobenius_sq, univ_unique, sum_singleton, mul_sum]
    refine sum_congr rfl fun c _ => ?_
    have e : (∑ j, X j b) c = ((ν/l : ℝ) : ℂ)*(low (fun j => (w*coin p (b j) : ℂ))*C) () c := by
      simp [X, v, low, Matrix.mul_apply, Fintype.sum_sum_type, mul_sum, mul_assoc]
    rw [e, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h := cosh_moment (P := rowLaw n p) (X := X) (iIndepFun_pi (X := fun j b => (ν/l*w*coin p b) • v j) fun _ =>
    (measurable_of_finite _).aemeasurable) (fun j => ?_) univ fun j _ b => ?_
  · simp only [sum] at h
    refine h.trans (Real.exp_le_exp.2 ?_)
    have m : ∀ j, ∫ b, coin p (b j)^2 ∂rowLaw n p = p*(1-p) := fun j =>
      (integral_pull (ev j) (f := fun b => coin p b^2) (measurable_of_finite _).aestronglyMeasurable).trans (coin_sq p)
    simp only [size, integral_const_mul, m]
    have s1 : ∑ j, ‖rowAt C (.inr j)‖^2 ≤ l^2 := by
      refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) hC 2)
      rw [← sum_rowAt, Fintype.sum_sum_type]; exact le_add_of_nonneg_left (by positivity)
    rw [← sum_mul, ← mul_sum]
    calc _ ≤ (ν/l*w)^2*l^2*(p*(1-p)) := by have := mul_nonneg p.2.1 (sub_nonneg.2 p.2.2); gcongr
      _ ≤ (ν/l*w)^2*l^2*(E*ν^4) := mul_le_mul_of_nonneg_left
          ((mul_le_of_le_one_right p.2.1 (sub_le_self _ p.2.1)).trans hp) (by positivity)
      _ = (w*ν^3)^2*E := by field_simp
      _ ≤ _ := mul_le_of_le_one_left E0 (pow_le_one₀ (by positivity) hw)
  · refine (integral_pull (ev j) (f := fun b => (ν/l*w*coin p b) • v j)
      (measurable_of_finite _).aestronglyMeasurable).trans ?_
    rw [integral_smul_const, integral_const_mul, coin_mean, mul_zero, zero_smul]
  · rw [norm_smul, hv, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ ν/l*w*1*(ν^2*l) := by gcongr; exacts [coin_abs p _, f _]
      _ = w*ν^3 := by field_simp
      _ ≤ 1 := hw

/-- The high moment of the noise on fixed coefficients. -/
lemma noise_moment (s0 : 0 ≤ s) (hV : ∀ (τ : Type) [Fintype τ] (X : Matrix n τ ℂ), ‖V*X‖^2 ≤ s*‖X‖^2)
    (C : Matrix (n ⊕ n) (n ⊕ n) ℂ) : Avg (std I) (fun g => (‖low (fun j => ∑ i, (g i:ℂ)*V i j)*C‖^2)^4)
    (momC 4*(s*‖C‖^2)^4) := by
  set X : Matrix n (n ⊕ n) ℂ := of fun j b => C (.inr j) b with hX
  have h := bd_square (fun (b : n ⊕ n) (i : I) => (V*X) i b) 3
  have m0 := momC_nonneg 4
  have x : ‖V*X‖^2 ≤ s*‖C‖^2 := by
    refine (hV _ X).trans ?_
    have := pow_le_pow_left₀ (norm_nonneg _) (down_le C) 2
    gcongr
  refine (avg_of h.integrable ((integral_mono h.integrable h.integrable.abs fun _ => le_abs_self _).trans h.le)).mono
    (fun g => le_of_eq ?_) ?_
  · rw [frobenius_sq, Fintype.sum_unique]
    congr 1
    refine sum_congr rfl fun b _ => ?_
    congr 2
    simp only [Matrix.mul_apply, low, Fintype.sum_sum_type, of_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      zero_mul, sum_const_zero, zero_add, sum_mul, mul_sum, hX]
    rw [sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  · rw [sum_comm, ← frobenius_sq]
    gcongr

/-- A large sum has a large term. -/
lemma split_large {E : Type*} [NormedAddCommGroup E] (a b : E) (T : ℝ) : (if T < ‖a+b‖ then ‖a+b‖^2 else 0) ≤
    4*(if T < 2*‖a‖ then ‖a‖^2 else 0)+4*(if T < 2*‖b‖ then ‖b‖^2 else 0) := by
  have t := norm_add_le a b
  have a0 := norm_nonneg a; have b0 := norm_nonneg b; have c0 := norm_nonneg (a+b)
  have s := (pow_le_pow_left₀ c0 t 2).trans (add_sq_le (a := ‖a‖) (b := ‖b‖))
  split_ifs <;> nlinarith

lemma centred_mem (j : n) : MemLp (fun y => centred p w V y j) 2 (entryLaw n I p) := by
  have h : ∀ l, MemLp (fun y : Entry n I => Src p y l) 2 (entryLaw n I p) := fun l =>
    (memLp_two_iff_integrable_sq (Src_mean p l).1.aestronglyMeasurable).2
      (by simpa only [pow_two] using (Src_int p l l).1)
  simp only [centred_src]
  exact memLp_finsetSum _ fun l _ => (h l).ofReal (K := ℂ) |>.mul_const (coef w V l j)

lemma centred_mean (j : n) : ∫ y, centred p w V y j ∂entryLaw n I p = 0 := by
  have i : ∀ l, Integrable (fun y : Entry n I => (Src p y l : ℂ)*coef w V l j) (entryLaw n I p) :=
    fun l => (Src_mean p l).1.ofReal.mul_const _
  simp only [centred_src]
  rw [integral_finsetSum _ fun l _ => i l]
  exact sum_eq_zero fun l _ => by rw [integral_mul_const, integral_complex_ofReal, (Src_mean p l).2]; simp

section tails
variable {l : ℝ} (hν : 0 < ν) (D2 : 2 ≤ D) (l0 : 0 < l) {C : Matrix (n ⊕ n) (n ⊕ n) ℂ} (hC : ‖C‖ ≤ l)
include hν D2 l0 hC

/-- The large forms of the coins. -/
lemma coin_tail {E : ℝ} (w0 : 0 ≤ w) (hw : w*ν^3 ≤ 1) (hp : p ≤ E*ν^4) (cap : 128*Real.exp E ≤ Real.exp (D/4)*ν^4)
    (f : ∀ a, ‖rowAt C a‖ ≤ ν^2*l) : Avg (rowLaw n p) (fun b => if D/ν*l < 2*‖low (fun j => (w*coin p (b j) : ℂ))*C‖
      then ‖low (fun j => (w*coin p (b j) : ℂ))*C‖^2 else 0) (ν^2*l^2/8) := by
  refine ((avg_of Integrable.of_finite (coin_moment hν w0 hw hp l0 f hC)).const_mul
    (by positivity : 0 ≤ 16*(l/ν)^2*Real.exp (-(D/4)))).mono (fun b => ?_) ?_
  · split_ifs with h
    · generalize ‖low (fun j => (w*coin p (b j) : ℂ))*C‖ = x at *
      obtain ⟨u, rfl⟩ : ∃ u, x = l/ν*u := ⟨ν/l*x, by field_simp⟩
      rw [show ν/l*(l/ν*u) = u by field_simp]
      have hu : D/2 ≤ u := by
        have : l/ν*D < l/ν*(2*u) := by linarith [show D/ν*l = l/ν*D by ring]
        linarith [lt_of_mul_lt_mul_left this (by positivity)]
      have e := Real.quadratic_le_exp_of_nonneg (show 0 ≤ u/2 by linarith)
      have e' : u^2 ≤ 8*Real.exp (u/2) := by linarith
      calc (l/ν*u)^2 = (l/ν)^2*u^2 := mul_pow _ _ _
        _ ≤ (l/ν)^2*(8*Real.exp (u/2)) := by gcongr
        _ ≤ (l/ν)^2*(8*Real.exp (u-D/4)) := by gcongr; linarith
        _ = 8*(l/ν)^2*Real.exp (-(D/4))*Real.exp u := by
          rw [sub_eq_neg_add, Real.exp_add]; ring
        _ ≤ 8*(l/ν)^2*Real.exp (-(D/4))*(2*Real.cosh u) := by
          gcongr; rw [Real.cosh_eq]; linarith [Real.exp_pos (-u)]
        _ = _ := by ring
    · have := Real.cosh_pos (ν/l*‖low (fun j => (w*coin p (b j) : ℂ))*C‖); positivity
  · rw [Real.exp_neg]
    calc _ = 16*(l/ν)^2*(Real.exp E)/Real.exp (D/4) := by ring
      _ ≤ 16*(l/ν)^2*(Real.exp (D/4)*ν^4/128)/Real.exp (D/4) := by gcongr; linarith
      _ = _ := by field_simp; norm_num

/-- The large forms of the noise. -/
lemma noise_tail (s0 : 0 ≤ s) (hs : s*ν ≤ 1) (mom : 16*momC 4 ≤ D)
    (hV : ∀ (τ : Type) [Fintype τ] (X : Matrix n τ ℂ), ‖V*X‖^2 ≤ s*‖X‖^2) :
    Avg (std I) (fun g => if D/ν*l < 2*‖low (fun j => ∑ i, (g i:ℂ)*V i j)*C‖
    then ‖low (fun j => ∑ i, (g i:ℂ)*V i j)*C‖^2 else 0) (ν^2*l^2/8) := by
  have m0 := momC_nonneg 4
  set T := D/ν*l with hT
  have T0 : 0 < T := by positivity
  refine ((noise_moment s0 hV C).const_mul (by positivity : 0 ≤ (2/T)^6)).mono (fun g => ?_) ?_
  · have x0 := norm_nonneg (low (fun j => ∑ i, (g i:ℂ)*V i j)*C)
    generalize ‖low (fun j => ∑ i, (g i:ℂ)*V i j)*C‖ = x at *
    split_ifs with h
    · have : 1 ≤ 2/T*x := by rw [div_mul_eq_mul_div, one_le_div T0]; exact h.le
      calc _ = 1^6*x^2 := by ring
        _ ≤ (2/T*x)^6*x^2 := by gcongr
        _ = _ := by ring
    · positivity
  · have sν : s^4*ν^6 ≤ ν^2 := by
      calc _ = (s*ν)^4*ν^2 := by ring
        _ ≤ 1^4*ν^2 := by gcongr
        _ = _ := by ring
    have d : 512*momC 4 ≤ D^6 := by
      have : (2:ℝ)^5 ≤ D^5 := by gcongr
      calc 512*momC 4 = 2^5*(16*momC 4) := by ring
        _ ≤ D^5*D := by gcongr
        _ = _ := by ring
    calc _ ≤ (2/T)^6*(momC 4*(s*l^2)^4) := by gcongr
      _ = 64*momC 4*(s^4*ν^6)*(l^2/D^6) := by rw [hT]; field_simp; ring
      _ ≤ 64*momC 4*ν^2*(l^2/D^6) := by gcongr
      _ = (512*momC 4)*(ν^2*l^2/8/D^6) := by ring
      _ ≤ D^6*(ν^2*l^2/8/D^6) := by gcongr
      _ = _ := by field_simp
end tails

/-- **The row law for coins and noise.** The bounds are uniform over all noises V of size at most √s. -/
theorem row_law {E : ℝ} (hν : 0 < ν) (D2 : 2 ≤ D) (w0 : 0 ≤ w) (hw : w*ν^3 ≤ 1) (hp : p ≤ E*ν^4) (s0 : 0 ≤ s)
    (hs : s*ν ≤ 1) (ν1 : ν ≤ 1) (E1 : 1 ≤ E) (hE : 4*E ≤ D) (cap : 128*Real.exp E ≤ Real.exp (D/4)*ν^4)
    (mom : 16*momC 4 ≤ D)
    (hV : ∀ (τ : Type) [Fintype τ] (X : Matrix n τ ℂ), ‖V*X‖^2 ≤ s*‖X‖^2) :
    RowLaw (entryLaw n I p) (centred p w V) D ν where
  meas := centred_meas
  sq := centred_mem
  mean := centred_mean
  var τ _ C := by
    refine (low_var hV s0 C).mono (fun _ => le_rfl) (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    have q : (p:ℝ)*(1-p) ≤ E*ν^4 := (mul_le_of_le_one_right p.2.1 (sub_le_self _ p.2.1)).trans hp
    rw [div_pow, le_div_iff₀ (by positivity)]
    calc _ ≤ (w^2*(E*ν^4)+s)*ν^2 := by gcongr
      _ = (w*ν^3)^2*E+s*ν*ν := by ring
      _ ≤ 1^2*E+1*1 := by gcongr
      _ ≤ D^2 := by nlinarith
  tail C l l0 f hC := by
    rcases l0.eq_or_lt with z | l0
    · have : C = 0 := norm_le_zero_iff.1 (by rwa [← z] at hC)
      subst this
      exact (avg_of (integrable_const (0:ℝ)) (by simp; positivity)).mono (fun y => by simp) le_rfl
    have coins := (coin_tail hν D2 l0 hC w0 hw hp cap f).comp
      (measurePreserving_fst (μ := rowLaw n p) (ν := std I))
    have noise := (noise_tail hν D2 l0 hC s0 hs mom hV).comp (measurePreserving_snd (μ := rowLaw n p) (ν := std I))
    refine ((coins.const_mul (by norm_num : (0:ℝ) ≤ 4)).add (noise.const_mul (by norm_num : (0:ℝ) ≤ 4))).mono
      (fun y => ?_) (le_of_eq (by ring))
    have e : low (centred p w V y)*C =
        low (fun j => (w*coin p (y.1 j) : ℂ))*C+low (fun j => ∑ i, (y.2 i:ℂ)*V i j)*C := by
      rw [← Matrix.add_mul]; congr 1; ext u (a | a) <;> simp [low, centred]
    rw [e]; exact split_large _ _ _
end law

/-! ### Product measures along maps of the indices -/

section maps
variable {ι ι' ι'' X : Type*} [Fintype ι] [Fintype ι'] [Fintype ι''] [MeasurableSpace X] (μ : Measure X)
  [IsProbabilityMeasure μ]

/-- Some of the independent coordinates. -/
lemma restrict_law (e : ι' ↪ ι) : MeasurePreserving (fun (x : ι → X) k => x (e k))
    (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
  have ind := (iIndepFun_pi (μ := fun _ : ι => μ) (X := fun _ x => x) fun _ => aemeasurable_id).precomp e.injective
  refine ⟨by fun_prop, ?_⟩
  rw [(iIndepFun_iff_map_fun_eq_pi_map fun k => (measurable_pi_apply (e k)).aemeasurable).1 ind]
  simp only [(measurePreserving_eval (fun _ : ι => μ) _).map_eq]

/-- A matrix of independent coordinates as one family. -/
lemma uncurry_law (e : ι'' ≃ ι × ι') : MeasurePreserving (fun (x : ι → ι' → X) k => x (e k).1 (e k).2)
    (Measure.pi fun _ => Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
  have c : MeasurePreserving (MeasurableEquiv.curry ι ι' X).symm (Measure.pi fun _ => Measure.pi fun _ => μ)
      (Measure.pi fun _ => μ) := ⟨MeasurableEquiv.measurable _, by
    simpa only [Measure.infinitePi_eq_pi] using Measure.infinitePi_map_curry_symm fun (_ : ι) (_ : ι') => μ⟩
  exact (restrict_law μ e.toEmbedding).comp c
end maps

end SparseEdge.MicroLaw.Replace.Decor
