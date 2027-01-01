module

public import SparseEdge.Ginibre.Model

@[expose] public section


/-! # Averages over the points of a pencil

For a function F of a matrix and a continuous function φ with compact support let

    average φ F l Q = ∫ φ(w) F(Q - l w) dw.

If F is smooth with bounded derivative, so is its average, and the derivative is the average of the derivative
(`smooth_average`). This makes integrals over w admissible fields for the integration by parts. For Gaussian Q the
mean of an average is the average of the means (`expect_average`), and products of averages are bounded by averages
(`average_pair`). The derivative of ℓ(Q) = ½ log det(Q*Q+1) in the direction X is Re Tr X*A (`log_deriv`). -/

open MeasureTheory Matrix Finset Filter Topology
open scoped Matrix.Norms.Frobenius ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.Ginibre
open Resolvent MicroLaw MicroLaw.Process Eigen

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma pencil_move (Q X : Matrix n n ℂ) (l w : ℂ) (s : ℝ) : pencil (Q+s • X) l w = pencil Q l w+s • X := by
  rw [pencil, pencil]; abel

lemma pencil_points (Q : Matrix n n ℂ) (l : ℂ) : Continuous (pencil Q l) := by unfold pencil; fun_prop

lemma pencil_base (l w : ℂ) : Continuous fun Q : Matrix n n ℂ => pencil Q l w := by unfold pencil; fun_prop

/-- The integral of φ(w) F(Q - l w) over w. -/
def average {𝕜 E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SMul 𝕜 E] (φ : ℂ → 𝕜) (F : Matrix n n ℂ → E)
    (l : ℂ) (Q : Matrix n n ℂ) : E := ∫ w, φ w • F (pencil Q l w)

section
variable {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  [SMulCommClass ℝ 𝕜 E] {φ : ℂ → 𝕜}
  (cφ : Continuous φ) (sφ : HasCompactSupport φ) (l : ℂ)
include cφ

lemma average_section {F : Matrix n n ℂ → E} (cF : Continuous F) (Q : Matrix n n ℂ) :
    Continuous fun w => φ w • F (pencil Q l w) := cφ.smul (cF.comp (pencil_points Q l))

include sφ

lemma average_integrable {F : Matrix n n ℂ → E} (cF : Continuous F) (Q : Matrix n n ℂ) :
    Integrable fun w => φ w • F (pencil Q l w) :=
  (average_section cφ l cF Q).integrable_of_hasCompactSupport sφ.smul_right

lemma average_bound (C : ℝ) : Integrable fun w => ‖φ w‖*C :=
  (cφ.norm.integrable_of_hasCompactSupport sφ.norm).mul_const C

lemma nice_average {F : Matrix n n ℂ → E} (hF : Nice F) : Nice (average φ F l) := by
  obtain ⟨cF, C, hC⟩ := hF
  have b (Q : Matrix n n ℂ) (w : ℂ) : ‖φ w • F (pencil Q l w)‖ ≤ ‖φ w‖*C := by rw [norm_smul]; gcongr; exact hC _
  have : FirstCountableTopology (Matrix n n ℂ) := inferInstanceAs (FirstCountableTopology (n → n → ℂ))
  refine ⟨continuous_of_dominated (fun Q => (average_section cφ l cF Q).aestronglyMeasurable)
    (fun Q => .of_forall (b Q)) (average_bound cφ sφ C)
    (.of_forall fun w => (cF.comp (pencil_base l w)).const_smul _), ∫ w, ‖φ w‖*C, fun Q => ?_⟩
  exact norm_integral_le_of_norm_le (average_bound cφ sφ C) (.of_forall (b Q))

/-- The derivative of an average. The function F need not be bounded. -/
theorem average_deriv {F : Matrix n n ℂ → E} {dF : Matrix n n ℂ → Matrix n n ℂ → E} (cF : Continuous F)
    (sF : ∀ X, Nice fun Q => dF Q X) (dd : ∀ Q X, HasDerivAt (fun s : ℝ => F (Q+s • X)) (dF Q X) 0)
    (Q X : Matrix n n ℂ) :
    HasDerivAt (fun s : ℝ => average φ F l (Q+s • X)) (average φ (fun Q => dF Q X) l Q) 0 := by
  obtain ⟨c, C, hC⟩ := sF X
  have d (w : ℂ) (s : ℝ) : HasDerivAt (fun s : ℝ => φ w • F (pencil (Q+s • X) l w))
      (φ w • dF (pencil (Q+s • X) l w) X) s := by
    have a : HasDerivAt (fun t : ℝ => t-s) 1 s := (hasDerivAt_id s).sub_const s
    have b := HasDerivAt.scomp_of_eq s (dd (pencil (Q+s • X) l w) X) a (by simp)
    have e : (fun t : ℝ => F (pencil (Q+t • X) l w)) = (fun r : ℝ => F (pencil (Q+s • X) l w+r • X)) ∘ fun t => t-s := by
      funext t; simp only [Function.comp, pencil_move, add_assoc, ← add_smul]; congr 3; ring
    have b' : HasDerivAt (fun t : ℝ => F (pencil (Q+t • X) l w)) (dF (pencil (Q+s • X) l w) X) s := by
      rw [e]; simpa using b
    exact b'.const_smul (φ w)
  have := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := (0:ℝ)) (s := Set.univ)
    (F := fun s w => φ w • F (pencil (Q+s • X) l w)) (F' := fun s w => φ w • dF (pencil (Q+s • X) l w) X)
    (bound := fun w => ‖φ w‖*C) univ_mem (.of_forall fun s => (average_section cφ l cF _).aestronglyMeasurable)
    (average_integrable cφ sφ l cF _) (average_section cφ l c _).aestronglyMeasurable
    (.of_forall fun w s _ => by rw [norm_smul]; gcongr; exact hC _) (average_bound cφ sφ C)
    (.of_forall fun w s _ => d w s)).2
  simp only [zero_smul, add_zero] at this
  exact this

/-- **Averages of smooth fields are smooth.** -/
theorem smooth_average {F : Matrix n n ℂ → E} {dF : Matrix n n ℂ → Matrix n n ℂ → E} (hF : Smooth F dF) :
    Smooth (average φ F l) fun Q X => average φ (fun Q => dF Q X) l Q :=
  ⟨nice_average cφ sφ l hF.nice, fun X => nice_average cφ sφ l (hF.slope X),
    average_deriv cφ sφ l hF.nice.1 hF.slope hF.deriv⟩

end

/-! ### Averages of real functions -/

section
variable {χ : ℂ → ℝ} (cχ : Continuous χ) (sχ : HasCompactSupport χ) (l : ℂ)
include cχ sχ

lemma average_nonneg (p : ∀ w, 0 ≤ χ w) {F : Matrix n n ℂ → ℝ} (h : ∀ Q, 0 ≤ F Q) (Q : Matrix n n ℂ) :
    0 ≤ average χ F l Q := integral_nonneg fun w => mul_nonneg (p w) (h _)

/-- A product of two averages. -/
lemma average_pair (p : ∀ w, 0 ≤ χ w) {F G H : Matrix n n ℂ → ℝ} (cF : Continuous F) (cG : Continuous G)
    (cH : Continuous H) (h : ∀ P R, F P*G R ≤ H P+H R) (Q : Matrix n n ℂ) :
    average χ F l Q*average χ G l Q ≤ 2*(∫ w, χ w)*average χ H l Q := by
  have iχ := cχ.integrable_of_hasCompactSupport (μ := volume) sχ
  have iH := average_integrable cχ sχ l cH Q
  have one (w : ℂ) : F (pencil Q l w)*average χ G l Q ≤ (∫ w, χ w)*H (pencil Q l w)+average χ H l Q := by
    unfold average
    rw [← integral_const_mul, ← integral_mul_const, ← integral_add (iχ.mul_const _) iH]
    refine integral_mono ((average_integrable cχ sχ l cG Q).const_mul _) ((iχ.mul_const _).add iH) fun v => ?_
    have := mul_le_mul_of_nonneg_left (h (pencil Q l w) (pencil Q l v)) (p v)
    simp only [smul_eq_mul]; linarith
  have two : average χ F l Q*average χ G l Q = ∫ w, χ w*(F (pencil Q l w)*average χ G l Q) := by
    rw [average, ← integral_mul_const]; simp only [smul_eq_mul, mul_assoc]
  have three : 2*(∫ w, χ w)*average χ H l Q = ∫ w, ((∫ w, χ w)*(χ w • H (pencil Q l w))+χ w*average χ H l Q) := by
    rw [integral_add (iH.const_mul _) (iχ.mul_const _), integral_const_mul, integral_mul_const]
    change _ = _*average χ H l Q+_; ring
  rw [two, three]
  refine integral_mono ?_ ((iH.const_mul _).add (iχ.mul_const _)) fun w => ?_
  · simpa only [smul_eq_mul, mul_assoc] using (average_integrable cχ sχ l cF Q).mul_const (average χ G l Q)
  · have := mul_le_mul_of_nonneg_left (one w) (p w)
    simp only [smul_eq_mul]; linarith

/-- The mean of an average. -/
theorem expect_average {F : Matrix n n ℂ → ℝ} (hF : Nice F) (N : Noise) (ζ : ℂ) (u : ℝ) :
    expect N ζ u (average χ F l) = ∫ w, χ w*expect N (ζ-l*w) u F := by
  obtain ⟨cF, C, hC⟩ := hF
  have c : Continuous fun x : (Coord N n → ℝ) × ℂ => pencil (shifted N ζ u x.1) l x.2 := by
    have := (shifted_continuous N ζ u (n := n)).comp (continuous_fst (Y := ℂ))
    simp only [Function.comp_def] at this
    unfold pencil; fun_prop
  have i : Integrable (Function.uncurry fun (g : Coord N n → ℝ) (w : ℂ) => χ w*F (pencil (shifted N ζ u g) l w))
      ((std (Coord N n)).prod volume) := by
    have b : Integrable (fun x : (Coord N n → ℝ) × ℂ => ‖χ x.2‖*C) ((std (Coord N n)).prod volume) :=
      (average_bound cχ sχ C).comp_snd _
    refine b.mono' ((cχ.comp continuous_snd).mul (cF.comp c)).aestronglyMeasurable (.of_forall fun x => ?_)
    simp only [Function.uncurry, norm_mul]; gcongr; exact hC _
  have swap := integral_integral_swap i
  simp only [expect, average, smul_eq_mul]
  rw [swap]
  simp only [integral_const_mul, shifted_pencil]

/-- A uniform bound for the means at the points of the support gives a bound for the mean of the average. -/
lemma expect_average_le (p : ∀ w, 0 ≤ χ w) {F : Matrix n n ℂ → ℝ} (hF : Nice F) (F0 : ∀ Q, 0 ≤ F Q) (N : Noise) (ζ : ℂ)
    (u : ℝ) {e : ℝ} (h : ∀ w, χ w ≠ 0 → expect N (ζ-l*w) u F ≤ e) :
    expect N ζ u (average χ F l) ≤ (∫ w, χ w)*e := by
  rw [expect_average cχ sχ l hF, ← integral_mul_const]
  refine integral_mono_of_nonneg (.of_forall fun w => mul_nonneg (p w) (integral_nonneg fun _ => F0 _))
    ((cχ.integrable_of_hasCompactSupport sχ).mul_const e) (.of_forall fun w => ?_)
  by_cases c : χ w = 0
  · simp [c]
  · exact mul_le_mul_of_nonneg_left (h w c) (p w)

end

/-! ### The logarithm of the determinant -/

lemma gram_continuous (κ : ℝ) : Continuous (gram κ : Matrix n n ℂ → Matrix n n ℂ) := by unfold Resolvent.gram; fun_prop

lemma log_continuous : Continuous (smoothLog 1 : Matrix n n ℂ → ℝ) :=
  ((Complex.continuous_re.comp (gram_continuous 1).matrix_det).log fun Q => (det_pos one_pos Q).2.ne').div_const 2

/-- The derivative of ½ log det(Q*Q+1). -/
theorem log_deriv (Q X : Matrix n n ℂ) :
    HasDerivAt (fun s : ℝ => smoothLog 1 (Q+s • X)) (Xᴴ*AA Q).trace.re 0 := by
  have h : HasDerivAt (fun s : ℝ => Q+s • X) X 0 :=
    (((hasDerivAt_id (0:ℝ)).smul_const X).const_add Q).congr_deriv (one_smul _ _)
  have s : HasDerivAt (fun s : ℝ => (Q+s • X)ᴴ) Xᴴ 0 :=
    (conjTransposeLinearEquiv n n ℝ ℂ).toLinearMap.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0:ℝ) h
  have g : HasDerivAt (fun s : ℝ => gram 1 (Q+s • X)) (Xᴴ*Q+Qᴴ*X) 0 := by
    refine ((s.mul h).add_const _).congr_deriv ?_
    simp
  have entry (i j : n) : HasDerivAt (fun s : ℝ => gram 1 (Q+s • X) i j) ((Xᴴ*Q+Qᴴ*X) i j) 0 :=
    (entryLinearMap ℝ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0:ℝ) g
  have d := RegularizedPotential.hasDerivAt_det entry (gram_unit one_pos (Q+(0:ℝ) • X))
  have q : Q+(0:ℝ) • X = Q := by simp
  obtain ⟨e, p⟩ := det_pos one_pos Q
  have re := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) d
  refine ((HasDerivAt.log (f := fun s : ℝ => (gram 1 (Q+s • X)).det.re) re
    (by rw [q]; exact p.ne')).div_const 2).congr_deriv ?_
  have c1 : (KK Q*(Qᴴ*X)).trace = conj (Xᴴ*AA Q).trace := by
    rw [starRingEnd_apply, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, AA, conjTranspose_mul,
      KK_star, Matrix.mul_assoc]
  have c2 : (KK Q*(Xᴴ*Q)).trace = (Xᴴ*AA Q).trace := by rw [AA, trace_mul_comm, Matrix.mul_assoc]
  rw [q]
  change ((gram 1 Q).det*(KK Q*(Xᴴ*Q+Qᴴ*X)).trace).re/(gram 1 Q).det.re/2 = _
  rw [Matrix.mul_add, trace_add, c1, c2, e, Complex.re_ofReal_mul, Complex.ofReal_re, mul_div_cancel_left₀ _ p.ne']
  simp

end SparseEdge.Ginibre
