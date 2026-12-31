module

public import SparseEdge.Gauss.Model
public import SparseEdge.Pencil.Flow

@[expose] public section


/-! # Blocks that disappear

If the inverse matrices of one diagonal block of the pencil tend to zero, this block has no influence in the limit:
the mean tends to the mean of the other block (`mean_fill`). For the count of a matrix Q with a large first block,
multiply Q from the right by S = diag(U,1), where U is the inverse of that block. Then QS and S have limits, and the
Gram resolvent of Q is S ((QS)*(QS) + κ² S*S)⁻¹ S*. The mean does not depend on the order of the indices
(`pencilMean_equiv`). -/

open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
open scoped ContDiff
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.Pencil
open Resolvent MicroLaw MicroLaw.Process

variable {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]

/-- The inverse of a convergent family of matrices. -/
lemma tendsto_inv {α : Type*} {l : Filter α} {W : α → Matrix n n ℂ} {W₀ : Matrix n n ℂ} (h : Tendsto W l (𝓝 W₀))
    (h0 : IsUnit W₀.det) : Tendsto (fun x => (W x)⁻¹) l (𝓝 W₀⁻¹) := by
  have d : Tendsto (fun x => (W x).det) l (𝓝 W₀.det) := ((continuous_id.matrix_det).tendsto W₀).comp h
  have a : Tendsto (fun x => (W x).adjugate) l (𝓝 W₀.adjugate) := ((continuous_id.matrix_adjugate).tendsto W₀).comp h
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  exact (d.inv₀ h0.ne_zero).smul a

open scoped Matrix.Norms.Frobenius in
/-- The count is continuous. -/
lemma reg_continuous {κ : ℝ} (hκ : 0 < κ) : Continuous (reg κ : Matrix n n ℂ → ℝ) := (reg_smooth hκ).continuous

/-- The limit of the formula of `reg_fill`. -/
lemma tendsto_form (κ : ℝ) {α : Type*} {l : Filter α} {S W : α → Matrix n n ℂ} {S₀ W₀ : Matrix n n ℂ}
    (hS : Tendsto S l (𝓝 S₀)) (hW : Tendsto W l (𝓝 W₀)) (h0 : IsUnit W₀.det) :
    Tendsto (fun x => κ^2*(S x*(W x)⁻¹*(S x)ᴴ).trace.re) l (𝓝 (κ^2*(S₀*W₀⁻¹*S₀ᴴ).trace.re)) := by
  have t (A : Matrix n n ℂ) : A.trace.re = ∑ i, (A i i).re := by simp [trace]
  have p : Tendsto (fun x => S x*(W x)⁻¹*(S x)ᴴ) l (𝓝 (S₀*W₀⁻¹*S₀ᴴ)) :=
    (hS.mul (tendsto_inv hW h0)).mul (((continuous_id.matrix_conjTranspose).tendsto S₀).comp hS)
  simp only [t]
  refine Tendsto.const_mul _ (tendsto_finsetSum _ fun i _ => ?_)
  exact (Complex.continuous_re.tendsto _).comp (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 p i) i)

/-- The count of a block matrix as the inverse of the first block tends to zero. -/
lemma reg_fill {κ : ℝ} (hκ : 0 < κ) {α : Type*} {l : Filter α} {R U : α → Matrix r r ℂ} {C : α → Matrix n n ℂ}
    {C₀ : Matrix n n ℂ} (hU : ∀ᶠ x in l, R x*U x = 1) (U0 : Tendsto U l (𝓝 0)) (hC : Tendsto C l (𝓝 C₀))
    (Y : Matrix (r ⊕ n) (r ⊕ n) ℂ) :
    Tendsto (fun x => reg κ (fromBlocks (R x) 0 0 (C x)+Y)) l (𝓝 (reg κ (C₀+Y.toBlocks₂₂))) := by
  let S (U : Matrix r r ℂ) : Matrix (r ⊕ n) (r ⊕ n) ℂ := fromBlocks U 0 0 1
  let Q (p : Matrix r r ℂ × Matrix n n ℂ) : Matrix (r ⊕ n) (r ⊕ n) ℂ := fromBlocks 1 0 0 p.2+Y*S p.1
  let W (p : Matrix r r ℂ × Matrix n n ℂ) : Matrix (r ⊕ n) (r ⊕ n) ℂ :=
    (Q p)ᴴ*Q p+((κ^2:ℝ):ℂ) • ((S p.1)ᴴ*S p.1)
  let f (p : Matrix r r ℂ × Matrix n n ℂ) : ℝ := κ^2*(S p.1*(W p)⁻¹*(S p.1)ᴴ).trace.re
  have cS : Continuous fun p : Matrix r r ℂ × Matrix n n ℂ => S p.1 :=
    continuous_fst.matrix_fromBlocks continuous_const continuous_const continuous_const
  have cQ : Continuous Q := (continuous_const.matrix_fromBlocks continuous_const continuous_const continuous_snd).add
    (continuous_const.matrix_mul cS)
  have cW : Continuous W := (cQ.matrix_conjTranspose.matrix_mul cQ).add
    (Continuous.const_smul (cS.matrix_conjTranspose.matrix_mul cS) ((κ^2:ℝ):ℂ))
  have value : ∀ᶠ x in l, reg κ (fromBlocks (R x) 0 0 (C x)+Y) = f (U x, C x) := by
    filter_upwards [hU] with x hx
    have SQ : (fromBlocks (R x) 0 0 (C x)+Y)*S (U x) = Q (U x, C x) := by
      simp only [Q, S, add_mul, fromBlocks_multiply, hx]; simp
    have uS : IsUnit (S (U x)).det := isUnit_det_of_left_inverse (B := fromBlocks (R x) 0 0 1) (by
      simp only [S, fromBlocks_multiply, hx]; simp)
    have WS : W (U x, C x) = (S (U x))ᴴ*gram κ (fromBlocks (R x) 0 0 (C x)+Y)*S (U x) := by
      have g (A S : Matrix (r ⊕ n) (r ⊕ n) ℂ) (c : ℂ) : (A*S)ᴴ*(A*S)+c • (Sᴴ*S) = Sᴴ*(Aᴴ*A+c • 1)*S := by
        simp only [conjTranspose_mul, mul_add, add_mul, Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul, one_mul]
      simp only [W, Resolvent.gram, ← SQ]; exact g _ _ _
    have uS' : IsUnit (S (U x))ᴴ.det := by rw [det_conjTranspose]; exact uS.star
    rw [reg_trace hκ, K]
    simp only [f]
    rw [WS, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.mul_assoc, mul_nonsing_inv _ uS, one_mul, Matrix.mul_assoc,
      nonsing_inv_mul _ uS', mul_one]
  -- the limit
  let X := C₀+Y.toBlocks₂₂
  let Z := Y.toBlocks₁₂
  let W' : Matrix (r ⊕ n) (r ⊕ n) ℂ := fromBlocks (1+Z*K κ X*Zᴴ) (-(Z*K κ X)) (-(K κ X*Zᴴ)) (K κ X)
  have hW : W (0, C₀) = fromBlocks 1 Z Zᴴ (Zᴴ*Z+gram κ X) := by
    have e : Q (0, C₀) = fromBlocks 1 Z 0 X := by
      simp only [Q, S]
      nth_rw 1 [← fromBlocks_toBlocks Y]
      simp [fromBlocks_multiply, fromBlocks_add, X, Z]
    simp only [W, e, S, Resolvent.gram, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_smul, fromBlocks_add]
    simp [add_assoc]
  have WW : W (0, C₀)*W' = 1 := by
    have k : gram κ X*K κ X = 1 := gram_K hκ X
    rw [hW, fromBlocks_multiply, ← fromBlocks_one]
    congr 1
    · simp [Matrix.mul_assoc]
    · simp
    · have : gram κ X*(K κ X*Zᴴ) = Zᴴ := by rw [← Matrix.mul_assoc, k, Matrix.one_mul]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_neg, Matrix.mul_assoc, this]; abel
    · simp only [add_mul, Matrix.mul_neg, k, Matrix.mul_assoc]; abel
  have uW : IsUnit (W (0, C₀)).det := isUnit_det_of_right_inverse WW
  have lim : f (0, C₀) = reg κ X := by
    rw [reg_trace hκ]
    simp only [f]
    rw [inv_eq_right_inv WW]
    simp [S, W', fromBlocks_multiply, fromBlocks_conjTranspose, trace]
  have cf : Tendsto f (𝓝 (0, C₀)) (𝓝 (f (0, C₀))) := tendsto_form κ (cS.tendsto _) (cW.tendsto _) uW
  rw [lim] at cf
  have := cf.comp (U0.prodMk_nhds hC)
  exact this.congr' (value.mono fun x hx => hx.symm)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : Noise} {κ : ι → ℝ} (hκ : ∀ q, 0 < κ q) {F : (ι → ℝ) → ℝ}
  (hF : Continuous F)

section
include hκ hF

/-- The test is a continuous function of the noise. -/
lemma test_continuous (T : ℝ) (Δ : ι → Matrix n n ℂ) :
    Continuous fun g : n × n × Fin N.c → ℝ => F fun q => reg (κ q) (Δ q+√T • N.mat g) := by
  have cm : Continuous fun g : n × n × Fin N.c → ℝ => N.mat g := by simp only [mat_sum]; fun_prop
  exact hF.comp (continuous_pi fun q => (reg_continuous (hκ q)).comp
    (continuous_const.add (Continuous.const_smul cm √T)))

/-- **A block whose inverse tends to zero disappears.** -/
theorem mean_fill (hs : HasCompactSupport F) (T : ℝ) {l : Filter ℝ} [l.IsCountablyGenerated]
    {R U : ℝ → ι → Matrix r r ℂ} {C : ℝ → ι → Matrix n n ℂ} {C₀ : ι → Matrix n n ℂ}
    (hU : ∀ᶠ x in l, ∀ q, R x q*U x q = 1) (U0 : ∀ q, Tendsto (fun x => U x q) l (𝓝 0))
    (hC : ∀ q, Tendsto (fun x => C x q) l (𝓝 (C₀ q))) :
    Tendsto (fun x => pencilMean N κ F T fun q => fromBlocks (R x q) 0 0 (C x q)) l
      (𝓝 (pencilMean N κ F T C₀)) := by
  obtain ⟨A, hA⟩ := hF.bounded_above_of_compact_support hs
  have mp := measurePreserving_fst.comp (parts_preserving (n := n) (m := r) N)
  have limit : pencilMean N κ F T C₀ = ∫ g, F (fun q => reg (κ q) (C₀ q+(√T • N.mat g).toBlocks₂₂))
      ∂(std ((r ⊕ n) × (r ⊕ n) × Fin N.c)) := by
    rw [pencilMean, ← mp.map_eq, integral_map mp.measurable.aemeasurable
      (test_continuous hκ hF T C₀).aestronglyMeasurable]
    rfl
  rw [limit]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => A)
    (.of_forall fun x => (test_continuous hκ hF T _).aestronglyMeasurable)
    (.of_forall fun x => .of_forall fun g => hA _)
    (integrable_const _) (.of_forall fun g => ?_)
  exact (hF.tendsto _).comp (tendsto_pi_nhds.2 fun q => reg_fill (hκ q) (hU.mono fun x hx => hx q) (U0 q) (hC q) _)

/-- The mean does not depend on the order of the indices. -/
lemma pencilMean_equiv (e : r ≃ n) (T : ℝ) (Δ : ι → Matrix n n ℂ) :
    pencilMean N κ F T (fun q => (Δ q).submatrix e e) = pencilMean N κ F T Δ := by
  let d := Equiv.prodCongr e (Equiv.prodCongr e (Equiv.refl (Fin N.c)))
  have hp := (measurePreserving_piCongrLeft (fun _ : n × n × Fin N.c => gaussianReal 0 1) d).symm
  unfold pencilMean std
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable (test_continuous hκ hF T _).aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun g => ?_)
  have eq (q : ι) : (Δ q).submatrix e e+√T • N.mat (fun i => g (d i)) = (Δ q+√T • N.mat g).submatrix e e := by
    ext i j; simp [Noise.mat, d]
  change F (fun q => reg (κ q) ((Δ q).submatrix e e+√T • N.mat (fun i => g (d i)))) = _
  simp_rw [eq, reg_submatrix]

end

end SparseEdge.Pencil
