module

public import SparseEdge.Bulk.ScalarSchurWeight
public import SparseEdge.Bulk.Volume

@[expose] public section


/-! # Conditioning on the free columns in the partial Schur decomposition -/

noncomputable section
open MeasureTheory Matrix Polynomial
open scoped ENNReal
namespace SparseEdge.Bulk

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "J" => Unit ⊕ ι
local notation "V" => ι → ℂ
local notation "R" => ι → ι → ℂ

local notation "Test" => Matrix (J) (J) ℂ → ℂ → ℝ≥0∞

private theorem pencilWeight_eq (F : Test) (r c : V) (D : Matrix ι ι ℂ) (z : ℂ)
    (hz : D.charpoly.eval z ≠ 0) :
    pencilWeight F r D c z =
      ENNReal.ofReal (‖deriv (fun w => (marked 0 r c D).charpoly.eval w / D.charpoly.eval w) z‖^2) *
      F (marked ((marked 0 r c D).charpoly.eval z / D.charpoly.eval z) r c D) z := by
  rw [(((marked 0 r c D).charpoly.hasDerivAt z).fun_div (D.charpoly.hasDerivAt z) hz).deriv]
  rfl

private theorem lintegral_marked_entry {F : Test} (hF : Measurable (Function.uncurry F))
    (r c : V) (D : Matrix ι ι ℂ)
    (hc : IsCoprime (marked 0 r c D).charpoly D.charpoly) :
    (∫⁻ a : ℂ, ((marked a r c D).charpoly.roots.map (F (marked a r c D))).sum) =
      ∫⁻ z : ℂ, pencilWeight F r D c z := by
  have hm := continuous_marked (a := fun p : ℂ × ℂ => p.1) (r := fun _ => r)
    (c := fun _ => c) (D := fun _ => D) continuous_fst continuous_const
    continuous_const continuous_const
  have he := lintegral_roots_sub_C_mul D.charpoly_monic.ne_zero hc
    (marked_wronskian_ne_zero r c D) (F := fun p => F (marked p.1 r c D) p.2)
    (hF.comp (hm.measurable.prodMk measurable_snd))
  refine Eq.trans ?_ (he.trans ?_)
  · refine lintegral_congr fun a => ?_
    rw [marked_charpoly a]
  · refine lintegral_congr_ae ?_
    filter_upwards [(finite_setOfPred_isRoot D.charpoly_monic.ne_zero).countable.ae_notMem volume]
      with z hz
    exact (pencilWeight_eq F r c D z hz).symm

private theorem jacobian_eq (F : Test) (b : V × R) (z : ℂ)
    (hz : (Matrix.of b.2).charpoly.eval z ≠ 0) (x : V) :
    ENNReal.ofReal (‖(z • 1 - Matrix.of b.2).det‖ ^ 2) *
      pencilWeight F b.1 (Matrix.of b.2) ((z • 1 - Matrix.of b.2) *ᵥ x) z =
      schurWeight F b z x := by
  unfold schurWeight
  dsimp only
  rw [pencilWeight_eq _ _ _ _ _ hz, marked_ratio_mulVec _ _ _ _ hz,
    ← marked_deriv b.1 x _ z hz, norm_mul, mul_pow, ENNReal.ofReal_mul (sq_nonneg _),
    eval_charpoly, scalar_apply, ← smul_one_eq_diagonal, ← mul_assoc, mul_comm
      (ENNReal.ofReal (‖(z • 1 - Matrix.of b.2).det‖ ^ 2))]

private theorem lintegral_column_subst (A : Matrix ι ι ℂ) (hd : A.det ≠ 0)
    {f g : (V) → ℝ≥0∞} (hf : Measurable f)
    (h : ∀ x, ENNReal.ofReal (‖A.det‖^2) * f (A *ᵥ x) = g x) :
    (∫⁻ x, f x) = ∫⁻ x, g x := by
  refine (lintegral_mulVec_add A 0 hd hf).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun x => by rw [add_zero]; exact h x

omit [Fintype ι] [DecidableEq ι] in
private theorem measurable_slice {f : (V) → ℂ → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) (z : ℂ) : Measurable fun c => f c z :=
  hf.comp (measurable_prodMk_right (y := z))

private theorem det_ne (D : Matrix ι ι ℂ) (z : ℂ) (hz : D.charpoly.eval z ≠ 0) :
    (z • 1 - D).det ≠ 0 := by
  rwa [eval_charpoly, scalar_apply, ← smul_one_eq_diagonal] at hz

private theorem lintegral_marked_column {F : Test} (hF : Measurable (Function.uncurry F))
    (b : V × R) (z : ℂ) (hz : (Matrix.of b.2).charpoly.eval z ≠ 0) :
    (∫⁻ c : V, pencilWeight F b.1 (Matrix.of b.2) c z) =
      ∫⁻ x : V, schurWeight F b z x := by
  exact lintegral_column_subst (z • 1 - Matrix.of b.2) (det_ne _ z hz)
    (f := fun c => pencilWeight F b.1 (Matrix.of b.2) c z) (g := schurWeight F b z)
    (measurable_slice (measurable_pencilWeight hF b.1 (Matrix.of b.2)) z)
    (jacobian_eq F b z hz)

theorem lintegral_schurWeight {F : Test} (hF : Measurable (Function.uncurry F))
    (b : V × R) (hb : ∀ᵐ c : V,
      IsCoprime (marked 0 b.1 c (Matrix.of b.2)).charpoly (Matrix.of b.2).charpoly) :
    (∫⁻ c : V, ∫⁻ a : ℂ, let T := marked a b.1 c (Matrix.of b.2)
                         (T.charpoly.roots.map (F T)).sum) =
      ∫⁻ z : ℂ, ∫⁻ x : V, schurWeight F b z x := by
  refine Eq.trans ?_ ((lintegral_lintegral_swap (μ := volume) (ν := volume)
    (measurable_pencilWeight hF b.1 (Matrix.of b.2)).aemeasurable).trans ?_)
  · exact lintegral_congr_ae (hb.mono fun c hc => lintegral_marked_entry hF _ c _ hc)
  · refine lintegral_congr_ae ?_
    filter_upwards [(finite_setOfPred_isRoot (Matrix.of b.2).charpoly_monic.ne_zero).countable.ae_notMem
      volume] with z hz
    exact lintegral_marked_column hF b z hz

end SparseEdge.Bulk
