module

public import SparseEdge.Bulk.OverlapMarked
public import SparseEdge.Bulk.Ordering
public import SparseEdge.Bulk.GaussianLaw
public import Mathlib.Probability.Kernel.CompProdEqIff

@[expose] public section


/-! # The conditional law of a diagonal overlap

P. Bourgade and G. Dubach, *The distribution of overlaps between eigenvectors
of Ginibre matrices*, arXiv 1801.01219v2, Theorem 2.2. Given all eigenvalues
z of a complex Ginibre matrix with entries of variance one, the diagonal
overlap at zᵢ has the law of ∏_{j≠i} (1+|gⱼ|²/|zᵢ-zⱼ|²) with independent
standard circular gⱼ. `labelled_law` is this statement for every nonnegative
test of the labelled eigenvalues and one overlap. `disintegration` is the
form with a conditional kernel.

The proof is theirs. The Schur form reduces the overlap to the triangular
matrix, and every eigenvalue contributes one independent factor. They remove
the last eigenvalue of the triangular matrix. `Overlap.inner` removes the one
next to the marked eigenvalue, since the Schur step in `OverlapSchur.lean`
works from that side. The factors are the same. Nothing is claimed about the
joint law of two overlaps. -/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal Real
namespace SparseEdge.Bulk.Overlap
open Assembly Eigen EdgeCanonical MicroLaw

/-- A symmetric selection of all points is the sum over their labellings. -/
lemma orderedSum_perm (k : ℕ) (f : (Fin k → ℂ) → ℝ≥0∞) (z : Fin k → ℂ) :
    orderedSum k f (fun _ => 1) (univ.val.map z) = ∑ σ : Equiv.Perm (Fin k), f (z ∘ σ) := by
  induction k with
  | zero =>
    rw [Fintype.sum_unique]
    simp only [orderedSum, univ_eq_empty, empty_val, Multiset.map_zero, Multiset.prod_zero, mul_one]
    exact congrArg f (Subsingleton.elim _ _)
  | succ k ih =>
    rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type]
    simp only [orderedSum, markedSum, Multiset.map_map, sum_map_val]
    refine sum_congr rfl fun p _ => ?_
    have e : univ.val.map z = z p ::ₘ univ.val.map (fun j : Fin k => z (Equiv.swap 0 p j.succ)) := by
      have h : univ.val.map z = univ.val.map (z ∘ Equiv.swap 0 p) := by
        rw [← Multiset.map_map]
        congr 1
        exact (congrArg Finset.val (Finset.map_univ_equiv (Equiv.swap 0 p))).symm
      rw [h, Fin.univ_succ, Finset.cons_val, map_val, Multiset.map_cons, Multiset.map_map]
      simp only [Function.comp_apply, Equiv.swap_apply_left]
      rfl
    simp only [Function.comp_apply]
    rw [e, Multiset.erase_cons_head, ih]
    refine sum_congr rfl fun σ _ => congrArg f (funext fun j => ?_)
    cases j using Fin.cases <;> simp

lemma gauss_perm {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    MeasurePreserving (fun g : Fin m → ℂ => g ∘ σ) (gaussVec (Fin m)) (gaussVec (Fin m)) :=
  measurePreserving_arrowCongr' (fun _ => circular) (fun _ => circular) σ.symm (MeasurableEquiv.refl ℂ)
    fun _ => MeasurePreserving.id _

lemma ensemble_perm {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    MeasurePreserving (fun g : Fin m → ℂ => g ∘ σ) (ensemble m) (ensemble m) := by
  have mp : MeasurePreserving (fun g : Fin m → ℂ => g ∘ σ) volume volume :=
    volume_preserving_arrowCongr' σ.symm (MeasurableEquiv.refl ℂ) (MeasurePreserving.id volume)
  refine ⟨mp.measurable, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply mp.measurable hs, ensemble, withDensity_apply _ hs,
    withDensity_apply _ (mp.measurable hs), ← mp.setLIntegral_comp_preimage hs
      (continuous_ensembleDensity m).measurable.ennreal_ofReal]
  simp only [ensembleDensity, corr_perm]

lemma measurable_product {m : ℕ} (i : Fin m) :
    Measurable fun p : (Fin m → ℂ) × (Fin m → ℂ) => EdgePositive.product p.1 i p.2 := by
  unfold EdgePositive.product; fun_prop

lemma measurable_factors_joint {n : ℕ} :
    Measurable fun p : ℂ × (Fin n → ℂ) × (Fin n → ℂ) => factors p.1 p.2.1 p.2.2 := by
  unfold factors; fun_prop

lemma product_perm {m : ℕ} (w g : Fin m → ℂ) (i j : Fin m) (τ : Equiv.Perm (Fin m)) (h : τ j = i) :
    EdgePositive.product (w ∘ τ) j (g ∘ τ) = EdgePositive.product w i g := by
  simp only [EdgePositive.product, Function.comp_apply, h]
  exact Equiv.prod_comp τ fun k => 1 + (‖w k - w i‖^2)⁻¹ * ‖g k‖^2

lemma factors_perm {n : ℕ} (u : ℂ) (w g : Fin n → ℂ) (τ : Equiv.Perm (Fin n)) :
    factors u (w ∘ τ) (g ∘ τ) = factors u w g :=
  Equiv.prod_comp τ fun k => 1 + (‖w k - u‖^2)⁻¹ * ‖g k‖^2

/-- The coordinate at the point itself integrates out. -/
lemma lintegral_product {n : ℕ} (u : ℂ) (w : Fin n → ℂ) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    (∫⁻ g, φ (EdgePositive.product (Fin.cons u w) 0 g) ∂gaussVec (Fin (n+1))) =
      ∫⁻ g, φ (factors u w g) ∂gaussVec (Fin n) := by
  have mp := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => circular) 0
  have hf : Measurable fun g : Fin n → ℂ => φ (factors u w g) :=
    hφ.comp (by unfold factors; fun_prop)
  have e := mp.lintegral_comp (hf.comp measurable_snd)
  rw [lintegral_prod _ (hf.comp measurable_snd).aemeasurable] at e
  simp only [Function.comp_apply, lintegral_const, measure_univ, mul_one] at e
  rw [← e]
  refine lintegral_congr fun g => congrArg φ ?_
  simp only [EdgePositive.product, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, sub_self,
    norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, _root_.inv_zero, zero_mul,
    add_zero, one_mul]
  rfl

private lemma label_sum (n : ℕ) (F : (Fin (n+1) → ℂ) × ℝ → ℝ≥0∞) (o : ℂ → ℝ) (z : Fin (n+1) → ℂ) :
    (∑ σ : Equiv.Perm (Fin (n+1)), F (z ∘ σ,o (z (σ 0)))) =
      ((ensemblePoints (n+1) z).map fun x => orderedSum n (fun w => F (Fin.cons x w,o x))
        (fun _ => 1) ((ensemblePoints (n+1) z).erase x)).sum :=
  (orderedSum_perm (n+1) (fun w => F (w,o (w 0))) z).symm

private lemma measurable_labelled {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {F : (Fin m → ℂ) × ℝ → ℝ≥0∞}
    (hF : Measurable F) {o : Ω × ℂ → ℝ} (ho : Measurable o) {r : Ω → Fin m → ℂ} (hr : Measurable r)
    (σ : Equiv.Perm (Fin m)) (i : Fin m) : Measurable fun x => F (r x ∘ σ,o (x,r x (σ i))) :=
  hF.comp (((gauss_perm σ).measurable.comp hr).prodMk
    (ho.comp (measurable_id.prodMk ((measurable_pi_apply (σ i)).comp hr))))

private lemma measurable_consed (n : ℕ) :
    Measurable fun p : ℂ × (Fin n → ℂ) => (Fin.cons p.1 p.2 : Fin (n+1) → ℂ) := by
  refine measurable_pi_iff.mpr fun i => ?_
  cases i using Fin.cases <;> simp <;> fun_prop

private lemma relabel_sum {n : ℕ} {H : (Fin n → ℂ) → (Fin n → ℂ) → ℝ≥0∞}
    (mH : Measurable (Function.uncurry H)) :
    (∫⁻ w, ∫⁻ g, ∑ σ : Equiv.Perm (Fin n), H (w ∘ σ) (g ∘ σ) ∂gaussVec (Fin n) ∂ensemble n) =
      (n.factorial : ℝ≥0∞) * ∫⁻ w, ∫⁻ g, H w g ∂gaussVec (Fin n) ∂ensemble n := by
  have mh : Measurable fun w => ∫⁻ g, H w g ∂gaussVec (Fin n) := mH.lintegral_prod_right'
  have ms (σ : Equiv.Perm (Fin n)) (w : Fin n → ℂ) : Measurable (H (w ∘ σ)) :=
    mH.comp measurable_prodMk_left
  calc
    _ = ∫⁻ w, ∑ σ : Equiv.Perm (Fin n), ∫⁻ g, H (w ∘ σ) g ∂gaussVec (Fin n) ∂ensemble n := by
      refine lintegral_congr fun w => ?_
      rw [lintegral_finsetSum (f := fun (σ : Equiv.Perm (Fin n)) (g : Fin n → ℂ) => H (w ∘ σ) (g ∘ σ)) _
        fun σ _ => (ms σ w).comp (gauss_perm σ).measurable]
      exact sum_congr rfl fun σ _ => (gauss_perm σ).lintegral_comp (ms σ w)
    _ = ∑ σ : Equiv.Perm (Fin n), ∫⁻ w, ∫⁻ g, H w g ∂gaussVec (Fin n) ∂ensemble n := by
      rw [lintegral_finsetSum (f := fun (σ : Equiv.Perm (Fin n)) (w : Fin n → ℂ) =>
        ∫⁻ g, H (w ∘ σ) g ∂gaussVec (Fin n)) _ fun σ _ => mh.comp (ensemble_perm σ).measurable]
      exact sum_congr rfl fun σ _ => (ensemble_perm σ).lintegral_comp mh
    _ = _ := by
      rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- Every labelling of the remaining points contributes equally. -/
private lemma inner_perm (n : ℕ) {F : (Fin (n+1) → ℂ) × ℝ → ℝ≥0∞} (hF : Measurable F) (u : ℂ) :
    (∫⁻ w, ∫⁻ g, (∏ i, distances u (w i)) *
        orderedSum n (fun v => F (Fin.cons u v,factors u w g)) (fun _ => 1) (ensemblePoints n w)
        ∂gaussVec (Fin n) ∂ensemble n) =
      (n.factorial : ℝ≥0∞) * ∫⁻ w, (∏ i, distances u (w i)) *
        ∫⁻ g, F (Fin.cons u w,EdgePositive.product (Fin.cons u w) 0 g) ∂gaussVec (Fin (n+1))
          ∂ensemble n := by
  let H (w g : Fin n → ℂ) := (∏ i, distances u (w i)) * F (Fin.cons u w,factors u w g)
  have mH : Measurable (Function.uncurry H) := by
    have a : Measurable fun p : (Fin n → ℂ) × (Fin n → ℂ) => ∏ i, distances u (p.1 i) := by
      unfold distances; fun_prop
    have b : Measurable fun p : (Fin n → ℂ) × (Fin n → ℂ) => (Fin.cons u p.1 : Fin (n+1) → ℂ) :=
      (measurable_consed n).comp (measurable_const.prodMk measurable_fst)
    have c : Measurable fun p : (Fin n → ℂ) × (Fin n → ℂ) => factors u p.1 p.2 := by
      unfold factors; fun_prop
    exact a.mul (hF.comp (b.prodMk c))
  have e (w g : Fin n → ℂ) : (∏ i, distances u (w i)) *
      orderedSum n (fun v => F (Fin.cons u v,factors u w g)) (fun _ => 1) (ensemblePoints n w) =
      ∑ σ : Equiv.Perm (Fin n), H (w ∘ σ) (g ∘ σ) := by
    rw [ensemblePoints, orderedSum_perm, mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    simp only [H, factors_perm]
    rw [← Equiv.prod_comp σ fun i => distances u (w i)]
    rfl
  simp_rw [e]
  rw [relabel_sum mH]
  congr 1
  refine lintegral_congr fun w => ?_
  rw [lintegral_product u w (φ := fun t => F (Fin.cons u w,t)) (hF.comp measurable_prodMk_left)]
  exact lintegral_const_mul _ (hF.comp (measurable_const.prodMk
    (show Measurable fun g => factors u w g by unfold factors; fun_prop)))

private lemma law_zero (n : ℕ) {F : (Fin (n+1) → ℂ) × ℝ → ℝ≥0∞} (hF : Measurable F)
    (z : Square (n+1) → Fin (n+1) → ℂ) (hr : ∀ A, ensemblePoints (n+1) (z A) = eigenvalues A) :
    (∫⁻ G, ∑ σ : Equiv.Perm (Fin (n+1)), F (z (Matrix.of G) ∘ σ,
        (overlap (Matrix.of G) 1 (z (Matrix.of G) (σ 0)) (z (Matrix.of G) (σ 0))).re)
        ∂gaussMat (Fin (n+1)) (Fin (n+1))) =
      ((n+1).factorial : ℝ≥0∞) *
        ∫⁻ w, ∫⁻ g, F (w,EdgePositive.product w 0 g) ∂gaussVec (Fin (n+1)) ∂ensemble (n+1) := by
  let Ψ (p : ℂ × ℝ) := orderedSum n (fun w => F (Fin.cons p.1 w,p.2)) (fun _ => 1)
  have mc := measurable_consed n
  have hΨ : SpectralTest Ψ := spectral_orderedSum n
    (G := fun (p : ℂ × ℝ) w => F (Fin.cons p.1 w,p.2)) (h := fun _ _ => 1)
    (hF.comp ((mc.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd))
    measurable_const
  have step (G : Fin (n+1) → Fin (n+1) → ℂ) :
      (∑ σ : Equiv.Perm (Fin (n+1)), F (z (Matrix.of G) ∘ σ,
        (overlap (Matrix.of G) 1 (z (Matrix.of G) (σ 0)) (z (Matrix.of G) (σ 0))).re)) =
      ((eigenvalues (Matrix.of G)).map fun z =>
        Ψ (z,(overlap (Matrix.of G) 1 z z).re) ((eigenvalues (Matrix.of G)).erase z)).sum := by
    rw [← hr]
    exact label_sum n F (fun x => (overlap (Matrix.of G) 1 x x).re) _
  simp_rw [step]
  rw [marked_law n hΨ]
  have inner := inner_perm n hF
  change (∫⁻ u : ℂ, _ * ∫⁻ w, ∫⁻ g, (∏ i, distances u (w i)) * orderedSum n
    (fun v => F (Fin.cons u v,factors u w g)) (fun _ => 1) (ensemblePoints n w)
      ∂gaussVec (Fin n) ∂ensemble n) = _
  simp_rw [inner, mul_left_comm _ (n.factorial : ℝ≥0∞)]
  rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _), ← ensemble_succ n
    (F := fun w => ∫⁻ g, F (w,EdgePositive.product w 0 g) ∂gaussVec (Fin (n+1)))
    (hF.comp (measurable_fst.prodMk (measurable_product 0))).lintegral_prod_right',
    ← mul_assoc, Nat.factorial_succ, Nat.cast_mul, mul_comm (n.factorial : ℝ≥0∞)]

/-- Bourgade–Dubach, Theorem 2.2, with uniform random labels. -/
theorem labelled_law (m : ℕ) (i : Fin m) {F : (Fin m → ℂ) × ℝ → ℝ≥0∞} (hF : Measurable F)
    (z : Square m → Fin m → ℂ) (hz : Measurable z) (hr : ∀ A, ensemblePoints m (z A) = eigenvalues A) :
    (∫⁻ G, ∑ σ : Equiv.Perm (Fin m), F (z (Matrix.of G) ∘ σ,
        (overlap (Matrix.of G) 1 (z (Matrix.of G) (σ i)) (z (Matrix.of G) (σ i))).re)
        ∂gaussMat (Fin m) (Fin m)) =
      (m.factorial : ℝ≥0∞) * ∫⁻ w, ∫⁻ g, F (w,EdgePositive.product w i g) ∂gaussVec (Fin m) ∂ensemble m := by
  obtain _ | n := m
  · exact i.elim0
  let τ := Equiv.swap 0 i
  have t (w : Fin (n+1) → ℂ) : (w ∘ τ) ∘ τ = w := by ext j; simp [τ]
  have mτ : Measurable fun w : Fin (n+1) → ℂ => w ∘ τ := (ensemble_perm τ).measurable
  have h := law_zero n (F := fun p => F (p.1 ∘ τ,p.2)) (hF.comp ((mτ.comp measurable_fst).prodMk
    measurable_snd)) z hr
  have mp : Measurable fun p : (Fin (n+1) → ℂ) × (Fin (n+1) → ℂ) =>
      F (p.1,EdgePositive.product p.1 i p.2) := hF.comp (measurable_fst.prodMk (measurable_product i))
  convert h using 1
  · refine lintegral_congr fun G => ?_
    rw [← Equiv.sum_comp (Equiv.mulRight τ)]
    refine sum_congr rfl fun σ _ => ?_
    have a : (Equiv.mulRight τ σ) i = σ 0 := by simp [τ]
    rw [a]
    rfl
  congr 1
  rw [← (ensemble_perm τ).lintegral_comp mp.lintegral_prod_right']
  refine lintegral_congr fun w => ?_
  rw [← (gauss_perm τ).lintegral_comp (f := fun g => F (w ∘ τ,EdgePositive.product (w ∘ τ) i g))
    (mp.comp measurable_prodMk_left)]
  refine lintegral_congr fun g => ?_
  dsimp only
  rw [product_perm w g 0 i τ (by simp [τ])]

section kernels
variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

/-- Image of a kernel under a map that also depends on the parameter. -/
def push (κ : Kernel α β) [IsMarkovKernel κ] {f : α × β → γ} (hf : Measurable f) : Kernel α γ where
  toFun a := (κ a).map fun b => f (a,b)
  measurable' := Measure.measurable_of_measurable_coe _ fun s hs => by
    have e (a : α) : ((κ a).map fun b => f (a,b)) s = κ a (Prod.mk a ⁻¹' (f ⁻¹' s)) :=
      Measure.map_apply (hf.comp measurable_prodMk_left) hs
    simp only [e]
    exact Kernel.measurable_kernel_prodMk_left (hf hs)

lemma push_apply (κ : Kernel α β) [IsMarkovKernel κ] {f : α × β → γ} (hf : Measurable f) (a : α) :
    push κ hf a = (κ a).map fun b => f (a,b) := rfl

instance (κ : Kernel α β) [IsMarkovKernel κ] {f : α × β → γ} (hf : Measurable f) :
    IsMarkovKernel (push κ hf) :=
  ⟨fun _ => ⟨(Measure.map_apply (hf.comp measurable_prodMk_left) .univ).trans measure_univ⟩⟩

lemma compProd_push (μ : Measure α) [IsProbabilityMeasure μ] (κ : Kernel α β) [IsMarkovKernel κ]
    {f : α × β → γ} (hf : Measurable f) {F : α × γ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂(μ ⊗ₘ push κ hf)) = ∫⁻ p, F (p.1,f p) ∂(μ ⊗ₘ κ) := by
  rw [Measure.lintegral_compProd hF, Measure.lintegral_compProd (f := fun p => F (p.1,f p))
    (hF.comp (measurable_fst.prodMk hf))]
  exact lintegral_congr fun _ => lintegral_map (hF.comp measurable_prodMk_left)
    (hf.comp measurable_prodMk_left)
end kernels

lemma neg_noise (m : ℕ) : MeasurePreserving (fun (g : Index m → ℝ) i j => complexNoise.mat (-g) i j)
    (law m) (gaussMat (Fin m) (Fin m)) :=
  (measurePreserving_complexNoise_mat (Fin m) (Fin m)).comp
    (measurePreserving_pi (fun _ : Index m => gaussianReal 0 1) (fun _ => gaussianReal 0 1)
      (f := fun _ x => -x) fun _ => ⟨by fun_prop, by rw [gaussianReal_map_neg, neg_zero]⟩)

/-- The measurable eigenvalue array with labels in Fin m. -/
def roots {m : ℕ} (A : Square m) (j : Fin m) : ℂ := rootArray A (Fin.cast (Fintype.card_fin m).symm j)

lemma measurable_roots {m : ℕ} : Measurable (roots (m := m)) :=
  measurable_pi_iff.mpr fun _ => measurable_rootArray _

lemma roots_points {m : ℕ} (A : Square m) : ensemblePoints m (roots A) = eigenvalues A := by
  rw [← rootArray_map A]
  change univ.val.map (rootArray A ∘ finCongr (Fintype.card_fin m).symm) = _
  rw [← Multiset.map_map]
  congr 1
  exact congrArg Finset.val (Finset.map_univ_equiv (finCongr (Fintype.card_fin m).symm))

/-- Eigenvalues in uniform random order, together with the noise. -/
def joint (m : ℕ) : Measure ((Fin m → ℂ) × (Index m → ℝ)) :=
  (m.factorial : ℝ≥0∞)⁻¹ • ∑ σ : Equiv.Perm (Fin m),
    (law m).map fun g => (roots (complexNoise.mat (-g)) ∘ σ,g)

lemma measurable_label {m : ℕ} (σ : Equiv.Perm (Fin m)) : Measurable fun g : Index m → ℝ =>
    (roots (complexNoise.mat (-g)) ∘ σ,g) :=
  ((ensemble_perm σ).measurable.comp (measurable_roots.comp (neg_noise m).measurable)).prodMk
    measurable_id

lemma lintegral_joint (m : ℕ) {F : (Fin m → ℂ) × (Index m → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂joint m) = (m.factorial : ℝ≥0∞)⁻¹ * ∫⁻ g, ∑ σ : Equiv.Perm (Fin m),
      F (roots (complexNoise.mat (-g)) ∘ σ,g) ∂law m := by
  rw [joint, lintegral_smul_measure, lintegral_finsetSum_measure,
    lintegral_finsetSum (f := fun (σ : Equiv.Perm (Fin m)) (g : Index m → ℝ) => F (roots (complexNoise.mat (-g)) ∘ σ,g)) _
      fun σ _ => hF.comp (measurable_label σ), smul_eq_mul]
  congr 1
  exact sum_congr rfl fun σ _ => lintegral_map hF (measurable_label σ)

lemma factorial_cancel (m : ℕ) (x : ℝ≥0∞) : (m.factorial : ℝ≥0∞)⁻¹ * ((m.factorial : ℝ≥0∞) * x) = x := by
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast m.factorial_ne_zero)
    (ENNReal.natCast_ne_top _), one_mul]

lemma joint_snd (m : ℕ) : (joint m).snd = law m := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [Measure.snd, lintegral_map hf measurable_snd, lintegral_joint m (F := fun p => f p.2) (hf.comp measurable_snd)]
  simp only [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [lintegral_const_mul _ hf, factorial_cancel]

instance (m : ℕ) : IsProbabilityMeasure (joint m) :=
  ⟨by rw [← Measure.snd_univ, joint_snd, measure_univ]⟩

lemma measurable_diag {m : ℕ} (hm : 0 < m) (i : Fin m) :
    Measurable fun p : (Fin m → ℂ) × (Index m → ℝ) => EdgeLists.diag p.1 p.2 i := by
  have e : (fun p : (Fin m → ℂ) × (Index m → ℝ) => EdgeLists.diag p.1 p.2 i) =
      (fun p : Square m × ℂ => (overlap p.1 1 p.2 p.2).re) ∘
        fun p : (Fin m → ℂ) × (Index m → ℝ) => (complexNoise.mat (-p.2),p.1 i) :=
    funext fun p => diag_unscaled hm p.1 p.2 i
  rw [e]
  exact measurable_overlap.comp (((neg_noise m).measurable.comp measurable_snd).prodMk
    ((measurable_pi_apply i).comp measurable_fst))

lemma joint_diag {m : ℕ} (hm : 0 < m) (i : Fin m) {F : (Fin m → ℂ) × ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F (p.1,EdgeLists.diag p.1 p.2 i) ∂joint m) =
      ∫⁻ w, ∫⁻ g, F (w,EdgePositive.product w i g) ∂gaussVec (Fin m) ∂ensemble m := by
  rw [lintegral_joint m (F := fun p => F (p.1,EdgeLists.diag p.1 p.2 i))
    (hF.comp (measurable_fst.prodMk (measurable_diag hm i)))]
  simp_rw [diag_unscaled hm]
  have h := labelled_law m i hF roots measurable_roots roots_points
  have ms (σ : Equiv.Perm (Fin m)) := measurable_labelled hF measurable_overlap
    (measurable_roots (m := m)) σ i
  have c := (neg_noise m).lintegral_comp (Finset.measurable_sum univ fun σ _ => ms σ)
  exact (congrArg _ (c.trans h)).trans (factorial_cancel m _)

lemma joint_fst {m : ℕ} (hm : 0 < m) : (joint m).fst = ensemble m := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [Measure.fst, lintegral_map hf measurable_fst]
  simpa using joint_diag hm ⟨0,hm⟩ (F := fun p => f p.1) (hf.comp measurable_fst)

lemma joint_support (m : ℕ) : ∀ᵐ p ∂joint m,
    eigenvalues (complexNoise.mat (-p.2)) = ensemblePoints m p.1 := by
  have ms : MeasurableSet {p : (Fin m → ℂ) × (Index m → ℝ) |
      ∃ σ : Equiv.Perm (Fin m), p.1 = roots (complexNoise.mat (-p.2)) ∘ σ} := by
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun σ => measurableSet_eq_fun measurable_fst
      (measurable_fst.comp ((measurable_label σ).comp measurable_snd))
  have h : ∀ᵐ p ∂joint m, ∃ σ : Equiv.Perm (Fin m), p.1 = roots (complexNoise.mat (-p.2)) ∘ σ := by
    refine Measure.ae_smul_measure ?_ _
    rw [← Measure.sum_fintype, Measure.ae_sum_iff]
    exact fun σ => (ae_map_iff (measurable_label σ).aemeasurable ms).mpr (.of_forall fun g => ⟨σ,rfl⟩)
  filter_upwards [h] with p ⟨σ,hp⟩
  rw [hp, ← roots_points, ensemblePoints, ensemblePoints, ← Multiset.map_map]
  congr 1
  exact (congrArg Finset.val (Finset.map_univ_equiv σ)).symm

/-- Bourgade–Dubach, Theorem 2.2, disintegrated over the labelled eigenvalues. -/
theorem disintegration (m : ℕ) (hm : 0 < m) : EdgeLists.Disintegration m := by
  let κ := (joint m).condKernel
  have e : ensemble m ⊗ₘ κ = joint m := by
    rw [← joint_fst hm]; exact (joint m).disintegrate κ
  refine ⟨fun z => ⟨κ z,inferInstance⟩,κ.measurable,?_,?_,?_⟩
  · exact (joint_snd m).symm.trans ((congrArg Measure.snd e.symm).trans (Measure.snd_compProd _ _))
  · exact Measure.ae_ae_of_ae_compProd (e ▸ joint_support m)
  rw [ae_all_iff]
  intro i
  have h : ensemble m ⊗ₘ push κ (measurable_diag hm i) =
      ensemble m ⊗ₘ push (Kernel.const _ (gaussVec (Fin m))) (measurable_product i) := by
    refine Measure.ext_of_lintegral _ fun F hF => ?_
    rw [compProd_push _ _ _ hF, compProd_push _ _ _ hF, e, joint_diag hm i hF,
      Measure.lintegral_compProd (f := fun p => F (p.1,EdgePositive.product p.1 i p.2)) (hF.comp (measurable_fst.prodMk (measurable_product i)))]
    rfl
  exact Kernel.ae_eq_of_compProd_eq h

end SparseEdge.Bulk.Overlap
