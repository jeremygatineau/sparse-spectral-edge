module

public import SparseEdge.Bulk.OverlapAlgebra
public import SparseEdge.Bulk.OverlapSchur
public import SparseEdge.Bulk.Quadratic

@[expose] public section


/-! # The excess of a Gaussian row over a complex Ginibre matrix

One Schur step removes an eigenvalue u and multiplies the excess at l by
1+|g|²/|l-u|², where g is a new standard circular variable. Induction on the
size gives the law of the excess jointly with the spectrum. -/

noncomputable section
open MeasureTheory Matrix Finset
open scoped ENNReal Real
namespace SparseEdge.Bulk.Overlap
open Assembly Eigen

section gauss
variable {ι : Type} [Fintype ι]

/-- Split off the scalar coordinate of a Gaussian row. -/
theorem lintegral_gaussVec_sum {f : (Unit ⊕ ι → ℂ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ s, f s ∂gaussVec (Unit ⊕ ι)) =
      ∫⁻ a, ∫⁻ t, f (Sum.elim (fun _ => a) t) ∂gaussVec ι ∂circular := by
  have h := measurePreserving_sumPiEquivProdPi_symm (fun _ : Unit ⊕ ι => circular)
  have hu := (measurePreserving_funUnique circular Unit).symm
  rw [← h.lintegral_comp hf, lintegral_prod _ (by exact (hf.comp h.measurable).aemeasurable),
    ← hu.lintegral_comp (by exact (hf.comp h.measurable).lintegral_prod_right')]
  refine lintegral_congr fun a => lintegral_congr fun t => congrArg f ?_
  ext (i|i) <;> rfl

theorem lintegral_gaussVec_pair {f : (ι ⊕ ι → ℂ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ s, f s ∂gaussVec (ι ⊕ ι)) = ∫⁻ r, ∫⁻ t, f (Sum.elim r t) ∂gaussVec ι ∂gaussVec ι := by
  have h := measurePreserving_sumPiEquivProdPi_symm (fun _ : ι ⊕ ι => circular)
  rw [← h.lintegral_comp hf, lintegral_prod _ (by exact (hf.comp h.measurable).aemeasurable)]
  refine lintegral_congr fun a => lintegral_congr fun t => congrArg f ?_
  ext (i|i) <;> rfl

theorem lintegral_gaussVec_cons {n : ℕ} {f : (Fin (n+1) → ℂ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ s, f s ∂gaussVec (Fin (n+1))) =
      ∫⁻ a, ∫⁻ t, f (Fin.cons a t) ∂gaussVec (Fin n) ∂circular := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => circular) 0).symm
  rw [← h.lintegral_comp hf]
  refine (lintegral_prod _ (hf.comp h.measurable).aemeasurable).trans ?_
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

theorem gaussVec_reindex {κ : Type} [Fintype κ] (e : ι ≃ κ) :
    MeasurePreserving (fun s : ι → ℂ => s ∘ e.symm) (gaussVec ι) (gaussVec κ) :=
  (measurePreserving_piCongrLeft (fun _ : ι => circular) e.symm).symm

variable [DecidableEq ι]

theorem lintegral_gaussVec_vecMul (U : Matrix ι ι ℂ) (hu : Uᴴ * U = 1) {f : (ι → ℂ) → ℝ≥0∞}
    (hf : Measurable f) : (∫⁻ s, f (s ᵥ* U) ∂gaussVec ι) = ∫⁻ s, f s ∂gaussVec ι := by
  have ht : Uᵀ ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose,
      show Uᵀᴴ = Uᴴᵀ from rfl, ← transpose_mul, hu, transpose_one]
  simpa only [mulVec_transpose] using (measurePreserving_gaussVec_unitary ⟨_, ht⟩).lintegral_comp hf

/-- A combination of two independent Gaussian rows is a multiple of one. -/
theorem lintegral_gaussVec_combine (a : ℂ) {f : (ι → ℂ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ r, ∫⁻ t, f (a • r + t) ∂gaussVec ι ∂gaussVec ι) =
      ∫⁻ r, f (((√(1+‖a‖^2) : ℝ) : ℂ) • r) ∂gaussVec ι := by
  set q : ℝ := √(1+‖a‖^2) with hq
  have q0 : 0 < q := by positivity
  have qs : (q : ℂ) * q = 1 + a * star a := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul,
      hq, Real.mul_self_sqrt (by positivity)]
    push_cast; rfl
  have qn : (q : ℂ) ≠ 0 := by exact_mod_cast q0.ne'
  let U : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := fromBlocks ((a/q) • 1) ((1/q : ℂ) • 1)
    ((-1/q : ℂ) • 1) ((star a/q) • 1)
  have hU : U ∈ Matrix.unitaryGroup (ι ⊕ ι) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, fromBlocks_conjTranspose,
      fromBlocks_multiply, ← fromBlocks_one]
    simp only [conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul, ← add_smul, Complex.star_def, map_div₀, map_neg, map_one,
      Complex.conj_ofReal, Complex.conj_conj]
    rw [Complex.star_def] at qs
    congr 1
    · convert one_smul ℂ (1 : Matrix ι ι ℂ) using 2
      field_simp; linear_combination -qs
    · convert zero_smul ℂ (1 : Matrix ι ι ℂ) using 2
      field_simp; ring
    · convert zero_smul ℂ (1 : Matrix ι ι ℂ) using 2
      field_simp; ring
    · convert one_smul ℂ (1 : Matrix ι ι ℂ) using 2
      field_simp; linear_combination -qs
  let g : (ι ⊕ ι → ℂ) → ℝ≥0∞ := fun s => f ((q:ℂ) • (s ∘ Sum.inl))
  have hg : Measurable g := hf.comp (by unfold Function.comp; fun_prop)
  have h := (measurePreserving_gaussVec_unitary ⟨U, hU⟩).lintegral_comp hg
  rw [lintegral_gaussVec_pair hg, lintegral_gaussVec_pair
    (by exact hg.comp (measurePreserving_gaussVec_unitary ⟨U, hU⟩).measurable)] at h
  refine Eq.trans ?_ (h.trans ?_)
  · refine lintegral_congr fun r => lintegral_congr fun t => congrArg f ?_
    ext i
    simp only [U, fromBlocks_mulVec, Function.comp_def, Sum.elim_inl, Sum.elim_inr, Pi.add_apply,
      Pi.smul_apply, smul_mulVec, one_mulVec, smul_eq_mul]
    field_simp
  · exact lintegral_congr fun r => by simp [g, Function.comp_def]

end gauss

theorem ensemble_succ (n : ℕ) {F : (Fin (n+1) → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    ((n+1 : ℕ) : ℝ≥0∞) * (∫⁻ z, F z ∂ensemble (n+1)) =
      ∫⁻ z : ℂ, ENNReal.ofReal (1/(π * n.factorial)) * ENNReal.ofReal (Real.exp (-‖z‖^2)) *
        ∫⁻ w, (∏ i, distances z (w i)) * F (Fin.cons z w) ∂ensemble n := by
  apply (ENNReal.mul_right_inj (a := n.factorial) (by positivity)
    (ENNReal.natCast_ne_top _)).mp
  rw [← mul_assoc, ← Nat.cast_mul, mul_comm n.factorial, ← Nat.factorial_succ,
    factorial_mul_lintegral_ensemble _ hF, ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  simp_rw [schurAverage_empty_zero_source]
  rw [lintegral_cons_tuple (by exact ((measurable_jac 0 (n+1)).mul hF).mul (by fun_prop))]
  refine lintegral_congr fun z => ?_
  have hd : Measurable (distances z) :=
    ((measurable_const.sub measurable_id).norm.pow_const 2).ennreal_ofReal
  have hg : Measurable (fun w : Fin n → ℂ => (∏ i, distances z (w i)) * F (Fin.cons z w)) :=
    (Finset.measurable_prod _ fun i _ => hd.comp (measurable_pi_apply i)).mul
      (hF.comp (measurable_cons_tuple.comp (measurable_const.prodMk measurable_id)))
  rw [mul_left_comm, factorial_mul_lintegral_ensemble _ hg,
    ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  refine lintegral_congr fun w => ?_
  rw [schurAverage_empty_zero_source, jac_cons, Fin.sum_univ_succ, neg_add, Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le, Nat.zero_add]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ac_rfl

theorem eval_ne (m : ℕ) (l : ℂ) :
    ∀ᵐ G ∂gaussMat (Fin m) (Fin m), (Matrix.of G).charpoly.eval l ≠ 0 := by
  let p : ℂ → ℝ≥0∞ := fun z => if z = l then 1 else 0
  have hp : Measurable p := Measurable.ite (measurableSet_singleton l) measurable_const measurable_const
  have hF : Measurable fun z : Fin m → ℂ => ((ensemblePoints m z).map p).sum := by
    simp only [ensemblePoints, Multiset.map_map, Finset.sum_map_val]
    exact Finset.measurable_sum _ fun i _ => hp.comp (measurable_pi_apply i)
  have h := lintegral_matrixGinibrePoints m (F := fun Z => (Z.map p).sum) hF
  have hz : (∫⁻ z, ((ensemblePoints m z).map p).sum ∂ensemble m) = 0 := by
    rw [lintegral_eq_zero_iff hF]
    have hv : ∀ᵐ z : Fin m → ℂ, ∀ i, z i ≠ l :=
      ae_all_iff.mpr fun i => Measure.ae_eval_ne (μ := fun _ : Fin m => (volume : Measure ℂ)) i l
    filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le hv] with z hz
    simp only [ensemblePoints, Multiset.map_map, Finset.sum_map_val]
    exact Finset.sum_eq_zero fun i _ => ite_eq_right (hz i)
  rw [hz, lintegral_eq_zero_iff] at h
  · filter_upwards [h] with G hG he
    have hr : l ∈ eigenvalues (Matrix.of G) :=
      (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mpr he
    have := Multiset.sum_eq_zero_iff.mp hG (p l) (Multiset.mem_map_of_mem p hr)
    simp [p] at this
  · exact measurable_marked_sum (F := fun _ => p) (hp.comp measurable_snd)

section step
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem excess_smul (D : Matrix ι ι ℂ) (c : ℂ) (r : ι → ℂ) (l : ℂ) :
    excess D (c • r) l = 1 + ‖c‖^2 * (excess D r l - 1) := by
  simp [excess, smul_vecMul, mul_pow, Finset.mul_sum]

theorem measurable_test {α : Type} [MeasurableSpace α] {Φ : α → Multiset ℂ → ℝ≥0∞}
    (hΦ : SpectralTest Φ) (Z : Multiset ℂ) : Measurable fun a => Φ a Z := by
  obtain ⟨L, rfl⟩ := Quot.exists_rep Z
  have h := (hΦ L.length).comp (measurable_id.prodMk (measurable_const (a := fun i => L.get i)))
  convert h using 2 with a
  simp only [Function.comp_apply, id]
  congr 1
  change (L : Multiset ℂ) = _
  rw [Fin.univ_val_map, List.ofFn_get]

theorem excess_comp {α : Type} [MeasurableSpace α] {A : α → Matrix ι ι ℂ} {s : α → ι → ℂ}
    (hA : Measurable A) (hs : Measurable s) (l : ℂ) : Measurable fun a => excess (A a) (s a) l :=
  (measurable_excess l).comp (f := fun a => (A a,s a)) (hA.prodMk hs)

theorem spectrum_comp {α : Type} [MeasurableSpace α] {Φ : ℝ → Multiset ℂ → ℝ≥0∞}
    (hΦ : SpectralTest Φ) {x : α → ℝ} {A : α → Matrix ι ι ℂ} (hx : Measurable x)
    (hA : Measurable A) : Measurable fun a => Φ (x a) (eigenvalues (A a)) :=
  (hΦ.measurable_roots (ι := ι)).comp (f := fun a => (x a,A a)) (hx.prodMk hA)

/-- Integrating the marked row gives one new independent factor. -/
theorem lintegral_excess_step (u l : ℂ) (D : Matrix ι ι ℂ) (h : l ≠ u)
    (hd : D.charpoly.eval l ≠ 0) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    (∫⁻ r, ∫⁻ s, φ (excess (marked u r 0 D) s l) ∂gaussVec (Unit ⊕ ι) ∂gaussVec ι) =
      ∫⁻ a, ∫⁻ r, φ ((1 + (‖u-l‖^2)⁻¹ * ‖a‖^2) * excess D r l) ∂gaussVec ι ∂circular := by
  have he {κ : Type} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℂ) :
      Measurable fun s => excess A s l := excess_comp measurable_const measurable_id l
  have hs (r : ι → ℂ) := lintegral_gaussVec_sum (hφ.comp (he (marked u r 0 D)))
  simp only [Function.comp_apply, excess_step u l _ _ _ D h hd] at hs
  simp_rw [hs]
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun a => ?_
    rw [lintegral_gaussVec_combine (a/(l-u))
      (f := fun r => φ (‖a/(l-u)‖^2 + excess D r l)) (hφ.comp ((he D).const_add _))]
    refine lintegral_congr fun r => congrArg φ ?_
    rw [excess_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity),
      norm_div, div_pow, norm_sub_rev l u, div_eq_inv_mul]
    ring
  · refine (Measurable.lintegral_prod_right' (f := fun p : ((ι → ℂ) × ℂ) × (ι → ℂ) =>
      φ (‖p.1.2/(l-u)‖^2 + excess D ((p.1.2/(l-u)) • p.1.1 + p.2) l)) ?_).aemeasurable
    have h₁ : Measurable fun p : ((ι → ℂ) × ℂ) × (ι → ℂ) => (p.1.2/(l-u)) • p.1.1 + p.2 := by fun_prop
    have h₂ : Measurable fun p : ((ι → ℂ) × ℂ) × (ι → ℂ) => ‖p.1.2/(l-u)‖^2 := by fun_prop
    exact hφ.comp (h₂.add ((he D).comp h₁))

end step

theorem factors_cons {n : ℕ} (l u a : ℂ) (w g : Fin n → ℂ) :
    factors l (Fin.cons u w) (Fin.cons a g) = (1 + (‖u-l‖^2)⁻¹ * ‖a‖^2) * factors l w g := by
  simp [factors, Fin.prod_univ_succ]

theorem points_cons {n : ℕ} (u : ℂ) (w : Fin n → ℂ) :
    ensemblePoints (n+1) (Fin.cons u w) = u ::ₘ ensemblePoints n w := by
  simp only [ensemblePoints, Fin.univ_succ, Finset.cons_val, map_val, Multiset.map_cons,
    Multiset.map_map]
  rfl

theorem measurable_factors (m : ℕ) (l : ℂ) :
    Measurable fun p : (Fin m → ℂ) × (Fin m → ℂ) => factors l p.1 p.2 :=
  Finset.measurable_prod _ fun i _ => by fun_prop

theorem measurable_factors_test {Φ : ℝ → Multiset ℂ → ℝ≥0∞} (hΦ : SpectralTest Φ) (m : ℕ) (l : ℂ) :
    Measurable fun p : (Fin m → ℂ) × (Fin m → ℂ) => Φ (factors l p.1 p.2) (ensemblePoints m p.1) :=
  (hΦ m).comp ((measurable_factors m l).prodMk measurable_fst)

theorem measurable_factors_row {Φ : ℝ → Multiset ℂ → ℝ≥0∞} (hΦ : SpectralTest Φ) {m : ℕ} (l : ℂ)
    (w : Fin m → ℂ) : Measurable fun g => Φ (factors l w g) (ensemblePoints m w) :=
  (measurable_factors_test hΦ m l).comp (f := fun g => (w,g)) (measurable_const.prodMk measurable_id)

/-- The test absorbing the squared characteristic polynomial at u. -/
theorem spectral_absorb {Φ : ℝ → Multiset ℂ → ℝ≥0∞} (hΦ : SpectralTest Φ) (u : ℂ) :
    SpectralTest fun x Z => (Z.map (distances u)).prod * Φ x (u ::ₘ Z) := by
  intro m
  refine Measurable.mul ?_ ((hΦ.cons.comp (g := fun x : ℝ => (x,u)) (by fun_prop)) m)
  simp only [Multiset.map_map, Finset.prod_map_val]
  have hd : Measurable (distances u) :=
    ((measurable_const.sub measurable_id).norm.pow_const 2).ennreal_ofReal
  exact Finset.measurable_prod _ fun i _ => hd.comp ((measurable_pi_apply i).comp measurable_snd)

theorem measurable_marked_row {n : ℕ} (u : ℂ) :
    Measurable fun p : (Fin n → ℂ) × (Fin n → Fin n → ℂ) => marked u p.1 0 (Matrix.of p.2) := by
  apply Measurable.of_eval_matrix
  rintro (i|i) (j|j) <;> simp only [marked, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.of_apply] <;> fun_prop

/-- Average over a Gaussian row in the Schur chart. -/
theorem lintegral_chart {n : ℕ} (l : ℂ) {Φ : ℝ → Multiset ℂ → ℝ≥0∞} (hΦ : SpectralTest Φ)
    (U B : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℂ) (hu : Uᴴ * U = 1) :
    (∫⁻ s, Φ (excess ((U * B * Uᴴ).submatrix (front n) (front n)) s l)
        (eigenvalues ((U * B * Uᴴ).submatrix (front n) (front n))) ∂gaussVec (Fin (n+1))) =
      ∫⁻ s, Φ (excess B s l) (eigenvalues B) ∂gaussVec (Unit ⊕ Fin n) := by
  have hf : Measurable fun s => Φ (excess B s l) (eigenvalues B) :=
    spectrum_comp hΦ (excess_comp measurable_const measurable_id l) measurable_const
  have hg : Measurable fun s : Unit ⊕ Fin n → ℂ => Φ (excess B (s ᵥ* U) l) (eigenvalues B) :=
    hf.comp (by unfold vecMul dotProduct; fun_prop)
  simp_rw [reindex_roots, conjugate_roots _ _ hu, excess_reindex,
    excess_unitary _ _ hu]
  rw [← lintegral_gaussVec_vecMul U hu hf]
  exact (gaussVec_reindex (front n)).lintegral_comp hg

theorem lintegral_swap_outer {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {μ : Measure α} {ν : Measure β} {ρ : Measure γ} [SFinite μ] [SFinite ν]
    [SFinite ρ] (f : α → β → γ → ℝ≥0∞) (hf : Measurable fun p : (α × β) × γ => f p.1.1 p.1.2 p.2) :
    (∫⁻ x, ∫⁻ y, ∫⁻ z, f x y z ∂ρ ∂ν ∂μ) = ∫⁻ y, ∫⁻ x, ∫⁻ z, f x y z ∂ρ ∂μ ∂ν :=
  lintegral_lintegral_swap hf.lintegral_prod_right'.aemeasurable

/-- Remove one marked row under the integral and apply the law in dimension n. -/
theorem inner_reduce {n : ℕ} (l : ℂ) {T : ℝ → Multiset ℂ → ℝ≥0∞} (hT : SpectralTest T)
    (ih : ∀ {Ψ : ℝ → Multiset ℂ → ℝ≥0∞}, SpectralTest Ψ →
      (∫⁻ G, ∫⁻ s, Ψ (excess (Matrix.of G) s l) (eigenvalues (Matrix.of G)) ∂gaussVec (Fin n)
        ∂gaussMat (Fin n) (Fin n)) =
      ∫⁻ w, ∫⁻ g, Ψ (factors l w g) (ensemblePoints n w) ∂gaussVec (Fin n) ∂ensemble n)
    (u : ℂ) (hu : l ≠ u) :
    (∫⁻ r, ∫⁻ G, ∫⁻ s, T (excess (marked u r 0 (Matrix.of G)) s l) (eigenvalues (Matrix.of G))
        ∂gaussVec (Unit ⊕ Fin n) ∂gaussMat (Fin n) (Fin n) ∂gaussVec (Fin n)) =
      ∫⁻ w, ∫⁻ a, ∫⁻ g, T ((1 + (‖u-l‖^2)⁻¹ * ‖a‖^2) * factors l w g) (ensemblePoints n w)
        ∂gaussVec (Fin n) ∂circular ∂ensemble n := by
  have hc : Measurable fun a : ℂ => 1 + (‖u-l‖^2)⁻¹ * ‖a‖^2 := by fun_prop
  have hof : Measurable (Matrix.of : (Fin n → Fin n → ℂ) → Square n) := Matrix.measurable_of _ _ ℂ
  refine (lintegral_swap_outer (fun (r : Fin n → ℂ) (G : Fin n → Fin n → ℂ) s =>
    T (excess (marked u r 0 (Matrix.of G)) s l) (eigenvalues (Matrix.of G)))
    (spectrum_comp hT (excess_comp ((measurable_marked_row u).comp measurable_fst)
      measurable_snd l) (hof.comp measurable_fst.snd))).trans ?_
  refine (lintegral_congr_ae ((eval_ne n l).mono fun G hG => lintegral_excess_step u l
    (Matrix.of G) hu hG (measurable_test hT (eigenvalues (Matrix.of G))))).trans ?_
  refine (lintegral_swap_outer (fun (G : Fin n → Fin n → ℂ) (a : ℂ) r =>
    T ((1 + (‖u-l‖^2)⁻¹ * ‖a‖^2) * excess (Matrix.of G) r l) (eigenvalues (Matrix.of G)))
    (spectrum_comp hT ((hc.comp measurable_fst.snd).mul (excess_comp
      (hof.comp measurable_fst.fst) measurable_snd l)) (hof.comp measurable_fst.fst))).trans ?_
  refine (lintegral_congr fun a => ih (hT.comp (g := fun x => (1 + (‖u-l‖^2)⁻¹ * ‖a‖^2) * x)
    (measurable_id.const_mul _))).trans ?_
  exact lintegral_swap_outer (fun (a : ℂ) (w : Fin n → ℂ) g =>
    T ((1 + (‖u-l‖^2)⁻¹ * ‖a‖^2) * factors l w g) (ensemblePoints n w))
    ((hT n).comp (((hc.comp measurable_fst.fst).mul ((measurable_factors n l).comp
      (measurable_fst.snd.prodMk measurable_snd))).prodMk measurable_fst.snd))

/-- One Schur step, with the squared characteristic polynomial in the test. -/
theorem inner_step {n : ℕ} (l : ℂ) {Φ : ℝ → Multiset ℂ → ℝ≥0∞} (hΦ : SpectralTest Φ)
    (ih : ∀ {Ψ : ℝ → Multiset ℂ → ℝ≥0∞}, SpectralTest Ψ →
      (∫⁻ G, ∫⁻ s, Ψ (excess (Matrix.of G) s l) (eigenvalues (Matrix.of G)) ∂gaussVec (Fin n)
        ∂gaussMat (Fin n) (Fin n)) =
      ∫⁻ w, ∫⁻ g, Ψ (factors l w g) (ensemblePoints n w) ∂gaussVec (Fin n) ∂ensemble n)
    (u : ℂ) (hu : l ≠ u) :
    (∫⁻ r, ∫⁻ G, ENNReal.ofReal (‖(Matrix.of G).charpoly.eval u‖^2) *
        ∫⁻ s, Φ (excess (marked u r 0 (Matrix.of G)) s l) (eigenvalues (marked u r 0 (Matrix.of G)))
          ∂gaussVec (Unit ⊕ Fin n) ∂gaussMat (Fin n) (Fin n) ∂gaussVec (Fin n)) =
      ∫⁻ w, (∏ i, distances u (w i)) * ∫⁻ g, Φ (factors l (Fin.cons u w) g)
        (ensemblePoints (n+1) (Fin.cons u w)) ∂gaussVec (Fin (n+1)) ∂ensemble n := by
  simp_rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, triangular_roots, ← distances_prod]
  refine (inner_reduce l (spectral_absorb hΦ u) ih u hu).trans (lintegral_congr fun w => ?_)
  have hp : (∏ i, distances u (w i)) ≠ ∞ := ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
  rw [lintegral_gaussVec_cons (measurable_factors_row hΦ l (Fin.cons u w)), ← lintegral_const_mul' _ _ hp]
  refine lintegral_congr fun a => ?_
  rw [← lintegral_const_mul' _ _ hp]
  refine lintegral_congr fun g => ?_
  rw [factors_cons, points_cons]
  simp only [ensemblePoints, Multiset.map_map, Finset.prod_map_val, Function.comp_apply]

/-- The law of the excess given the other eigenvalues, by induction on their number. -/
theorem inner (m : ℕ) (l : ℂ) {Φ : ℝ → Multiset ℂ → ℝ≥0∞} (hΦ : SpectralTest Φ) :
    (∫⁻ G, ∫⁻ s, Φ (excess (Matrix.of G) s l) (eigenvalues (Matrix.of G)) ∂gaussVec (Fin m)
        ∂gaussMat (Fin m) (Fin m)) =
      ∫⁻ w, ∫⁻ g, Φ (factors l w g) (ensemblePoints m w) ∂gaussVec (Fin m) ∂ensemble m := by
  induction m generalizing Φ with
  | zero => simp [excess, factors, ensemblePoints, eigenvalues, Matrix.charpoly_isEmpty]
  | succ n ih =>
    apply (ENNReal.mul_right_inj (a := (n+1 : ℕ)) (by positivity) (ENNReal.natCast_ne_top _)).mp
    let F (A : Square (n+1)) (_ : ℂ) : ℝ≥0∞ :=
      ∫⁻ s, Φ (excess A s l) (eigenvalues A) ∂gaussVec (Fin (n+1))
    have hF : Measurable (Function.uncurry F) :=
      (Measurable.lintegral_prod_right' (f := fun p : Square (n+1) × (Fin (n+1) → ℂ) =>
        Φ (excess p.1 p.2 l) (eigenvalues p.1)) (spectrum_comp hΦ (excess_comp measurable_fst
          measurable_snd l) measurable_fst)).comp measurable_fst
    have h := schur_step hF (fun z r D => ∫⁻ s, Φ (excess (marked z r 0 D) s l)
      (eigenvalues (marked z r 0 D)) ∂gaussVec (Unit ⊕ Fin n))
      (.of_forall fun z => .of_forall fun G _ x r =>
        lintegral_chart l hΦ (chartU x) _ (chartU_star_mul x))
    have hs (A : Square (n+1)) : ((eigenvalues A).map (F A)).sum =
        ((n+1 : ℕ) : ℝ≥0∞) * ∫⁻ s, Φ (excess A s l) (eigenvalues A) ∂gaussVec (Fin (n+1)) := by
      simp only [F, Multiset.map_const', Multiset.sum_replicate, card_eigenvalues,
        Fintype.card_fin, nsmul_eq_mul]
    simp_rw [hs] at h
    rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)] at h
    rw [h, ensemble_succ n (measurable_factors_test hΦ (n+1) l).lintegral_prod_right']
    refine lintegral_congr_ae ((Measure.ae_ne volume l).mono fun u hu => ?_)
    dsimp only
    rw [inner_step l hΦ ih u hu.symm]

end SparseEdge.Bulk.Overlap
