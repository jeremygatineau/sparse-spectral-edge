module

public import SparseEdgeSolution.NoiseSensitivity.Points

@[expose] public section


/-! # The views of the library are readings of windows -/
open MeasureTheory Filter Topology Set Metric Matrix
open scoped ContDiff CompactlySupported NNReal ENNReal ComplexConjugate
noncomputable section
namespace SparseEdge.NoiseSensitivity
open SparseEdge SparseEdge.Assembly SparseEdge.Bulk.JointEdge SparseEdge.Bulk.EdgeMarks
  SparseEdge.Bulk.EdgeIndependent SparseEdge.Bulk.EdgePositive SparseEdge.Eigen SparseEdge.Limit
  SparseEdge.Limit.WindowPencil SparseEdge.MicroLaw
open SparseEdge.Prediction (Consistent disk)

/-! ### Sums over eigenvalues -/

lemma sum_statistic (Z : Multiset ℂ) (f : ℂ → ℝ) : ∑ a : Z, f a.1 = statistic f Z := by
  rw [statistic, ← Multiset.map_univ_comp_coe]; rfl

lemma integral_sums {I E : Type} [Fintype I] [MeasurableSpace E] [MeasurableSingletonClass E] (x : I → E) (f : E → ℝ) :
    ∫ y, f y ∂(∑ i, Measure.dirac (x i)) = ∑ i, f (x i) := by
  rw [integral_finsetSum_measure fun i _ => integrable_dirac (by finiteness)]
  simp only [integral_dirac]

lemma spectral_fst (K : Field) {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (b s : ℂ) (N : ℝ) (f : ℂ → ℝ) :
    ∫ x, f x ∂(spectralWindow K M b s N).1.1 = statistic (fun a => f (s * (a - b))) M.charpoly.roots :=
  (integral_sums _ f).trans (sum_statistic _ fun a => f (s * (a - b)))

/-- The overlap of two eigenvalues. -/
def crossing {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (a a' : ℂ) : ℂ := (projector M a * (projector M a')ᴴ).trace

lemma spectral_snd {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (b s : ℂ) (N : ℝ) (f : ℂ × ℂ × ℂ → ℝ) :
    ∫ x, f x ∂(spectralWindow .complex M b s N).1.2 = statistic (fun a => statistic (fun a' =>
      f (s * (a - b), s * (a' - b), crossing M a a' / N)) M.charpoly.roots) M.charpoly.roots := by
  refine ((integral_finsetSum_measure fun i _ => integrable_finsetSum_measure.2 fun j _ =>
    integrable_dirac (by finiteness)).trans ?_)
  rw [← sum_statistic]
  refine Finset.sum_congr rfl fun a _ => (integral_sums _ f).trans ?_
  exact sum_statistic _ fun a' => f (s * (a - b), s * (a' - b), crossing M a a' / N)

lemma projector_eq {n : ℕ} {Q M : Matrix (Fin n) (Fin n) ℂ} {l w a c : ℂ} (hc : c ≠ 0)
    (h : pencil Q l w = c • (M - a • 1)) : Eigen.projector Q l w = projector M a := by
  rw [projector_scale (P := M) (b := 1) (u := a) hc (by rw [h, pencil, one_mul])]
  rw [Eigen.projector, pencil, one_mul, projector]

/-- The sums over the zeros of a pencil are sums over the eigenvalues of a matrix. -/
lemma pencil_statistic {n : ℕ} {Q M : Matrix (Fin n) (Fin n) ℂ} {l t b : ℂ} (hl : l ≠ 0) (ht : t ≠ 0)
    (e : Q = (l * t) • (M - b • 1)) (f : ℂ → ℝ) :
    statistic f (pencilZeros Q l) = statistic (fun a => f (t * (a - b))) M.charpoly.roots := by
  have k : l⁻¹ • Q = t • M + (-(t * b)) • 1 := by
    rw [e, smul_smul, inv_mul_cancel_left₀ hl, smul_sub, smul_smul, neg_smul, sub_eq_add_neg]
  change statistic f (eigenvalues _) = _
  rw [k, eigenvalues_affine ht, statistic_map]
  exact congrArg (statistic · _) (funext fun a => congrArg f (by ring))

lemma pencil_pairs {n : ℕ} {Q M : Matrix (Fin n) (Fin n) ℂ} {l t b : ℂ} (hl : l ≠ 0) (ht : t ≠ 0)
    (e : Q = (l * t) • (M - b • 1)) (f : ℂ × ℂ × ℂ → ℝ) (u β h : ℂ) :
    WindowPencil.pairs f u β h ⟨n, Q, l⟩ = statistic (fun a => statistic (fun a' =>
      f (u * (t * (a - b)) + β, u * (t * (a' - b)) + β, h * (crossing M a a' / (l * conj l)))) M.charpoly.roots)
        M.charpoly.roots := by
  have p (a : ℂ) : Eigen.projector Q l (t * (a - b)) = projector M a := by
    refine projector_eq (mul_ne_zero hl ht) ?_
    rw [pencil, e, smul_sub, smul_sub, smul_smul, smul_smul, sub_sub, ← add_smul]
    congr 2; ring
  rw [WindowPencil.pairs, WindowPencil.roots, pencil_statistic hl ht e]
  refine congrArg (statistic · _) (funext fun a => (pencil_statistic hl ht e _).trans ?_)
  refine congrArg (statistic · _) (funext fun a' => ?_)
  simp only [WindowPencil.mark, Eigen.overlap, p, crossing]

/-! ### Moved windows -/

lemma move_fst (t : ℂ) (w : Window) (f : ℂ → ℝ) : ∫ x, f x ∂(w.move t).1.1 = ∫ x, f (x + t) ∂w.1.1 :=
  (Homeomorph.addRight t).measurableEmbedding.integral_map _

lemma move_snd (t : ℂ) (w : Window) (f : ℂ × ℂ × ℂ → ℝ) :
    ∫ x, f x ∂(w.move t).1.2 = ∫ x, f (x.1 + t, x.2.1 + t, x.2.2) ∂w.1.2 :=
  ((Homeomorph.addRight t).prodCongr ((Homeomorph.addRight t).prodCongr (.refl ℂ))).measurableEmbedding.integral_map _

/-- The window seen from the chosen circle. -/
def place (d : ℝ≥0) (C : Circle) (p : ℝ) (w : Window) : Window :=
  match C with
  | .effective => w
  | .unit => w.move ((p / (2 * √((d : ℝ) / (d - 1))) : ℝ) : ℂ)

lemma limit_place {Γ : Type} {k : ℕ} (d : ℝ≥0) (C : Circle) (x : ℝ × (Γ → Fin k → Window)) (i : Fin k) (s : Γ) :
    limitWindows d C x i s = place d C x.1 (x.2 s i) := by cases C <;> rfl

/-- The circle as a truth value. -/
def Circle.isOwn : Circle → Bool
  | .effective => true
  | .unit => false

lemma place_fst (d : ℝ≥0) (C : Circle) (p : ℝ) (w : Window) (f : ℂ → ℝ) :
    ∫ x, f x ∂(place d C p w).1.1 = ∫ x, f (x + shift d C.isOwn p) ∂w.1.1 := by
  cases C
  · simp [place, shift, Circle.isOwn]
  · exact move_fst _ _ _

lemma place_snd (d : ℝ≥0) (C : Circle) (p : ℝ) (w : Window) (f : ℂ × ℂ × ℂ → ℝ) :
    ∫ x, f x ∂(place d C p w).1.2 = ∫ x, f (x.1 + shift d C.isOwn p, x.2.1 + shift d C.isOwn p, x.2.2) ∂w.1.2 := by
  cases C
  · simp [place, shift, Circle.isOwn]
  · exact move_snd _ _ _

/-! ### The views -/

/-- A bound for the positions at which the probe is not zero. -/
lemma exists_bound (j : ℕ) : ∃ S : ℝ, ∀ x y z : ℂ, probe₂ j (x, y, z) ≠ 0 → ‖x‖ < S ∧ ‖y‖ < S := by
  obtain ⟨R, hR⟩ := (probe₂_smooth j).2.isBounded.subset_closedBall 0
  refine ⟨R + 1, fun x y z h => ?_⟩
  have := spatial_of hR x y z h
  exact ⟨by linarith, by linarith⟩

def bound (j : ℕ) : ℝ := (exists_bound j).choose

lemma bound_spec (j : ℕ) {t : ℂ × ℂ × ℂ} (h : probe₂ j t ≠ 0) : ‖t.1‖ < bound j ∧ ‖t.2.1‖ < bound j :=
  (exists_bound j).choose_spec t.1 t.2.1 t.2.2 h

/-- The views which read the probes. -/
def view (K : Field) (C : Circle) : ℕ × Bool → View
  | (j, false) => .zero (probe j) ⟨(probe_smooth j).1, (probe_smooth j).2⟩ C.isOwn
  | (j, true) => match K with
    | .real => .zero 0 ⟨contDiff_const, .zero⟩ C.isOwn
    | .complex => .mark (probe₂ j) (probe₂ j).continuous (bound j)
        ⟨(probe₂_smooth j).2, fun _ _ _ h => ⟨(bound_spec j h).1.le, (bound_spec j h).2.le⟩⟩ C.isOwn

def gather (y : ℕ × Bool → ℝ) (j : ℕ) : ℝ × ℝ := (y (j, false), y (j, true))

lemma continuous_gather : Continuous gather := by unfold gather; fun_prop

theorem gather_read {K : Field} {x : Stored} (h : Good K x) (d : ℝ≥0) (C : Circle) (p : ℝ) :
    gather (fun q => (view K C q).read d p x) = readings (place d C p (toWindow K x)) := by
  refine funext fun j => Prod.ext ?_ ?_
  · exact ((place_fst d C p _ (probe j)).trans (by rw [toWindow_fst h]; rfl)).symm
  · refine Eq.trans ?_ (place_snd d C p _ (probe₂ j)).symm
    cases K
    · change ∫ z, (0 : ℂ → ℝ) _ ∂_ = ∫ x, _ ∂(0 : Measure (ℂ × ℂ × ℂ))
      simp
    · rw [toWindow_complex h]
      set b := shift d C.isOwn p
      refine (pair_integral h (n := index (bound j) b) (f := fun x => probe₂ j (x.1 + b, x.2.1 + b, x.2.2))
        fun t ht => ?_).symm
      have : ‖t.1 + b‖ < bound j ∧ ‖t.2.1 + b‖ < bound j := bound_spec j ht
      have le : bound j + ‖b‖ ≤ index (bound j) b := Nat.le_ceil _
      have a (x : ℂ) : ‖x‖ ≤ ‖x + b‖ + ‖b‖ := by simpa using norm_sub_le (x + b) b
      exact ⟨by linarith [this.1, a t.1], by linarith [this.2, a t.2.1]⟩

/-! ### The graph -/

lemma adjacency_eq (d : ℝ≥0) {n : ℕ} (A : Graph n) :
    (√d : ℂ)⁻¹ • (adjacency A).map ((↑) : ℝ → ℂ) = normalized d A := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.map_apply, adjacency, normalized, Matrix.of_apply, smul_eq_mul]
  push_cast; ring

lemma perron_eq {n : ℕ} (A : Graph n) : perronRoot A = Perron.perronRoot A := by
  rw [perronRoot, Perron.perronRoot]
  congr 2

lemma graph_fst (d : ℝ≥0) (C : Circle) (K : Field) (z : ℂ) {n : ℕ} (A : Graph n) (f : ℂ → ℝ) :
    ∫ x, f x ∂(graphWindow d C K z A).1.1 = statistic f (Own.centerPoints d z C.isOwn A) := by
  refine (spectral_fst _ _ _ _ _ f).trans ?_
  rw [adjacency_eq]
  cases C
  · change _ = statistic f (Own.ownPoints d z A)
    rw [Own.ownPoints, statistic_map, perron_eq]; rfl
  · change _ = statistic f (graphPoints d z A)
    rw [graphPoints, statistic_map]
    simp only [Complex.ofReal_one, one_mul]; rfl

lemma graph_snd {Γ : Type} {d : ℝ≥0} (hd : 1 < d) (C : Circle) (z : ℕ → Γ → ℂ) (i : Γ) {n : ℕ}
    (hz : ‖z n i‖ = 1) (A : Graph n) (f : ℂ × ℂ × ℂ → ℝ) :
    ∫ x, f x ∂(graphWindow d C .complex (z n i) A).1.2 =
      Bulk.EdgeCompare.graphValues d z (fun _ : Unit => i) (fun _ => f) (fun _ => C.isOwn) n A () := by
  rcases n.eq_zero_or_pos with rfl | hn
  · refine (spectral_snd _ _ _ _ f).trans ?_
    have e (M : Matrix (Fin 0) (Fin 0) ℂ) : M.charpoly.roots = 0 := by simp [Matrix.charpoly]
    have e' (Q : Matrix (Fin 0) (Fin 0) ℂ) (l : ℂ) : pencilZeros Q l = 0 := e _
    rw [e]
    change _ = statistic _ (pencilZeros (graphPencil d (z 0) 0 i A) (graphSlope 0 i))
    rw [e']; rfl
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have s0 : (√n : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 n0).ne'
  have a0 : (Closing.scale n : ℂ) ≠ 0 := by exact_mod_cast (Closing.scale_pos n).ne'
  have l0 := Nearby.slope_ne hn
  have d1 : 1 < (d : ℝ) := by exact_mod_cast hd
  have c0 : 0 < (d : ℝ) / (d - 1) := div_pos (by linarith) (by linarith)
  have c1 : (√((d : ℝ) / (d - 1)) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 c0).ne'
  have one : conj (z n i) * z n i = 1 := by rw [Complex.conj_mul', hz]; norm_num
  have e : graphPencil d (z n) n i A = (Nearby.slopeOf n * √n) • (normalized d A - z n i • 1) := by
    have : Nearby.slopeOf n * √n = (Closing.scale n : ℂ)⁻¹ := by simp only [Nearby.slopeOf]; field_simp
    rw [this, graphPencil]
    congr 1
    ext j k
    by_cases h : j = k <;> simp [SingularValues.shifted, normalized, h]
  refine (spectral_snd _ _ _ _ f).trans ?_
  refine Eq.trans ?_ (pencil_pairs l0 s0 e f _ _ _).symm
  rw [adjacency_eq]
  have q : (√((n : ℝ) / ((d : ℝ) / (d - 1))) : ℂ) = √n / √((d : ℝ) / (d - 1)) := by
    rw [Real.sqrt_div n0.le]; push_cast; rfl
  have r : ((√((d : ℝ) / (d - 1) * n) : ℝ) : ℂ) = √((d : ℝ) / (d - 1)) * √n := by
    rw [Real.sqrt_mul c0.le]; push_cast; rfl
  have pos (a : ℂ) : (√((n : ℝ) / ((d : ℝ) / (d - 1))) : ℂ) * conj (z n i) * (a - (match C with
        | .effective => √(perronRoot A / d)
        | .unit => 1 : ℝ) * z n i) = conj (z n i) / √((d : ℝ) / (d - 1)) * (√n * (a - z n i)) +
      if C.isOwn then -(Own.ownShift d A : ℂ) else 0 := by
    cases C
    · simp only [Circle.isOwn, ↓reduceIte, Own.ownShift, perron_eq]
      push_cast
      rw [q]
      linear_combination (√n / √((d : ℝ) / (d - 1)) : ℂ) * (1 - (√(Perron.perronRoot A / d) : ℂ)) * one
    · simp only [Circle.isOwn, q]
      push_cast
      ring
  refine congrArg (statistic · _) (funext fun a => congrArg (statistic · _) (funext fun a' => congrArg f ?_))
  refine Prod.ext (pos a) (Prod.ext (pos a') ?_)
  change crossing _ a a' / ((√((d : ℝ) / (d - 1) * n) : ℝ) : ℂ) = _
  rw [slope_square hn, r]
  field_simp

theorem gather_actual {Γ : Type} {d : ℝ≥0} (hd : 1 < d) (C : Circle) (K : Field) (z : ℕ → Γ → ℂ) (i : Γ) {n : ℕ}
    (hz : ‖z n i‖ = 1) (A : Graph n) :
    gather (fun q => actual d z i n A (view K C q)) = readings (graphWindow d C K (z n i) A) := by
  refine funext fun j => Prod.ext (graph_fst d C K _ A _).symm ?_
  cases K
  · change statistic 0 _ = ∫ x, _ ∂(0 : Measure (ℂ × ℂ × ℂ))
    simp [statistic]
  · exact (graph_snd hd C z i hz A _).symm

/-! ### Gaussian matrices -/

/-- The noise of the library for each type of matrix. -/
def Field.noise : Field → Noise
  | .real => realNoise
  | .complex => complexNoise

theorem gather_observe (K : Field) (d : ℝ≥0) (p : ℝ) {m : ℕ} (hm : 0 < m) (g : Bulk.EdgeMixed.space K.noise m) :
    gather (fun q => (view K .effective q).observe d p (pencilAt K.noise m g)) =
      readings (ginibreWindow K (K.noise.mat (-g))) := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have s0 : 0 < √(m : ℝ) := Real.sqrt_pos.2 m0
  have t0 : (√m : ℂ) ≠ 0 := by exact_mod_cast s0.ne'
  have sq := model_square (norm_one (α := ℂ)) s0 m
  have l0 : edgeSlope m ≠ 0 := fun h => by
    change edgeSlope m * _ = _ at sq
    rw [h, zero_mul] at sq
    exact (div_pos m0 s0).ne' (by exact_mod_cast sq.symm)
  have e : edgeMatrix K.noise m g = (edgeSlope m * √m) • (((√m : ℂ)⁻¹ • K.noise.mat (-g)) - (1 : ℂ) • 1) := by
    have a : edgeSlope m * √m = -(Ginibre.scalar √m 0 m : ℂ) := by
      rw [show edgeSlope m = -(conj (1 : ℂ) * (Ginibre.scalar √m 0 m / √m : ℝ)) from rfl, map_one, one_mul]; push_cast; field_simp
    have b : (Ginibre.scalar √m 0 m : ℂ) * (√m : ℂ)⁻¹ = √√(m : ℝ) := by
      rw [Ginibre.scalar, add_zero, Real.div_sqrt]; push_cast; field_simp
    have neg : K.noise.mat (-g) = -K.noise.mat g := by
      ext i j; simp [Noise.mat]
    rw [a, neg, smul_sub, one_smul, smul_smul, neg_mul, b, neg_smul, neg_smul, smul_neg, neg_neg,
      sub_neg_eq_add, add_comm]
    rfl
  refine funext fun j => Prod.ext ?_ ?_
  · change statistic (fun w => probe j (w + shift d true p)) (pencilZeros (edgeMatrix K.noise m g) (edgeSlope m)) = _
    rw [pencil_statistic l0 t0 e]
    refine Eq.trans ?_ (spectral_fst _ _ _ _ _ (probe j)).symm
    simp [shift]
  · cases K
    · change statistic (fun w => (0 : ℂ → ℝ) _) _ = ∫ x, _ ∂(0 : Measure (ℂ × ℂ × ℂ))
      simp [statistic]
    · change WindowPencil.pairs (probe₂ j) 1 (shift d true p) 1 ⟨m, _, _⟩ = _
      rw [pencil_pairs l0 t0 e]
      refine Eq.trans ?_ (spectral_snd _ _ _ _ (probe₂ j)).symm
      rw [sq]
      have k : (m : ℝ) / √m = √m := Real.div_sqrt
      simp [shift, k]

end SparseEdge.NoiseSensitivity
