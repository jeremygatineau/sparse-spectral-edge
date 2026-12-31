module

public import SparseEdge.Rows.PairMass
public import SparseEdge.Rows.Sizes

@[expose] public section


/-! # The matrices of `noisy` as slots, and their conjugates

`toJoint` groups the coins and the Gaussian coordinates by rows. Each shift then is a slot with the mean
entry √d ν and the shift z/ν³ (`draw_model`), and the diagonal bound for `noisy` controls the samples which are not fine
(`slot_ok`). The conjugate of a slot is again a slot (`Slot.Ok.conj`): it exchanges W₁ᵀW₂ and W₁ᴴW₂. -/
open MeasureTheory ProbabilityTheory Matrix Finset Function
open scoped Matrix.Norms.Frobenius ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.MicroLaw.Replace.Decor
open Green Green.Micro SingularValues Resolvent Drift

/-! ### Conjugation -/

section conjugate
variable {n : Type} [Fintype n] [DecidableEq n] {κ : ℝ}

/-- The complex conjugate, entry by entry. -/
def cj (Q : Matrix n n ℂ) : Matrix n n ℂ := Q.map conj

/-- The resolvent of the conjugate matrix is the transposed resolvent. -/
lemma res_conj (Q : Matrix n n ℂ) : res κ (cj Q) = (res κ Q)ᵀ := by
  have e : shift (herm (cj Q)) κ = (shift (herm Q) κ)ᵀ := by
    rw [shift, shift, transpose_sub, transpose_smul, transpose_one]
    congr 1; ext (i | i) (j | j) <;> simp [herm, cj]
  exact (congrArg _ e).trans (transpose_nonsing_inv _).symm

/-- The conjugate matrix has the same count. -/
lemma reg_conj (Q : Matrix n n ℂ) : reg κ (cj Q) = reg κ Q := by rw [reg, res_conj, trace_transpose, reg]

lemma rowAt_conj (hk : 0 < κ) (Q : Matrix n n ℂ) (a : n ⊕ n) : ‖rowAt (res κ (cj Q)) a‖ = ‖rowAt (res κ Q) a‖ := by
  rw [res_conj, ← colAt_rowAt hk]; exact frobenius_norm_transpose (colAt (res κ Q) a)

/-- W₁ᵀW₂ for the conjugate matrix is W₁ᴴW₂. -/
lemma SS_conj {κ' : ℝ} (hk : 0 < κ) (Q Q' : Matrix n n ℂ) : ‖SS κ κ' (cj Q) Q'‖ = ‖(lower κ Q)ᴴ*lower κ' Q'‖ := by
  have e : ∀ a b, ((lower κ Q)ᴴ*lower κ' Q') a b = side n a*SS κ κ' (cj Q) Q' a b := fun a b => by
    simp only [SS, Matrix.mul_apply, transpose_apply, lower, of_apply, conjTranspose_apply, mul_sum, res_conj]
    refine sum_congr rfl fun j _ => ?_
    have := res_side hk Q a (.inr j)
    rw [show side n (.inr j) = -1 from rfl, conjTranspose_apply] at this
    linear_combination res κ' Q' (.inr j) b*this
  have s : ∀ a, ‖side n a‖ = 1 := fun a => by cases a <;> simp [side]
  simp only [Matrix.frobenius_norm_def, e, norm_mul, s, one_mul]

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {D ν : ℝ}

/-- The slot of the conjugate matrix. -/
def Slot.conj (a : Slot n Ω) : Slot n Ω :=
  ⟨fun y j => starRingEnd ℂ (a.x y j), starRingEnd ℂ a.m, starRingEnd ℂ a.ζ, a.κ⟩

/-- The matrix of the conjugate slot is the conjugate matrix. -/
lemma Slot.conj_P (a : Slot n Ω) (ω : n → Ω) : a.conj.P ω = cj (a.P ω) := by
  ext i j; by_cases h : i = j <;> simp [Slot.P, Slot.conj, cj, h]

/-- The conjugate row satisfies the same row law. -/
lemma RowLaw.conj {x : Ω → n → ℂ} (R : RowLaw ρ x D ν) : RowLaw ρ (fun y j => starRingEnd ℂ (x y j)) D ν := by
  have e : ∀ (y : Ω) {τ : Type} [Fintype τ] (C : Matrix (n ⊕ n) τ ℂ), ‖low (fun j => starRingEnd ℂ (x y j))*C‖ =
    ‖low (x y)*C.map (starRingEnd ℂ)‖ :=
    fun y τ _ C => by
      rw [← norm_conj_map (low (x y)*_), Matrix.map_mul]
      congr 2
      · ext u (a | a) <;> simp [low]
      · ext a b; simp
  refine ⟨fun j => Complex.continuous_conj.measurable.comp (R.meas j),
    fun j => ?_, fun j => ?_, fun τ _ C => ?_, fun C l l0 f hC => ?_⟩
  · exact (R.sq j).norm.mono (Complex.continuous_conj.measurable.comp (R.meas j)).aestronglyMeasurable
      (.of_forall fun y => by rw [RCLike.norm_conj, norm_norm])
  · rw [integral_conj, R.mean, map_zero]
  · simp only [e]; rw [← norm_conj_map C]; exact R.var τ _
  · simp only [e]
    refine R.tail _ l l0 (fun a => ?_) (by rwa [norm_conj_map])
    rw [show rowAt (C.map (starRingEnd ℂ)) a = (rowAt C a).map (starRingEnd ℂ) from rfl, norm_conj_map]; exact f a

/-- The conjugate slot satisfies the same hypotheses. -/
lemma Slot.Ok.conj {U : ℝ} {a : Slot n Ω} (A : a.Ok ρ D ν U) : a.conj.Ok ρ D ν U := { A with
  law := A.law.conj
  hζ := by rw [Slot.conj, RCLike.norm_conj]; exact A.hζ
  hm := by rw [Slot.conj, RCLike.norm_conj]; exact A.hm
  gap := by
    have : a.conj.ζ-Fintype.card n*a.conj.m = starRingEnd ℂ (a.ζ-Fintype.card n*a.m) := by simp [Slot.conj]
    rw [this, RCLike.norm_conj]; exact A.gap
  rare := by
    refine A.rare.mono (fun ω => le_of_eq ?_) le_rfl
    have h : a.conj.Fine D ν ω ↔ a.Fine D ν ω := by
      simp only [Slot.Fine, Slot.G, Slot.len, Slot.count, a.conj_P ω]
      simp only [show a.conj.κ = a.κ from rfl, rowAt_conj A.hk, reg_conj]
    classical exact if_congr h rfl rfl }
end conjugate

/-! ### The rows of the joint sample -/

section rows
variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {n : ℕ} {d s ν D κ : ℝ} (Z : Γ → Noise) (z : Γ → ℂ)

/-- The Gaussian coordinates of one row. -/
abbrev Tones (Z : Γ → Noise) (n : ℕ) := Σ r : Γ, Fin n × Fin (Z r).c

/-- The coins and Gaussian coordinates of all rows. -/
def toJoint (ω : Fin n → Entry (Fin n) (Tones Z n)) : JointSample Γ Z n :=
  (fun i => (ω i).1, fun q => (ω q.2.1).2 ⟨q.1, q.2.2⟩)

/-- The law of the rows of the joint sample. -/
abbrev jointRows (d s : ℝ) (Z : Γ → Noise) (n : ℕ) : Measure (Fin n → Entry (Fin n) (Tones Z n)) :=
  rowsLaw (Fin n) (entryLaw (Fin n) (Tones Z n) (tilt d s n))

lemma toJoint_law : MeasurePreserving (toJoint (n := n) Z) (jointRows d s Z n) (jointLaw d s Z n) := by
  let e : Coord Γ (Fin n) Z ≃ Fin n × Tones Z n :=
    ⟨fun q => (q.2.1, ⟨q.1, q.2.2⟩), fun q => ⟨q.2.1, q.1, q.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  exact ((MeasurePreserving.id (rowsLaw (Fin n) (rowLaw (Fin n) (tilt d s n)))).prod
    (uncurry_law (gaussianReal 0 1) e)).comp (measurePreserving_arrowProdEquivProdArrow (Fin n → Bool) (Tones Z n → ℝ)
      (Fin n) _ _)

/-- The coefficients of the noise at the shift r, with variance s. -/
def tone (s : ℝ) (r : Γ) : Matrix (Tones Z n) (Fin n) ℂ := of fun q j => if q.1 = r ∧
    q.2.1 = j then (√s:ℂ)*(Z q.1).e q.2.2 else 0

lemma tone_le (s0 : 0 ≤ s) (r : Γ) {τ : Type} [Fintype τ] (X : Matrix (Fin n) τ ℂ) : ‖tone (n := n) Z s r*X‖^2 ≤
    s*‖X‖^2 := by
  have e : ∀ q b, (tone (n := n) Z s r*X) q b = if q.1 = r then (√s:ℂ)*(Z q.1).e q.2.2*X q.2.1 b else 0 := fun q b => by
    rw [Matrix.mul_apply, sum_eq_single q.2.1 (fun j _ h => by simp [tone, Ne.symm h]) (by simp)]
    by_cases h : q.1 = r <;> simp [tone, h]
  rw [frobenius_sq, Fintype.sum_sigma, sum_eq_single r (fun l _ h => by simp [e, h]) (by simp), Fintype.sum_prod_type,
    frobenius_sq, mul_sum]
  refine le_of_eq (sum_congr rfl fun j _ => ?_)
  simp only [e, ite_true, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg s),
    Real.sq_sqrt s0, ← mul_sum]
  rw [← sum_mul, ← mul_sum, (Z r).unit, mul_one]

lemma tone_apart {r l : Γ} (h : r ≠ l) (f : ℂ → ℂ) (f0 : f 0 = 0) :
    ((tone (n := n) Z s r).map f)ᵀ*tone (n := n) Z s l = 0 := by
  ext j k
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun q _ => ?_
  by_cases a : q.1 = r
  · simp [tone, a, h]
  · simp [tone, a, f0]

lemma tone_twist {r : Γ} (h : twist (Z r) = 0) : (tone (n := n) Z s r)ᵀ*tone (n := n) Z s r = 0 := by
  ext j k
  rw [Matrix.mul_apply, Fintype.sum_sigma, sum_eq_single r (fun l _ h => by simp [tone, h]) (by simp),
    Fintype.sum_prod_type, sum_eq_single j (fun l _ h => by simp [tone, h]) (by simp)]
  by_cases e : j = k
  · have : ∑ c, (√s:ℂ)*(Z r).e c*((√s:ℂ)*(Z r).e c) = (√s:ℂ)^2*twist (Z r) := by
      rw [twist, mul_sum]; exact sum_congr rfl fun c _ => by ring
    simpa [tone, e, h] using this
  · simp [tone, e]

/-- The matrix at the shift r in units of ν³. -/
abbrev slot (d s ν : ℝ) (n : ℕ) (r : Γ) (κ : ℝ) : Slot (Fin n) (Entry (Fin n) (Tones Z n)) :=
  coinSlot d s ν n κ (z r) (tone Z s r)

/-- The matrix of `noisy` at one shift, in units of ν³, is the matrix of a slot. -/
lemma draw_model (hd : 0 < d) (hν : 0 < ν) (nν : (n:ℝ) = 1/ν^4) (r : Γ) (ω : Fin n → Entry (Fin n) (Tones Z n)) :
    (draw d (ν^3) z Z n s (toJoint Z ω).1 (toJoint Z ω).2).1 r = (slot Z z d s ν n r κ).P ω := by
  ext i j
  have sd : (√d:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hd).ne'
  have v0 : (ν:ℂ) ≠ 0 := by exact_mod_cast hν.ne'
  have dd : (d:ℂ) = (√d:ℂ)*√d := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt hd.le]
  have g : (√s:ℂ)*∑ c, ((ω i).2 ⟨r, j, c⟩:ℂ)*(Z r).e c = ∑ q, ((ω i).2 q:ℂ)*tone Z s r q j := by
    rw [Fintype.sum_sigma, sum_eq_single r (fun l _ h => by simp [tone, h]) (by simp), Fintype.sum_prod_type,
      sum_eq_single j (fun l _ h => by simp [tone, h]) (by simp), mul_sum]
    exact sum_congr rfl fun c _ => by simp [tone]; ring
  simp only [draw, coinSlot, Slot.P, centred, coin, tiltedQ, shifted, toJoint, Matrix.add_apply, Matrix.smul_apply,
    of_apply, smul_eq_mul, Noise.mat, g, nν]
  generalize ∑ q, ((ω i).2 q:ℂ)*tone Z s r q j = G
  generalize (tilt d s n : ℝ) = p
  by_cases b : (ω i).1 j <;> by_cases h : i = j <;> simp [b, h] <;> field_simp <;> rw [dd] <;> ring

/-- An average over the rows bounds the expectation under `noisy`. -/
lemma noisy_le {a X : ℝ} {φ : Space Γ (Fin n) → ℝ} (cφ : Continuous φ) (φ0 : ∀ Q, 0 ≤ φ Q)
    (h : Avg (jointRows d s Z n) (fun ω => φ (draw d a z Z n s (toJoint Z ω).1 (toJoint Z ω).2)) X) :
    noisy d a z Z n s φ ≤ X := by
  have m : Measurable fun x : JointSample Γ Z n => draw d a z Z n s x.1 x.2 := by
    refine Measurable.prodMk (measurable_pi_iff.2 fun r => ?_)
      ((measurable_of_finite (score d (tilt d s n))).comp measurable_fst)
    have proj : Measurable fun x : JointSample Γ Z n => fun k => x.2 ⟨r, k⟩ :=
      measurable_pi_iff.2 fun k => (measurable_pi_apply (⟨r, k⟩ : Coord Γ (Fin n) Z)).comp measurable_snd
    exact ((measurable_of_finite fun A : Sample n => (a:ℂ)⁻¹ • tiltedQ d s (z r) A).comp measurable_fst).add
      (((measurable_mat (Z r)).comp proj).const_smul (√s:ℂ))
  have mφ := cφ.measurable.comp m
  have T := toJoint_law (n := n) (d := d) (s := s) Z
  obtain ⟨F, iF, lF, bF⟩ := h
  have i := iF.mono' (mφ.comp T.measurable).aestronglyMeasurable
    (.of_forall fun ω => (Real.norm_of_nonneg (φ0 _)).trans_le (lF ω))
  have i' := (T.integrable_comp mφ.aestronglyMeasurable).1 i
  calc noisy d a z Z n s φ = ∫ x, φ (draw d a z Z n s x.1 x.2) ∂jointLaw d s Z n := (integral_prod _ i').symm
    _ = _ := (integral_pull T mφ.aestronglyMeasurable).symm
    _ ≤ _ := (integral_mono i iF lF).trans bF

/-! ### The hypotheses on the slots -/

variable {Z z} {g c κ' : ℝ} {r r' : Γ}

/-- The diagonal bound at the shift r fails with probability at most Dν⁴. -/
def Diagonal (Z : Γ → Noise) (z : Γ → ℂ) (d s c D ν κ : ℝ) (n : ℕ) (r : Γ) : Prop :=
  (jointRows d s Z n).real {ω | HighDiag (((ν^3 : ℝ) : ℂ) • (slot Z z d s ν n r κ).P ω) (ν^3*κ) n c} ≤ D*ν^4

/-- The slots of `noisy` satisfy the hypotheses of the row estimates. -/
theorem slot_ok (L : Large d g c D ν n) (top : κ ≤ D) (inv : 1 ≤ D*κ) (s0 : 0 ≤ s) (hs : s*ν ≤ 1)
    (hz : ‖z r‖ ≤ (1+√d)/2) (h : Diagonal Z z d s c D ν κ n r) :
    (slot Z z d s ν n r κ).Ok (entryLaw (Fin n) (Tones Z n) (tilt d s n)) D ν :=
  coin_ok L le_rfl n.le_succ inv (L.width top) s0 s0 hs (fun _ _ X => tone_le Z s0 r X) hz h

/-- The same slot at a shrinking width. The row law and the diagonal estimate retain their original constants. -/
theorem slot_ok_at (L : Large d g c D ν n) {U : ℝ} (one : 1 ≤ U) (small : D^9*ν*U ≤ 1)
    (top : κ*U ≤ D) (inv : 1 ≤ D*U*κ) (s0 : 0 ≤ s) (hs : s*ν ≤ 1)
    (hz : ‖z r‖ ≤ (1+√d)/2) (h : Diagonal Z z d s c D ν κ n r) :
    (slot Z z d s ν n r κ).Ok (entryLaw (Fin n) (Tones Z n) (tilt d s n)) D ν U := by
  have := L.dD
  have := L.hd
  have k : 0 < κ := pos_of_mul_pos_right (by linarith : 0 < D*U*κ) (mul_nonneg (by linarith) (by linarith))
  exact coin_ok_at L le_rfl n.le_succ one small inv (L.width ((le_mul_of_one_le_right k.le one).trans top))
    s0 s0 hs (fun _ _ X => tone_le Z s0 r X) hz h

/-- The diagonal estimate for one matrix with noise in this form. -/
lemma diagonal_of_noisy (L : Large d g c D ν n) (s0 : 0 ≤ s) (hs : s*ν ≤ 1)
    (h : ((bernoulliMatrix n (tilt d s n)).prod (std _)).real
      {x : Sample n × Gauss n (Z r) | HighDiag (tiltedQ d s (z r) x.1+perturb (Z r) (ν^3*√s) x.2) (ν^3*κ) n c} ≤
      2*c/n+2*(n*(momC 8*(n*(ν^3*√s)^2)^8))) : Diagonal Z z d s c D ν κ n r := by
  have hν := L.hν
  have T := (slot_law (n := n) d s Z r).comp (toJoint_law (n := n) (d := d) (s := s) Z)
  have e : {ω | HighDiag (((ν^3 : ℝ) : ℂ) • (slot Z z d s ν n r κ).P ω) (ν^3*κ) n c} = (slotSample Z r ∘ toJoint Z) ⁻¹'
      {x : Sample n × Gauss n (Z r) | HighDiag (tiltedQ d s (z r) x.1+perturb (Z r) (ν^3*√s) x.2) (ν^3*κ) n c} := by
    ext ω
    change HighDiag _ _ _ _ ↔ HighDiag _ _ _ _
    rw [← draw_model Z z (by linarith [L.hd]) hν L.nν, draw_scale (by positivity)]; rfl
  have m := diag_meas (Q := fun x : Sample n × Gauss n (Z r) => tiltedQ d s (z r) x.1+perturb (Z r) (ν^3*√s) x.2)
    (fun i j => ((measurable_of_finite fun A : Sample n => tiltedQ d s (z r) A i j).comp measurable_fst).add
      ((perturb_meas _ _ i j).comp measurable_snd)) (ν^3*κ) c
  unfold Diagonal
  rw [e, T.measureReal_preimage m.nullMeasurableSet]
  refine h.trans ?_
  have t : (n:ℝ)*(ν^3*√s)^2 ≤ ν := by
    rw [mul_pow, Real.sq_sqrt s0, L.nν, show 1/ν^4*((ν^3)^2*s) = ν*(s*ν) by field_simp]
    exact mul_le_of_le_one_right hν.le hs
  have m0 := momC_nonneg 8
  have t8 : (n:ℝ)*(momC 8*((n:ℝ)*(ν^3*√s)^2)^8) ≤ momC 8*ν^4 := by
    have := pow_le_pow_left₀ (by positivity) t 8
    calc _ ≤ (n:ℝ)*(momC 8*ν^8) := by gcongr
      _ = _ := by rw [L.nν]; field_simp
  have t1 : 2*c/n = 2*c*ν^4 := by rw [L.nν]; field_simp
  have := mul_le_mul_of_nonneg_right L.cD (show 0 ≤ ν^4 by positivity)
  have := mul_nonneg L.c0 (show 0 ≤ ν^4 by positivity)
  linarith

/-! ### Two shifts -/

variable {U : ℝ}

/-- Two slots with the same coins and orthogonal noises, for a product of the shifts away from 1. -/
lemma pair_match_at (L : Large d g c D ν n) (s0 : 0 ≤ s) (hs : s*ν ≤ 1) {a b : Slot (Fin n) (Entry (Fin n) (Tones Z n))}
    (A : a.Ok (entryLaw (Fin n) (Tones Z n) (tilt d s n)) D ν U)
    (B : b.Ok (entryLaw (Fin n) (Tones Z n) (tilt d s n)) D ν U) (hκ : a.κ*U ≤ D) (hκ' : b.κ*U ≤ D)
    {V V' : Matrix (Tones Z n) (Fin n) ℂ}
    (ha : ∀ y j, a.x y j = centred (tilt d s n) (1/(√d*ν^3)) V y j)
    (hb : ∀ y j, b.x y j = centred (tilt d s n) (1/(√d*ν^3)) V' y j) (hV : Vᵀ*V' = 0) {u : ℂ}
    (hu : a.ζ*b.ζ = ((ν^6 : ℝ) : ℂ)⁻¹*u) (gap : g ≤ ‖u-1‖) :
    Avg (jointRows d s Z n) (fun ω => a.mix b ω^2) ((D^47*U^3*ν)^2) := by
  have hν := L.hν; have hd := L.hd; have dD := L.dD
  have d0 : 0 < d := by linarith
  refine Slot.pair_mass_for_tests A B hκ hκ' (β := (((1/(√d*ν^3))^2*((tilt d s n : ℝ)*(1-tilt d s n)) : ℝ) : ℂ))
    (fun j k => ?_) ?_
  · simp only [ha, hb]; rw [centred_cov, hV]; simp
  set y := (n:ℝ)*(tilt d s n : ℝ)/d*(1-tilt d s n) with hy
  have e : ν^6*‖a.ζ*b.ζ-Fintype.card (Fin n)*(((1/(√d*ν^3))^2*((tilt d s n : ℝ)*(1-tilt d s n)) : ℝ) : ℂ)‖ =
    ‖u-(y:ℂ)‖ := by
    have v0 : (ν:ℂ) ≠ 0 := by exact_mod_cast hν.ne'
    have d0' : (d:ℂ) ≠ 0 := by exact_mod_cast d0.ne'
    have q : u-(y:ℂ) = ((ν^6 : ℝ) : ℂ)*
        (a.ζ*b.ζ-Fintype.card (Fin n)*(((1/(√d*ν^3))^2*((tilt d s n : ℝ)*(1-tilt d s n)) : ℝ) : ℂ)) := by
      rw [hu, hy, div_pow, mul_pow, Real.sq_sqrt d0.le, Fintype.card_fin]; push_cast; field_simp
    rw [q, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [e]
  have m := tilt_match d0 L.dn s0 ((le_div_iff₀ hν).2 hs)
  have sn : √(n:ℝ) = 1/ν^2 := by
    rw [L.nν, Real.sqrt_div zero_le_one, Real.sqrt_one, show ν^4 = (ν^2)^2 by ring, Real.sqrt_sq (by positivity)]
  rw [show (1/ν)/√(n:ℝ)+((1/ν)^2+2*d)/n = ν+ν^2+2*d*ν^4 by rw [sn, L.nν]; field_simp; ring] at m
  have h2 : ν^2 ≤ ν := pow_le_of_le_one hν.le L.ν1 (by norm_num)
  have h4 : ν^4 ≤ ν := pow_le_of_le_one hν.le L.ν1 (by norm_num)
  have small : D*|1-y| ≤ 1 := by
    have b1 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2*d by linarith)
    have b2 := mul_le_mul_of_nonneg_right dD hν.le
    have b3 : |1-y| ≤ D*ν := m.trans (by nlinarith)
    exact (mul_le_mul_of_nonneg_left b3 (by linarith)).trans L.sq_small
  have tri : ‖u-1‖ ≤ ‖u-(y:ℂ)‖+|1-y| := by
    rw [show u-1 = (u-(y:ℂ))-((1-y : ℝ):ℂ) by push_cast; ring]
    exact (norm_sub_le _ _).trans (by rw [Complex.norm_real, Real.norm_eq_abs])
  have := mul_le_mul_of_nonneg_left (gap.trans tri) (show 0 ≤ D by linarith)
  have := L.gD
  linarith

lemma pair_match (L : Large d g c D ν n) (s0 : 0 ≤ s) (hs : s*ν ≤ 1) {a b : Slot (Fin n) (Entry (Fin n) (Tones Z n))}
    (A : a.Ok (entryLaw (Fin n) (Tones Z n) (tilt d s n)) D ν)
    (B : b.Ok (entryLaw (Fin n) (Tones Z n) (tilt d s n)) D ν) (hκ : a.κ ≤ D) (hκ' : b.κ ≤ D)
    {V V' : Matrix (Tones Z n) (Fin n) ℂ}
    (ha : ∀ y j, a.x y j = centred (tilt d s n) (1/(√d*ν^3)) V y j)
    (hb : ∀ y j, b.x y j = centred (tilt d s n) (1/(√d*ν^3)) V' y j) (hV : Vᵀ*V' = 0) {u : ℂ}
    (hu : a.ζ*b.ζ = ((ν^6 : ℝ) : ℂ)⁻¹*u) (gap : g ≤ ‖u-1‖) :
    Avg (jointRows d s Z n) (fun ω => a.mix b ω^2) ((D^47*ν)^2) := by
  simpa only [one_pow, mul_one] using pair_match_at L s0 hs A B
    (by simpa using hκ) (by simpa using hκ') ha hb hV hu gap

/-- The transposed product, for the noises of two shifts or circular noise. -/
theorem pair_transpose_at (L : Large d g c D ν n) (s0 : 0 ≤ s) (hs : s*ν ≤ 1)
    (A : (slot Z z d s ν n r κ).Ok (entryLaw (Fin n) (Tones Z n) (tilt d s n)) D ν U)
    (B : (slot Z z d s ν n r' κ').Ok (entryLaw (Fin n) (Tones Z n) (tilt d s n)) D ν U) (hκ : κ*U ≤ D) (hκ' : κ'*U ≤ D)
    (tw : r = r' → twist (Z r) = 0)
    (gap : g ≤ ‖z r*z r'-1‖) :
    Avg (jointRows d s Z n) (fun ω => (slot Z z d s ν n r κ).mix (slot Z z d s ν n r' κ') ω^2) ((D^47*U^3*ν)^2) := by
  refine pair_match_at L s0 hs A B hκ hκ' (fun _ _ => rfl) (fun _ _ => rfl) ?_ (u := z r*z r') ?_ gap
  · by_cases h : r = r'
    · subst h; exact tone_twist Z (tw rfl)
    · simpa using tone_apart (n := n) (s := s) Z h id rfl
  · simp only [coinSlot]; push_cast; ring

/-- The product with the adjoint, for two different shifts. -/
theorem pair_adjoint_at (L : Large d g c D ν n) (s0 : 0 ≤ s) (hs : s*ν ≤ 1)
    (A : (slot Z z d s ν n r κ).Ok (entryLaw (Fin n) (Tones Z n) (tilt d s n)) D ν U)
    (B : (slot Z z d s ν n r' κ').Ok (entryLaw (Fin n) (Tones Z n) (tilt d s n)) D ν U)
    (hκ : κ*U ≤ D) (hκ' : κ'*U ≤ D) (h : r ≠ r') (gap : g ≤ ‖conj (z r)*z r'-1‖) :
    Avg (jointRows d s Z n) (fun ω => (slot Z z d s ν n r κ).conj.mix (slot Z z d s ν n r' κ') ω^2)
    ((D^47*U^3*ν)^2) := by
  refine pair_match_at L s0 hs A.conj B hκ hκ' (V := (tone Z s r).map conj) (fun y j => ?_) (fun _ _ => rfl)
    (tone_apart Z h _ (map_zero _)) (u := conj (z r)*z r') ?_ gap
  · simp [Slot.conj, coinSlot, centred]
  · simp only [coinSlot, Slot.conj, map_mul, map_inv₀, Complex.conj_ofReal]; push_cast; ring

/-- Fixed-width case of `pair_transpose_at`. -/
theorem pair_transpose (L : Large d g c D ν n) (s0 : 0 ≤ s) (hs : s*ν ≤ 1)
    (A : (slot Z z d s ν n r κ).Ok (entryLaw (Fin n) (Tones Z n) (tilt d s n)) D ν)
    (B : (slot Z z d s ν n r' κ').Ok (entryLaw (Fin n) (Tones Z n) (tilt d s n)) D ν) (hκ : κ ≤ D) (hκ' : κ' ≤ D)
    (tw : r = r' → twist (Z r) = 0)
    (gap : g ≤ ‖z r*z r'-1‖) :
    Avg (jointRows d s Z n) (fun ω => (slot Z z d s ν n r κ).mix (slot Z z d s ν n r' κ') ω^2) ((D^47*ν)^2) := by
  simpa only [one_pow, mul_one] using pair_transpose_at L s0 hs A B
    (by simpa using hκ) (by simpa using hκ') tw gap

/-- Fixed-width case of `pair_adjoint_at`. -/
theorem pair_adjoint (L : Large d g c D ν n) (s0 : 0 ≤ s) (hs : s*ν ≤ 1)
    (A : (slot Z z d s ν n r κ).Ok (entryLaw (Fin n) (Tones Z n) (tilt d s n)) D ν)
    (B : (slot Z z d s ν n r' κ').Ok (entryLaw (Fin n) (Tones Z n) (tilt d s n)) D ν)
    (hκ : κ ≤ D) (hκ' : κ' ≤ D) (h : r ≠ r') (gap : g ≤ ‖conj (z r)*z r'-1‖) :
    Avg (jointRows d s Z n) (fun ω => (slot Z z d s ν n r κ).conj.mix (slot Z z d s ν n r' κ') ω^2)
    ((D^47*ν)^2) := by
  simpa only [one_pow, mul_one] using pair_adjoint_at L s0 hs A B
    (by simpa using hκ) (by simpa using hκ') h gap
end rows

end SparseEdge.MicroLaw.Replace.Decor
