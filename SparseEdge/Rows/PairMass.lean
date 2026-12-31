module

public import SparseEdge.Rows.Direction
public import SparseEdge.Rows.PairMeans

@[expose] public section


/-! # The lower rows of the resolvents at two shifts are nearly orthogonal

Let q² be the mean of the square of `Slot.overlap`, the weighted size of the product S of the lower rows. The test of
`Slot.pairTest` has the sum ζ₁ ζ₂ M over the own rows and n β M over new rows, and M is -κ₁ κ₂ times this square. So
`row_balance` bounds |ζ₁ ζ₂ - nβ| q² by the changes of the test and by the mass of the constant direction. The
changes are products of an activity with S and an activity without S, or two of the latter. The result is the
quadratic inequality q² ≤ D^k (U³ν q + U⁶ν²), and hence q ≤ D^47 U³ν (`pair_mass`). -/
open MeasureTheory ProbabilityTheory Matrix Finset Function
open scoped Matrix.Norms.Frobenius ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.MicroLaw.Replace.Decor
open Green Resolvent

variable {U : ℝ}
variable {n : Type} {Ω : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace Ω] {ρ : Measure Ω} {D ν : ℝ}
namespace Slot
variable {a b : Slot n Ω} (A : a.Ok ρ D ν U) (B : b.Ok ρ D ν U)
include A B

/-! ### Size and measurability -/

lemma cross_meas (c d : n ⊕ n) : Measurable fun ω => a.cross b ω c d :=
  measurable_product (A := fun ω => (lower a.κ (a.P ω))ᵀ) (B := fun ω => lower b.κ (b.P ω))
    (fun c _ => A.G_meas _ c) (fun _ d => B.G_meas _ d) c d

lemma mix_meas : Measurable (a.overlap b) :=
  ((pairRoot_weight A B).meas.pow_const 3).mul (norm_meas (cross_meas A B))

lemma size_le {t : (n → Ω) → ℝ} (W : a.Weight t) (ω : n → Ω) : t ω*‖a.G ω‖ ≤ D^2*U :=
  (W.size A ω).trans (by have := A.D2; rw [div_eq_mul_one_div]; exact (mul_le_mul_of_nonneg_left A.lower (by linarith)).trans_eq (by ring))

lemma mix_le (ω : n → Ω) : a.overlap b ω ≤ D^4*U^2 := by
  have hU := A.u_pos
  have W := pairRoot_weight A B; have W' : b.Weight (a.pairRoot b) := pairRoot_comm (a := a) ▸ pairRoot_weight B A
  have p := W.pos ω
  have l : ‖a.cross b ω‖ ≤ ‖a.G ω‖*‖b.G ω‖ := (Matrix.frobenius_norm_mul _ _).trans (by
    rw [frobenius_norm_transpose]
    exact mul_le_mul (norm_block_le _ Sum.inr_injective injective_id) (norm_block_le _ Sum.inr_injective injective_id)
      (norm_nonneg _) (norm_nonneg _))
  calc _ ≤ a.pairRoot b ω^2*(‖a.G ω‖*‖b.G ω‖) :=
        mul_le_mul (pow_le_pow_of_le_one p.le (W.one A ω) (by norm_num)) l (norm_nonneg _) (by positivity)
    _ = (a.pairRoot b ω*‖a.G ω‖)*(a.pairRoot b ω*‖b.G ω‖) := by ring
    _ ≤ D^2*U*(D^2*U) := mul_le_mul (size_le A B W ω) (size_le B A W' ω) (by positivity) (by positivity)
    _ = _ := by ring

/-- The size of the test in terms of both excesses. -/
lemma pairTest_le (ω : n → Ω) (y : Ω) : ‖a.pairTest b ω y‖ ≤ 16*D^6*U^2/ν^2*(1+(a.excess D ν ω y+b.excess D ν ω y)) := by
  have W := pairRoot_weight A B; have W' : b.Weight (a.pairRoot b) := pairRoot_comm (a := a) ▸ pairRoot_weight B A
  have p := W.pos ω; have hν := A.hν; have hU := A.u_pos; have D2 := A.D2
  have form : ∀ {c : Slot n Ω}, c.Ok ρ D ν U → c.Weight (a.pairRoot b) →
      (a.pairRoot b ω*‖low (c.x y)*c.G ω‖)^2 ≤ 16*D^6*U^2/ν^2*(1+c.excess D ν ω y) := fun {c} H V => by
    have := H.hk; have e := c.excess_nonneg (D := D) (ν := ν) ω y
    refine (V.form H ω y).trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
    calc _ = (4*D^2/ν)^2*(1/c.κ)^2 := by field_simp
      _ ≤ (4*D^2/ν)^2*(D*U)^2 := by gcongr; exact H.lower
      _ = _ := by ring
  have f₁ := form A W; have f₂ := form B W'
  calc _ ≤ a.pairRoot b ω^2*(‖low (a.x y)*a.G ω‖*‖low (b.x y)*b.G ω‖) := by
        refine (entry_le_norm (_ • _) () ()).trans ?_
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        refine mul_le_mul (pow_le_pow_of_le_one p.le (W.one A ω) (by norm_num))
          ((Matrix.frobenius_norm_mul _ _).trans ?_) (norm_nonneg _) (by positivity)
        rw [frobenius_norm_transpose]
        exact mul_le_mul (right_le _) (right_le _) (norm_nonneg _) (norm_nonneg _)
    _ = (a.pairRoot b ω*‖low (a.x y)*a.G ω‖)*(a.pairRoot b ω*‖low (b.x y)*b.G ω‖) := by ring
    _ ≤ (16*D^6*U^2/ν^2*(1+a.excess D ν ω y)+16*D^6*U^2/ν^2*(1+b.excess D ν ω y))/2 := by
      linarith [two_mul_le_add_sq (a.pairRoot b ω*‖low (a.x y)*a.G ω‖) (a.pairRoot b ω*‖low (b.x y)*b.G ω‖)]
    _ ≤ _ := by
      have := a.excess_nonneg (D := D) (ν := ν) ω y; have := b.excess_nonneg (D := D) (ν := ν) ω y
      have : 0 ≤ 16*D^6*U^2/ν^2 := by positivity
      nlinarith

variable [IsProbabilityMeasure ρ]

lemma pairTest_meas : Measurable fun p : (n → Ω) × Ω => a.pairTest b p.1 p.2 := by
  have f : ∀ {c : Slot n Ω}, c.Ok ρ D ν U → ∀ u j,
      Measurable fun p : (n → Ω) × Ω => (low (c.x p.2)*c.G p.1*right n) u j :=
    fun H => measurable_product (B := fun _ => right n)
      (low_meas H.law measurable_snd fun c d => (H.G_meas c d).comp measurable_fst) fun _ _ => measurable_const
  exact (Complex.measurable_ofReal.comp (((pairRoot_weight A B).meas.pow_const 6).comp measurable_fst)).mul
    (measurable_product (B := fun p : (n → Ω) × Ω => (low (b.x p.2)*b.G p.1*right n)ᵀ) (f A) (fun j c => f B c j) () ())

/-! ### Energies -/

/-- The part of the activity with the factor S has the energy of `overlap`. -/
lemma mixed_energy {q : ℝ} (q0 : 0 ≤ q) (h : Avg (rowsLaw n ρ) (fun ω => a.overlap b ω^2) (q^2)) :
    Energy (twoLaw n ρ) (a.mixed b ν) (D^7*q) := by
  have W := pairRoot_weight A B; have hU := A.u_pos; have D2 := A.D2; have hk := A.hk
  have e : Energy (twoLaw n ρ) (fun i ω => a.pairRoot b ω.1^3*‖rowAt (a.cross b ω.1) (.inl i)‖) q :=
    upper_energy q0 h.old
  have E := e.fresh fun i => ((W.meas.pow_const 3).comp measurable_fst).mul
    (norm_meas fun _ d => (cross_meas A B _ d).comp measurable_fst)
  have prop (ω : n → Ω) : a.κ*‖a.propagated b ω‖ ≤ ‖a.cross b ω‖ := by
    let J := (a.cross b ω).map conj
    change a.κ*‖res a.κ (a.P ω)*J‖ ≤ _
    rw [← norm_conj_map (a.cross b ω)]
    change a.κ*‖res a.κ (a.P ω)*J‖ ≤ ‖J‖
    refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2
    rw [mul_pow, frobenius_sq, frobenius_sq, sum_comm, mul_sum, sum_comm (f := fun i j => ‖J i j‖^2)]
    exact sum_le_sum fun i _ => Green.Micro.ward_contraction (herm_isHermitian (a.P ω)) hk J i
  have mp (i j) : Measurable fun ω => a.propagated b ω i j :=
    measurable_product A.G_meas (B := fun ω => (a.cross b ω).map conj)
      (fun c d => Complex.continuous_conj.measurable.comp (cross_meas A B c d)) i j
  have ep : Energy (twoLaw n ρ) (fun i ω => a.pairRoot b ω.1^3*‖rowAt (a.propagated b ω.1) (.inl i)‖) (q/a.κ) := by
    refine upper_energy (by positivity) ?_
    rw [div_pow, div_eq_inv_mul]
    refine (h.old.const_mul (inv_nonneg.2 (sq_nonneg _))).mono (fun ω => ?_) le_rfl
    rw [← inv_pow, ← mul_pow]
    have h0 := W.pos ω.1
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [le_inv_mul_iff₀ hk, mul_left_comm, overlap]
    exact mul_le_mul_of_nonneg_left (prop _) (by positivity)
  have Ep := ep.fresh fun i => ((W.meas.pow_const 3).comp measurable_fst).mul
    (norm_meas fun _ d => (mp _ d).comp measurable_fst)
  refine (((after_G A W (mix_meas A B) (mix_nonneg A B) q0 h).const_mul hk.le).add
    (E.add (Ep.const_mul hk.le))).mono (fun i ω => mixed_nonneg A B i ω) (fun i ω => le_rfl) ?_
  calc _ = (7*D^2+2)*q := by field_simp; ring
    _ ≤ (7*D^2+D^2)*q := by gcongr; nlinarith
    _ = 2^3*D^2*q := by ring
    _ ≤ D^3*D^2*q := by gcongr
    _ = D^5*q := by ring
    _ ≤ _ := by gcongr <;> linarith

/-- The energy of both activities. -/
lemma acts_energy : Energy (twoLaw n ρ) (fun i ω => a.act ν (a.pairRoot b) i ω+b.act ν (a.pairRoot b) i ω) (D^7*U) := by
  have W := pairRoot_weight A B; have W' : b.Weight (a.pairRoot b) := pairRoot_comm (a := a) ▸ pairRoot_weight B A
  have hU := A.u_pos; have D2 := A.D2; have hν := A.hν
  have le : ∀ {c : Slot n Ω}, c.Ok ρ D ν U → 8*D^2/c.κ ≤ D^6*U := fun {c} H => by
    have := H.hk
    calc _ = 2^3*D^2*(1/c.κ) := by ring
      _ ≤ D^3*D^2*(D*U) := by gcongr; exact H.lower
      _ = _ := by ring
  refine ((act_energy A W).add (act_energy B W')).mono (fun i ω => add_nonneg (act_nonneg hν.le W.pos)
    (act_nonneg hν.le W.pos)) (fun i ω => le_rfl) ((add_le_add (le A) (le B)).trans ?_)
  calc D^6*U+D^6*U = 2*(D^6*U) := by ring
    _ ≤ D*(D^6*U) := by gcongr
    _ = _ := by ring

/-- The weighted column sums at the common weight. -/
lemma flat_avg (hκ : a.κ ≤ D) {t : (n → Ω) → ℝ} (t0 : ∀ ω, 0 < t ω) (le : ∀ ω, t ω^2*(1+a.count ω) ≤ 1) :
    Avg (rowsLaw n ρ) (fun ω => (t ω^2*‖flatRow n*a.G ω‖)^2) ((D^23*U^2/ν)^2) := by
  have hk := A.hk; have hU := A.u_pos; have D2 := A.D2; have hν := A.hν
  refine ((direction_mass A).const_mul (sq_nonneg (2*D))).mono (fun ω => ?_) ?_
  · have c := A.count_nonneg ω
    rw [← mul_pow, sums, flatRow, G, low_col hk, ← G, ← mul_assoc]
    refine pow_le_pow_left₀ (by have := t0 ω; positivity) (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) 2
    rw [a.root_sq ω c, ← div_eq_mul_inv, le_div_iff₀ (by linarith)]
    calc t ω^2*(1+a.count ω) ≤ t ω^2*(2*D*(1+a.count ω)) := by gcongr; nlinarith
      _ = 2*D*(t ω^2*(1+a.count ω)) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by linarith) (le ω)
  · rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have inv := A.lower
    calc _ = 2*D^20/ν*(1/a.κ)^2 := by field_simp
      _ ≤ D*D^20/ν*(D*U)^2 := by gcongr
      _ = _ := by ring

/-! ### The balance -/

variable (ha : a.κ*U ≤ D) (hb : b.κ*U ≤ D) {β : ℂ} (cov : ∀ j k, ∫ y, a.x y j*b.x y k ∂ρ = if j = k then β else 0)
include ha hb cov

/-- **The balance of the rows at two shifts.** -/
lemma pair_balance {q : ℝ} (q0 : 0 ≤ q) (h : Avg (rowsLaw n ρ) (fun ω => a.overlap b ω^2) (q^2)) :
    ‖a.ζ*b.ζ-Fintype.card n*β‖*(a.κ*b.κ*∫ ω, a.overlap b ω^2 ∂rowsLaw n ρ) ≤ D^43*U/ν^5*q+D^52*U^4/ν^4 := by
  have hν := A.hν; have hU := A.u_pos; have D2 := A.D2; have ν1 := A.ν1; have k₁ := A.hk; have k₂ := B.hk
  have W := pairRoot_weight A B; have W' : b.Weight (a.pairRoot b) := pairRoot_comm (a := a) ▸ pairRoot_weight B A
  have E := acts_energy A B
  have F := (mixed_energy A B q0 h).add (mixed_energy B A q0 (by rwa [mix_comm]))
  have mM : Measurable (a.pairMass b) := by
    rw [funext (pairMass_eq k₁ k₂)]
    exact Complex.measurable_ofReal.comp ((((mix_meas A B).pow_const 2).const_mul _).neg)
  have iM : Integrable (a.pairMass b) (rowsLaw n ρ) :=
    .of_bound mM.aestronglyMeasurable (a.κ*b.κ*(D^4*U^2)^2) (.of_forall fun ω => by
      rw [pairMass_eq k₁ k₂, Complex.norm_real, norm_neg, Real.norm_of_nonneg (by positivity)]
      gcongr; exacts [mix_nonneg A B ω, mix_le A B ω])
  have own := ((avg_const (4*D^6*U^2/ν^3)).add (((flat_avg A B (A.scaled ha) W.pos W.le).add (flat_avg B A (B.scaled hb) W.pos W'.le)).const_mul
    (by positivity : 0 ≤ 2*D^2/ν^2))).mono (own_mass A B (A.scaled ha) (B.scaled hb)) le_rfl
  have bal := row_balance (pairTest_meas A B) (A.excess_ok.add B.excess_ok) (by positivity) (pairTest_le A B)
    (fun i ω => mul_nonneg (add_nonneg (act_nonneg hν.le W.pos) (act_nonneg hν.le W.pos)) (by
      have := mixed_nonneg A B i ω; have := mixed_nonneg B A i ω
      have := act_nonneg (a := a) (i := i) (ω := ω) hν.le W.pos
      have := act_nonneg (a := b) (i := i) (ω := ω) hν.le W.pos
      positivity))
    (E.mul ((F.const_mul (by positivity : 0 ≤ D^28/ν^5)).add (E.const_mul (by positivity : 0 ≤ D^24*U^2/ν^4))))
    (fun i ω C => have ⟨C, C'⟩ := C.split excess_nonneg excess_nonneg; pair_change A B ha hb C C')
    iM own (new_mean A B cov)
  have M0 : 0 ≤ a.κ*b.κ*∫ ω, a.overlap b ω^2 ∂rowsLaw n ρ := by
    have := integral_nonneg (μ := rowsLaw n ρ) fun ω => sq_nonneg (a.overlap b ω); positivity
  simp only [pairMass_eq k₁ k₂, integral_complex_ofReal, integral_neg, integral_const_mul, Complex.norm_real, norm_neg,
    Real.norm_of_nonneg M0] at bal
  refine bal.trans ?_
  have u24 : U^2 ≤ U^4 := pow_le_pow_right₀ A.one (by norm_num)
  calc _ = 2*D^42*U/ν^5*q+(D^38*U^4+1152*ν^2*D^7*U^2+4*ν*D^6*U^2+2^2*D^48*U^4)/ν^4 := by field_simp; ring
    _ ≤ D*D^42*U/ν^5*q+(D^50*U^4+D^50*U^4+D^50*U^4+D^50*U^4)/ν^4 := by
      have z1 : 1152*ν^2*D^7 ≤ D^50 := by
        calc _ ≤ 2^11*1^2*D^7 := by gcongr; norm_num
          _ ≤ D^11*1^2*D^7 := by gcongr
          _ = D^18 := by ring
          _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)
      have z2 : 4*ν*D^6 ≤ D^50 := by
        calc _ ≤ 2^2*1*D^6 := by gcongr; norm_num
          _ ≤ D^2*1*D^6 := by gcongr
          _ = D^8 := by ring
          _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)
      have z3 : 2^2*D^48 ≤ D^50 := by
        calc _ ≤ D^2*D^48 := by gcongr
          _ = _ := by ring
      gcongr <;> linarith
    _ = D^43*U/ν^5*q+2^2*D^50*U^4/ν^4 := by ring
    _ ≤ D^43*U/ν^5*q+D^2*D^50*U^4/ν^4 := by gcongr
    _ = _ := by ring

/-- **Two shifts.** The lower rows of the two resolvents are nearly orthogonal, if the shifts stay away from the
covariance of the rows. -/
theorem pair_mass (gap : 1 ≤ D*(ν^6*‖a.ζ*b.ζ-Fintype.card n*β‖)) :
    Avg (rowsLaw n ρ) (fun ω => a.overlap b ω^2) ((D^47*U^3*ν)^2) := by
  have hν := A.hν; have hU := A.u_pos; have D2 := A.D2; have k₁ := A.hk; have k₂ := B.hk
  have i : Integrable (fun ω => a.overlap b ω^2) (rowsLaw n ρ) :=
    .of_bound ((mix_meas A B).pow_const 2).aestronglyMeasurable ((D^4*U^2)^2) (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (mix_nonneg A B ω) (mix_le A B ω) 2)
  refine avg_root i fun q q0 hq => ?_
  have bal := pair_balance A B ha hb cov q0 (avg_of i hq.le)
  rw [hq] at bal
  have quad : q^2 ≤ D^46*U^3*ν*q+(D^28*U^3*ν)^2 := by
    calc q^2 = 1*(1*1*q^2) := by ring
      _ ≤ D*(ν^6*‖a.ζ*b.ζ-Fintype.card n*β‖)*((D*U*a.κ)*(D*U*b.κ)*q^2) := by gcongr; exacts [A.inv, B.inv]
      _ = D^3*U^2*ν^6*(‖a.ζ*b.ζ-Fintype.card n*β‖*(a.κ*b.κ*q^2)) := by ring
      _ ≤ D^3*U^2*ν^6*(D^43*U/ν^5*q+D^52*U^4/ν^4) := by gcongr
      _ = D^46*U^3*ν*q+D^55*U^6*ν^2 := by field_simp
      _ ≤ D^46*U^3*ν*q+D^56*U^6*ν^2 := by gcongr <;> linarith
      _ = _ := by ring
  refine (root_le (by positivity) (by positivity) quad).trans ?_
  calc _ ≤ D^46*U^3*ν+D^46*U^3*ν := by gcongr <;> linarith
    _ = 2*D^46*U^3*ν := by ring
    _ ≤ D*D^46*U^3*ν := by gcongr
    _ = _ := by ring

/-- The comparison code also uses the smaller weight H⁻⁶. -/
theorem pair_mass_for_tests (gap : 1 ≤ D*(ν^6*‖a.ζ*b.ζ-Fintype.card n*β‖)) :
    Avg (rowsLaw n ρ) (fun ω => a.mix b ω^2) ((D^47*U^3*ν)^2) := by
  refine (pair_mass A B ha hb cov gap).mono (fun ω => ?_) le_rfl
  have h := pairRoot_weight A B
  have := h.pos ω
  refine pow_le_pow_left₀ (by unfold mix; positivity) ?_ 2
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one this.le (h.one A ω) (by decide : 3 ≤ 12)) (norm_nonneg _)

end Slot
end SparseEdge.MicroLaw.Replace.Decor
