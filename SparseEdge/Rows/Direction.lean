module

public import SparseEdge.Rows.Activity
public import SparseEdge.Tools.Scale

@[expose] public section


/-! # The constant direction carries little mass of the resolvent

Let g = G 1ᵀ be the column sums of the resolvent on the lower copy and t⁻² = 1+count. The test of a row y is
t⁴ y g (`Slot.flatTest`). By the row equations its sum over the own rows is (ζ-nm) t⁴ (1 g) up to a term of order κ,
and its mean over a new row vanishes. The imaginary part of 1 g is κ‖g‖². The change of the test is at most a
product of two activities: one of g and one of G (`flat_change`). So `row_balance` is a quadratic inequality for
the root r of the mean of t⁴‖g‖². The result is `direction_mass`: r is at most D^19/(ν κ²), uniformly in κ ≤ 1/ν. -/
open MeasureTheory ProbabilityTheory Matrix Finset Function
open scoped Matrix.Norms.Frobenius
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.MicroLaw.Replace.Decor
open Green Resolvent

variable {U : ℝ}
variable {n : Type} {Ω : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace Ω] {ρ : Measure Ω}

/-- A mean square is bounded if its root satisfies the bound. -/
lemma avg_root {f : (n → Ω) → ℝ} {c : ℝ} (i : Integrable (fun ω => f ω^2) (rowsLaw n ρ))
    (h : ∀ q, 0 ≤ q → ∫ ω, f ω^2 ∂rowsLaw n ρ = q^2 → q ≤ c) : Avg (rowsLaw n ρ) (fun ω => f ω^2) (c^2) := by
  have e := (Real.sq_sqrt (integral_nonneg fun ω => sq_nonneg (f ω) : 0 ≤ ∫ ω, f ω^2 ∂rowsLaw n ρ)).symm
  exact avg_of i (e.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) (h _ (Real.sqrt_nonneg _) e) 2))

namespace Slot
variable (a : Slot n Ω)

/-- The column sums of the resolvent on the lower copy. -/
def sums (ω : n → Ω) : Matrix (n ⊕ n) Unit ℂ := a.G ω*(flatRow n)ᴴ
/-- The weight of the constant direction. -/
def root (ω : n → Ω) : ℝ := (√(1+a.count ω))⁻¹
omit [MeasurableSpace Ω] in
/-- The weight depends only on the count, also for widths below one. -/
lemma root_sq (ω : n → Ω) (h : 0 ≤ a.count ω) : a.root ω^2 = (1+a.count ω)⁻¹ := by
  rw [root, inv_pow, Real.sq_sqrt (by linarith)]

/-- The test of the row y in the constant direction. -/
def flatTest (ω : n → Ω) (y : Ω) : ℂ := ((a.root ω^4 : ℝ) : ℂ)*(low (a.x y)*a.sums ω) () ()
/-- The sum of the test over all rows, up to the factor ζ - nm. -/
def flatMass (ω : n → Ω) : ℂ := ((a.root ω^4 : ℝ) : ℂ)*(flatRow n*a.sums ω) () ()

variable {a} {D ν : ℝ} (A : a.Ok ρ D ν U)
include A

lemma root_weight : a.Weight a.root :=
  weight_of ((measurable_reg A.P_meas).const_add _) A.hk fun _ => le_rfl

/-- The energy of the column sums. -/
lemma flatMass_im (ω : n → Ω) : (a.flatMass ω).im = a.κ*(a.root ω^2*‖a.sums ω‖)^2 := by
  have := low_energy A.hk (a.P ω) fun _ : n => 1
  rw [flatMass, Complex.im_ofReal_mul, sums, ← Matrix.mul_assoc]
  change a.root ω^4*((flatRow n*res a.κ (a.P ω)*(flatRow n)ᴴ) () ()).im = _
  rw [flatRow, ← this]; unfold G; ring

omit A in
lemma up_flat (i : n) : up i*(flatRow n)ᴴ = 0 := by ext u v; simp [up, flatRow, low, Matrix.mul_apply]

/-- The sum of the test over the own rows. -/
lemma flat_own (ω : n → Ω) : ‖∑ i, a.flatTest ω (ω i)-(a.ζ-Fintype.card n*a.m)*a.flatMass ω‖ ≤
    ∑ i, a.root ω^2*‖rowAt (a.sums ω) (.inl i)‖*a.κ := by
  have W := root_weight A
  have t0 := (W.pos ω).le
  have t2 := pow_le_one₀ t0 (W.one A ω) (n := 2)
  have one : (flatRow n*a.sums ω) () () = ∑ i, a.sums ω (.inr i) () := by simp [flatRow, low, Matrix.mul_apply]
  have o : ∀ i, (low (a.x (ω i))*a.sums ω) () () = a.κ*Complex.I*a.sums ω (.inl i) ()
      -a.m*(flatRow n*a.sums ω) () ()+a.ζ*a.sums ω (.inr i) () := fun i => by
    rw [sums, own_mul a A.hk, up_flat, zero_add]; rfl
  have e : ∑ i, a.flatTest ω (ω i)-(a.ζ-Fintype.card n*a.m)*a.flatMass ω =
      ∑ i, ((a.root ω^4 : ℝ) : ℂ)*(a.κ*Complex.I*a.sums ω (.inl i) ()) := by
    simp only [flatTest, flatMass, o, ← mul_sum, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    rw [← one]; ring
  rw [e]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg A.hk.le]
  calc _ = a.root ω^2*(a.root ω^2*‖a.sums ω (.inl i) ()‖*a.κ) := by ring
    _ ≤ 1*(a.root ω^2*‖rowAt (a.sums ω) (.inl i)‖*a.κ) := by
      have := A.hk; gcongr; exact entry_le_norm (rowAt (a.sums ω) (.inl i)) () ()
    _ = _ := one_mul _

/-- **The change of the test** when the row i is exchanged: the activity in the column sums times a small factor. -/
lemma flat_change {i : n} {ω : (n → Ω) × (n → Ω)} (C : Calm (a.excess D ν) i ω) :
    ‖a.flatTest (renew i ω) (ω.2 i)-a.flatTest ω.1 (ω.2 i)‖ ≤ a.after ν (fun ω => a.root ω^2) a.sums i ω*
      (4/ν^3*(a.root ω.1*‖low (a.x (ω.2 i))*colAt (a.G ω.1) (.inl i)‖)+D^11/(a.κ*ν^2)) := by
  have W := root_weight A
  have hk := A.hk; have hν := A.hν; have D2 := A.D2
  have t0 := W.pos ω.1; have t0' := W.pos (renew i ω)
  have t1 := W.one A ω.1; have t1' := W.one A (renew i ω)
  have c := A.count_nonneg ω.1; have c' := A.count_nonneg (renew i ω)
  have k : 128 ≤ D^7 := le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two D2 7)
  obtain ⟨near, dt⟩ := weight_near 2 (H := 1+a.count ω.1) (H' := 1+a.count (renew i ω)) (by linarith)
    (by linarith) (by
      rw [show 1+a.count (renew i ω)-(1+a.count ω.1) = a.count (renew i ω)-a.count ω.1 by ring]
      exact count_near A C) (by
        linarith [A.rate, A.rate_small])
  have ch := weighted_change A C W (flatRow n)ᴴ near
  change a.root ω.1^2*‖_*a.sums (renew i ω)-_*a.sums ω.1‖ ≤
    _*(a.root (renew i ω)*(‖_*a.sums (renew i ω)‖+‖_*a.sums (renew i ω)‖))+_*‖rowAt (a.sums (renew i ω)) _‖ at ch
  change a.root ω.1 ≤ 2*a.root (renew i ω) at near
  change |a.root (renew i ω)^4-a.root ω.1^4| ≤ _*a.root (renew i ω)^4 at dt
  have split : a.flatTest (renew i ω) (ω.2 i)-a.flatTest ω.1 (ω.2 i) =
      ((a.root (renew i ω)^4-a.root ω.1^4 : ℝ) : ℂ)*(low (a.x (ω.2 i))*a.sums (renew i ω)) () ()
      +((a.root ω.1^4 : ℝ) : ℂ)*(low (a.x (ω.2 i))*a.sums (renew i ω)-low (a.x (ω.2 i))*a.sums ω.1) () () := by
    rw [flatTest, flatTest, Matrix.sub_apply]; push_cast; ring
  have b := entry_le_norm (low (a.x (ω.2 i))*a.sums (renew i ω)) () ()
  have b' := entry_le_norm (low (a.x (ω.2 i))*a.sums (renew i ω)-low (a.x (ω.2 i))*a.sums ω.1) () ()
  rw [split]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  simp only [after]
  generalize ‖low (a.x (ω.2 i))*a.sums (renew i ω)-low (a.x (ω.2 i))*a.sums ω.1‖ = d at *
  have y0 := norm_nonneg (low (a.x (ω.2 i))*a.sums (renew i ω))
  have z0 := norm_nonneg (low (a.x (ω.1 i))*a.sums (renew i ω))
  have u0 := norm_nonneg (rowAt (a.sums (renew i ω)) (.inl i))
  have x0 : 0 ≤ a.root ω.1*‖low (a.x (ω.2 i))*colAt (a.G ω.1) (.inl i)‖ := by positivity
  generalize ‖low (a.x (ω.2 i))*a.sums (renew i ω)‖ = y at *
  generalize ‖low (a.x (ω.1 i))*a.sums (renew i ω)‖ = z at *
  generalize ‖rowAt (a.sums (renew i ω)) (.inl i)‖ = u at *
  generalize a.root ω.1*‖low (a.x (ω.2 i))*colAt (a.G ω.1) (.inl i)‖ = x at *
  generalize a.root ω.1 = t at *
  generalize a.root (renew i ω) = t' at *
  have t4 : t'^4 ≤ t'^2 := pow_le_pow_of_le_one t0'.le t1' (by norm_num)
  have tt : t^2 ≤ 2*t' := (pow_le_of_le_one t0.le t1 two_ne_zero).trans near
  have tt' : t^2 ≤ 4*t'^2 := (pow_le_pow_left₀ t0.le near 2).trans_eq (by ring)
  calc _ ≤ 2*2^2*(3*(4*D^3*ν/a.κ))*t'^4*y+t^2*(t^2*d) := by
        refine add_le_add (mul_le_mul dt b (norm_nonneg _) (by positivity)) ?_
        rw [← mul_assoc, ← pow_add]; gcongr
    _ ≤ 2*2^2*(3*(4*D^3*ν/a.κ))*t'^4*y+(t^2*(2*x*(t'*(y+z)))+t^2*(32*D^4/(ν^2*a.κ)*u)) := by
        rw [← mul_add]; gcongr
    _ ≤ 2*2^2*(3*(4*D^3*ν/a.κ))*t'^2*y+((2*t')*(2*x*(t'*(y+z)))+4*t'^2*(32*D^4/(ν^2*a.κ)*u)) := by gcongr
    _ = 4/ν^3*x*(t'^2*(ν^3*(y+z)))+(96*D^3*1*(t'^2*ν^3*y)+128*D^4*(t'^2*u))/(a.κ*ν^2) := by field_simp; ring
    _ ≤ 4/ν^3*x*(t'^2*(ν^3*(y+z)+u))+(D^7*D^3*D*(t'^2*ν^3*(y+z))+D^7*D^4*(t'^2*u))/(a.κ*ν^2) := by
        gcongr <;> linarith
    _ = _ := by field_simp

section mass
variable [IsProbabilityMeasure ρ]

lemma sums_meas (c : n ⊕ n) (u : Unit) : Measurable fun ω => a.sums ω c u :=
  measurable_product (B := fun _ => (flatRow n)ᴴ) A.G_meas (fun _ _ => measurable_const) c u

omit [IsProbabilityMeasure ρ] in
/-- A product with the constant row, with the weight t⁴. -/
lemma flat_le {τ σ : Type} [Fintype τ] [Fintype σ] (ω : n → Ω) (X : Matrix Unit τ ℂ) (Y : Matrix τ σ ℂ) (s : σ) :
    ‖((a.root ω^4 : ℝ) : ℂ)*(X*Y) () s‖ ≤ a.root ω*(‖X‖*‖Y‖) := by
  have t0 := (root_weight A).pos ω
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul (pow_le_of_le_one t0.le ((root_weight A).one A ω) (by norm_num))
    ((entry_le_norm _ _ _).trans (Matrix.frobenius_norm_mul _ _)) (norm_nonneg _) t0.le

omit [IsProbabilityMeasure ρ] in
lemma sums_le (ω : n → Ω) : a.root ω*‖a.sums ω‖ ≤ D/a.κ*(1/ν^2) := by
  have t0 := (root_weight A).pos ω; have := A.hk; have := A.D2
  refine (mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul _ _) t0.le).trans ?_
  rw [Matrix.frobenius_norm_conjTranspose, flatRow_norm, ← mul_assoc]
  exact mul_le_mul ((root_weight A).size A ω) A.root_card (Real.sqrt_nonneg _) (by positivity)

omit [IsProbabilityMeasure ρ] in
/-- The size of the test in terms of the excess. -/
lemma flatTest_le (ω : n → Ω) (y : Ω) : ‖a.flatTest ω y‖ ≤ 4*D^2/(ν*a.κ)*(1/ν^2)*(1+a.excess D ν ω y) := by
  have hk := A.hk; have hν := A.hν; have D2 := A.D2; have t0 := (root_weight A).pos ω
  have e := a.excess_nonneg (D := D) (ν := ν) ω y
  have f : a.root ω*‖low (a.x y)*a.G ω‖ ≤ 4*D^2/(ν*a.κ)*(1+a.excess D ν ω y) := by
    refine le_of_sq_le_sq (((root_weight A).form A ω y).trans ?_) (by positivity)
    rw [mul_pow]; gcongr; nlinarith
  rw [flatTest, sums, ← Matrix.mul_assoc]
  refine (flat_le A ω _ _ ()).trans ?_
  rw [Matrix.frobenius_norm_conjTranspose, flatRow_norm]
  calc _ = a.root ω*‖low (a.x y)*a.G ω‖*√(Fintype.card n) := by ring
    _ ≤ 4*D^2/(ν*a.κ)*(1+a.excess D ν ω y)*(1/ν^2) := by gcongr; exact A.root_card
    _ = _ := by ring

lemma flatMass_int : Integrable a.flatMass (rowsLaw n ρ) := by
  have hk := A.hk; have hν := A.hν; have D2 := A.D2
  refine .of_bound ((Complex.measurable_ofReal.comp ((root_weight A).meas.pow_const 4)).mul (measurable_product
    (A := fun _ => flatRow n) (fun _ _ => measurable_const) (sums_meas A) () ())).aestronglyMeasurable
      (1/ν^2*(D/a.κ*(1/ν^2))) (.of_forall fun ω => ?_)
  have := (root_weight A).pos ω
  calc _ ≤ a.root ω*(√(Fintype.card n)*‖a.sums ω‖) := (flat_le A ω _ _ ()).trans_eq (by rw [flatRow_norm])
    _ = √(Fintype.card n)*(a.root ω*‖a.sums ω‖) := by ring
    _ ≤ _ := mul_le_mul A.root_card (sums_le A ω) (by positivity) (by positivity)

/-- **The balance of the rows** in the constant direction. -/
lemma direction_balance {r : ℝ} (r0 : 0 ≤ r) (h : Avg (rowsLaw n ρ) (fun ω => (a.root ω^2*‖a.sums ω‖)^2) (r^2)) :
    ‖a.ζ-Fintype.card n*a.m‖*‖∫ ω, a.flatMass ω ∂rowsLaw n ρ‖ ≤
      7*D*r*(4/ν^3*(D/ν*(D/a.κ))+D^11/(a.κ*ν^2)/ν^2)+12*(4*D^2/(ν*a.κ)*(1/ν^2)*(3*D))+r*(a.κ/ν^2) := by
  have W := root_weight A
  have hk := A.hk; have hν := A.hν; have D2 := A.D2
  have t0 := fun ω => (W.pos ω).le
  have F := after_energy A (sums_meas A) (W.meas.pow_const 2) (fun ω => sq_nonneg _) r0 h
    ((h.const_mul (sq_nonneg (4*D/ν^3))).mono (fun ω => by
      have o := A.own_sum ω (flatRow n)ᴴ
      simp only [up_flat, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero, mul_zero,
        add_zero] at o
      exact (mul_le_mul_of_nonneg_left o (sq_nonneg _)).trans_eq (by unfold sums; ring))
      (by rw [← mul_pow]; gcongr; norm_num))
  have own := ((upper_energy r0 h).mul (A.const_energy _ hk.le)).mono (flat_own A) le_rfl
  have bal := row_balance (t := a.flatTest) (β := 0) ((Complex.measurable_ofReal.comp ((W.meas.pow_const 4).comp
      measurable_fst)).mul (low_meas A.law measurable_snd (fun c u => (sums_meas A c u).comp measurable_fst) () ()))
    A.excess_ok (by positivity) (flatTest_le A) (fun i ω => mul_nonneg (after_nonneg hν.le (sq_nonneg _) _)
      (by have := t0 ω.1; positivity))
    (F.mul (((col_energy A W).const_mul (by positivity : 0 ≤ 4/ν^3)).add (A.const_energy _
      (by positivity : 0 ≤ D^11/(a.κ*ν^2))))) (fun i ω C => flat_change A C) (flatMass_int A) own
    (fun ω => by simp only [flatTest]; rw [integral_const_mul, row_mean A.law, mul_zero, zero_mul])
  rwa [mul_zero, sub_zero] at bal

/-- **The constant direction.** The weighted mass of the column sums of the resolvent is small. -/
theorem direction_mass : Avg (rowsLaw n ρ) (fun ω => (a.root ω^2*‖a.sums ω‖)^2) ((D^19/(ν*a.κ^2))^2) := by
  have W := root_weight A
  have hk := A.hk; have hν := A.hν; have D2 := A.D2; have top := A.top; have gap := A.gap
  have D0 : 0 < D := by linarith
  have i : Integrable (fun ω => (a.root ω^2*‖a.sums ω‖)^2) (rowsLaw n ρ) :=
    .of_bound (((W.meas.pow_const 2).mul (norm_meas (sums_meas A))).pow_const 2).aestronglyMeasurable
      ((D/a.κ*(1/ν^2))^2) (.of_forall fun ω => by
        have := (W.pos ω).le
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        refine pow_le_pow_left₀ (by positivity) (le_trans ?_ (sums_le A ω)) 2
        gcongr; exact pow_le_of_le_one this (W.one A ω) two_ne_zero)
  refine avg_root i fun r r0 hr => ?_
  have bal := direction_balance A r0 (avg_of i hr.le)
  have im : a.κ*r^2 ≤ ‖∫ ω, a.flatMass ω ∂rowsLaw n ρ‖ := by
    rw [← hr, ← integral_const_mul]
    simp only [← flatMass_im A]
    exact (integral_im (flatMass_int A)).trans_le (RCLike.im_le_norm _)
  -- the quadratic inequality
  have quad : r^2 ≤ D^18/(ν*a.κ^2)*r+(D^6/a.κ)^2 := by
    refine le_of_mul_le_mul_left ?_ hk
    calc a.κ*r^2 ≤ D*(ν^3*‖a.ζ-Fintype.card n*a.m‖)*(a.κ*r^2) := le_mul_of_one_le_left (by positivity) gap
      _ ≤ D*ν^3*(‖a.ζ-Fintype.card n*a.m‖*‖∫ ω, a.flatMass ω ∂rowsLaw n ρ‖) := by
        rw [show ∀ x y : ℝ, D*(ν^3*x)*y = D*ν^3*(x*y) from fun x y => by ring]; gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left bal (by positivity)
      _ = (7*D^2*(4*D^2+D^11)+D*(a.κ*ν)^2)/(ν*a.κ)*r+144*D^4/a.κ := by field_simp; ring
      _ ≤ D^18/(ν*a.κ)*r+D^8*D^4/a.κ := by
        have : 144 ≤ D^8 := le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two D2 8)
        have : 7*D^2*(4*D^2+D^11)+D*(a.κ*ν)^2 ≤ D^18 := by
          have : (a.κ*ν)^2 ≤ 1 := pow_le_one₀ (by positivity) top
          calc _ ≤ 7*D^2*D^12+D*1 := by gcongr; ladder D2
            _ ≤ _ := by ladder D2
        gcongr
      _ = _ := by field_simp
  refine (root_le (by positivity) (by positivity) quad).trans ?_
  calc _ = D^18/(ν*a.κ^2)+D^6*(a.κ*ν)/(ν*a.κ^2) := by field_simp
    _ ≤ D^18/(ν*a.κ^2)+D^18*1/(ν*a.κ^2) := by gcongr <;> linarith
    _ = 2*D^18/(ν*a.κ^2) := by ring
    _ ≤ D*D^18/(ν*a.κ^2) := by gcongr
    _ = _ := by ring
end mass

end Slot
end SparseEdge.MicroLaw.Replace.Decor
