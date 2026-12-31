module

public import SparseEdge.Noise.CopyWeights
public import SparseEdge.Nearby.NoiseCorrelation

@[expose] public section


/-! # A row model for correlated copies

Each observation reads a different unit vector of the same independent Gaussian coordinates
at its direction. Changing that vector changes the coefficients of a slot, leaving the law of
the underlying rows unchanged. -/
open MeasureTheory ProbabilityTheory Matrix Finset Function Filter Topology
open scoped Matrix.Norms.Frobenius ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.Nearby.Shared.Copies
open Green SingularValues Resolvent MicroLaw MicroLaw.Drift MicroLaw.Replace MicroLaw.Replace.Decor

variable {Γ Λ : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype Λ] [DecidableEq Λ]
  {n : ℕ} {d s ν D κ κ' g c U : ℝ} {r r' : Γ} {x y : ℂ}

structure Profile (Λ : Type*) [Fintype Λ] where
  w : Λ → Option Λ → ℝ
  unit : ∀ l, ∑ i, w l i ^ 2 = 1

/-- The reference field fixes the latent coordinate type for each direction. -/
def ref (Λ : Type*) [Fintype Λ] [DecidableEq Λ] (Z : Γ → Noise) (r : Γ) :=
  (Z r).expand (fun i : Option Λ => if i = none then 1 else 0) (by simp)

variable (o : Λ → Γ) (Z : Γ → Noise) (P : Profile Λ)

def field (l : Λ) (r : Γ) := (Z r).expand (P.w l) (P.unit l)

/-- Every projection is a usual slot on the same probability space. -/
def matrices (d a s : ℝ) (z : Λ → ℂ) (n : ℕ) (A : Sample n) (g : Coord Γ (Fin n) (ref Λ Z) → ℝ) :
    Space Λ (Fin n) :=
  (fun l => (draw d a (fun _ => z l) (field Z P l) n s A g).1 (o l), score d (tilt d s n) A)

def mean (d a s : ℝ) (z : Λ → ℂ) (n : ℕ) (φ : Space Λ (Fin n) → ℝ) :=
  ∫ X, φ (matrices o Z P d a s z n X.1 X.2) ∂jointLaw d s (ref Λ Z) n

lemma matrices_meas (d a s : ℝ) (z : Λ → ℂ) :
    Measurable fun X : JointSample Γ (ref Λ Z) n => matrices o Z P d a s z n X.1 X.2 := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun l => ?_)
    ((measurable_of_finite (score d (tilt d s n))).comp measurable_fst)
  have proj : Measurable fun X : JointSample Γ (ref Λ Z) n =>
      fun k => X.2 ⟨o l, k⟩ :=
    measurable_pi_iff.2 fun k => (measurable_pi_apply (⟨o l, k⟩ : Coord Γ (Fin n) (ref Λ Z))).comp measurable_snd
  exact ((measurable_of_finite fun A : Sample n => (a:ℂ)⁻¹ • tiltedQ d s (z l) A).comp measurable_fst).add
    (((measurable_mat (field Z P l (o l))).comp proj).const_smul (√s:ℂ))

lemma mean_event (d a s : ℝ) (z : Λ → ℂ) {S : Set (Space Λ (Fin n))} (h : IsOpen S) :
    mean o Z P d a s z n (S.indicator fun _ => 1) =
      (jointLaw d s (ref Λ Z) n).real {X | matrices o Z P d a s z n X.1 X.2 ∈ S} := by
  have m : MeasurableSet {X : JointSample Γ (ref Λ Z) n | matrices o Z P d a s z n X.1 X.2 ∈ S} :=
    matrices_meas o Z P d a s z h.measurableSet
  rw [← integral_indicator_one m]
  rfl

abbrev coeff (s : ℝ) (l : Λ) (r : Γ) : Matrix (Tones (ref Λ Z) n) (Fin n) ℂ :=
  Matrix.of fun q j => if q.1 = r ∧ q.2.1 = j then (√s:ℂ)*(Z q.1).mixed (P.w l) q.2.2 else 0

lemma orthogonal {l m : Λ} (h : r ≠ r') (f : ℂ → ℂ) (f0 : f 0 = 0) :
    ((coeff (n := n) Z P s l r).map f)ᵀ*coeff (n := n) Z P s m r' = 0 := by
  ext j k
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun q _ => ?_
  by_cases a : q.1 = r
  · simp [coeff, a, h]
  · simp [coeff, a, f0]

lemma circular {l m : Λ} (h : twist (Z r) = 0) :
    (coeff (n := n) Z P s l r)ᵀ*coeff (n := n) Z P s m r = 0 := by
  ext j k
  rw [Matrix.mul_apply, Fintype.sum_sigma, sum_eq_single r (fun t _ ht => by simp [coeff, ht]) (by simp),
    Fintype.sum_prod_type, sum_eq_single j (fun t _ ht => by simp [coeff, ht]) (by simp)]
  by_cases e : j = k
  · have hz := (Z r).mixed_transpose (P.w l) (P.w m)
    rw [h, mul_zero] at hz
    simp only [coeff, of_apply, transpose_apply, true_and, ite_true, e, Matrix.zero_apply]
    change ∑ a, (√s:ℂ)*(Z r).mixed (P.w l) a*((√s:ℂ)*(Z r).mixed (P.w m) a) = 0
    simp only [mul_mul_mul_comm (√s:ℂ) _ (√s:ℂ), ← mul_sum, hz, mul_zero]
  · simp [coeff, e]

section pair
variable {o Z P} {l m : Λ} (L : Large d g c D ν n) (s0 : 0 ≤ s) (hs : s*ν ≤ 1)
  (A : (slotAt (field Z P l) d s ν n (o l) x κ).Ok
    (entryLaw (Fin n) (Tones (ref Λ Z) n) (tilt d s n)) D ν U)
  (B : (slotAt (field Z P m) d s ν n (o m) y κ').Ok
    (entryLaw (Fin n) (Tones (ref Λ Z) n) (tilt d s n)) D ν U)
  (hκ : κ*U ≤ D) (hκ' : κ'*U ≤ D)
include L s0 hs A B hκ hκ'

lemma plain (tw : o l = o m → twist (Z (o l)) = 0) (gap : g ≤ ‖x*y-1‖) :
    Avg (jointRows d s (ref Λ Z) n) (fun ω =>
      (slotAt (field Z P l) d s ν n (o l) x κ).mix (slotAt (field Z P m) d s ν n (o m) y κ') ω^2)
      ((D^47*U^3*ν)^2) := by
  refine pair_match_at (Z := ref Λ Z) L s0 hs A B hκ hκ'
    (V := coeff Z P s l (o l)) (V' := coeff Z P s m (o m))
    (fun _ _ => rfl) (fun _ _ => rfl) ?_ (slot_product x y) gap
  by_cases h : o l = o m
  · rw [← h]; exact circular Z P (tw h)
  · simpa using orthogonal (l := l) (m := m) (n := n) (s := s) Z P h id rfl

lemma adj (h : o l ≠ o m) (gap : g ≤ ‖conj x*y-1‖) :
    Avg (jointRows d s (ref Λ Z) n) (fun ω =>
      (slotAt (field Z P l) d s ν n (o l) x κ).conj.mix (slotAt (field Z P m) d s ν n (o m) y κ') ω^2)
      ((D^47*U^3*ν)^2) := by
  refine pair_match_at (Z := ref Λ Z) L s0 hs A.conj B hκ hκ'
    (V := (coeff Z P s l (o l)).map conj) (V' := coeff Z P s m (o m))
    (fun y j => ?_) (fun _ _ => rfl) (orthogonal Z P h _ (map_zero _)) ?_ gap
  · simp [Slot.conj, coinSlot, centred]; rfl
  · simp only [coinSlot, Slot.conj, map_mul, map_inv₀, Complex.conj_ofReal]; exact slot_product _ _

end pair
end SparseEdge.Nearby.Shared.Copies
