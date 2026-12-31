module

public import SparseEdge.Walks.PathTerms

@[expose] public section


/-! # One graph statistic for a finite linear combination

Select every summand, its coefficient, and all polynomial arguments
before declaring the site. The component bounds can then be summed
against the *same* minor test and the gated mean square estimate applies
to the *combined* increment. -/
open MeasureTheory Filter Finset Real
open scoped NNReal
noncomputable section
namespace SparseEdge.Walks.PathPolynomial
open SingularValues
variable {ι : Type*} [Fintype ι]

def combined (d : ℝ) (p : unitInterval) (N : ℕ) (t : ι → Term) (a x : ι → ℝ)
    {m : ℕ} (b : Sample m) := ∑ i, a i * (t i).value d (x i) p N b

def coefficient (d : ℝ) (t : ι → Term) (a x : ι → ℝ) :=
  ∑ i, a i * (t i).sigma d (x i)

lemma combined_relabel (d : ℝ) (p : unitInterval) (N : ℕ) (t : ι → Term) (a x : ι → ℝ)
    {m : ℕ} (σ : Equiv.Perm (Fin m)) (b : Sample m) :
    combined d p N t a x (relabel σ b) = combined d p N t a x b := by
  simp only [combined,Term.value_relabel]

lemma coefficient_le {d : ℝ} (hd : 1 < d) (t : ι → Term) (a : ι → ℝ) {x : ι → ℝ}
    (hx : ∀ i, |x i| ≤ 1) :
    |coefficient d t a x| ≤ (∑ i, |a i|)*(d/(d-1)) := by
  rw [coefficient,sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
    Size.mul le_rfl ((t i).sigma_le hd (hx i)))

end SparseEdge.Walks.PathPolynomial

namespace SparseEdge.MicroLaw.Balance.Site
open Drift Signed Signed.NoisyClose Green Green.Micro Walks Walks.PathPolynomial
variable {Γ ι : Type*} [Fintype Γ] [Fintype ι] {n k : ℕ} {S : Site Γ n} {Q : ℝ}
  {t : ι → Term} {a x : ι → ℝ}

structure Combination (S : Site Γ n) (k : ℕ) (Q : ℝ) (t : ι → Term) (a x : ι → ℝ) : Prop where
  walk : S.WalkRoom k Q
  lengths : ∀ i, (t i).length ≤ k
  args : ∀ i, S.PathArg (x i)
  count : (Fintype.card ι:ℝ) ≤ S.M
  weight : ∑ i, |a i| ≤ S.M
  square : ∑ i, a i^2 ≤ S.M
  stat : ∀ {m : ℕ} (b : Sample m), S.stat b = combined S.d S.p (n+1) t a x b

namespace Combination
variable (D : S.Combination k Q t a x)
include D

lemma change (w : Sample (n+1)) :
    S.stat w-S.stat (cutBits 0 w) = ∑ i, a i * S.increment (t i) (x i) w := by
  rw [D.stat,D.stat,combined,combined,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => (mul_sub _ _ _).symm

lemma step :
    ∫ w, (S.vertex.g w*(S.stat w - S.stat (cutBits 0 w)))^2 ∂S.law ≤ S.M^4*S.ν^4 := by
  obtain ⟨p,m,d1,dm,r,s⟩ := S.facts
  let u (w : Sample (n+1)) (i) := S.vertex.g w*S.increment (t i) (x i) w
  have pt (w) : (S.vertex.g w*(S.stat w - S.stat (cutBits 0 w)))^2 ≤
      S.M*(∑ i, u w i^2) := by
    rw [D.change,mul_sum,show (∑ i, S.vertex.g w*(a i*S.increment (t i) (x i) w)) =
        ∑ i, a i*u w i from sum_congr rfl fun i _ => mul_left_comm _ _ _]
    exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_right D.square (by positivity))
  integrate pt
  have e (i) : ∫ w, u w i^2 ∂S.law ≤ S.M*S.ν^4 := term_second D.walk (D.args i) _ (D.lengths i)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => e i) (by positivity : 0 ≤ S.M)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  grw [D.count]; scale

lemma sigma : |coefficient S.d t a x| ≤ S.M^4 := by
  obtain ⟨p,m,d1,dm,r,s⟩ := S.facts
  refine (coefficient_le S.deg t a (fun i => (D.args i).unit)).trans ?_
  exact (mul_le_mul D.weight S.M_large.2.2.1 (div_nonneg S.dp.le (sub_nonneg.mpr d1))
    (by positivity)).trans (by scale)

theorem paired (I : S.bare.Inputs) (H : S.Ready) :
    Paired S.law S.vertex S.T S.ν ((S.M^4)^3) (coefficient S.d t a x) := by
  intro α
  obtain ⟨p,m,d1,dm,r,s⟩ := S.facts
  have b (i) := (term_match H I D.walk (D.args i) (t i) (D.lengths i) α).smul
    (c := a i) (le_refl |a i|)
  refine (Small.sum (s := univ) (fun i _ => b i)).congr ?_ ?_
  · intro w _
    have e : (S.vertex.x w).2-(S.vertex.y w).2 = _ := D.change w
    rw [e]
    simp only [coefficient,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  · rw [← sum_mul]
    have t0 := S.Tp
    grw [D.weight]
    scale

end Combination
end SparseEdge.MicroLaw.Balance.Site
