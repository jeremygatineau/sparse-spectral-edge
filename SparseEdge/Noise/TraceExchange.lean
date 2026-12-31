module

public import SparseEdge.Noise.TraceWard
public import SparseEdge.Noise.TraceStep

@[expose] public section


/-! # Removing the second diagonal moment from the noisy vertex exchange -/
noncomputable section
open MeasureTheory Matrix Finset Filter Real
open scoped NNReal
namespace SparseEdge.TraceLaw.Noisy
open MicroLaw MicroLaw.Drift MicroLaw.Signed MicroLaw.Signed.NoisyClose Green Green.Micro Resolvent SingularValues
variable {n : ℕ} {d : ℝ≥0} {L O : ℝ}

namespace Trial
variable (S : Trial d n L)

lemma measurable_sq : Measurable S.sq := by
  have m (i j : Fin n) : Measurable fun x => imagBlock (herm (S.mat x)) S.η Sum.inl i j :=
    Complex.measurable_im.comp (measurable_res (minor_meas _ _ _ _) (.inl i) (.inl j))
  unfold sq
  simp_rw [integral_fintype Integrable.of_finite,smul_eq_mul]
  refine Finset.measurable_sum _ fun y _ => measurable_const.mul ?_
  change Measurable (fun M => S.inc M y ^ 2)
  unfold inc inForm quadratic
  exact (measurable_const.add (Finset.measurable_sum _ fun i _ =>
    Finset.measurable_sum _ fun j _ => measurable_const.mul (m i j))).pow_const _

lemma finite (T : ℝ) : IntegrableOn (S.localMoment S.sq T) S.good S.μ := by
  have m : Measurable (S.localMoment S.sq T) :=
    Measurable.ite (measurableSet_le S.B_measurable measurable_const)
      (S.measurable_sq.div ((S.B_measurable.add_const _).pow_const _)) measurable_const
  refine Integrable.of_bound m.aestronglyMeasurable (L^3) ?_
  filter_upwards [ae_restrict_mem S.good_meas] with x hx
  have s0 := σ_pos (S := S) (M := x)
  have h := second_crude hx
  rw [Real.norm_eq_abs,localMoment]
  split
  · rw [abs_of_nonneg (div_nonneg h.1 (sq_nonneg _)),div_le_iff₀ (sq_pos_of_pos s0)]
    exact h.2
  · rw [abs_zero]; have := S.L0; positivity

def load (f ψ : ℝ → ℝ) (M : Draw n S.F) :=
  |f (S.B M)| *S.σ M^3+|ψ (S.B M)| *S.σ M^2

def term (f ψ : ℝ → ℝ) (M : Draw n S.F) :=
  f (S.B M)*(S.mean M/‖S.z‖^2-S.B M-S.mean M*S.sq M/(‖S.z‖^2)^2)+ψ (S.B M)*(S.D M-S.sq M)

/-- Lower-bound form of the signed exchange of a vertex and the minor. -/
def Exchange : Prop :=
  ∀ {a T : ℝ} {f ψ : ℝ → ℝ}, S.Tests a T f ψ →
  ∀ w : Draw n S.F → ℝ, IntegrableOn w S.good S.μ →
  (∀ x ∈ S.good, w x ≤ S.term f ψ x-2/L*S.load f ψ x) →
  (∫ x in S.good, w x ∂S.μ) ≤ S.θ*(10^6*a*(1+∫ x in S.good, S.localMoment S.sq T x ∂S.μ)+100)

variable {S}

/-- The Gaussian variance enters the linear term, while the second diagonal moment is absorbed
by the Bernoulli fourth moment. -/
theorem Exchange.balance (exchange : S.Exchange) : S.Balance S.sq := by
  refine ⟨fun _ => integral_nonneg fun _ => sq_nonneg _,S.finite,?_⟩
  intro a b T f g E hg w iw hw
  have L1 := S.L1; have L0 := S.L0; have θ0 := S.θ_pos; have ηp := S.ηp
  have c1 := one_le_coeff S.deg
  have d1 : 0 < (d:ℝ)-1 := by linarith [S.deg]
  have b0 : 0 ≤ b := by
    have := (abs_nonneg _).trans (hg 0 le_rfl)
    rwa [le_div_iff₀ (by have := S.rp; positivity),zero_mul] at this
  let κ := 2*coeff d*b*S.θ
  have κ0 : 0 ≤ κ := by unfold κ; positivity
  have X := exchange E (fun x => w x-κ) (iw.sub (integrable_const κ)) (by
    intro M hM
    have s0 := σ_pos (S := S) (M := M)
    have G : |g (S.B M)| *S.σ M^2 ≤ b := (le_div_iff₀ (by positivity)).1 (hg _ B0)
    have e : |g (S.B M)/((d:ℝ)-1)| ≤ coeff d*|g (S.B M)| := by
      rw [abs_div,abs_of_pos d1,div_eq_mul_one_div,mul_comm]
      gcongr
      exact S.inv_le
    have term_le := (abs_le.mp (integrand hM (f (S.B M)) (g (S.B M)))).2
    have pay : coeff d*(|g (S.B M)| *((2*S.θ+1/L^2)*S.σ M^2)) ≤
        κ+coeff d/L*(|g (S.B M)| *S.σ M^2) := by
      calc _ = 2*coeff d*(|g (S.B M)| *S.σ M^2)*S.θ+
            coeff d*(1/L^2)*(|g (S.B M)| *S.σ M^2) := by ring
        _ ≤ 2*coeff d*b*S.θ+coeff d*(1/L)*(|g (S.B M)| *S.σ M^2) := by
          gcongr
          scale
        _ = _ := by unfold κ; ring
    have X : 1/L ≤ coeff d/L := by gcongr
    have F0 := abs_nonneg (f (S.B M))
    have G0 := abs_nonneg (g (S.B M))
    have p := mul_le_mul_of_nonneg_right X (show 0 ≤ |f (S.B M)| *(S.η+S.σ M^3) by positivity)
    have p' := mul_le_mul_of_nonneg_right X (show 0 ≤ |f (S.B M)| *S.σ M^3 by positivity)
    have q := mul_le_mul_of_nonneg_right e (show 0 ≤ 1/L*S.σ M^2 by positivity)
    have k := hw M hM
    unfold term load
    unfold σ at *
    simp only [div_eq_mul_inv] at term_le k pay p p' q ⊢
    linarith only [term_le,k,pay,p,p',q,
      show 0 ≤ (coeff d*L⁻¹)*(|g (S.B M)| *(S.B M+S.r)^2) by positivity,
      show 0 ≤ (coeff d*L⁻¹)*(|f (S.B M)| *S.η) by positivity,
      show 0 ≤ (coeff d*L⁻¹)*(|f (S.B M)| *(S.B M+S.r)^3) by positivity])
  rw [integral_sub iw (integrable_const _), setIntegral_const, smul_eq_mul] at X
  have small : S.μ.real S.good*κ ≤ κ := mul_le_of_le_one_left κ0 measureReal_le_one
  unfold κ at *
  linarith

end Trial

/-- Exchange suffices for the two-width proposition and the full chain. -/
theorem sharp_of_exchange (hd : 1 < (d:ℝ))
    (ex : ∀ {n : ℕ} {L : ℝ} (S : Trial d n L), momC 2 + momC 100 ≤ L → S.Wide → S.Exchange) : Sharp d O :=
  sharp_of_balance hd fun S m h => ⟨S.sq, Trial.Exchange.balance (S := S) (ex S m h)⟩

end SparseEdge.TraceLaw.Noisy
