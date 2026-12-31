module

public import SparseEdge.Noise.TraceEstimate

@[expose] public section


/-! # Integrated mixed and outgoing weights at one minor -/
noncomputable section
open MeasureTheory Matrix Finset Real
open scoped NNReal ComplexConjugate
namespace SparseEdge.TraceLaw.Noisy.Trial
open MicroLaw MicroLaw.Drift MicroLaw.Signed MicroLaw.Signed.NoisyClose Green Green.Micro Resolvent SingularValues
variable {n : ℕ} {d : ℝ≥0} {L a T : ℝ} (S : Trial d n L) {f ψ : ℝ → ℝ}

private lemma mean_numbers {μ q q' s h θ t : ℝ} (l : 100 ≤ L) (a0 : 0 ≤ a) (s0 : 0 < s)
    (h0 : 0 < h) (θ0 : 0 < θ) (θ1 : θ ≤ 1/1024) (t0 : 0 ≤ t)
    (μ0 : 0 ≤ μ) (μ1 : μ ≤ 2*s) (q0 : 0 ≤ q) (q'0 : 0 ≤ q') (q'1 : q' ≤ q+s^2)
    (hθ : h ≤ θ*s) (small : s ≤ 1/L^38) :
    a/s^3*(800*h+4400*h*θ+1100*θ*μ)*q' +
      (a/s^3*(4400*h*θ*s+1100*θ*s*μ)+(L^18+t*(L^10/s^2))*(4*h))*μ ≤
      θ*(10^6*a*(1+q/s^2)+1+8*L^10*t) := by
  have h1 : 800*h+4400*h*θ+1100*θ*μ ≤ 4000*(θ*s) := by
    linarith [mul_le_mul hθ θ1 θ0.le (by positivity),mul_le_mul_of_nonneg_left μ1 θ0.le,mul_pos θ0 s0]
  have h2 : 4400*h*θ*s+1100*θ*s*μ ≤ 4000*(θ*s^2) := by
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul hθ θ1 θ0.le (by positivity)) s0.le
    have mm := mul_le_mul_of_nonneg_left μ1 (mul_nonneg θ0.le s0.le)
    linarith [mul_pos θ0 (sq_pos_of_pos s0)]
  have h3 : L^18*(4*h)*μ ≤ θ := by
    calc _ ≤ L^18*(4*(θ*(1/L^38)))*(2*(1/L^38)) := by
          gcongr
          · exact hθ.trans (by gcongr)
          · exact μ1.trans (by gcongr)
      _ ≤ θ := by scale
  calc _ = a/s^3*(800*h+4400*h*θ+1100*θ*μ)*q' + a/s^3*(4400*h*θ*s+1100*θ*s*μ)*μ +
        L^18*(4*h)*μ+t*(L^10/s^2)*(4*h)*μ := by ring
    _ ≤ a/s^3*(4000*(θ*s))*(q+s^2)+a/s^3*(4000*(θ*s^2))*(2*s)+θ+t*(L^10/s^2)*(4*(θ*s))*(2*s) := by
      gcongr
    _ = θ*(a*(12000+4000*(q/s^2))+1+8*L^10*t) := by field_simp; ring
    _ ≤ _ := by
      have := div_nonneg q0 (sq_nonneg s)
      rw [mul_comm (10^6:ℝ) a, mul_assoc a (10^6:ℝ)]
      gcongr; linarith

set_option maxHeartbeats 800000 in
theorem weight_mean {S : Trial d n L} (E : S.Tests a T f ψ) (hmom : momC 2 + momC 100 ≤ L)
    (M : Draw n S.F) (hM : M ∈ S.near T) :
    let cost := fun y => S.mixedWeight a T M (S.colInput M y)*(4*S.h*S.colInput M y)+
      S.outWeight a T M (S.colInput M y)*S.mean M
    Integrable cost S.lawIn ∧ (∫ y, cost y ∂S.lawIn) ≤
      S.θ*(10^6*a*(1+S.localMoment S.sq T M)+1+8*L^10*S.tameᶜ.indicator 1 M) := by
  intro cost
  let s := S.σ M
  let μ := S.mean M
  let t := S.tameᶜ.indicator (1 : Draw n S.F → ℝ) M
  let u := a/s^3*(800*S.h+4400*S.h*S.θ+1100*S.θ*μ)
  let v := a/s^3*(4400*S.h*S.θ*s+1100*S.θ*s*μ)+(L^18+t*(L^10/s^2))*(4*S.h)
  have eq : cost = fun y => u*S.colInput M y^2+v*S.colInput M y := by
    funext y
    simp only [cost,mixedWeight,outWeight,Set.indicator_of_mem hM,Pi.one_apply,one_mul,u,v,μ,s,t]
    ring
  have estimate := ((S.sq_avg M).mul u).add ((S.in_avg M).mul v)
  have m₂ : S.sq' M ≤ S.sq M+s^2 := by
    have l := S.L1
    have r : 1/L^4 ≤ 1 := by scale
    exact sub_le_iff_le_add'.mp (((abs_le.mp (S.second_diff hmom M)).2).trans
      (mul_le_of_le_one_left (sq_nonneg _) r))
  rw [eq, estimate.eq, localMoment, ite_eq_left (show S.B M ≤ 2*T from hM.2)]
  have h := S.mean_bounds M
  refine ⟨estimate.i, ?_⟩
  exact mean_numbers (q' := S.sq' M) (q := S.sq M) S.L1 E.pos (σ_pos (S := S) (M := M)) S.h_pos
    S.θ_pos S.θ_le (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    h.1 h.2 (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _) m₂ θ_σ (E.σ_small hM.2)

end SparseEdge.TraceLaw.Noisy.Trial
