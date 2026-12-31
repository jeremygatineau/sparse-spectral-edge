module

public import SparseEdge.Noise.TraceInner
public import SparseEdge.Noise.TraceLong
public import SparseEdge.Noise.TraceCost

@[expose] public section


/-! # Conditional exchange of a vertex for its Schur expansion

Integrate the outgoing list at fixed incoming list. Then integrate
the incoming list, using the weighted mixed moment and the long-list
penalty. The two steps only use the slope at a fixed minor. -/
noncomputable section
open MeasureTheory Matrix Finset Real Filter
open scoped NNReal ComplexConjugate
namespace SparseEdge.TraceLaw.Noisy.Trial
open MicroLaw MicroLaw.Drift MicroLaw.Signed MicroLaw.Signed.NoisyClose Green Green.Micro Resolvent SingularValues
variable {n : ℕ} {d : ℝ≥0} {L a T : ℝ} (S : Trial d n L) {f ψ : ℝ → ℝ}

/-- Charge the failure of the diagonal cap to the outer observable. -/
def paidOuter (f ψ : ℝ → ℝ) (k : Fin (n+1)) (x : Draw (n+1) S.F) :=
  S.outer f ψ k x + L^12/S.r^2*(S.bad k).indicator 1 x

def wideWeight (M : Draw n S.F) := S.tame.indicator 1 M*(L^11/S.r^2)*(4*S.h₀)

def cost (a T : ℝ) (M : Draw n S.F) (y : ListDraw n S.F) :=
  S.mixedWeight a T M (S.colInput M y)*(4*S.h*S.colInput M y)+
    S.outWeight a T M (S.colInput M y)*S.mean M

def lower (a T : ℝ) (f ψ : ℝ → ℝ) (M : Draw n S.F) (y : ListDraw n S.F) :=
  S.expectedInner M f ψ (S.colInput M y) (S.colInput M y^2)-S.cost a T M y-
    S.wideWeight M*S.colWide M y-(1/L*S.load f ψ M+L^8*S.h)

variable {S}

lemma Tests.slope (E : S.Tests a T f ψ) : ∃ p, ∀ M, S.Slope a T f p M := by
  refine ⟨fun M => if S.B M ≤ 2*T then (E.first (S.B M) B0).slope.choose else 0,
    fun M => ⟨fun hM => ?_,fun hM => ?_⟩⟩
  · have s0 := σ_pos (S := S) (M := M)
    have j := (E.first (S.B M) B0).slope.choose_spec
    simp only [ite_eq_left hM]
    refine ⟨j.1.trans_eq (by field_simp),fun v v0 hv => (j.2 v v0 hv).trans_eq (by field_simp)⟩
  · exact ite_eq_right hM.not_ge

set_option maxHeartbeats 600000 in
lemma Tests.integrate_out (E : S.Tests a T f ψ) (k : Fin (n+1)) {M : Draw n S.F} (hM : M ∈ S.near T)
    (y : ListDraw n S.F) (G : S.Fresh → ℝ) (ig : Integrable G S.ν)
    (p : Draw n S.F → ℝ)
    (h : ∀ x : S.Fresh, let z := assemble S.F k (M,y,x)
      S.inner f ψ p k z ≤ G x+
        S.mixedWeight a T M (S.C k z)*S.W k z+S.outWeight a T M (S.C k z)*S.A k z+
        S.tame.indicator 1 M*(L^11/S.r^2)*S.W₀ k z+(1/L*S.load f ψ M+L^8*S.h)) :
    S.lower a T f ψ M y ≤ ∫ x, G x ∂S.ν := by
  let m := S.mixedWeight a T M (S.colInput M y)
  let o := S.outWeight a T M (S.colInput M y)
  let w := S.tame.indicator 1 M*(L^11/S.r^2)
  have a0 := E.pos; have s0 := σ_pos (S := S) (M := M); have θ0 := S.θ_pos
  have t0 := ind_nonneg S.tameᶜ M
  have c0 : 0 ≤ S.colInput M y := input_nonneg _ S.ηp _
  have m0 : 0 ≤ m := by have := ind_nonneg (S.near T) M; unfold m mixedWeight; positivity
  have w0 : 0 ≤ w := by have := S.L0; have := ind_nonneg S.tame M; unfold w; positivity
  have I := S.inner_avg f ψ p k M hM.1 y
  have A := S.out_avg M
  obtain ⟨i₁,b₁⟩ := S.mixed_mean M y S.ηp
  obtain ⟨i₂,b₂⟩ := S.mixed_mean M y S.up
  let H := 1/L*S.load f ψ M+L^8*S.h
  have R : Avg S.ν (fun x => G x+m*S.mixed M y S.η x+o*S.rowInput M x+w*S.mixed M y S.u x+H)
      ((∫ x, G x ∂S.ν)+m*(∫ x, S.mixed M y S.η x ∂S.ν)+o*S.mean M+
        w*(∫ x, S.mixed M y S.u x ∂S.ν)+H) :=
    ((((Avg.mk ig rfl).add ((Avg.mk i₁ rfl).mul m)).add (A.mul o)).add ((Avg.mk i₂ rfl).mul w)).add (.const _ _)
  have le := (I.eq.symm.trans_le (integral_mono I.i R.i (fun x => by
    simpa only [(S.forms_id k M y x).1,(S.forms_id k M y x).2.1,(S.mixed_id k M y x).1,
      (S.mixed_id k M y x).2] using h x))).trans_eq R.eq
  have a₁ := mul_le_mul_of_nonneg_left b₁ m0
  have a₂ := mul_le_mul_of_nonneg_left b₂ w0
  change _ ≤ m*(4*S.h*S.colInput M y) at a₁
  change _ ≤ w*(4*S.h₀*S.colWide M y) at a₂
  change S.expectedInner M f ψ _ _-(m*(4*S.h*S.colInput M y)+o*S.mean M)-
    w*(4*S.h₀)*S.colWide M y-H ≤ _
  linarith only [le,a₁,a₂]

lemma Tests.integrate_both (E : S.Tests a T f ψ) (hmom : momC 2 + momC 100 ≤ L)
    (k : Fin (n+1)) {M : Draw n S.F} (hM : M ∈ S.near T)
    (ig : Integrable (fun y => S.paidOuter f ψ k (assemble S.F k (M,y))) S.ρ) :
    Integrable (S.lower a T f ψ M) S.lawIn ∧
    ∫ y, S.lower a T f ψ M y ∂S.lawIn ≤
      (∫ y, S.paidOuter f ψ k (assemble S.F k (M,y)) ∂S.ρ)+10/size n := by
  obtain ⟨p,hp⟩ := E.slope
  obtain ⟨P,iP,bP,hP⟩ := S.long_penalty hmom k M hM.1
  have iw := (weight_mean E hmom M hM).1
  have lower_i : Integrable (S.lower a T f ψ M) S.lawIn :=
    ((((S.expectedInner_avg M f ψ).i.sub iw).sub ((S.wide_avg M).i.const_mul _)).sub (integrable_const _))
  let G := fun z : S.Lists => S.paidOuter f ψ k (assemble S.F k (M,z))+P z
  have i : Integrable G (S.lawIn.prod S.ν) := ig.add iP
  have upper : ∫ z, G z ∂S.ρ ≤ (∫ y, S.paidOuter f ψ k (assemble S.F k (M,y)) ∂S.ρ)+10/size n := by
    unfold G; rw [integral_add ig iP]
    exact add_le_add le_rfl bP
  refine ⟨lower_i,le_trans ?_ upper⟩
  rw [integral_prod _ i]
  refine integral_mono_ae lower_i i.integral_prod_left ?_
  filter_upwards [i.prod_right_ae] with y iy
  refine E.integrate_out k hM y _ iy p fun x => ?_
  let z := assemble S.F k (M,y,x)
  have rem : remove S.F k z = M := S.remove_assembled _ _ _
  have h := (abs_le.mp (E.defect hp k z (hP (y,x)).1 (by
    rw [rem]; exact fun _ => (hP (y,x)).2))).1
  rw [rem,Set.indicator_of_mem hM.1] at h
  change S.inner f ψ p k z ≤
    S.outer f ψ k z+L^12/S.r^2*(S.bad k).indicator 1 z+P (y,x)+_+_+_+_
  linarith only [h]

end SparseEdge.TraceLaw.Noisy.Trial
