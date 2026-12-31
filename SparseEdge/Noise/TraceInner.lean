module

public import SparseEdge.Noise.TraceEstimate

@[expose] public section


/-! # Mean of the expansion at a deleted vertex -/
noncomputable section
open MeasureTheory Matrix Finset Real
open scoped NNReal ComplexConjugate
namespace SparseEdge.TraceLaw.Noisy.Trial
open MicroLaw MicroLaw.Drift MicroLaw.Signed MicroLaw.Signed.NoisyClose Green Green.Micro Resolvent SingularValues
variable {n : ℕ} {d : ℝ≥0} {L : ℝ} (S : Trial d n L)

def expectedInner (M : Draw n S.F) (f ψ : ℝ → ℝ) (c q : ℝ) :=
  f (S.B M)*(c/‖S.z‖^2-S.B M-q/((‖S.z‖^2)^2)*S.mean M)+ψ (S.B M)*(S.D M-q)

lemma expectedInner_avg (M : Draw n S.F) (f ψ : ℝ → ℝ) :
    Avg S.lawIn (fun y => S.expectedInner M f ψ (S.colInput M y) (S.colInput M y^2))
      (S.expectedInner M f ψ (S.mean M) (S.sq' M)) := by
  let q := ‖S.z‖^2
  have a := ((((S.in_avg M).mul (1/q)).sub (.const _ (S.B M))).sub
    ((S.sq_avg M).mul (S.mean M/q^2))).mul (f (S.B M))
  have b := ((Avg.const _ (S.D M)).sub (S.sq_avg M)).mul (ψ (S.B M))
  refine (a.add b).congr ?_ ?_
  · intro x; unfold expectedInner q; ring
  · unfold expectedInner q; ring

lemma expectedInner_near (hmom : momC 2 + momC 100 ≤ L) (M : Draw n S.F) (f ψ : ℝ → ℝ) :
    S.term f ψ M ≤ S.expectedInner M f ψ (S.mean M) (S.sq' M)+1/L*S.load f ψ M := by
  have l := S.L1; have lp := S.L0
  have hp := σ_pos (S := S) (M := M)
  have q : 1/4 ≤ (‖S.z‖^2)^2 := by
    have t := S.shift.trans (by scale : (1:ℝ)/L^100 ≤ 1/2)
    nlinarith [(abs_le.mp t).1]
  have h := S.second_diff hmom M
  have e : S.term f ψ M-S.expectedInner M f ψ (S.mean M) (S.sq' M) =
      f (S.B M)*(S.mean M/(‖S.z‖^2)^2*(S.sq' M-S.sq M))+ψ (S.B M)*(S.sq' M-S.sq M) := by
    unfold term expectedInner; ring
  have b : S.mean M/(‖S.z‖^2)^2 ≤ 8*S.σ M :=
    (div_le_div₀ (by positivity : 0 ≤ 2*S.σ M) (S.mean_bounds M).2 (by norm_num : (0:ℝ) < 1/4) q).trans_eq (by ring)
  have h1 := Size.mul ((abs_of_nonneg (div_nonneg (S.mean_bounds M).1 (sq_nonneg _))).trans_le b) h
  have h2 := Size.add (Size.mul (le_refl |f (S.B M)|) h1) (Size.mul (le_refl |ψ (S.B M)|) h)
  rw [← e] at h2
  rw [add_comm,← sub_le_iff_le_add]
  refine ((le_abs_self _).trans h2).trans ?_
  unfold load
  rw [mul_add (1/L)]
  refine add_le_add ?_ ?_
  · rw [mul_left_comm (1/L)]
    exact mul_le_mul_of_nonneg_left (by scale) (abs_nonneg _)
  · rw [mul_left_comm (1/L)]
    exact mul_le_mul_of_nonneg_left (by scale) (abs_nonneg _)

lemma mixed_id (k : Fin (n+1)) (M : Draw n S.F) (y : ListDraw n S.F) (x : S.Fresh) :
    let z := assemble S.F k (M,y,x)
    S.W k z = S.mixed M y S.η x ∧ S.W₀ k z = S.mixed M y S.u x := by
  dsimp only
  have a := S.mixed_assembled k M (y,x) S.η
  have b := S.mixed_assembled k M (y,x) S.u
  simp only [W,W₀,e,e₀,v,a.1,a.2,b.1,b.2,mixed,and_self]

lemma forms_id (k : Fin (n+1)) (M : Draw n S.F) (y : ListDraw n S.F) (x : S.Fresh) :
    let z := assemble S.F k (M,y,x)
    S.A k z = S.rowInput M x ∧ S.C k z = S.colInput M y ∧ S.C₀ k z = S.colWide M y :=
  ⟨(S.forms_assembled k M (y,x) S.ηp).1,(S.forms_assembled k M (y,x) S.ηp).2,
    (S.forms_assembled k M (y,x) S.up).2⟩

set_option maxHeartbeats 600000 in
lemma inner_avg (f ψ : ℝ → ℝ) (p : Draw n S.F → ℝ) (k : Fin (n+1))
    (M : Draw n S.F) (hM : M ∈ S.good) (y : ListDraw n S.F) :
    Avg S.ν (fun x => S.inner f ψ p k (assemble S.F k (M,y,x)))
      (S.expectedInner M f ψ (S.colInput M y) (S.colInput M y^2)) := by
  let q := ‖S.z‖^2
  let C := S.colInput M y
  let F := f (S.B M)
  let U := ((F*C*2/q^2:ℝ):ℂ)*conj S.z
  let V := ((S.h/q*(F-p M*(C/q-S.B M)):ℝ):ℂ)*conj S.z
  have e := S.linear_zero 1 (S.linE M y S.η) U
  have v := S.linear_zero 0 (S.linV M y S.η) V
  have a : Avg S.ν (fun x => (U*S.linear 1 (S.linE M y S.η) x).re) 0 := ⟨e.1,e.2⟩
  have b : Avg S.ν (fun x => (V*S.linear 0 (S.linV M y S.η) x).re) 0 := ⟨v.1,v.2⟩
  have c := (Avg.const S.ν (F*(C/q-S.B M)+ψ (S.B M)*(S.D M-C^2))).sub ((S.out_avg M).mul (F*C^2/q^2))
  refine (c.add (a.add b)).congr ?_ ?_
  · intro x
    have i := S.forms_id k M y x
    have j := S.mixed_assembled k M (y,x) S.η
    simp only [inner,remove_assembled,Set.indicator_of_mem hM,Pi.one_apply,one_mul,i.1,i.2.1,
      opening,Trial.e,Trial.v,j.1,j.2,U,V,mul_assoc,Complex.re_ofReal_mul,C,F,q]
    ring
  · unfold expectedInner C F q; ring

end SparseEdge.TraceLaw.Noisy.Trial
