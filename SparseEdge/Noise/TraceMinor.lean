module

public import SparseEdge.Noise.TraceModel
public import SparseEdge.TraceLaw.Chain

@[expose] public section


/-! # Deletion at fixed noise intensity

The minor retains the same edge probability, Gaussian coefficient
and denominator as the full matrix. -/
noncomputable section
open MeasureTheory ProbabilityTheory Matrix Finset Filter Real
open scoped NNReal
namespace SparseEdge.TraceLaw.Noisy
open MicroLaw MicroLaw.Drift MicroLaw.Signed MicroLaw.Signed.NoisyClose Green Green.Micro Resolvent SingularValues
variable {n : ℕ} {d : ℝ≥0} {L : ℝ}

abbrev Draw (n : ℕ) (F : Noise) := Sample n × Gauss n F

def remove (F : Noise) (k : Fin (n+1)) (x : Draw (n+1) F) : Draw n F :=
  (cutBits k x.1, fun p => x.2 (k.succAbove p.1,k.succAbove p.2.1,p.2.2))

abbrev minorLaw (n : ℕ) (d : ℝ≥0) (s : ℝ) (F : Noise) : Measure (Draw n F) :=
  (bernoulliMatrix n (tilt d s (n+1))).prod (std _)

def minor (d : ℝ≥0) (s : ℝ) (z : ℂ) (F : Noise) (σ : ℝ) (x : Draw n F) :=
  core d (tilt d s (n+1)) z x.1 + perturb F (size n^(-(3/4):ℝ)*√σ) x.2

lemma remove_law (s : ℝ) (F : Noise) (k : Fin (n+1)) :
    MeasurePreserving (remove F k) (law n d s F) (minorLaw n d s F) := by
  let μ := gaussianReal 0 1
  let e : Fin n × Fin n × Fin F.c ↪ Fin (n+1) × Fin (n+1) × Fin F.c :=
    ⟨fun p => (k.succAbove p.1,k.succAbove p.2.1,p.2.2),by
      rintro ⟨i,j,l⟩ ⟨i',j',l'⟩
      simp [Fin.succAbove_right_injective.eq_iff]⟩
  have W : MeasurePreserving (fun (x : Gauss (n+1) F) i => x (e i)) (std _) (std _) := by
    have ind := (iIndepFun_pi (μ := fun _ : Fin (n+1) × Fin (n+1) × Fin F.c => μ)
      (X := fun _ x => x) fun _ => aemeasurable_id).precomp e.injective
    refine ⟨by fun_prop, ?_⟩
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun i => (measurable_pi_apply (e i)).aemeasurable).1 ind]
    simp only [(measurePreserving_eval (fun _ => μ) _).map_eq]; rfl
  exact (measurePreserving_fst.comp (Green.vertex_split k (tilt d s (n+1)))).prod W

lemma minor_eq (s : ℝ) (z : ℂ) (F : Noise) (σ : ℝ) (k : Fin (n+1)) (x : Draw (n+1) F) :
    minor d s z F σ (remove F k x) = deleted k (Q d s z F σ x) := by
  unfold Q
  rw [deleted, Matrix.submatrix_add]
  change _ = deleted k (core d (tilt d s (n+1)) z x.1) + _
  rw [core_delete]; rfl

lemma trace_gap (s : ℝ) (z : ℂ) (F : Noise) (σ : ℝ) (k : Fin (n+1)) (x : Draw (n+1) F)
    {η : ℝ} (he : 0 < η) :
    |trace d s z F σ η x-normTrace (size n) η (minor d s z F σ (remove F k x))| ≤ 1/(size n*η) := by
  have np := size_pos n
  rw [minor_eq,trace,normTrace,normTrace,← sub_div,abs_div,abs_of_pos (by positivity : 0 < size n*η)]
  exact div_le_div_of_nonneg_right (reg_deleted he k _) (by positivity)

lemma minor_meas (s : ℝ) (z : ℂ) (F : Noise) (σ : ℝ) (i j : Fin n) :
    Measurable fun x : Draw n F => minor d s z F σ x i j :=
  ((measurable_of_finite fun A => core d (tilt d s (n+1)) z A i j).comp measurable_fst).add
    ((perturb_meas F _ i j).comp measurable_snd)

lemma B_meas (s : ℝ) (z : ℂ) (F : Noise) (σ η : ℝ) :
    Measurable fun x : Draw n F => normTrace (size n) η (minor d s z F σ x) :=
  (measurable_reg (minor_meas s z F σ)).div_const _

lemma minor_tail (s : ℝ) (z : ℂ) (F : Noise) (σ : ℝ) {R K : ℝ} (hR : 0 < R)
    (grain : 1/(size n*R^3) ≤ R) (hK : K+1 ≤ L) :
    (minorLaw n d s F).real {x | L*R < normTrace (size n) (R^3) (minor d s z F σ x)} ≤
    (law n d s F).real {x | K*R < trace d s z F σ (R^3) x} := by
  rw [← (remove_law s F 0).measureReal_preimage
    (measurableSet_lt measurable_const (B_meas s z F σ (R^3))).nullMeasurableSet]
  refine measureReal_mono fun x hx => ?_
  have b := (abs_le.mp (trace_gap (d := d) s z F σ 0 x (pow_pos hR 3))).1
  change L*R < normTrace (size n) (R^3) (minor d s z F σ (remove F 0 x)) at hx
  change K*R < trace d s z F σ (R^3) x
  linarith [mul_le_mul_of_nonneg_right hK hR.le]

end SparseEdge.TraceLaw.Noisy
