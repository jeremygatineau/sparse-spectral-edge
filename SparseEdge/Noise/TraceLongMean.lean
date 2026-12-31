module

public import SparseEdge.Noise.TraceLongForms

@[expose] public section


/-! # Mean cost of large lists -/
noncomputable section
open MeasureTheory Matrix Finset Real
open scoped NNReal ComplexConjugate
namespace SparseEdge.TraceLaw.Noisy.Trial
open MicroLaw MicroLaw.Drift MicroLaw.Signed MicroLaw.Signed.NoisyClose Green Green.Micro Resolvent SingularValues
open MicroLaw.Balance.Site.Data (listDeg listDeg_tail listDeg_nonneg)
variable {n : ℕ} {d : ℝ≥0} {L : ℝ} (S : Trial d n L)

structure Paid (f : S.Lists → ℝ) (k : ℝ) : Prop where
  finite : Integrable f S.ρ
  bound : ∫ y, f y ∂S.ρ ≤ k/size n^20

variable {S}
lemma Paid.add {f g : S.Lists → ℝ} {k l : ℝ} (hf : S.Paid f k) (hg : S.Paid g l) :
    S.Paid (fun y => f y+g y) (k+l) :=
  ⟨hf.finite.add hg.finite, by rw [integral_add hf.finite hg.finite,add_div]; exact add_le_add hf.bound hg.bound⟩

private lemma paid_pull {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {pr : S.Lists → Ω} {f : Ω → ℝ}
    (h : MeasurePreserving pr S.ρ μ) (i : Integrable f μ) (u : ∫ y, f y ∂μ ≤ 1/size n^20) :
    S.Paid (fun y => f (pr y)) 1 := by
  refine ⟨h.integrable_comp_of_integrable i, ?_⟩
  rw [← integral_map h.measurable.aemeasurable (by rw [h.map_eq]; exact i.aestronglyMeasurable),h.map_eq]
  exact u

variable (S)
lemma charge_paid (hmom : momC 2 + momC 100 ≤ L) (M : Draw n S.F) : S.Paid (S.charge M) 5 := by
  have a := S.mark_moment hmom S.F S.ηp (σ_pos (S := S) (M := M)) (S.mat M) B_le
  have c := S.mark_moment hmom (conjugated S.F) S.ηp (σ_pos (S := S) (M := M)) (S.mat M)ᴴ
    (by rw [normTrace,reg_star S.ηp]; exact B_le)
  have u := S.mark_moment hmom (conjugated S.F) S.up (S.wid_pos M) (S.mat M)ᴴ
    (by rw [normTrace,reg_star S.up]; exact le_add_of_nonneg_right S.Rp.le)
  have fi : S.Paid (fun y => flag S.l y.1.1) 1 :=
    paid_pull (pr := fun y => y.1.1) (measurePreserving_fst.comp measurePreserving_fst) .of_finite S.degree_mean
  have fo : S.Paid (fun y => flag S.l y.2.2.1) 1 :=
    paid_pull (pr := fun y => y.2.2.1) (measurePreserving_fst.comp
      (measurePreserving_snd.comp measurePreserving_snd)) .of_finite S.degree_mean
  have pa : S.Paid (fun y => S.zA M y^100) 1 :=
    paid_pull (f := fun g => mark S.F S.t S.η (S.σ M) (S.mat M) g ^ 100) (pr := fun y => y.2.2.2) (measurePreserving_snd.comp
      (measurePreserving_snd.comp measurePreserving_snd)) a.1 a.2
  have pc : S.Paid (fun y => S.zC M y^100) 1 :=
    paid_pull (f := fun g => mark (conjugated S.F) S.t S.η (S.σ M) (S.mat M)ᴴ g ^ 100) (pr := fun y => y.1.2) (measurePreserving_snd.comp measurePreserving_fst) c.1 c.2
  have pu : S.Paid (fun y => S.zWide M y^100) 1 :=
    paid_pull (f := fun g => mark (conjugated S.F) S.t S.u (S.B₀ M + S.R) (S.mat M)ᴴ g ^ 100) (pr := fun y => y.1.2) (measurePreserving_snd.comp measurePreserving_fst) u.1 u.2
  rw [show (5:ℝ) = 1+1+1+1+1 by norm_num]
  exact ((((fi.add fo).add pa).add pc).add pu)

end SparseEdge.TraceLaw.Noisy.Trial
