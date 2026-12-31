module

public import SparseEdge.Bulk.EdgeMarks

@[expose] public section


/-! # Resampling only the circular factors in a mixed Gaussian model -/
open MeasureTheory Filter Topology Metric Set
open scoped NNReal ComplexConjugate
noncomputable section
namespace SparseEdge.Bulk.EdgeMixed
open Eigen Assembly Limit Limit.WindowPencil MicroLaw MicroLaw.Process MicroLaw.Drift MicroLaw.Closing EdgeCanonical EdgeIndependent EdgeCompare Nearby

variable {Γ : Type*} [Fintype Γ] (v : Γ → ℂ) (m : ℕ)

abbrev space (N : Noise) (m : ℕ) := Fin m × Fin m × Fin N.c → ℝ
abbrev distLaw (N : Noise) (m : ℕ) := std (Fin m × Fin m × Fin N.c)
abbrev mixedLaw (v : Γ → ℂ) (m : ℕ) := Measure.pi fun i => distLaw (symmetry (v i)) m

def asNoise {N : Noise} (h : N = complexNoise) (g : Index m → ℝ) : space N m := h.symm ▸ g

lemma copy {N : Noise} (h : N = complexNoise) :
    MeasurePreserving (asNoise m h) (law m) (distLaw N m) := by
  subst N
  exact MeasurePreserving.id _

lemma copied {N : Noise} (h : N = complexNoise) (g : Index m → ℝ) :
    edgeMatrix N m (asNoise m h g) = edgeMatrix complexNoise m g := by subst N; rfl

lemma kind {z : ℂ} (hz : z.im ≠ 0) : symmetry z = complexNoise := by simp [symmetry,hz]

def refresh (x : Noises v m × (Γ → Index m → ℝ)) : Noises v m :=
  fun i => if h : (v i).im = 0 then x.1 i else asNoise m (kind h) (x.2 i)

theorem refresh_law :
    MeasurePreserving (refresh v m) ((mixedLaw v m).prod (noise Γ m)) (mixedLaw v m) := by
  have h : Measurable (refresh v m) := by
    refine Measurable.of_eval fun i => ?_
    by_cases a : (v i).im = 0
    · simpa only [refresh,dite_eq_left a] using! (measurable_pi_apply i).comp
        (measurable_fst (α := Noises v m) (β := Γ → Index m → ℝ))
    simpa only [refresh,dite_eq_right a] using! (copy m (kind a)).measurable.comp
      ((measurable_pi_apply i).comp (measurable_snd (α := Noises v m) (β := Γ → Index m → ℝ)))
  refine ⟨h,(Measure.pi_eq fun s hs => ?_).symm⟩
  let A (i : Γ) := if (v i).im = 0 then s i else univ
  let B (i : Γ) := if h : (v i).im = 0 then (univ : Set (Index m → ℝ)) else asNoise m (kind h) ⁻¹' s i
  have e : refresh v m ⁻¹' univ.pi s = (univ.pi A) ×ˢ (univ.pi B) := by
    ext x
    simp only [mem_preimage,mem_univ_pi,mem_prod,← forall_and]
    exact forall_congr' fun i => by by_cases a : (v i).im = 0 <;> simp [refresh,A,B,a]
  rw [Measure.map_apply h (.univ_pi hs),e,Measure.prod_prod,Measure.pi_pi,Measure.pi_pi,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases a : (v i).im = 0
  · simp [A,B,a]
  simp only [A,B,ite_eq_right a,dite_eq_right a,measure_univ,one_mul]
  exact (copy m (kind a)).measure_preimage (hs i).nullMeasurableSet

set_option maxHeartbeats 600000 in
theorem refresh_model (d : ℝ) (a : ℕ → ℕ) (n : ℕ) :
    MeasurePreserving (fun x : (Sample n × Noises v (a n)) × (Γ → Index (a n) → ℝ) =>
      (x.1.1,refresh v (a n) (x.1.2,x.2))) ((modelLaw d v a n).prod (noise Γ (a n))) (modelLaw d v a n) :=
  ((MeasurePreserving.id (tiltedLaw d time n)).prod (refresh_law v (a n))).comp
    (measurePreserving_prodAssoc (tiltedLaw d time n) (mixedLaw v (a n)) (noise Γ (a n)))

end SparseEdge.Bulk.EdgeMixed
