module

public import SparseEdge.Limit.PairPerturb

@[expose] public section


open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped NNReal ENNReal ComplexConjugate Real
noncomputable section
namespace SparseEdge.Limit.PairPerturb
open Eigen Assembly MicroLaw MicroLaw.Drift MicroLaw.Closing Nearby Walks Perron Own WindowPencil

open MicroLaw.Process

lemma along {f : PairParam → ℝ} (cf : Continuous f) (hf : HasCompactSupport f)
    {A : ℕ → WindowPencil} (bound : ∀ R : ℝ, ∃ C : ℝ, ∀ᶠ n in atTop, (diskSize R (A n):ℝ) ≤ C)
    {u h : ℂ} (hu : u ≠ 0) (hh : h ≠ 0) {b : ℂ} {a : ℕ → PairParam}
    (ha : Tendsto a atTop (𝓝 (u,b,h))) :
    Tendsto (fun n => pairs f (a n).1 (a n).2.1 (a n).2.2 (A n) - pairs f u b h (A n)) atTop (𝓝 0) := by
  obtain ⟨R,_,H⟩ := pairs_stable cf hf hu hh b
  obtain ⟨C,hC⟩ := bound R
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [ha.eventually (H C ε he),hC] with n hn cn
  rw [Real.dist_eq, sub_zero]
  exact hn _ cn

lemma compare {f : PairParam → ℝ} (cf : Continuous f) (hf : HasCompactSupport f)
    {A : ℕ → WindowPencil} (bound : ∀ R : ℝ, ∃ C : ℝ, ∀ᶠ n in atTop, (diskSize R (A n):ℝ) ≤ C)
    {u h : ℂ} (hu : u ≠ 0) (hh : h ≠ 0) {b : ℂ} {a d : ℕ → PairParam}
    (ha : Tendsto a atTop (𝓝 (u,b,h))) (hd : Tendsto d atTop (𝓝 (u,b,h))) :
    Tendsto (fun n => pairs f (a n).1 (a n).2.1 (a n).2.2 (A n) -
      pairs f (d n).1 (d n).2.1 (d n).2.2 (A n)) atTop (𝓝 0) := by
  simpa only [sub_sub_sub_cancel_right,sub_zero] using
    (along cf hf bound hu hh ha).sub (along cf hf bound hu hh hd)

lemma tight_of_input {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Γ : Type*} {d : ℕ → ℕ}
    {Q : ∀ n, Γ → Ω n → Matrix (Fin (d n)) (Fin (d n)) ℂ} {l : ℕ → Γ → ℂ}
    {H : ∀ n, Ω n → ℝ} {W : ∀ n, Γ → Ω n → ℝ} {v : Γ → ℂ} {t : ℕ → ℂ} {a : ℕ → Γ → ℂ}
    (h : SplitInput P Q l H W v t a) (i : Γ) : LocalTight P (sample Q l i) := by
  intro R _ ε he
  obtain ⟨χ,tχ,pχ,one⟩ := exists_plateau R
  obtain ⟨C,hC⟩ := zeros_tight h i tχ ε he
  refine ⟨C,hC.mono fun n hn => (measureReal_mono ?_).trans hn⟩
  intro ω bad
  have le (x : ℂ) : (closedBall (0:ℂ) R).indicator (1 : ℂ → ℝ) x ≤ χ x := by
    by_cases hx : x ∈ closedBall (0:ℂ) R
    · rw [indicator_of_mem hx,one x (mem_closedBall_zero_iff.mp hx)]; exact le_rfl
    rw [indicator_of_notMem hx]; exact pχ x
  change C < |(diskSize R (sample Q l i n ω):ℝ)| at bad
  rw [abs_of_nonneg (by positivity),diskSize,number_eq] at bad
  exact bad.trans_le ((statistic_le le _).trans (le_abs_self _))

variable {Γ : Type*} [Fintype Γ] {d : ℝ≥0} {v : Γ → ℂ} {m : ℕ → ℕ}

abbrev graphRecord (d : ℝ≥0) (z : ℕ → Γ → ℂ) :=
  Probe.record (fun n => graphPencil d (z n) n) graphSlope (scores d)

abbrev referenceRecord (d : ℝ≥0) (v : Γ → ℂ) (m : ℕ → ℕ) :=
  Probe.record (modelPencil d 1 v (level m)) (levelSlope v m) (modelScores d v m)

def canonical (v : Γ → ℂ) (m : ℕ → ℕ) (i : Γ) (n : ℕ) (ω : Sample n × Noises v (m n)) : WindowPencil :=
  ⟨m n,edgeMatrix (symmetry (v i)) (m n) (ω.2 i),edgeSlope (m n)⟩

lemma canonical_tight (hd : 1 < (d:ℝ)) (size : Sized d m) (i : Γ) :
    LocalTight (modelLaw d v m) (canonical v m i) := by
  have inp := edge_input (symmetry_cases (v i)) (sized_large hd size)
  intro R hR ε he
  obtain ⟨C,hC⟩ := tight_of_input inp () R hR ε he
  refine ⟨C,hC.mono fun n hn => ?_⟩
  have mp := (measurePreserving_eval (fun r => std (Fin (m n) × Fin (m n) × Fin (symmetry (v r)).c)) i).comp
    (measurePreserving_snd (μ := tiltedLaw d time n))
  have ms := measurable_diskSize R (inp.measurable_pencil n ()) (measurable_const (a := edgeSlope (m n)))
  exact (mp.measureReal_preimage (measurableSet_lt (measurable_const (a := C)) ((measurable_of_countable (fun j : ℕ => |(j:ℝ)|)).comp ms)).nullMeasurableSet).trans_le hn
end SparseEdge.Limit.PairPerturb
