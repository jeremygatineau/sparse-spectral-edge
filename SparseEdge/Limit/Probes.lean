module

public import SparseEdge.Limit.MarkMeas
public import SparseEdge.Eigen.Transfer

@[expose] public section


/-! # Joint observables of a family

Each coordinate can read one component of the auxiliary vector, one smooth
zero sum, or one regularized count. Repeated windows are allowed.
-/
open Filter Topology MeasureTheory
open scoped NNReal BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Limit
open Eigen Assembly Resolvent

inductive Probe (Γ J : Type*) where
  | aux (j : J)
  | zero (r : Γ) (f : ℂ → ℝ) (tf : Test f)
  | reg (r : Γ) (w : ℂ) (b : ℝ) (hb : 0 < b)

abbrev Record (Γ J : Type*) := (J → ℝ) × (Γ → WindowPencil)

namespace Probe
variable {Γ J : Type*}

def read (p : Probe Γ J) (x : Record Γ J) := match p with
  | aux j => x.1 j
  | zero r f _ => statistic f (x.2 r).roots
  | reg r w b _ => (x.2 r).count w b

private def which (r₀ : Γ) : Probe Γ J → Γ
  | aux _ => r₀
  | zero r _ _ | reg r _ _ _ => r

private def test : Probe Γ J → ℂ → ℝ
  | zero _ f _ => f
  | _ => 0

private lemma isTest (p : Probe Γ J) : Test (test p) := by
  cases p
  · exact ⟨contDiff_const, HasCompactSupport.zero⟩
  · assumption
  · exact ⟨contDiff_const, HasCompactSupport.zero⟩

private def center : Probe Γ J → ℂ
  | reg _ w _ _ => w
  | _ => 0

private def scale : Probe Γ J → ℝ
  | reg _ _ b _ => b
  | _ => 1

private lemma pos (p : Probe Γ J) : 0 < scale p := by
  cases p
  · exact one_pos
  · exact one_pos
  · assumption

private def select {k : ℕ} (p : Fin k → Probe Γ J)
    (x : ((J → ℝ) × (Γ × Fin k → ℝ)) × (Fin k → ℝ)) (i : Fin k) := match p i with
  | aux j => x.1.1 j
  | zero _ _ _ => x.2 i
  | reg r _ _ _ => x.1.2 (r,i)

variable [Fintype Γ] [Fintype J]

private theorem lip {k : ℕ} (p : Fin k → Probe Γ J) : LipschitzWith 1 (select p) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one,one_mul]
  refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
  simp only [select,Prod.dist_eq]
  cases p i with
  | aux j => exact ((dist_le_pi_dist _ _ j).trans (le_max_left _ _)).trans (le_max_left _ _)
  | zero r f tf => exact (dist_le_pi_dist _ _ i).trans (le_max_right _ _)
  | reg r w b hb => exact ((dist_le_pi_dist _ _ (r,i)).trans (le_max_right _ _)).trans (le_max_left _ _)

variable {Ω Ω' : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ω' n)]
  {P : ∀ n, Measure (Ω n)} {P' : ∀ n, Measure (Ω' n)}
  [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (P' n)]
  {d d' : ℕ → ℕ} {Q : ∀ n, Γ → Ω n → Matrix (Fin (d n)) (Fin (d n)) ℂ}
  {Q' : ∀ n, Γ → Ω' n → Matrix (Fin (d' n)) (Fin (d' n)) ℂ}
  {l l' : ℕ → Γ → ℂ} {H : ∀ n, Ω n → ℝ} {H' : ∀ n, Ω' n → ℝ} {W : ∀ n, Γ → Ω n → ℝ}
  {W' : ∀ n, Γ → Ω' n → ℝ} {z : Γ → ℂ} {t t' : ℕ → ℂ} {a a' : ℕ → Γ → ℂ}
  {X : ∀ n, Ω n → J → ℝ} {X' : ∀ n, Ω' n → J → ℝ}

def record (Q : ∀ n, Γ → Ω n → Matrix (Fin (d n)) (Fin (d n)) ℂ)
    (l : ℕ → Γ → ℂ) (X : ∀ n, Ω n → J → ℝ) (n : ℕ) (ω : Ω n) : Record Γ J :=
  (X n ω,fun i => ⟨d n,Q n i ω,l n i⟩)

omit [Fintype Γ] [Fintype J] [∀ n, IsProbabilityMeasure (P n)] in
lemma measurable (h : SplitInput P Q l H W z t a) (mX : ∀ n, Measurable (X n))
    (p : Probe Γ J) (n : ℕ) : Measurable fun ω => read p (record Q l X n ω) := by
  cases p with
  | aux j => exact (measurable_pi_apply j).comp (mX n)
  | zero r f tf =>
    exact WindowPencil.measurable_roots (h.measurable_pencil n r) (measurable_const (a := l n r)) f tf
  | reg r w b hb =>
    exact (measurable_pi_apply (r,())).comp (h.measurable_counts (fun _ : Unit => w) (fun _ => b) n)

omit [Fintype Γ] [Fintype J] [∀ n, MeasurableSpace (Ω n)] in
private lemma select_eq {k : ℕ} (p : Fin k → Probe Γ J) (r₀ : Γ) (n : ℕ) (ω : Ω n) :
    select p ((X n ω, counts (center ∘ p) (scale ∘ p) Q l n ω),
      fun i => statistic (test (p i)) (pencilZeros (Q n (which r₀ (p i)) ω) (l n (which r₀ (p i))))) =
    fun i => read (p i) (record Q l X n ω) := by
  funext i
  simp only [select,counts,Function.comp_apply]
  cases p i <;> rfl

theorem agreement [Nonempty Γ] (h : SplitInput P Q l H W z t a)
    (h' : SplitInput P' Q' l' H' W' z t' a')
    (mX : ∀ n, Measurable (X n)) (mX' : ∀ n, Measurable (X' n))
    (same : CompareCounts P P' Q Q' l l' X X')
    {k : ℕ} (p : Fin k → Probe Γ J) (F : (Fin k → ℝ) →ᵇ ℝ) {L : ℝ≥0} (hF : LipschitzWith L F) :
    Tendsto (fun n => ∫ ω, F (fun i => read (p i) (record Q l X n ω)) ∂P n-
      ∫ ω, F (fun i => read (p i) (record Q' l' X' n ω)) ∂P' n) atTop (𝓝 0) := by
  let r₀ := Classical.arbitrary Γ
  let G := F.compContinuous ⟨select p,(lip p).continuous⟩
  have t := zeros_and_counts h h' mX mX' same (center ∘ p) (scale ∘ p) (fun i => pos (p i))
    (which r₀ ∘ p) (test ∘ p) (fun i => isTest (p i)) G (hF.comp (lip p))
  refine t.congr fun n => congrArg₂ (· - ·) ?_ ?_
  · exact integral_congr_ae (.of_forall fun ω => congrArg F (select_eq p r₀ n ω))
  · exact integral_congr_ae (.of_forall fun ω => congrArg F (select_eq p r₀ n ω))

end Probe
end SparseEdge.Limit
