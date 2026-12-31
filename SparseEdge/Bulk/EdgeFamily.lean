module

public import SparseEdge.Limit.FamiliesAgreement
public import SparseEdge.Bulk.EdgeCanonical

@[expose] public section


/-! # Finite-family transfer with arbitrary couplings and repeated directions

An observation may read an auxiliary coordinate, any of the regularized
counts, a zero sum, or a simultaneous-permutation-invariant function on
the full matrix in a circular continuity disk. Each marked comparison
needs only the limiting zero law of the corresponding left marginal. -/
open MeasureTheory Filter Topology Metric
open scoped NNReal BoundedContinuousFunction ComplexConjugate
noncomputable section
namespace SparseEdge.Bulk.EdgeFamily
open Eigen Assembly Limit Limit.WindowPencil Limit.EdgeWindow MicroLaw MicroLaw.Process MicroLaw.Closing

variable {Γ J I : Type*} [Fintype Γ] [Fintype J] [Fintype I]
  {Ω Ω' : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ω' n)]
  {P : ∀ n, Measure (Ω n)} {P' : ∀ n, Measure (Ω' n)}
  [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (P' n)]
  {D D' : ℕ → ℕ} {Q : ∀ n, Γ → Ω n → Matrix (Fin (D n)) (Fin (D n)) ℂ}
  {Q' : ∀ n, Γ → Ω' n → Matrix (Fin (D' n)) (Fin (D' n)) ℂ}
  {l l' : ℕ → Γ → ℂ} {H : ∀ n, Ω n → ℝ} {H' : ∀ n, Ω' n → ℝ} {W : ∀ n, Γ → Ω n → ℝ}
  {W' : ∀ n, Γ → Ω' n → ℝ} {v : Γ → ℂ} {t t' : ℕ → ℂ} {a a' : ℕ → Γ → ℂ}

def Agreement (P : ∀ n, Measure (Ω n)) (P' : ∀ n, Measure (Ω' n))
    (Q : ∀ n, Γ → Ω n → Matrix (Fin (D n)) (Fin (D n)) ℂ)
    (Q' : ∀ n, Γ → Ω' n → Matrix (Fin (D' n)) (Fin (D' n)) ℂ)
    (l l' : ℕ → Γ → ℂ) (X : ∀ n, Ω n → J → ℝ) (X' : ∀ n, Ω' n → J → ℝ) :=
  ∀ {A : Type} [Fintype A] (w : A → ℂ) (κ : A → ℝ), (∀ i, 0 < κ i) →
    ∀ F : (J → ℝ) × (Γ × A → ℝ) →ᵇ ℝ, ∀ L, LipschitzWith L F → Tendsto (fun n =>
      ∫ ω, F (X n ω, counts w κ Q l n ω) ∂P n-
      ∫ ω, F (X' n ω, counts w κ Q' l' n ω) ∂P' n) atTop (𝓝 0)

inductive Observation (ok : Γ → ℝ → Prop) : (Record Γ J → ℝ) → Prop
  | basic (p : Probe Γ J) : Observation ok p.read
  | marked (i : Γ) (R : ℝ) (pos : 0 < R) (allow : ok i R)
      (g : MarkFamily) (cg : ∀ k, Continuous (g k)) (sym : SymmetricMarks g) :
      Observation ok (fun x => markedTest g R (x.2 i))

variable {X : ∀ n, Ω n → J → ℝ} {X' : ∀ n, Ω' n → J → ℝ}
  (mX : ∀ n, Measurable (X n)) (mX' : ∀ n, Measurable (X' n))
  (tx : ∀ j, BoundedInLaw P fun n ω => X n ω j) (ty : ∀ j, BoundedInLaw P' fun n ω => X' n ω j)
  (f : I → Record Γ J → ℝ) (F : (I → ℝ) →ᵇ ℝ) {L : ℝ≥0} (hF : LipschitzWith L F)

def Difference (P : ∀ n, Measure (Ω n)) (P' : ∀ n, Measure (Ω' n))
    (Q : ∀ n, Γ → Ω n → Matrix (Fin (D n)) (Fin (D n)) ℂ)
    (Q' : ∀ n, Γ → Ω' n → Matrix (Fin (D' n)) (Fin (D' n)) ℂ)
    (l l' : ℕ → Γ → ℂ) (X : ∀ n, Ω n → J → ℝ) (X' : ∀ n, Ω' n → J → ℝ)
    (f : I → Record Γ J → ℝ) (F : (I → ℝ) →ᵇ ℝ) :=
  Tendsto (fun n => ∫ ω, F (fun i => f i (Probe.record Q l X n ω)) ∂P n-
    ∫ ω, F (fun i => f i (Probe.record Q' l' X' n ω)) ∂P' n) atTop (𝓝 0)

variable [Nonempty Γ] [Nonempty I]
include mX mX' tx ty hF

theorem transfer (h : SplitInput P Q l H W v t a) (h' : SplitInput P' Q' l' H' W' v t' a')
    (same : Agreement P P' Q Q' l l' X X') {ok : Γ → ℝ → Prop} (hf : ∀ j, Observation ok (f j))
    {Ξ : Type*} [MeasurableSpace Ξ] (ν : Γ → Measure Ξ) [∀ i, IsProbabilityMeasure (ν i)]
    (E : Γ → Ξ → Measure ℂ) (valid : ∀ i R, ok i R →
      TestLimit (fun n ω => pencilZeros (Q n i ω) (l n i)) P (ν i) (E i) ∧
      (∀ x, IsLocallyFiniteMeasure (E i x)) ∧ (∀ᵐ x ∂ν i, ∀ z, E i x {z} ≤ 1) ∧
      (∀ᵐ x ∂ν i, E i x (sphere 0 R) = 0)) :
    Difference P P' Q Q' l l' X X' f F := by
  refine marked_transfer h h' mX mX' tx ty same f (fun j => ?_) F hF
  generalize e : f j = u
  have c := hf j
  rw [e] at c
  cases c with
  | basic p => exact .basic p
  | marked i R pos allow g cg sym =>
    obtain ⟨lim,finite,simple,clear⟩ := valid i R allow
    exact matched_coordinate h h' mX mX' (compareCounts_of_lipschitz h h' mX mX' tx ty same)
      i lim finite simple pos clear g cg sym

def allowed (d : ℝ) (v : Γ → ℂ) (i : Γ) (R : ℝ) :=
  (v i).im ≠ 0 ∧ ∀ᵐ x ∂EdgeWindow.law d (fun _ : Unit => v i),
    EdgeWindow.process d (fun _ : Unit => v i) () x (sphere 0 R) = 0

abbrev graph (d : ℝ≥0) (z : ℕ → Γ → ℂ) (A : ∀ n, Γ → Ω n → Sample n) :=
  fun n i ω => graphPencil d (z n) n i (A n i ω)

theorem graph_reference {d : ℝ≥0} (hd : 1 < (d:ℝ)) (hv : ∀ i, ‖v i‖ = 1)
    (z : ℕ → Γ → ℂ) (hz : ∀ n i, ‖z n i‖ = 1)
    (lim : ∀ i, Tendsto (fun n => z n i) atTop (𝓝 (v i))) (real : ∀ i, (v i).im = 0 → ∀ n, (z n i).im = 0)
    {A : ∀ n, Γ → Ω n → Sample n} (law : ∀ n i, MeasurePreserving (A n i) (P n) (graphLaw d n))
    {N : Γ → Noise} {m : ℕ → ℕ} {p : ∀ n, Γ → Ω' n → ℝ}
    {G : ∀ n i, Ω' n → Ginibre.Coord (N i) (Fin (m n)) → ℝ}
    (model : Ginibre.Model N ((d:ℝ)/(d-1)) P' time m v p G)
    (same : Agreement P P' (graph d z A) (Ginibre.matrices N time m p G) graphSlope
      (Ginibre.slopes time m v) X X') (hf : ∀ j, Observation (allowed d v) (f j)) :
    Difference P P' (graph d z A) (Ginibre.matrices N time m p G) graphSlope
      (Ginibre.slopes time m v) X X' f F := by
  obtain ⟨_,h⟩ := graph_family hd hv z hz lim real law
  have h' := reference_family hd hv z hz lim real law model (same_counts_zero same)
  refine transfer mX mX' tx ty f F hF h h' same hf
    (fun i => EdgeWindow.law d (fun _ : Unit => v i))
    (fun i => EdgeWindow.process d (fun _ : Unit => v i) ()) ?_
  rintro i R ⟨hi,clear⟩
  let u := fun _ : Unit => v i
  have hu : ∀ j, ‖u j‖ = 1 := fun _ => hv i
  refine ⟨?_,EdgeWindow.finite hd hu (),EdgeWindow.simple hd hu () hi edgeLaw_simple,clear⟩
  exact TestLimit.pull (graph_limit hd hu (fun _ _ ne => (ne rfl).elim)
    (fun n _ => z n i) (fun n _ => hz n i) (fun _ => lim i) (fun _ => real i) ())
    tendsto_id (fun n => law n i)

abbrev canonical (N : Γ → Noise) (m : ℕ → ℕ)
    (G : ∀ n i, Ω n → Fin (m n) × Fin (m n) × Fin (N i).c → ℝ) :=
  fun n i ω => edgeMatrix (N i) (m n) (G n i ω)

theorem canonical_comparison {N : Γ → Noise} (kind : ∀ i, N i = complexNoise ∨ N i = realNoise)
    {m m' : ℕ → ℕ} (hm : Tendsto m atTop atTop) (hm' : Tendsto m' atTop atTop)
    {G : ∀ n i, Ω n → Fin (m n) × Fin (m n) × Fin (N i).c → ℝ}
    {G' : ∀ n i, Ω' n → Fin (m' n) × Fin (m' n) × Fin (N i).c → ℝ}
    (law : ∀ n i, MeasurePreserving (G n i) (P n) (std _))
    (law' : ∀ n i, MeasurePreserving (G' n i) (P' n) (std _))
    (same : Agreement P P' (canonical N m G) (canonical N m' G')
      (fun n _ => edgeSlope (m n)) (fun n _ => edgeSlope (m' n)) X X')
    (hf : ∀ j, Observation (fun i R => N i = complexNoise ∧ EdgeCanonical.Clear R) (f j)) :
    Difference P P' (canonical N m G) (canonical N m' G')
      (fun n _ => edgeSlope (m n)) (fun n _ => edgeSlope (m' n)) X X' f F := by
  refine transfer mX mX' tx ty f F hF (canonical_family kind hm law) (canonical_family kind hm' law')
    same hf (fun _ => (edgeLaw complexNoise : Measure Configuration)) (fun _ => points) ?_
  rintro i R ⟨e,c⟩
  refine ⟨?_,points_finite,edgeLaw_simple,c⟩
  have one (M : Noise) (eq : M = complexNoise)
      (B : ∀ n, Ω n → Fin (m n) × Fin (m n) × Fin M.c → ℝ)
      (hB : ∀ n, MeasurePreserving (B n) (P n) (std _)) :
      TestLimit (fun n ω => pencilZeros (edgeMatrix M (m n) (B n ω)) (edgeSlope (m n))) P
        (edgeLaw complexNoise : Measure Configuration) points := by
    subst M
    exact TestLimit.pull EdgeCanonical.zero_limit hm hB
  intro k u tu
  exact one _ e _ (fun n => law n i) u tu

end SparseEdge.Bulk.EdgeFamily
