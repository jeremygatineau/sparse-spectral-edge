module

public import SparseEdge.Limit.WindowBounds
public import SparseEdge.Limit.ReadTests
public import SparseEdge.Limit.MarkMeasTest
public import SparseEdge.Limit.Families

@[expose] public section


/-! # Transfer for finite families, including the projector matrices

No assumption on the coupling of different coordinates is used. In the
coordinates of a pencil with slope l, marks are Oᵢⱼ / |l|². One comparison
can use many disks for the same direction. Keep the auxiliary coordinates
and any unmarked zero tests in the list as well.
-/
open Filter Topology MeasureTheory Set
open scoped NNReal BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Limit
open Eigen Assembly WindowPencil

variable {Γ J : Type*} {R : ℝ}

def inspect (i : Γ) (R : ℝ) (n : ℕ) : Probe Γ J :=
  if n.unpair.1 = 0 then .zero i (testSeq R n.unpair.2).val (testSeq R n.unpair.2).property.1
  else .reg i (offsets (n.unpair.1-1)) (width n.unpair.2) Nat.one_div_pos_of_nat

lemma inspect_eq (x : Record Γ J) (i : Γ) (R : ℝ) (n : ℕ) :
    (inspect i R n).read x = observations R (x.2 i) n := by
  unfold inspect observations
  split <;> rfl

lemma good_mono {r s M N δ ε : ℝ} {k j : ℕ} (hr : r ≤ s) (hM : M ≤ N)
    (hd : ε ≤ δ) (hk : k ≤ j) : Good R r M δ k ⊆ Good R s N ε j := by
  rintro A ⟨a,b,c,d,u,h,v,w⟩
  exact ⟨a,b.trans hM,c,d.trans hk,u,h,fun i => (v i).trans hr,fun i j ne => hd.trans (w i j ne)⟩

variable {Ω Ω' : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ω' n)]
  {P : ∀ n, Measure (Ω n)} {P' : ∀ n, Measure (Ω' n)}
  [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (P' n)]
  {U : ∀ n, Ω n → Record Γ J} {V : ∀ n, Ω' n → Record Γ J}

/-- A symmetric continuous matched-list test can be read from the joint data. -/
theorem WindowPencil.WindowTest.readable {f : WindowPencil → ℝ} (tf : WindowTest R f) (i : Γ)
    (hu : Probable P (fun n ω => (U n ω).2 i) R)
    (hv : Probable P' (fun n ω => (V n ω).2 i) R) :
    Readable P P' U V (fun x => f (x.2 i)) := by
  intro η he
  obtain ⟨r,M,δ,k,r0,lt,d0,x⟩ := hu η he
  obtain ⟨s,N,ε,j,s0,lt',e0,y⟩ := hv η he
  let G := Good R (max r s) (max M N) (min δ ε) (max k j)
  refine ⟨inspect i R, {x | x.2 i ∈ G}, ?_, ?_⟩
  · intro u v gu gv obs
    simp only [inspect_eq] at obs
    exact tf.reads (lt_max_of_lt_left r0) (max_lt lt lt') (lt_min d0 e0)
      (fun n => (u n).2 i) (fun n => (v n).2 i) gu gv obs
  · filter_upwards [x,y] with n a b
    refine ⟨(measureReal_mono ?_).trans a,(measureReal_mono ?_).trans b⟩
    · intro ω h e
      exact h (good_mono (le_max_left _ _) (le_max_left _ _)
      (min_le_left _ _) (le_max_left _ _) e)
    · intro ω h e
      exact h (good_mono (le_max_right _ _) (le_max_right _ _)
        (min_le_right _ _) (le_max_right _ _) e)

/-- An item can be a count, an auxiliary coordinate, a smooth zero test,
or a continuous test of a whole matrix on a continuity disk. -/
inductive MarkedCoordinate (P : ∀ n, Measure (Ω n)) (P' : ∀ n, Measure (Ω' n))
    (U : ∀ n, Ω n → Record Γ J) (V : ∀ n, Ω' n → Record Γ J) : (Record Γ J → ℝ) → Prop
  | basic (p : Probe Γ J) : MarkedCoordinate P P' U V p.read
  | marks (i : Γ) (R : ℝ) (g : MarkFamily) (cg : ∀ k, Continuous (g k)) (sym : SymmetricMarks g)
      (left : Probable P (fun n ω => (U n ω).2 i) R) (right : Probable P' (fun n ω => (V n ω).2 i) R) :
      MarkedCoordinate P P' U V (fun x => markedTest g R (x.2 i))

variable [Fintype Γ] [Fintype J]
  {d d' : ℕ → ℕ} {Q : ∀ n, Γ → Ω n → Matrix (Fin (d n)) (Fin (d n)) ℂ}
  {Q' : ∀ n, Γ → Ω' n → Matrix (Fin (d' n)) (Fin (d' n)) ℂ}
  {l l' : ℕ → Γ → ℂ} {H : ∀ n, Ω n → ℝ} {H' : ∀ n, Ω' n → ℝ} {W : ∀ n, Γ → Ω n → ℝ}
  {W' : ∀ n, Γ → Ω' n → ℝ} {z : Γ → ℂ} {t t' : ℕ → ℂ} {a a' : ℕ → Γ → ℂ}
  {X : ∀ n, Ω n → J → ℝ} {X' : ∀ n, Ω' n → J → ℝ}

/-- Finite-family transfer in the coordinates of the pencils. -/
theorem marked_transfer [Nonempty Γ] {I : Type*} [Fintype I] [Nonempty I]
    (h : SplitInput P Q l H W z t a) (h' : SplitInput P' Q' l' H' W' z t' a')
    (mX : ∀ n, Measurable (X n)) (mX' : ∀ n, Measurable (X' n))
    (tx : ∀ j, BoundedInLaw P fun n ω => X n ω j) (ty : ∀ j, BoundedInLaw P' fun n ω => X' n ω j)
    (same : ∀ {A : Type} [Fintype A] (w : A → ℂ) (κ : A → ℝ), (∀ i, 0 < κ i) →
      ∀ F : (J → ℝ) × (Γ × A → ℝ) →ᵇ ℝ, ∀ L, LipschitzWith L F → Tendsto (fun n =>
        ∫ ω, F (X n ω, counts w κ Q l n ω) ∂P n-
        ∫ ω, F (X' n ω, counts w κ Q' l' n ω) ∂P' n) atTop (𝓝 0))
    (f : I → Record Γ J → ℝ)
    (hf : ∀ i, MarkedCoordinate P P' (Probe.record Q l X) (Probe.record Q' l' X') (f i))
    (F : (I → ℝ) →ᵇ ℝ) {L : ℝ≥0} (hF : LipschitzWith L F) :
    Tendsto (fun n => ∫ ω, F (fun i => f i (Probe.record Q l X n ω)) ∂P n-
      ∫ ω, F (fun i => f i (Probe.record Q' l' X' n ω)) ∂P' n) atTop (𝓝 0) := by
  refine transfer_tests h h' mX mX' (compareCounts_of_lipschitz h h' mX mX' tx ty same) f ?_ ?_ ?_ F hF
  · intro n i
    generalize e : f i = g
    have c := hf i
    rw [e] at c
    cases c with
    | basic p => exact p.measurable h mX n
    | marks j R g cg => exact measurable_markedTest R cg (h.measurable_pencil n j) (measurable_const (a := l n j))
  · intro n i
    generalize e : f i = g
    have c := hf i
    rw [e] at c
    cases c with
    | basic p => exact p.measurable h' mX' n
    | marks j R g cg => exact measurable_markedTest R cg (h'.measurable_pencil n j) (measurable_const (a := l' n j))
  · intro i
    generalize e : f i = g
    have c := hf i
    rw [e] at c
    cases c with
    | basic p => exact p.readable
    | marks j R g cg sym x y => exact (markedTest_window R cg sym).readable j x y

end SparseEdge.Limit
