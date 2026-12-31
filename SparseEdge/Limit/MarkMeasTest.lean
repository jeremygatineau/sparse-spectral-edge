module

public import SparseEdge.Limit.MarkMeas
public import SparseEdge.Limit.WindowRead

@[expose] public section


open MeasureTheory Set Matrix
open scoped ComplexConjugate
noncomputable section
namespace SparseEdge.Limit.WindowPencil
open Eigen Assembly
variable {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ} {R : ℝ}

abbrev MarkFamily := ∀ k : ℕ, (Fin k → ℂ) × (Fin k → Fin k → ℂ) → ℝ

def SymmetricMarks (g : MarkFamily) : Prop :=
  ∀ k (e : Equiv.Perm (Fin k)) (u : Fin k → ℂ) (H : Fin k → Fin k → ℂ),
    g k (u ∘ e, fun i j => H (e i) (e j)) = g k (u,H)

def markedValue (g : MarkFamily) (R : ℝ) (A : WindowPencil) (k : ℕ) :=
  let u := diskList R A k
  g k (u, fun i j => A.mark (u i) (u j))

def markedTest (g : MarkFamily) (R : ℝ) (A : WindowPencil) :=
  markedValue g R A (diskSize R A)

variable {g : MarkFamily}

lemma markedTest_eq (sym : SymmetricMarks g) (A : WindowPencil) (u : Fin k → ℂ)
    (h : A.inside R = Finset.univ.val.map u) :
    markedTest g R A = g k (u, fun i j => A.mark (u i) (u j)) := by
  have e : diskSize R A = k := by
    have c := congrArg Multiset.card ((diskList_eq R A).symm.trans h)
    simpa only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin] using c
  unfold markedTest
  rw [e]
  have v := diskList_eq R A
  rw [e] at v
  obtain ⟨p,hp⟩ := disk_permutation (v.symm.trans h)
  unfold markedValue
  rw [← hp]
  exact sym k p u (fun i j => A.mark (u i) (u j))

lemma markedTest_window (R : ℝ) (cg : ∀ k, Continuous (g k)) (sym : SymmetricMarks g) :
    WindowTest R (markedTest g R) :=
  fun k => ⟨g k, fun _ _ _ _ => (cg k).continuousAt, fun A u => markedTest_eq sym A u⟩

lemma measurable_markedTest (R : ℝ) (cg : ∀ k, Continuous (g k))
    {Q : Ω → Matrix (Fin n) (Fin n) ℂ} {l : Ω → ℂ} (mQ : Measurable Q) (ml : Measurable l) :
    Measurable fun ω => markedTest g R ⟨n,Q ω,l ω⟩ := by
  let F (p : Ω × ℕ) := markedValue g R ⟨n,Q p.1,l p.1⟩ p.2
  have m : Measurable F := by
    refine measurable_from_prod_countable_left fun k => ?_
    have a := measurable_diskList R mQ ml k
    have b := measurable_pi_iff.mp a
    exact (cg k).measurable.comp (a.prodMk (measurable_pi_iff.mpr fun i =>
      measurable_pi_iff.mpr fun j => measurable_mark mQ ml (b i) (b j)))
  exact m.comp (measurable_id.prodMk (measurable_diskSize R mQ ml))

/-- A single test works for every sample space and every fixed matrix size,
including pencils with random slopes. -/
theorem exists_markedTest (R : ℝ) (cg : ∀ k, Continuous (g k)) (sym : SymmetricMarks g)
    {B : ℝ} (bd : ∀ k x, |g k x| ≤ B) :
    ∃ f : WindowPencil → ℝ, WindowTest R f ∧ (∀ A, |f A| ≤ B) ∧
      (∀ {k} (A : WindowPencil) (u : Fin k → ℂ), A.inside R = Finset.univ.val.map u →
        f A = g k (u, fun i j => A.mark (u i) (u j))) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {Q : Ω → Matrix (Fin n) (Fin n) ℂ}
        {l : Ω → ℂ}, Measurable Q → Measurable l → Measurable fun ω => f ⟨n,Q ω,l ω⟩ :=
  ⟨markedTest g R, markedTest_window R cg sym, fun A => bd (diskSize R A) _,
    fun A u => markedTest_eq sym A u, fun mQ ml => measurable_markedTest R cg mQ ml⟩
end SparseEdge.Limit.WindowPencil
