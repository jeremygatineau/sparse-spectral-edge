module

public import SparseEdge.Noise.TraceMinor

@[expose] public section


/-! # Splitting both sources at one vertex -/
noncomputable section
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped NNReal
namespace SparseEdge.TraceLaw.Noisy
open MicroLaw MicroLaw.Drift MicroLaw.Signed MicroLaw.Signed.NoisyClose Green Green.Micro Resolvent SingularValues

lemma zip {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] (a : Measure A) (b : Measure B) (c : Measure C) (d : Measure D)
    [SFinite a] [SFinite b] [SFinite c] [SFinite d] :
    MeasurePreserving (fun x : (A × B) × (C × D) => ((x.1.1,x.2.1),(x.1.2,x.2.2)))
      ((a.prod b).prod (c.prod d)) ((a.prod c).prod (b.prod d)) := by
  have s := ((measurePreserving_prodAssoc c b d).comp
    (Measure.measurePreserving_swap.prod (MeasurePreserving.id d))).comp (measurePreserving_prodAssoc b c d).symm
  exact (measurePreserving_prodAssoc a c (b.prod d)).symm.comp (((MeasurePreserving.id a).prod s).comp
    (measurePreserving_prodAssoc a b (c.prod d)))

variable {n : ℕ} {d : ℝ≥0} (F : Noise) (k : Fin (n+1))

abbrev ListDraw (n : ℕ) (F : Noise) := (Fin n → Bool) × RowG n F
abbrev Loop (F : Noise) := Bool × (Fin F.c → ℝ)
abbrev listLaw (n : ℕ) (F : Noise) (p : unitInterval) : Measure (ListDraw n F) :=
  (bitLaw (Fin n) p).prod (std _)
abbrev loopLaw (F : Noise) (p : unitInterval) : Measure (Loop F) :=
  (bernoulliMeasure true false p).prod (std _)
abbrev freshLaw (n : ℕ) (F : Noise) (p : unitInterval) :=
  (loopLaw F p).prod (listLaw n F p)

def incoming (x : Draw (n+1) F) : ListDraw n F :=
  (NoisyClose.low k x.1, fun p => x.2 (k.succAbove p.1,k,p.2))
def outgoing (x : Draw (n+1) F) : Loop F × ListDraw n F :=
  ((x.1 k k, fun l => x.2 (k,k,l)), (out k x.1).2, fun p => x.2 (k,k.succAbove p.1,p.2))

def split (x : Draw (n+1) F) := (remove F k x,incoming F k x,outgoing F k x)

private def labels :
    (Fin n × Fin n × Fin F.c) ⊕ ((Fin n × Fin F.c) ⊕ (Fin F.c ⊕ (Fin n × Fin F.c))) ≃
      Fin (n+1) × Fin (n+1) × Fin F.c := by
  let f : (Fin n × Fin n × Fin F.c) ⊕ ((Fin n × Fin F.c) ⊕ (Fin F.c ⊕ (Fin n × Fin F.c))) →
      Fin (n+1) × Fin (n+1) × Fin F.c :=
    Sum.elim (fun p => (k.succAbove p.1,k.succAbove p.2.1,p.2.2)) (Sum.elim
      (fun p => (k.succAbove p.1,k,p.2)) (Sum.elim (fun l => (k,k,l))
      (fun p => (k,k.succAbove p.1,p.2))))
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨?_,?_⟩)
  · rintro (⟨i,j,l⟩|⟨i,l⟩|l|⟨j,l⟩) (⟨i',j',l'⟩|⟨i',l'⟩|l'|⟨j',l'⟩) <;>
      simp [f, Fin.succAbove_right_injective.eq_iff,Fin.succAbove_ne, Ne.symm (Fin.succAbove_ne k _)]
  · simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    ring

lemma split_law (s : ℝ) : MeasurePreserving (split F k) (law n d s F)
    ((minorLaw n d s F).prod ((listLaw n F (tilt d s (n+1))).prod (freshLaw n F (tilt d s (n+1))))) := by
  let p := tilt d s (n+1)
  have h1 := std_split (labels F k)
  have h2 := std_split (Equiv.refl ((Fin n × Fin F.c) ⊕ (Fin F.c ⊕ (Fin n × Fin F.c))))
  have h3 := std_split (Equiv.refl (Fin F.c ⊕ (Fin n × Fin F.c)))
  have h4 := ((MeasurePreserving.id (std (Fin n × Fin F.c))).prod h3).comp h2
  have h5 := ((MeasurePreserving.id (std (Fin n × Fin n × Fin F.c))).prod h4).comp h1
  have both := (Green.vertex_split k p).prod h5
  have a := zip (bernoulliMeasure true false p) (bitLaw (Fin n) p) (std (Fin F.c)) (std (Fin n × Fin F.c))
  have b := ((MeasurePreserving.id (listLaw n F p)).prod a).comp (zip _ _ _ _)
  exact ((MeasurePreserving.id (minorLaw n d s F)).prod b).comp ((zip _ _ _ _).comp both)

lemma split_injective : Function.Injective (split F k) := by
  intro x y h
  have e := Prod.mk.inj h
  have m := Prod.mk.inj e.1
  have i := Prod.mk.inj (Prod.mk.inj e.2).1
  have o := Prod.mk.inj (Prod.mk.inj e.2).2
  have l := Prod.mk.inj o.1
  have r := Prod.mk.inj o.2
  apply Prod.ext
  · funext a b
    cases a using Fin.succAboveCases k <;> cases b using Fin.succAboveCases k
    · exact l.1
    · exact congrFun r.1 _
    · exact congrFun i.1 _
    · exact congrFun (congrFun m.1 _) _
  · funext p
    obtain ⟨a,b,c⟩ := p
    cases a using Fin.succAboveCases k <;> cases b using Fin.succAboveCases k
    · exact congrFun l.2 c
    · exact congrFun r.2 (_,c)
    · exact congrFun i.2 (_,c)
    · exact congrFun m.2 (_,_,c)

/-- Insert the two lists and loop at vertex k. -/
def stitch {X : Type*} (M : Fin n → Fin n → X) (y : Fin n → X) (l : X) (r : Fin n → X) :=
  Fin.insertNth (α := fun _ => Fin (n+1) → X) k (Fin.insertNth (α := fun _ => X) k l r)
    (fun i => Fin.insertNth (α := fun _ => X) k (y i) (M i))

abbrev Pieces (n : ℕ) (F : Noise) := Draw n F × ListDraw n F × Loop F × ListDraw n F

def assemble (p : Pieces n F) : Draw (n+1) F :=
  (stitch k p.1.1 p.2.1.1 p.2.2.1.1 p.2.2.2.1,
    fun i => stitch k (fun a b => p.1.2 (a,b,i.2.2)) (fun a => p.2.1.2 (a,i.2.2))
      (p.2.2.1.2 i.2.2) (fun b => p.2.2.2.2 (b,i.2.2)) i.1 i.2.1)

@[simp] lemma split_assemble (p : Pieces n F) : split F k (assemble F k p) = p := by
  ext <;> simp [split,assemble,remove,stitch,cutBits,incoming,outgoing,NoisyClose.low,out]

@[simp] lemma assemble_split (x : Draw (n+1) F) : assemble F k (split F k x) = x :=
  split_injective F k (split_assemble F k _)

lemma measurable_assemble : Measurable (assemble F k) := by
  refine Measurable.prodMk ?_ ?_
  · exact (measurable_of_finite (fun p : Sample n × (Fin n → Bool) × Bool × (Fin n → Bool) =>
      stitch k p.1 p.2.1 p.2.2.1 p.2.2.2)).comp
      (show Measurable fun p : Pieces n F => (p.1.1,p.2.1.1,p.2.2.1.1,p.2.2.2.1) by fun_prop)
  · refine measurable_pi_iff.2 fun i => ?_
    obtain ⟨a,b,c⟩ := i
    cases a using Fin.succAboveCases k <;> cases b using Fin.succAboveCases k <;>
      simp only [stitch,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove] <;> fun_prop

lemma assemble_law (s : ℝ) : MeasurePreserving (assemble F k)
    ((minorLaw n d s F).prod ((listLaw n F (tilt d s (n+1))).prod (freshLaw n F (tilt d s (n+1)))))
    (law n d s F) := by
  refine ⟨measurable_assemble F k,?_⟩
  rw [← (split_law (d := d) F k s).map_eq,Measure.map_map (measurable_assemble F k)
    (split_law (d := d) F k s).measurable,show assemble F k ∘ split F k = id by ext x : 1; exact assemble_split F k x,
    Measure.map_id]

end SparseEdge.TraceLaw.Noisy
