module

public import SparseEdge.Bulk.JointLocal

@[expose] public section


/-! # Mixed-center response to one perturbation per window -/
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Bulk.JointEdge
open Eigen Assembly Limit Limit.WindowPencil MicroLaw MicroLaw.Closing MicroLaw.Drift
  EdgeCompare EdgeIndependent EdgeMixed Perron Own Nearby Walks MicroLaw.Process
open EdgeMarks EdgeSpeed
open scoped EdgePositive
local instance : BorelSpace Window := Prod.borelSpace
set_option synthInstance.maxSize 1024

namespace Moving
abbrev Keys (I : Type*) := Codes I (Fin 0)
abbrev Read (Γ J I : Type*) := RecordSpace Γ J × (Bool × Keys I → ℝ)
abbrev Input (Γ J : Type*) := RecordSpace Γ J × (Γ → Lists)

variable {Γ I J : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype I] [DecidableEq I] [Fintype J]
variable (r : I → Γ) (u : I → ℂ → ℂ) (o : I → Bool) (R : ℝ)

def test (t : ℝ) (j : Bool × Keys I) : TestFn :=
  if j.1 then forms (weights u o t) j.2 else major (radius R t)

def fixed (t : ℝ) (x : Input Γ J) : Read Γ J I :=
  (x.1,fun j => readPair (test u o R t j) 0
    (x.2 (code r j.2) (index (radius R t) 0)))

def initial (d : ℝ≥0) (z : ℕ → Γ → ℂ) (a : J → Γ) (q : J → View) (t : ℝ) (n : ℕ)
    (A : Sample n) : Read Γ J I :=
  (fullGraph d z a q n A,graphValues d z (fun j => code r j.2) (test u o R t) (fun _ => true) n A)

def start (d : ℝ) (a : J → Γ) (q : J → View) (x : Source Γ) : Input Γ J :=
  (fullLimit d a q x,fun i => (x.2 i).2.2)

def delta (d : ℝ) (x : Source Γ) := x.1.1/(2*√(d/(d-1)))

def lawRead (d : ℝ) (x : Source Γ) (j : Keys I) :=
  readPair (forms (weights u o (delta d x)) j) 0
    ((x.2 (code r j)).2.2 (index (radius R (delta d x)) 0))

def graphRead (d : ℝ≥0) (z : ℕ → Γ → ℂ) (n : ℕ) (A : Sample n) :=
  graphValues d z (code r) (forms (weights u o (ownShift d A))) (fun _ => true) n A

omit [Fintype Γ] [DecidableEq Γ] [DecidableEq I] [Fintype J] [Fintype I] in
lemma meas {u : I → ℂ → ℂ} (cu : ∀ i, Continuous (u i)) (d : ℝ) :
    Measurable (lawRead r u o R d) := by
  refine Measurable.of_eval fun j => ?_
  let H (t : ℝ) := readPair (forms (weights u o t) j) 0
  have h : Measurable (Function.uncurry H) := by
    refine measurable_uncurry_of_continuous_of_measurable (fun l => ?_)
      (fun t => (readPair_cont (cont_forms (weights_cont cu o t) j) _).measurable)
    rcases j with j|⟨i,k,b⟩
    · exact j.elim0
    have a := move_cont (o i)
    have v := move_cont (o k)
    have ci := cu i
    have ck := cu k
    unfold H readPair
    simp only [forms,aug,Sum.elim_inr,EdgeSpeed.product,weights]
    cases b <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop
  have sel : Measurable (fun p : ℕ × Lists => p.2 p.1) :=
    measurable_from_prod_countable_right fun i => measurable_pi_apply i
  have m : Measurable (delta (Γ := Γ) d) := by unfold delta; fun_prop
  have i : Measurable (fun x : Source Γ => index (radius R (delta d x)) 0) := by
    unfold index radius
    exact (((measurable_const.add (continuous_abs.measurable.comp m)).add_const _).add_const _).nat_ceil
  exact h.comp (m.prodMk (sel.comp (i.prodMk (((measurable_pi_apply (code r j)).comp measurable_snd).snd.snd))))

omit [Fintype Γ] [DecidableEq Γ] [DecidableEq I] [Fintype J] [Fintype I] in
lemma fixed_cont {u : I → ℂ → ℂ} (cu : ∀ i, Continuous (u i)) (t : ℝ) :
    Continuous (fixed (J := J) r u o R t) := by
  refine continuous_fst.prodMk (continuous_pi fun j => (readPair_cont (f := test u o R t j) ?_ 0).comp
    ((continuous_apply _).comp ((continuous_apply _).comp continuous_snd)))
  unfold test
  split
  · exact cont_forms (weights_cont cu o t) _
  exact major_cont _

variable {d : ℝ≥0} {v : Γ → ℂ} (hd : 1 < (d:ℝ)) (hv : ∀ i, ‖v i‖ = 1)
    (distinct : ∀ i j, i ≠ j → v i ≠ v j ∧ v i ≠ conj (v j))
    (z : ℕ → Γ → ℂ) (hz : ∀ n i, ‖z n i‖ = 1)
    (lim : ∀ i, Tendsto (fun n => z n i) atTop (𝓝 (v i)))
    (real : ∀ i, (v i).im = 0 → ∀ n, (z n i).im = 0)
    (D : Disks) (a : J → Γ) (q : J → View) (ok : ∀ i, ViewFits (v (a i)) (q i))
    (nr : ∀ i, (v (r i)).im ≠ 0) {u : I → ℂ → ℂ} (cu : ∀ i, Continuous (u i))
    (su : ∀ i w, u i w ≠ 0 → ‖w‖ ≤ R)

include hd hv distinct hz lim real ok nr cu su in
omit [DecidableEq I] in
lemma frozen (k : ℕ) (b : Fin k → ℝ) :
    TendstoInDistribution (fun n x i => initial r u o R d z a q (b i) n x) atTop
      (fun x i => fixed r u o R (b i) (start d a q x)) (graphLaw d) (experiment d v D) := by
  let e (j : Fin k × Bool × Keys I) := code r j.2.2
  let f (j : Fin k × Bool × Keys I) := test u o R (b j.1) j.2
  let S (j : Fin k × Bool × Keys I) := radius R (b j.1)
  have h := spatial hd hv distinct z hz lim real D a q ok e
    (fun j => (show ∀ i, (v (code r i)).im ≠ 0 from Sum.rec (fun i => i.elim0) (fun p => nr p.1)) j.2.2)
    (f := f) (fun j => by
      unfold f test
      split
      · exact cont_forms (weights_cont cu o _) _
      exact major_cont _) S (fun j => by
      intro x y w hw
      unfold f test at hw
      split at hw
      · have p := support su o _ _ x y w hw
        exact ⟨p.1.trans (le_add_of_nonneg_right (by norm_num)),p.2.trans (le_add_of_nonneg_right (by norm_num))⟩
      exact major_spatial _ _ _ _ hw) (fun _ => true)
  let project (x : RecordSpace Γ J × (Fin k × Bool × Keys I → ℝ)) (i : Fin k) : Read Γ J I :=
    (x.1,fun j => x.2 (i,j))
  exact h.continuous_comp (show Continuous project by unfold project; fun_prop)

include hd hv distinct hz lim real ok nr cu su in
omit [DecidableEq I] in
lemma moving :
    TendstoInDistribution (fun n x => (fullGraph d z a q n x,graphRead r u o d z n x)) atTop
      (fun x => (fullLimit d a q x,lawRead r u o R d x)) (graphLaw d) (experiment d v D) := by
  have m : Measurable (fullLimit d a q) :=
    (measurable_with_firsts (show Continuous (fun x : CloudCoordinates.State Γ J => x.2)
      from continuous_snd)).comp (outcome_meas d a q)
  refine local_law (fun _ => .of_discrete) (m.prodMk (meas r o R cu d)) (start d a q)
    (initial r u o R d z a q) (fixed r u o R) (fixed_cont r o R cu)
    (frozen r o R hd hv distinct z hz lim real D a q ok nr cu su) ?_
  intro y
  let t := delta d y
  refine ⟨t,?_⟩
  intro s hs x hx
  have h1 : Tendsto (fun i => fullGraph d z a q (s i) (x i)) atTop (𝓝 (fullLimit d a q y)) := hx.fst_nhds
  refine h1.prodMk_nhds ?_
  apply tendsto_pi_nhds.mpr
  intro j
  have hp : Tendsto (fun i => perron d (x i)) atTop (𝓝 y.1.1) := hx.fst_nhds.fst_nhds.fst_nhds.fst_nhds.fst_nhds
  have ht : Tendsto (fun i => ownShift d (x i)) atTop (𝓝 t) := PairPerturb.own_lim hd hs x hp
  let F (i) := initial r u o R d z a q t (s i) (x i)
  let L := fixed r u o R t (start d a q y)
  have base : Tendsto (fun i => (F i).2 (true,j)) atTop (𝓝 (L.2 (true,j))) :=
    tendsto_pi_nhds.mp hx.snd_nhds _
  have bound : Tendsto (fun i => (F i).2 (false,j)) atTop (𝓝 (L.2 (false,j))) :=
    tendsto_pi_nhds.mp hx.snd_nhds _
  let K := |L.2 (false,j)|+1
  have p : 0 < K := by unfold K; positivity
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let δ := ε/2/K
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [ht.eventually (uniform cu su o t j hδ),
    bound.eventually_le_const (show L.2 (false,j) < K by unfold K; linarith [le_abs_self (L.2 (false,j))]),
    Metric.tendsto_nhds.mp base (ε/2) (half_pos he)] with i hi bi li
  have near : dist (graphRead r u o d z (s i) (x i) j) ((F i).2 (true,j)) ≤ δ*(F i).2 (false,j) := by
    rw [Real.dist_eq]
    exact statistic_sub_le (fun _ => statistic_sub_le (fun _ => hi _) _) _
  have h := near.trans (mul_le_mul_of_nonneg_left bi hδ.le)
  rw [show δ*K = ε/2 by unfold δ; field_simp] at h
  exact (dist_triangle _ ((F i).2 (true,j)) _).trans_lt
    ((add_lt_add_of_le_of_lt h li).trans_eq (by ring))

end Moving

open Matrix Eigen.Velocity Moving
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {Γ I J : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype I] [DecidableEq I] [Fintype J]

/-- Each test selects its origin independently. The white noise is indexed
by direction and matrix entry only, also when two tests use opposite origins. -/
def mixedGraph (d : ℝ≥0) (z : ℕ → Γ → ℂ) (r : I → Γ) (u : I → ℂ → ℂ) (o : I → Bool)
    (n : ℕ) (A : Sample n) (g : White Γ n → ℝ) (i : I) :=
  EdgeSpeed.graph d z r u (o i) n A g i

omit [Fintype Γ] [DecidableEq Γ] [DecidableEq I] [Fintype I] in
lemma mixed_eq (d : ℝ≥0) (z : ℕ → Γ → ℂ) (hz : ∀ n i, ‖z n i‖ = 1)
    (r : I → Γ) (u : I → ℂ → ℂ) (o : I → Bool) (n : ℕ) (A : Sample n) :
    mixedGraph d z r u o n A = EdgeSpeed.graph d z r (weights u o (ownShift d A)) true n A := by
  funext g i
  cases e : o i <;> simp [mixedGraph,EdgeSpeed.graph,weights,e,Moving.move,EdgeSpeed.translate (hz n (r i))]

/-- One disk and one Gaussian velocity per occurrence, before changing origins. -/
theorem mixed_conditional {v : Γ → ℂ} (D : Disks) (d : ℝ) (r : I → Γ)
    (nr : ∀ i, (v (r i)).im ≠ 0) (u : I → ℂ → ℂ) (R : ℝ) (o : I → Bool) :
    ∀ᵐ x ∂experiment d v D,
      (std _).map (matched d r (weights u o (delta d x)) (radius R (delta d x)) true (project x)) =
      (std _).map (Velocity.sample (decode r (lawRead r u o R d x))) := by
  filter_upwards [psd D d r nr] with x hx
  let L := selected d (radius R (delta d x)) true (project x)
  let G (i : Γ) := of (L i).2.2
  have h (i : I) : root (G (r i)) * (root (G (r i)))ᴴ = G (r i) :=
    root_cov (hx i _).nonneg
  unfold matched
  rw [block_law]
  apply congrArg (fun H : Matrix I I ℂ => (std _).map (Velocity.sample H))
  symm
  refine decode_eq (K := fun i => Fin (L i).1) r (weights u o (delta d x))
    (fun i l => (L i).2.1 l + shift d true x.1.1) (fun i => root (G i) * (root (G i))ᴴ)
    _ (fun i j b => ?_)
  rw [h]
  rfl

set_option maxHeartbeats 650000 in
/-- Joint convergence of velocities with one centering flag per spatial
test, retaining all observations from the exact-radius edge experiment. -/
theorem mixed_velocities {d : ℝ≥0} (hd : 1 < (d:ℝ)) {v : Γ → ℂ} (hv : ∀ i, ‖v i‖ = 1)
    (distinct : ∀ r s, r ≠ s → v r ≠ v s ∧ v r ≠ conj (v s))
    (z : ℕ → Γ → ℂ) (hz : ∀ n r, ‖z n r‖ = 1)
    (lim : ∀ r, Tendsto (fun n => z n r) atTop (𝓝 (v r)))
    (real : ∀ r, (v r).im = 0 → ∀ n, (z n r).im = 0)
    (D : Disks) (a : J → Γ) (q : J → View) (ok : ∀ i, ViewFits (v (a i)) (q i))
    (r : I → Γ) (nr : ∀ i, (v (r i)).im ≠ 0) {u : I → ℂ → ℂ} (cu : ∀ i, Continuous (u i))
    (R : ℝ) (su : ∀ i w, u i w ≠ 0 → ‖w‖ ≤ R) (o : I → Bool) :
    TendstoInDistribution (fun n p =>
      ((fullGraph d z a q n p.1,decode r (graphRead r u o d z n p.1)),mixedGraph d z r u o n p.1 p.2))
      atTop (fun p => let C := decode r (lawRead r u o R d p.1)
                      ((fullLimit d a q p.1,C),Velocity.sample C p.2))
      (fun n => (graphLaw d n).prod (std (White Γ n))) ((experiment d v D).prod (std (I × Bool))) := by

  have h := moving r o R hd hv distinct z hz lim real D a q ok nr cu su
  have c : Continuous (decode (J := Fin 0) r) := by
    let e : Base (Fin 0) := 0
    exact (continuous_snd.comp (continuous_bundle (k := 0) (J := Fin 0) r)).comp
      (continuous_const (y := e) |>.prodMk continuous_id)
  have w := h.continuous_comp (continuous_fst.prodMk (c.comp continuous_snd))
  refine mixed_limit w (fun n => std (White Γ n)) (mixedGraph d z r u o)
    (fun _ => .of_discrete) (fun n => Measurable.of_eval fun i =>
      (measurable_pi_apply i).comp (f := Function.uncurry (EdgeSpeed.graph d z r u (o i) n)) (graph_meas d z r u (o i) n)) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn A
  rw [mixed_eq d z hz]
  exact graph_law hd z hz Fin.elim0 Fin.elim0 Fin.elim0 r (weights u o (ownShift d A)) true hn A

end SparseEdge.Bulk.JointEdge
