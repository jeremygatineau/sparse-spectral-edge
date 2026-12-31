module

public import SparseEdge.Bulk.JointSpatial
public import SparseEdge.Bulk.EdgeGraphVelocity

@[expose] public section


/-! # Gaussian response in the entire joint edge experiment -/
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Bulk.JointEdge
open Eigen Assembly Limit Limit.WindowPencil MicroLaw MicroLaw.Closing MicroLaw.Drift
  EdgeCompare EdgeIndependent EdgeMixed Perron Own Nearby Walks MicroLaw.Process
open EdgeMarks
open scoped EdgePositive
local instance : BorelSpace Window := Prod.borelSpace
set_option synthInstance.maxSize 1024

open Matrix Eigen.Velocity EdgeSpeed
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {Γ I J : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype I] [DecidableEq I] [Fintype J]

def project (x : Source Γ) : EdgeSpeed.Experiment Γ :=
  ((x.1,fun i => (x.2 i).2.1),fun i => (x.2 i).2.2)

def code (r : I → Γ) : Codes I (Fin 0) → Γ := atWindow Fin.elim0 r

def forms (u : I → ℂ → ℂ) : Codes I (Fin 0) → TestFn := aug Fin.elim0 u

def covariance (d : ℝ) (r : I → Γ) (u : I → ℂ → ℂ) (R : ℝ) (o : Bool) (x : Source Γ) :=
  decode r (extra d (code r) (forms u) (extendBy I Fin.elim0 R) (extendBy I Fin.elim0 o) x)

def graphCov (d : ℝ≥0) (z : ℕ → Γ → ℂ) (r : I → Γ) (u : I → ℂ → ℂ) (o : Bool)
    (n : ℕ) (A : Sample n) :=
  decode r (graphValues d z (code r) (forms u) (extendBy I Fin.elim0 o) n A)

omit [DecidableEq Γ] [Fintype Γ] [Fintype I] [DecidableEq I] in
lemma cont_forms {u : I → ℂ → ℂ} (cu : ∀ i, Continuous (u i)) :
    ∀ i, Continuous (forms u i) := by
  rintro (i|⟨i,l,t⟩)
  · exact i.elim0
  change Continuous (EdgeSpeed.product (u i) (u l) t)
  unfold EdgeSpeed.product
  have ci := cu i
  have cl := cu l
  cases t <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop

omit [DecidableEq Γ] [DecidableEq I] in
lemma psd {v : Γ → ℂ} (D : Disks) (d : ℝ) (r : I → Γ) (nr : ∀ i, (v (r i)).im ≠ 0)
    :
    ∀ᵐ x ∂experiment d v D, ∀ i : I, ∀ l,
      (of ((project x).2 (r i) l).2.2).PosSemidef := by
  rw [ae_all_iff]
  intro i
  have p : ∀ᵐ w ∂(joint (Limit.symmetry_cases (v (r i))) D : Measure Window),
      ∀ l, (of (w.2.2 l).2.2).PosSemidef := by
    have h := semidefinite D
    have e : (joint (Limit.symmetry_cases (v (r i))) D).map (fun x => x.2.2) = circularLaw D := by
      have b : symmetry (v (r i)) = complexNoise := by simp [symmetry,nr i]
      exact (show ∀ {N : Noise} (h : N = complexNoise ∨ N = realNoise), N = complexNoise →
        (joint h D).map (fun x => x.2.2) = circularLaw D from
          by rintro N h rfl; exact joint_marks D) _ b
    rw [← e,ProbabilityMeasure.toMeasure_map] at h
    exact ae_of_ae_map measurable_snd.snd.aemeasurable h
  exact Measure.quasiMeasurePreserving_snd.ae
    ((Measure.quasiMeasurePreserving_eval (μ := fun j => (joint (Limit.symmetry_cases (v j)) D :
      Measure Window)) (r i)).ae p)

/-- Conditional on the full experiment, use a single velocity list per
direction, even when several spatial observations refer to it. -/
theorem conditional {v : Γ → ℂ} (D : Disks) (d : ℝ) (r : I → Γ)
    (nr : ∀ i, (v (r i)).im ≠ 0) (u : I → ℂ → ℂ) (R : ℝ) (o : Bool) :
    ∀ᵐ x ∂experiment d v D, (std _).map (matched d r u R o (project x)) =
      (std _).map (Velocity.sample (covariance d r u R o x)) := by
  filter_upwards [psd D d r nr] with x hx
  let L := selected d R o (project x)
  let G (i : Γ) := of (L i).2.2
  have h (i : I) : root (G (r i)) * (root (G (r i)))ᴴ = G (r i) :=
    root_cov (hx i _).nonneg
  unfold matched
  rw [block_law]
  apply congrArg (fun H : Matrix I I ℂ => (std _).map (Velocity.sample H))
  symm
  refine decode_eq (K := fun i => Fin (L i).1) r u
    (fun i l => (L i).2.1 l + shift d o x.1.1) (fun i => root (G i) * (root (G i))ᴴ)
    _ (fun i j b => ?_)
  rw [h]
  rfl

set_option maxHeartbeats 650000 in
/-- The graph theorem including the Gaussian perturbations. All earlier
observations and both scores remain visible when the velocities are added. -/
theorem velocities {d : ℝ≥0} (hd : 1 < (d:ℝ)) {v : Γ → ℂ} (hv : ∀ i, ‖v i‖ = 1)
    (distinct : ∀ r s, r ≠ s → v r ≠ v s ∧ v r ≠ conj (v s))
    (z : ℕ → Γ → ℂ) (hz : ∀ n r, ‖z n r‖ = 1)
    (lim : ∀ r, Tendsto (fun n => z n r) atTop (𝓝 (v r)))
    (real : ∀ r, (v r).im = 0 → ∀ n, (z n r).im = 0)
    (D : Disks) (a : J → Γ) (q : J → View) (ok : ∀ i, ViewFits (v (a i)) (q i))
    (r : I → Γ) (nr : ∀ i, (v (r i)).im ≠ 0) {u : I → ℂ → ℂ} (cu : ∀ i, Continuous (u i))
    (R : ℝ) (su : ∀ i w, u i w ≠ 0 → ‖w‖ ≤ R) (o : Bool) :
    TendstoInDistribution (fun n p =>
      ((fullGraph d z a q n p.1,graphCov d z r u o n p.1),EdgeSpeed.graph d z r u o n p.1 p.2))
      atTop (fun p => let C := covariance d r u R o p.1
                      ((fullLimit d a q p.1,C),Velocity.sample C p.2))
      (fun n => (graphLaw d n).prod (std (White Γ n))) ((experiment d v D).prod (std (I × Bool))) := by
  have s : ∀ i, Spatial (forms u i) (extendBy I (Fin.elim0 : Fin 0 → ℝ) R i) := by
    rintro (i|⟨i,l,t⟩)
    · exact i.elim0
    intro x y z h
    change EdgeSpeed.product (u i) (u l) t (x,y,z) ≠ 0 at h
    exact ⟨su i _ (fun e => h (by simp [EdgeSpeed.product,e])),
      su l _ (fun e => h (by simp [EdgeSpeed.product,e]))⟩
  have h := spatial hd hv distinct z hz lim real D a q ok (code r)
    (Sum.rec (fun i => i.elim0) (fun p => nr p.1)) (cont_forms cu) _ s (extendBy I Fin.elim0 o)
  have c : Continuous (decode (J := Fin 0) r) := by
    let e : Base (Fin 0) := 0
    exact (continuous_snd.comp (continuous_bundle (k := 0) (J := Fin 0) r)).comp
      (continuous_const (y := e) |>.prodMk continuous_id)
  have w := h.continuous_comp (continuous_fst.prodMk (c.comp continuous_snd))
  exact mixed_limit w (fun n => std (White Γ n)) (EdgeSpeed.graph d z r u o)
    (fun _ => .of_discrete) (graph_meas d z r u o)
    ((eventually_gt_atTop 0).mono fun _ hn =>
      graph_law hd z hz Fin.elim0 Fin.elim0 Fin.elim0 r u o hn)

end SparseEdge.Bulk.JointEdge
