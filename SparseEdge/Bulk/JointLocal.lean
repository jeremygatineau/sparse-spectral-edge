module

public import SparseEdge.Bulk.JointVelocity

@[expose] public section


/-! # Gaussian velocities with an independent choice of origin for every test

Freeze the common displacement at its value on a limiting sample. The
pair tests then have deterministic spatial weights. An extra positive
pair test controls the error as the displacement changes. Open sets can
be checked by finite unions of these local tests.
-/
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

section Local
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    [IsProbabilityMeasure Q] {Z W E H : Type*} [TopologicalSpace Z] [SecondCountableTopology Z]
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [TopologicalSpace.PseudoMetrizableSpace E] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]

lemma local_law {X : ∀ n, Ω n → H} {Y : Ω' → H}
    (mx : ∀ n, Measurable (X n)) (my : Measurable Y) (B : Ω' → Z)
    (U : W → ∀ n, Ω n → E) (V : W → Z → E) (c : ∀ w, Continuous (V w))
    (fin : ∀ (k : ℕ) (a : Fin k → W), TendstoInDistribution
      (fun n x j => U (a j) n x) atTop (fun y j => V (a j) (B y)) P Q)
    (witness : ∀ y, ∃ w, ∀ s : ℕ → ℕ, Tendsto s atTop atTop → ∀ x : ∀ i, Ω (s i),
      Tendsto (fun i => U w (s i) (x i)) atTop (𝓝 (V w (B y))) →
      Tendsto (fun i => X (s i) (x i)) atTop (𝓝 (Y y))) :
    TendstoInDistribution X atTop Y P Q := by
  classical
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric E
  refine ⟨fun n => (mx n).aemeasurable,my.aemeasurable,tendsto_of_forall_isOpen_le_liminf' fun G hG => ?_⟩
  simp only [ProbabilityMeasure.coe_mk, Measure.map_apply my hG.measurableSet]
  by_cases e : (Y ⁻¹' G).Nonempty
  swap
  · simp [Set.not_nonempty_iff_eq_empty.mp e]
  let ι := ↥(Y ⁻¹' G)
  have : Nonempty ι := e.to_subtype
  have loc (y : ι) : ∃ (w : W) (D : Set E), IsOpen D ∧ V w (B y) ∈ D ∧
      ∀ᶠ n in atTop, ∀ x, U w n x ∈ D → X n x ∈ G := by
    obtain ⟨w,hw⟩ := witness y
    by_contra! no
    have b (k : ℕ) : ∃ n, k ≤ n ∧ ∃ x, dist (U w n x) (V w (B y)) < 1/((k:ℝ)+1) ∧ X n x ∉ G := by
      obtain ⟨n,hx,hn⟩ := ((no w _ isOpen_ball (mem_ball_self (by positivity :
        0 < 1/((k:ℝ)+1)))).and_eventually (eventually_ge_atTop k)).exists
      exact ⟨n,hn,hx⟩
    choose s hs x hx bad using b
    have u := hw s (tendsto_atTop_mono hs tendsto_id) x (tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun i => (hx i).le) tendsto_one_div_add_atTop_nhds_zero_nat))
    obtain ⟨i,hi⟩ := (u.eventually (hG.mem_nhds y.property)).exists
    exact bad i hi
  choose w D op hit good using loc
  let A (y : ι) := V (w y) ⁻¹' D y
  obtain ⟨a,ha⟩ := eq_open_union_nat A fun y => (op y).preimage (c _)
  have sub : Y ⁻¹' G ⊆ ⋃ j, B ⁻¹' A (a j) := by
    rw [← preimage_iUnion,ha]
    exact fun y h => mem_iUnion.mpr ⟨⟨y,h⟩, hit ⟨y,h⟩⟩
  refine (measure_mono sub).trans ?_
  rw [measure_iUnion_eq_iSup_accumulate]
  refine iSup_le fun m => ?_
  let t (j : Fin (m+1)) := a j
  let S := ⋃ j : Fin (m+1), (fun p : Fin (m+1) → E => p j) ⁻¹' D (t j)
  have o : IsOpen S := isOpen_iUnion fun j => (op _).preimage (continuous_apply j)
  have h := fin (m+1) (fun j => w (t j))
  have low := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.tendsto o
  simp only [ProbabilityMeasure.coe_mk] at low
  rw [Measure.map_apply_of_aemeasurable h.aemeasurable_limit o.measurableSet] at low
  refine le_trans (measure_mono ?_) (low.trans (liminf_le_liminf ?_))
  · intro y hy
    obtain ⟨j,hj,h⟩ := mem_iUnion₂.mp hy
    exact mem_iUnion.mpr ⟨⟨j,Nat.lt_succ_of_le hj⟩,h⟩
  filter_upwards [eventually_all.mpr fun j => good (t j)] with n hn
  rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) o.measurableSet,
    Measure.map_apply (mx n) hG.measurableSet]
  apply measure_mono
  intro x hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hx
  exact hn j x hj

end Local

namespace Moving
open EdgeSpeed
variable {I : Type*}

def move (o : Bool) (t : ℝ) : ℂ := if o then 0 else t

def weights (u : I → ℂ → ℂ) (o : I → Bool) (t : ℝ) (i : I) (x : ℂ) :=
  u i (x + move (o i) t)

lemma move_cont (o : Bool) : Continuous (move o) := by unfold move; split <;> fun_prop

lemma weights_cont {u : I → ℂ → ℂ} (c : ∀ i, Continuous (u i)) (o : I → Bool) (t : ℝ) (i : I) :
    Continuous (weights u o t i) := (c i).comp (continuous_id.add continuous_const)

lemma support {u : I → ℂ → ℂ} {R : ℝ} (s : ∀ i x, u i x ≠ 0 → ‖x‖ ≤ R)
    (o : I → Bool) (t : ℝ) (j : Codes I (Fin 0)) :
    Spatial (forms (weights u o t) j) (R+|t|) := by
  have one (i : I) (x : ℂ) (h : weights u o t i x ≠ 0) : ‖x‖ ≤ R+|t| := by
    have b : ‖move (o i) t‖ ≤ |t| := by unfold move; split <;> simp
    have := norm_sub_norm_le x (-move (o i) t)
    rw [norm_neg,sub_neg_eq_add] at this
    linarith [s i _ h]
  rcases j with j|⟨i,l,b⟩
  · exact j.elim0
  intro x y z h
  change EdgeSpeed.product (weights u o t i) (weights u o t l) b (x,y,z) ≠ 0 at h
  exact ⟨one i x (fun e => h (by simp [EdgeSpeed.product,e])),
    one l y (fun e => h (by simp [EdgeSpeed.product,e]))⟩

def radius (R t : ℝ) := R+|t|+2
def taper (S : ℝ) (x : ℂ) := max 0 (min 1 (S-‖x‖))
def major (S : ℝ) (p : PairParam) := taper S p.1 * taper S p.2.1 * ‖p.2.2‖

lemma major_cont (S : ℝ) : Continuous (major S) := by unfold major taper; fun_prop

lemma major_spatial (S : ℝ) : Spatial (major S) S := by
  have e (x : ℂ) (h : ¬ ‖x‖ ≤ S) : taper S x = 0 :=
    max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr (not_le.mp h).le))
  intro x y z h
  exact ⟨le_of_not_gt fun a => h (by simp [major,e _ a.not_ge]),
    le_of_not_gt fun a => h (by simp [major,e _ a.not_ge])⟩

set_option maxHeartbeats 450000 in
lemma uniform {u : I → ℂ → ℂ} (c : ∀ i, Continuous (u i)) {R : ℝ} (s : ∀ i x, u i x ≠ 0 → ‖x‖ ≤ R)
    (o : I → Bool) (t : ℝ) (j : Codes I (Fin 0)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ b in 𝓝 t, ∀ x : PairParam,
      |forms (weights u o b) j x - forms (weights u o t) j x| ≤ ε * major (radius R t) x := by
  rcases j with j|⟨i,l,k⟩
  · exact j.elim0
  let f (a : ℝ) (p : ℂ × ℂ) := weights u o a i p.1 * conj (weights u o a l p.2)
  let g (p : ℝ × ℂ × ℂ) := ‖f p.1 p.2 - f t p.2‖
  have cg : Continuous g := by
    have ci := c i
    have cl := c l
    have mi := move_cont (o i)
    have ml := move_cont (o l)
    unfold g f weights
    fun_prop
  let S := R+|t|+1
  obtain ⟨U,V,op,_,ht,hV,h⟩ := generalized_tube_lemma (isCompact_singleton (x := t))
    (isCompact_closedBall (0 : ℂ × ℂ) S) (isOpen_lt cg (continuous_const (y := ε)))
    (by rintro ⟨b,x⟩ ⟨hb,_⟩; change b = t at hb; simp [g,hb,he])
  filter_upwards [op.mem_nhds (ht (mem_singleton t)),
    (continuous_abs.tendsto t).eventually_le_const (show |t| < |t|+1 by linarith)] with b hb hb' p
  rcases p with ⟨x,y,z⟩
  by_cases inside : ‖x‖ ≤ S ∧ ‖y‖ ≤ S
  · have a : ‖f b (x,y) - f t (x,y)‖ < ε :=
      h (a := (b,x,y)) ⟨hb,hV (mem_closedBall_zero_iff.mpr (by rw [Prod.norm_def]; exact max_le inside.1 inside.2))⟩
    have one (w : ℂ) (hw : ‖w‖ ≤ S) : taper (radius R t) w = 1 := by
      have b : 1 ≤ radius R t-‖w‖ := by unfold radius; unfold S at hw; linarith
      rw [taper,min_eq_left b,max_eq_right zero_le_one]
    have le : ‖f b (x,y)*z - f t (x,y)*z‖ ≤ ε*‖z‖ := by
      rw [← sub_mul,norm_mul]; exact mul_le_mul_of_nonneg_right a.le (norm_nonneg _)
    simp only [major,one x inside.1,one y inside.2,one_mul]
    cases k
    · simpa only [Complex.sub_im] using! (Complex.abs_im_le_norm _).trans le
    · simpa only [Complex.sub_re] using! (Complex.abs_re_le_norm _).trans le
  have zero (a : ℝ) (ha : |a| ≤ |t|+1) :
      forms (weights u o a) (.inr (i,l,k)) (x,y,z) = 0 := by
    by_contra bad
    have e := support s o a (.inr (i,l,k)) x y z bad
    exact inside ⟨e.1.trans (by unfold S; linarith),e.2.trans (by unfold S; linarith)⟩
  rw [zero b hb',zero t (by linarith),sub_self,abs_zero]
  unfold major taper
  positivity

end Moving
end SparseEdge.Bulk.JointEdge
