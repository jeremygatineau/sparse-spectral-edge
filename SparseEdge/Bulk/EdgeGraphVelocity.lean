module

public import SparseEdge.Bulk.EdgeVelocityRead
public import SparseEdge.Eigen.VelocityMix

@[expose] public section


/-! # Graph velocities jointly with both centerings and the two scores

Spatial weights can isolate every member of a simple list. Their linear
statistics use the same perturbation throughout each window. The limit
uses one random continuity disk per window large enough for all the
weights, with one row of the Gaussian draw per occurrence. -/
open Matrix MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped NNReal ComplexConjugate MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
namespace SparseEdge.Bulk.EdgeSpeed
open Eigen Assembly Limit Limit.WindowPencil MicroLaw MicroLaw.Closing EdgeCompare
  EdgeIndependent EdgeMarks EdgeMixed Eigen.Velocity
open scoped EdgePositive

variable {Γ I J : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype I] [DecidableEq I]
  [Fintype J] {d : ℝ≥0} {k : ℕ}

abbrev Experiment (Γ : Type*) := (Score × (Γ → Configuration)) × (Γ → Lists)

def bundle (r : I → Γ) (x : Data (Fin k) (Codes I J)) : Data (Fin k) J × Matrix I I ℂ :=
  ((x.1,fun j => x.2 (.inl j)),decode r x.2)

omit [Fintype Γ] [Fintype I] [Fintype J] [DecidableEq I] in
lemma continuous_bundle (r : I → Γ) :
    Continuous (bundle (k := k) (J := J) r) := by
  refine Continuous.prodMk (by fun_prop) (Continuous.matrixOf (continuous_pi fun i =>
    continuous_pi fun j => ?_))
  by_cases e : r i = r j
  · simp only [ite_eq_left e]
    have mk (a b : ℝ) : (⟨a,b⟩ : ℂ) = a + b * Complex.I := by apply Complex.ext <;> simp
    simp_rw [mk]
    fun_prop
  simp only [ite_eq_right e]
  exact continuous_const

def lawData (d : ℝ) (a : Fin k → Γ) (g : Fin k → ℂ → ℝ) (b : Fin k → Bool)
    (j : J → Γ) (f : J → TestFn) (S : J → ℝ) (o : J → Bool)
    (r : I → Γ) (u : I → ℂ → ℂ) (R : ℝ) (own : Bool) (x : Experiment Γ) :=
  bundle r (result d a g b (atWindow j r) (aug f u) (extendBy I S R) (extendBy I o own) x)

def graphData (d : ℝ≥0) (z : ℕ → Γ → ℂ)
    (a : Fin k → Γ) (g : Fin k → ℂ → ℝ) (b : Fin k → Bool)
    (j : J → Γ) (f : J → TestFn) (o : J → Bool)
    (r : I → Γ) (u : I → ℂ → ℂ) (own : Bool) (n : ℕ) (A : Sample n) :=
  bundle r (graphBase d z a g b n A,
    graphValues d z (atWindow j r) (aug f u) (extendBy I o own) n A)

/-- Select a continuity disk *after* the score is known. Its radius exceeds
R plus the translation, even for an arbitrarily large displacement. -/
def selected (d R : ℝ) (own : Bool) (x : Experiment Γ) (a : Γ) :=
  x.2 a (index R (shift d own x.1.1.1))

def matched (d : ℝ) (r : I → Γ) (u : I → ℂ → ℂ) (R : ℝ) (own : Bool) (x : Experiment Γ) :=
  let L := selected d R own x
  blockDraw (K := fun a => Fin (L a).1) (J := fun a => Fin (L a).1) r
    (fun i k => u i ((L (r i)).2.1 k + shift d own x.1.1.1))
    (fun a => root (of (L a).2.2))

omit [Fintype J] in
/-- The conditional draw in the limit has exactly the law obtained by
attaching a velocity to each point of the selected random lists. -/
theorem matched_law (d : ℝ) (v : Γ → ℂ) (D : Disks)
    (a : Fin k → Γ) (g : Fin k → ℂ → ℝ) (b : Fin k → Bool)
    (j : J → Γ) (f : J → TestFn) (S : J → ℝ) (o : J → Bool)
    (r : I → Γ) (u : I → ℂ → ℂ) (R : ℝ) (own : Bool) :
    ∀ᵐ x ∂mixed d v D, (std _).map (matched d r u R own x) =
      (std _).map (Velocity.sample (lawData d a g b j f S o r u R own x).2) := by
  have p : ∀ᵐ x ∂mixed d v D, ∀ i : Γ, ∀ l, (of (x.2 i l).2.2).PosSemidef := by
    refine ae_all_iff.mpr fun i => ?_
    exact Measure.quasiMeasurePreserving_snd.ae
      ((Measure.quasiMeasurePreserving_eval (μ := fun _ : Γ => (circularLaw D : Measure Lists)) i).ae
        (semidefinite D))
  filter_upwards [p] with x hx
  let L := selected d R own x
  let G (i : Γ) := of (L i).2.2
  have h (i : Γ) : root (G i) * (root (G i))ᴴ = G i :=
    root_cov (hx i _).nonneg
  unfold matched
  rw [block_law]
  apply congrArg (fun H : Matrix I I ℂ => (std _).map (Velocity.sample H))
  change blockCov r _ (fun i => root (G i) * (root (G i))ᴴ) = _
  simp only [h]
  symm
  exact decode_eq (K := fun i => Fin (L i).1) r u
    (fun i l => (L i).2.1 l + shift d own x.1.1.1) G _ (fun _ _ _ => rfl)

/-- On every finite simple list these statistics determine all the attached
velocities, including points arbitrarily close to the disk boundary. -/
theorem recover {m : ℕ} {p : Fin m → ℂ} {R : ℝ} (hp : Function.Injective p)
    (inside : ∀ i, ‖p i‖ < R) {V W : Fin m → ℂ}
    (h : ∀ u : ℂ → ℂ, Continuous u → (∀ z, u z ≠ 0 → ‖z‖ ≤ R) →
      ∑ i, u (p i) * V i = ∑ i, u (p i) * W i) : V = W := by
  funext i
  let K := p '' ({i}ᶜ : Set (Fin m))
  have o : IsOpen (ball 0 R ∩ Kᶜ) := isOpen_ball.inter
    ((Set.toFinite _).image p).isClosed.isOpen_compl
  have mem : p i ∈ ball 0 R ∩ Kᶜ :=
    ⟨mem_ball_zero_iff.mpr (inside i),fun ⟨j,hj,e⟩ => hj (hp e)⟩
  obtain ⟨δ,d,sub⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds mem)
  let χ : ContDiffBump (p i) := ⟨δ/2,δ,half_pos d,half_lt_self d⟩
  have small (z) (hz : χ z ≠ 0) := sub (mem_ball.mpr (lt_of_not_ge fun b => hz (χ.zero_of_le_dist b)))
  have read (U : Fin m → ℂ) : ∑ j, (χ (p j) : ℂ) * U j = U i := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),χ.one_of_mem_closedBall
      (mem_closedBall_self (half_pos d).le),Complex.ofReal_one,one_mul]
    intro j _ ne
    have e : χ (p j) = 0 := by_contra fun hn => (small _ hn).2 ⟨j,ne,rfl⟩
    rw [e,Complex.ofReal_zero,zero_mul]
  exact (read V).symm.trans ((h (fun z => χ z) (Complex.continuous_ofReal.comp χ.continuous)
    (fun z hz => (mem_ball_zero_iff.mp (small z (by simpa using hz)).1).le)).trans (read W))

theorem translate {z : ℂ} (hz : ‖z‖ = 1) {n : ℕ} (A : Sample n) (x : ℂ) :
    position d z false A x = position d z true A x + (Own.ownShift d A : ℂ) := by
  rw [← graph_position d hz,← graph_position d hz]
  simp

set_option maxHeartbeats 800000 in
theorem graph_velocity [Nonempty Γ] (hd : 1 < (d:ℝ))
    {v : Γ → ℂ} (hv : ∀ i, ‖v i‖ = 1)
    (distinct : ∀ r s, r ≠ s → v r ≠ v s ∧ v r ≠ conj (v s))
    (z : ℕ → Γ → ℂ) (hz : ∀ n r, ‖z n r‖ = 1)
    (lim : ∀ r, Tendsto (fun n => z n r) atTop (𝓝 (v r)))
    (real : ∀ r, (v r).im = 0 → ∀ n, (z n r).im = 0)
    (a : Fin k → Γ) (ha : ∀ j, (v (a j)).im = 0)
    {g : Fin k → ℂ → ℝ} (tg : ∀ j, Test (g j)) (b : Fin k → Bool)
    (D : Disks) (j : J → Γ) (nj : ∀ i, (v (j i)).im ≠ 0)
    {f : J → TestFn} (cf : ∀ i, Continuous (f i))
    (S : J → ℝ) (out : ∀ i, Spatial (f i) (S i)) (o : J → Bool)
    (r : I → Γ) (nr : ∀ i, (v (r i)).im ≠ 0)
    {u : I → ℂ → ℂ} (cu : ∀ i, Continuous (u i))
    (R : ℝ) (su : ∀ i w, u i w ≠ 0 → ‖w‖ ≤ R) (own : Bool) :
    TendstoInDistribution
      (fun n p => (graphData d z a g b j f o r u own n p.1,graph d z r u own n p.1 p.2))
      atTop (fun p => let y := lawData d a g b j f S o r u R own p.1
                      (y,Velocity.sample y.2 p.2))
      (fun n => (graphLaw d n).prod (std (White Γ n))) ((mixed d v D).prod (std (I × Bool))) := by
  have c : ∀ i, Continuous (aug f u i) := by
    rintro (i|⟨i,l,t⟩)
    · exact cf i
    change Continuous (product (u i) (u l) t)
    unfold product
    have ci := cu i
    have cl := cu l
    clear cf
    cases t <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop
  have s : ∀ i, Spatial (aug f u i) (extendBy I S R i) := by
    rintro (i|⟨i,l,t⟩)
    · exact out i
    intro x y z h
    change product (u i) (u l) t (x,y,z) ≠ 0 at h
    exact ⟨su i _ (fun e => h (by simp [product,e])),su l _ (fun e => h (by simp [product,e]))⟩
  have h := spatial_pairs hd hv distinct z hz lim real a ha tg b D (atWindow j r)
    (Sum.rec nj (fun p => nr p.1)) c (extendBy I S R) s (extendBy I o own)
  have w := h.continuous_comp (continuous_bundle (k := k) (J := J) r)
  exact mixed_limit w (fun n => std (White Γ n)) (graph d z r u own)
    (fun _ => .of_discrete) (graph_meas d z r u own)
    ((eventually_gt_atTop 0).mono fun _ hn => graph_law hd z hz j f o r u own hn)

end SparseEdge.Bulk.EdgeSpeed
