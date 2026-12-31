module

public import SparseEdge.Limit.WindowRead
public import SparseEdge.Limit.ReadTests
public import SparseEdge.Limit.WindowBounds
public import SparseEdge.Limit.TraceMove
public import SparseEdge.Tools.InProbability

@[expose] public section


/-! # Reading a count at a random offset

The modulus is needed only near the observation itself. Its centre may
depend on the whole matrix. A zero gap and one potential integral give
the modulus simultaneously for all positive widths. -/
open MeasureTheory Filter Topology Metric Set
open scoped Matrix.Norms.Frobenius
noncomputable section
namespace SparseEdge.Limit.ScoreCount
open Eigen WindowPencil Nearby Resolvent

variable {Γ : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {U : ∀ n, Ω n → Record Γ (Fin 2)} {i : Γ} {z : ℂ}

def center (z : ℂ) (p : ℝ) := z * (p:ℂ) / 2
def probe (i : Γ) (z : ℂ) (b : ℝ) (x : Record Γ (Fin 2)) :=
  (x.2 i).count (center z (x.1 0)) b

def Safe (i : Γ) (z : ℂ) (r C : ℝ) : Set (Record Γ (Fin 2)) :=
  {x | ‖center z (x.1 0)‖ ≤ C ∧ ∀ w : ℂ, ‖w - center z (x.1 0)‖ ≤ r → ∀ b > 0,
      |(x.2 i).count w b - probe i z b x| ≤ b^2*C*‖w - center z (x.1 0)‖}

def Stable (P : ∀ n, Measure (Ω n)) (U : ∀ n, Ω n → Record Γ (Fin 2)) (i : Γ) (z : ℂ) :=
  ∀ ε > 0, ∃ r C, 0 < r ∧ 0 < C ∧ ∀ᶠ n in atTop, (P n).real {ω | U n ω ∉ Safe i z r C} ≤ ε

theorem stable {d : ℕ → ℕ} {Q : ∀ n, Γ → Ω n → Matrix (Fin (d n)) (Fin (d n)) ℂ}
    {l a : ℕ → Γ → ℂ} {H : ∀ n, Ω n → ℝ} {W : ∀ n, Γ → Ω n → ℝ}
    {v : Γ → ℂ} {t : ℕ → ℂ} {X : ∀ n, Ω n → Fin 2 → ℝ}
    (h : SplitInput P Q l H W v t a) (hz : ‖z‖ = 1)
    (tight : BoundedInLaw P (fun n ω => X n ω 0))
    (gap : ∀ ε > 0, ∃ r > 0, ∀ᶠ n in atTop, (P n).real {ω |
      ∃ w ∈ pencilZeros (Q n i ω) (l n i), ‖w-center z (X n ω 0)‖ < 3*r} ≤ ε) :
    Stable P (Probe.record Q l X) i z := by
  intro ε he
  obtain ⟨r,hr,g⟩ := gap (ε/3) (by positivity)
  obtain ⟨L,tL⟩ := tight (ε/3) (by positivity)
  let R := L+2*r+r
  obtain ⟨b,cost,b0,b1⟩ := ((h.soft i R 1 one_pos (ε/3) (by positivity)).and
    ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ))).and
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1))))).exists
  have bp : 0 < b := b0
  let B := Real.exp (Real.exp 4/r^2*(1/b^2)/kerMass)
  let C := max L ((B+B)*(B/r))
  have B0 : 0 < B := Real.exp_pos _
  refine ⟨r,C,hr,lt_max_of_lt_right (by positivity),?_⟩
  filter_upwards [g,tL,cost,h.slope] with n gn tn cn hn
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add gn ((measureReal_union_le _ _).trans (add_le_add tn cn))).trans (by linarith)))
  intro ω bad
  by_contra no
  obtain ⟨far,low,sm⟩ := show _ ∧ ¬ _ ∧ ¬ _ from ⟨(not_or.mp no).1,not_or.mp (not_or.mp no).2⟩
  let u := center z (X n ω 0)
  have hu : ‖u‖ ≤ L := by
    simp only [u,center,norm_div,norm_mul,hz,one_mul,Complex.norm_real,Real.norm_eq_abs,
      Complex.norm_ofNat]
    exact (div_le_self (abs_nonneg _) (by norm_num)).trans (not_lt.mp low)
  have mass : (WindowPencil.mk _ (Q n i ω) (l n i)).potential R ≤ 1/b^2 :=
    (le_div_iff₀' (by positivity : 0 < b^2)).mpr
      ((potential_le _ (hn i) bp b1.le).trans (not_lt.mp sm))
  have inv := inverse_disk (Q := Q n i ω) (hn i) hr (add_le_add_left hu (2*r))
    (fun w hw => le_of_not_gt fun a => far ⟨w,hw,a⟩) mass
  apply bad
  refine ⟨hu.trans (le_max_left _ _),fun w hw κ hk => ?_⟩
  obtain ⟨dw,bw⟩ := inv w (mem_closedBall_iff_norm.mpr (hw.trans (by linarith)))
  obtain ⟨du,bu⟩ := inv u (mem_closedBall_self (by positivity))
  refine (reg_move hk dw du).trans ?_
  rw [mul_assoc (κ^2)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  refine (mul_le_mul (add_le_add bw bu) (inverse_move hr inv hw) (norm_nonneg _) (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

lemma safe_mono {r C s D : ℝ} (a : s ≤ r) (b : C ≤ D) :
    Safe i z r C ⊆ Safe i z s D := by
  intro x hx
  exact ⟨hx.1.trans b,fun w hw t ht => (hx.2 w (hw.trans a) t ht).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b (sq_nonneg _)) (norm_nonneg _))⟩

variable {Ω' : ℕ → Type*} [∀ n, MeasurableSpace (Ω' n)]
  {P' : ∀ n, Measure (Ω' n)} [∀ n, IsProbabilityMeasure (P' n)]
  {V : ∀ n, Ω' n → Record Γ (Fin 2)} {b : ℝ}

theorem readable (h : Stable P U i z) (h' : Stable P' V i z) (hb : 0 < b) :
    Readable P P' U V (probe i z b) := by
  intro ε he
  obtain ⟨r,C,hr,hC,g⟩ := h ε he
  obtain ⟨s,D,hs,hD,g'⟩ := h' ε he
  let M := max C D
  let δ := min r s
  let p : ℕ → Probe Γ (Fin 2) := fun n => Nat.casesOn n (.aux 0)
    (fun j => .reg i (offsets j) b hb)
  refine ⟨p,Safe i z δ M,?_,?_⟩
  · intro x y gx gy obs
    have t : Tendsto (fun n => center z ((x n).1 0)-center z ((y n).1 0)) atTop (𝓝 0) := by
      simpa only [center,Complex.ofReal_zero,mul_zero,zero_div,Complex.ofReal_sub,mul_sub,sub_div]
        using! (((show Tendsto (fun n => (x n).1 0-(y n).1 0) atTop (𝓝 0) from obs 0).ofReal).const_mul z).div_const 2
    refine tendsto_of_subseq_tendsto fun a ha => ?_
    obtain ⟨u,_,c,hc,lim⟩ := (isCompact_closedBall (0:ℂ) M).tendsto_subseq
      (x := fun n => center z ((x (a n)).1 0)) fun n => mem_closedBall_zero_iff.mpr (gx _).1
    have ta := ha.comp hc.tendsto_atTop
    have lim' : Tendsto (fun n => center z ((y (a (c n))).1 0)) atTop (𝓝 u) := by
      simpa [Function.comp_def] using lim.sub (t.comp ta)
    refine ⟨c,Metric.tendsto_nhds.mpr fun η e => ?_⟩
    have m : 0 < M := lt_max_of_lt_left hC
    have d : 0 < δ := lt_min hr hs
    let q := min δ (η/(3*(b^2*M)))
    have q0 : 0 < q := by unfold q; positivity
    obtain ⟨j,hj⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt u q0
    rw [dist_comm,dist_eq_norm] at hj
    have near (w) (gw : w ∈ Safe i z δ M) (hw : ‖offsets j - center z (w.1 0)‖ < q) :
        |(w.2 i).count (offsets j) b - probe i z b w| < η/3 := by
      refine (gw.2 _ (hw.le.trans (min_le_left _ _)) _ hb).trans_lt ?_
      have l := (lt_div_iff₀ (by positivity : 0 < 3*(b^2*M))).mp (hw.trans_le (min_le_right _ _))
      linarith
    filter_upwards [(lim.const_sub (offsets j)).norm.eventually_lt_const hj,
      (lim'.const_sub (offsets j)).norm.eventually_lt_const hj,
      (obs (j+1) |>.comp ta).abs.eventually_lt_const (show |(0:ℝ)| < η/3 by simpa using (by positivity : 0 < η/3))]
      with n h₁ h₂ h₃
    change |((x (a (c n))).2 i).count (offsets j) b - ((y (a (c n))).2 i).count (offsets j) b| < η/3 at h₃
    simp only [Real.dist_eq,sub_zero]
    have e₁ := abs_lt.mp (near _ (gx _) h₁)
    have e₂ := abs_lt.mp (near _ (gy _) h₂)
    rw [abs_lt] at h₃ ⊢
    constructor <;> linarith
  filter_upwards [g,g'] with n a b
  refine ⟨(measureReal_mono ?_).trans a,(measureReal_mono ?_).trans b⟩
  · exact fun _ hn h => hn (safe_mono (min_le_left _ _) (le_max_left _ _) h)
  · exact fun _ hn h => hn (safe_mono (min_le_right _ _) (le_max_right _ _) h)

theorem move (h : Stable P U i z) (hb : 0 < b) {w : ∀ n, Ω n → ℂ}
    (lim : Tendsto (fun x : Σ n, Ω n => w x.1 x.2 - center z ((U x.1 x.2).1 0))
      (inProbability P atTop) (𝓝 0)) :
    Tendsto (fun x : Σ n, Ω n => ((U x.1 x.2).2 i).count (w x.1 x.2) b - probe i z b (U x.1 x.2))
      (inProbability P atTop) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => eventually_inProbability.mpr ?_
  refine Metric.tendsto_nhds.mpr fun η e => ?_
  obtain ⟨r,C,hr,hC,g⟩ := h _ (half_pos e)
  have t := eventually_inProbability.mp (lim.norm.eventually_lt_const
    (show ‖(0:ℂ)‖ < min r (ε/(b^2*C)) by rw [norm_zero]; positivity))
  filter_upwards [g,t.eventually_lt_const (half_pos e)] with n hn tn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  refine (measureReal_mono ?_).trans_lt ((measureReal_union_le _ _).trans_lt
    ((add_lt_add_of_le_of_lt hn tn).trans_eq (add_halves η)))
  intro ω bad
  by_contra no
  obtain ⟨a,c⟩ := not_or.mp no
  have v := lt_min_iff.mp (not_not.mp c)
  apply bad
  rw [Real.dist_eq,sub_zero]
  exact ((not_not.mp a).2 _ v.1.le _ hb).trans_lt ((lt_div_iff₀' (by positivity)).mp v.2)

end SparseEdge.Limit.ScoreCount
