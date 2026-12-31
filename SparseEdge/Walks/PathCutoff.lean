module

public import SparseEdge.Walks.PathAbsorption
public import SparseEdge.Rate.Jets

@[expose] public section


/-! # Smooth scalar cutoffs at the two radii -/
open MeasureTheory Finset Filter Topology
open scoped ContDiff
noncomputable section
namespace SparseEdge.Walks.PathPolynomial
open MicroLaw.Drift MicroLaw.Rate

def base (t : ℝ) := gate (5/4+t/2)
def ramp (t : ℝ) := t*base t
def window (L t : ℝ) := base (L⁻¹*t)
def clip (L t : ℝ) := t*window L t

lemma window_mem (L t : ℝ) : window L t ∈ Set.Icc (0:ℝ) 1 := ⟨gate.nonneg, gate.le_one⟩

lemma window_one {L : ℝ} (hL : 0 < L) (t : ℝ) (ht : |t| < 3*L/2) : window L t = 1 := by
  have a : |L⁻¹*t| ≤ 3/2 := by rw [abs_mul, abs_of_pos (by positivity), inv_mul_le_iff₀ hL]; linarith
  apply gate_one <;> linarith [abs_le.mp a]

lemma window_inner {L : ℝ} (hL : 0 < L) (t : ℝ) (ht : |t| ≤ L) : window L t = 1 :=
  window_one hL t (by linarith)

lemma window_out {L : ℝ} (hL : 0 < L) (t : ℝ) (ht : 2*L ≤ |t|) : window L t = 0 := by
  apply gate.zero_of_le_dist
  change 1 ≤ dist (5/4+L⁻¹*t/2) (5/4:ℝ)
  rw [Real.dist_eq, add_sub_cancel_left, abs_div, abs_mul, abs_of_pos (by positivity : 0 < L⁻¹),
    abs_of_pos (by norm_num : (0:ℝ) < 2), le_div_iff₀ (by norm_num), le_inv_mul_iff₀ hL]
  linarith

lemma window_near {L : ℝ} (hL : 0 < L) (t : ℝ) (ht : |t| ≤ L) :
    window L =ᶠ[𝓝 t] fun _ => (1:ℝ) := by
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds (show |t| < 3*L/2 by linarith))]
    with y hy using window_one hL y hy

lemma window_flat {L : ℝ} (hL : 0 < L) (t : ℝ) (ht : |t| ≤ L) :
    deriv (window L) t = 0 := (window_near hL t ht).deriv_eq.trans (deriv_const _ _)

lemma truncated_flat {L : ℝ} (hL : 0 < L) (t : ℝ) (ht : |t| ≤ 32*L) :
    deriv (truncated (window L)) t = 1 := by
  have h : truncated (window L) =ᶠ[𝓝 t] id := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds (show |t| < 48*L by linarith))] with y hy
    change |y| < 48*L at hy
    rw [truncated, window_one hL _ (by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 32)]; linarith), mul_one]; rfl
  exact h.deriv_eq.trans (deriv_id _)

private lemma jet_compact {f : ℝ → ℝ} (c : ContDiff ℝ 3 f) (s : HasCompactSupport f) :
    ∃ K : ℝ, Jet 3 K 1 f := by
  choose B b using fun i : Fin 4 => (c.continuous_iteratedFDeriv (m := i.val)
    (by exact_mod_cast Nat.lt_succ_iff.mp i.2)).bounded_above_of_compact_support (s.iteratedFDeriv i)
  refine ⟨∑ i, |B i|, c, fun k hk t => ?_⟩
  rw [one_pow, mul_one, ← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact (b ⟨k, by omega⟩ _).trans ((le_abs_self _).trans
    (single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _) (mem_univ _)))

lemma cutoff_jets : ∃ K : ℝ, 1 ≤ K ∧ Jet 3 K 1 base ∧ Jet 3 K 1 ramp := by
  have c : ContDiff ℝ 3 base := gate.contDiff.comp (by fun_prop)
  have s : HasCompactSupport base := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (-2:ℝ)) (b := 2)) fun y hy => ?_
    have : 2*1 ≤ |y| := by
      by_contra! h
      exact hy (by rw [Set.mem_Icc]; constructor <;> linarith [abs_le.mp (show |y| ≤ 2 by linarith)])
    simpa [window] using window_out one_pos y this
  obtain ⟨A,a⟩ := jet_compact c s
  obtain ⟨B,b⟩ := jet_compact (show ContDiff ℝ 3 ramp from contDiff_id.mul c) (show HasCompactSupport ((fun y : ℝ => y)*base) from s.mul_left)
  exact ⟨1+A+B, by linarith [a.nonneg,b.nonneg], a.mono zero_le_one (by linarith [b.nonneg]),
    b.mono zero_le_one (by linarith [a.nonneg])⟩

variable {K L : ℝ}

lemma relax {f : ℝ → ℝ} {s : ℝ} (h : Jet 3 K s f) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Jet 3 K 1 f := by
  have k := h.nonneg
  exact ⟨h.smooth, fun i hi y => (h.bound i hi y).trans (by
    rw [one_pow,mul_one]; exact mul_le_of_le_one_right k (pow_le_one₀ hs.1 hs.2))⟩

lemma window_jet (h : Jet 3 K 1 base) (hL : 1 ≤ L) : Jet 3 K L⁻¹ (window L) := by
  simpa only [sub_zero,window] using! h.affine (inv_nonneg.mpr (by linarith : 0 ≤ L)) 0

lemma clip_jet (h : Jet 3 K 1 ramp) (hL : 1 ≤ L) : Jet 3 (L*K) L⁻¹ (clip L) := by
  have p : 0 < L := by linarith
  have e : clip L = fun y => L*ramp (L⁻¹*(y-0)) := by
    funext y; simp only [clip, window, ramp, sub_zero]; field_simp
  rw [e]
  simpa [abs_of_pos p] using (h.affine (inv_nonneg.mpr p.le) 0).const_mul L

lemma truncated_jet (h : Jet 3 K 1 ramp) (hL : 1 ≤ L) :
    Jet 3 (32*L*K) (32*L)⁻¹ (truncated (window L)) := by
  have e : truncated (window L) = clip (32*L) := by
    funext y; simp only [clip, window, truncated]; congr 2; ring
  rw [e]
  exact clip_jet h (by linarith)

lemma window_slope (h : Jet 3 K 1 base) (hL : 1 ≤ L) (t : ℝ) :
    |deriv (window L) t| ≤ K*L⁻¹ := by simpa using (window_jet h hL).bound 1 (by decide) t

lemma truncated_slope (h : Jet 3 K 1 ramp) (hL : 1 ≤ L) (t : ℝ) :
    |deriv (truncated (window L)) t| ≤ K := by
  have p : 0 < L := by linarith
  have q := (truncated_jet h hL).bound 1 (by decide) t
  rw [iteratedDeriv_one, pow_one] at q
  exact q.trans_eq (by field_simp)

end SparseEdge.Walks.PathPolynomial
