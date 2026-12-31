module

public import SparseEdge.Entrance.Mixture
public import SparseEdge.Rate.Jets

@[expose] public section


/-! # The functional at dilated widths

A change of all widths by one factor t is a dilation of the matrix, that is, a change of the weights and of the time by
the factor 1/t² (`mean_scale`). In the limit L changes to the parameters p/t² and c/t⁴ (`limitA_scale`). So the constants
for fixed widths η give explicit powers of t for the widths tη. The derivatives of L in p and in c at the widths tη are
`slopeP` and `slopeC`. They are smooth in p, with bounds for all derivatives (`functional_jets`). -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ContDiff
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.MicroLaw.Rate
open Resolvent Added

variable {J : Type*} [Fintype J] [DecidableEq J] {N : Noise} {η : J → ℝ} {F : (J → ℝ) → ℝ}

/-- **Dilation of the widths.** -/
lemma mean_scale {n : Type*} [Fintype n] [DecidableEq n] (he : ∀ j, 0 < η j) {t : ℝ} (ht : 0 < t) (b : n → ℝ) (u : ℝ) :
    mean N (fun j => t*η j) F b u = mean N η F (fun i => b i/t^2) (u/t^2) := by
  have s (x : ℝ) : √(x/t^2) = √x/t := by rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq ht.le]
  have e (g) : model N b u g = (t:ℂ) • model N (fun i => b i/t^2) (u/t^2) g := by
    have a : (Matrix.diagonal fun i => ((u/√(b i) : ℝ) : ℂ)) =
        (t:ℂ) • Matrix.diagonal fun i => ((u/t^2/√(b i/t^2) : ℝ) : ℂ) := by
      rw [← Matrix.diagonal_smul]
      congr 1; funext i
      rw [Pi.smul_apply, smul_eq_mul, ← Complex.ofReal_mul, s]
      congr 1; field_simp
    have c : (√u : ℂ) = t*(√(u/t^2) : ℝ) := by rw [s, ← Complex.ofReal_mul]; congr 1; field_simp
    rw [model, model, smul_add, smul_smul, ← a, ← c]
  have r (g j) : reg (t*η j) (model N b u g) = reg (η j) (model N (fun i => b i/t^2) (u/t^2) g) := by
    rw [e]; exact (scale_res (he j) _ ht).2
  simp only [mean, r]

/-- The mean as a function of the multiset of weights. -/
lemma mval_scale (he : ∀ j, 0 < η j) (hF : Continuous F) {t : ℝ} (ht : 0 < t) (u : ℝ) (S : Multiset ℝ) :
    mval N (fun j => t*η j) F u S = mval N η F (u/t^2) (S.map (·/t^2)) := by
  classical
  refine (mean_scale he ht _ _).trans ((mval_map hF _ _).trans ?_)
  congr 1
  conv_rhs => rw [← Multiset.map_univ_coe S, Multiset.map_map]
  rfl

/-- **The limit at dilated widths.** -/
lemma limitA_scale (he : ∀ j, 0 < η j) (hF : ContDiff ℝ ∞ F) (hs : HasCompactSupport F) (N : Noise) {t : ℝ}
    (ht : 0 < t) (p : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    limitA N (fun j => t*η j) F p c = limitA N η F (p/t^2) (c/t^4) := by
  have he' j := mul_pos ht (he j)
  obtain ⟨_, -, h⟩ := (mval_fam he' hF hs N).near (means_base he' N)
  obtain ⟨E, E0, h'⟩ := (mval_fam he hF hs N).near (means_base he N)
  refine tendsto_nhds_unique (h p c hc).1 (tendsto_iff_norm_sub_tendsto_zero.2 ?_)
  have ct1 := ct_tendsto p hc
  have z := ((((quarter_tendsto.mul_const (1/t^4))).add ((((quarter_tendsto.const_add c).mul (cw_tendsto c)).mul_const
    (1/t^6)))).add ((tendsto_const_nhds.div_atTop ct1 (a := (1:ℝ))).mul_const (t^2))).const_mul E
  rw [show E*(0*(1/t^4)+(c+0)*0*(1/t^6)+0*t^2) = 0 by ring] at z
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ z
  filter_upwards [ct1.eventually_ge_atTop (t^2), ct1.eventually_gt_atTop 0] with k hk hk'
  obtain ⟨-, f1, f2, f3, f4⟩ := cl_facts (p := p) hc k
  have t2 : 0 < t^2 := by positivity
  have := (h' (p/t^2) (c/t^4) (by positivity)).2 ((cl c k).map (·/t^2)) (ct p c k/t^2) (fun x hx => by
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx; exact div_pos (f1 y hy) t2) ((one_le_div t2).2 hk)
  have s1 : ((cl c k).map (·/t^2)).sum = (cl c k).sum/t^2 := by
    simpa using Multiset.sum_map_div (cl c k) id (t^2)
  have s2 : Added.sq ((cl c k).map (·/t^2)) = Added.sq (cl c k)/t^4 := by
    simp only [Added.sq, Multiset.map_map, Function.comp_def, div_pow, ← pow_mul]; exact Multiset.sum_map_div _ _ _
  have s3 : cube ((cl c k).map (·/t^2)) = cube (cl c k)/t^6 := by
    simp only [cube, Multiset.map_map, Function.comp_def, div_pow, ← pow_mul]; exact Multiset.sum_map_div _ _ _
  rw [s1, s2, s3, f3, f4, ← sub_div, ← sub_div, ← sub_div, f2, sub_self, zero_div, abs_zero, add_sub_cancel_left,
    abs_of_pos (by positivity : 0 < 1/4^k/t^4), ← mval_scale he hF.continuous ht] at this
  exact this.trans_eq (by field_simp; ring)

/-- The derivative of L at the widths tη in p. -/
def slopeP (N : Noise) (η : J → ℝ) (F : (J → ℝ) → ℝ) (t c p : ℝ) : ℝ := 1/t^2*limitP N η F (1/t^2*p) (c/t^4)
/-- The derivative of L at the widths tη in c. -/
def slopeC (N : Noise) (η : J → ℝ) (F : (J → ℝ) → ℝ) (t c p : ℝ) : ℝ := 1/t^4*limitC N η F (1/t^2*p) (c/t^4)

lemma fam_iterate {f : Fn} (h : Fam (Means N η) f) (k : ℕ) : Fam (Means N η) ((cf 1)^[k] f) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.coeff 1

/-- The limits of the functions of the family have bounded derivatives in p. -/
lemma limit_jet (he : ∀ j, 0 < η j) {f : Fn} (h : Fam (Means N η) f) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ c, 0 ≤ c → Jet m K 1 fun p => lim f p c := by
  choose C C0 hC using fun k => (fam_iterate h k).lim_bound (means_base he N)
  refine ⟨∑ k ∈ range (m+1), C k, sum_nonneg fun k _ => C0 k, fun c hc => ?_⟩
  refine jet_of_chain (f := fun k p => lim ((cf 1)^[k] f) p c) (fun k p => ?_) (fun k p => hC k p c hc) m
  simp only [Function.iterate_succ_apply']
  exact (fam_iterate h k).lim_deriv (means_base he N) hc p

/-- **L and its first derivatives at the widths tη** have bounded derivatives in p, with a factor 1/t² for each
derivative in p and 1/t⁴ for the derivative in c. -/
theorem functional_jets (he : ∀ j, 0 < η j) (hF : ContDiff ℝ ∞ F) (hs : HasCompactSupport F) (N : Noise) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {t c : ℝ}, 0 < t → 0 ≤ c → ∀ o : ℝ,
      Jet m K (1/t^2) (fun u => limitA N (fun j => t*η j) F (u-o) c) ∧
      Jet m (1/t^2*K) (1/t^2) (fun u => slopeP N η F t c (u-o)) ∧
      Jet m (1/t^4*K) (1/t^2) (fun u => slopeC N η F t c (u-o)) := by
  have h := mval_fam he hF hs N
  obtain ⟨A, A0, hA⟩ := limit_jet he h m
  obtain ⟨B, B0, hB⟩ := limit_jet he (h.coeff 1) m
  obtain ⟨C, C0, hC⟩ := limit_jet he h.quadratic m
  refine ⟨A+B+C, by positivity, fun {t c} ht hc o => ?_⟩
  have s0 : 0 ≤ 1/t^2 := by positivity
  have c0 : 0 ≤ c/t^4 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have e u : limitA N (fun j => t*η j) F (u-o) c = limitA N η F (1/t^2*(u-o)) (c/t^4) := by
      rw [limitA_scale he hF hs N ht _ hc, div_eq_mul_one_div, mul_comm]
    simp only [e]
    exact ((hA _ c0).affine s0 o).mono s0 (by linarith)
  · have := (((hB _ c0).affine s0 o).mono s0 (by linarith : B ≤ A+B+C)).const_mul (1/t^2)
    rwa [abs_of_nonneg s0] at this
  · have := (((hC _ c0).affine s0 o).mono s0 (by linarith : C ≤ A+B+C)).const_mul (1/t^4)
    rwa [abs_of_nonneg (by positivity)] at this

end SparseEdge.MicroLaw.Rate
