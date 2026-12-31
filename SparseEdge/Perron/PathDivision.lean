module

public import SparseEdge.Perron.PathSequence

@[expose] public section


/-! # The centered resolvent on a disk

First approximate the quotient by a fixed walk polynomial using the
two Schwarz estimates for the determinant and adjugate. Remove the
returns at fixed order and sum the simple path tail on the larger disk.
There is no moment assumption on the inverse. -/
open MeasureTheory Filter Topology Finset
noncomputable section
namespace SparseEdge.Perron
open Walks SingularValues
variable {d r R : ℝ} {n k : ℕ}

def response (S : Matrix (Fin n) (Fin n) ℝ) (x : ℂ) :=
  (ctotal (1-x•cx S)⁻¹-n)/(√n:ℝ)

def pathPoly (d : ℝ) (A : Sample n) (k : ℕ) (x : ℂ) : ℂ :=
  ∑ j ∈ range k, x^(j+1)*(Walks.PathCoupling.coeff d (edgeProb d.toNNReal n) j A : ℂ)

private def budget (d R : ℝ) (A : Sample n) :=
  ∑ j ∈ range n, R^(j+1)*|Walks.PathCoupling.coeff d (edgeProb d.toNNReal n) j A|

private lemma budget_bound (hd : 1 < d) (hR : 0 < R) (hRd : R < √d) {η : ℝ} (hη : 0 < η) :
    ∃ B > 0, ∀ᶠ n : ℕ in atTop, (graph d n).real {A | B < budget d R A} ≤ η := by
  have d0 : 0 < d := by linarith
  let s := √(1/d)
  have sp : 0 < s := by unfold s; positivity
  have t : R*s < 1 := by
    simp only [s, Real.sqrt_div zero_le_one,Real.sqrt_one,mul_one_div]
    exact (div_lt_one (Real.sqrt_pos.2 d0)).2 hRd
  let C := ∑' j : ℕ, (R*s)^j
  have c : 0 ≤ C := tsum_nonneg fun _ => by positivity
  refine ⟨(C+1)/η, by positivity, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop d] with n hn
  let p := edgeProb d.toNNReal n
  have eq : (p:ℝ) = d/n := edgeProb_eq d0 hn
  have a (j : ℕ) : ∫ A : Sample n, |Walks.PathCoupling.coeff d p j A| ∂graph d n ≤ s^(j+1) := by
    refine mean_abs_le .of_discrete .of_finite (by positivity) ?_
    have ss : (s^(j+1))^2 = (1/d)^(j+1) := by
      rw [← pow_mul, mul_comm, pow_mul,Real.sq_sqrt (by positivity)]
    change (∫ A : Sample n, (Walks.PathCoupling.scale d n j*simpleTotal p (j+1) A)^2 ∂bernoulliMatrix n p) ≤ _
    simp only [mul_pow, integral_const_mul, ss, sq (simpleTotal _ _ _), simple_self]
    simpa only [mul_pow] using Walks.PathCoupling.term_bound d0 p eq.le j
  have b : ∫ A : Sample n, budget d R A ∂graph d n ≤ C := by
    simp only [budget,FiniteMean.sum,integral_const_mul]
    refine (sum_le_sum (fun j _ => (mul_le_mul_of_nonneg_left (a j)
      (show 0 ≤ R^(j+1) by positivity)).trans ?_)).trans
      ((summable_geometric_of_lt_one (show 0 ≤ R*s by positivity) t).sum_le_tsum _ (fun j _ => by positivity))
    rw [← mul_pow]
    exact pow_le_pow_of_le_one (by positivity) t.le j.le_succ
  refine le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_left
    (measureReal_mono (fun A h => show (C+1)/η ≤ budget d R A from le_of_lt h)) (show 0 ≤ (C+1)/η by positivity)).trans
    ((mul_meas_ge_le_integral_of_nonneg (.of_forall fun A => show 0 ≤ budget d R A by
      unfold budget; positivity) .of_finite ((C+1)/η)).trans (b.trans ?_))) (by positivity)
  rw [div_mul_cancel₀ _ hη.ne']; linarith

private lemma tail_budget (d : ℝ) (hr : 0 < r) (hR : r < R) (A : Sample n) (hk : k ≤ n)
    {x : ℂ} (hx : ‖x‖ ≤ r) :
    ‖pathPoly d A n x-pathPoly d A k x‖ ≤ (r/R)^(k+1)*budget d R A := by
  have R0 : 0 < R := hr.trans hR
  rw [pathPoly,pathPoly,← sum_range_add_sum_Ico _ hk,add_sub_cancel_left]
  unfold budget
  rw [mul_sum]
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans
    (sum_le_sum_of_subset_of_nonneg (fun j hj => mem_range.2 (mem_Ico.1 hj).2) (fun _ _ _ => by positivity)))
  intro j hj
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) hx _).trans ?_) (abs_nonneg _)
  have u := pow_le_pow_of_le_one (show 0 ≤ r/R by positivity) ((div_lt_one R0).2 hR).le
    (Nat.succ_le_succ (mem_Ico.1 hj).1)
  exact (div_le_iff₀ (by positivity)).mp (by rw [← div_pow]; exact u)

private def discrepancy (d r : ℝ) (k : ℕ) (w : Σ n, Sample n) :=
  ∑ j ∈ range k, r^(j+1)*|walkTerm d j w-Walks.PathCoupling.coeff d (edgeProb d.toNNReal w.1) j w.2|

private lemma truncation (hd : 0 < d) (r : ℝ) (k : ℕ) :
    Tendsto (discrepancy d r k) (sparse d) (𝓝 0) := by
  unfold discrepancy
  simpa only [abs_zero,mul_zero,sum_const_zero] using tendsto_finsetSum (range k)
    (fun j _ => (Walks.PathCoupling.simple_near_walk hd j).abs.const_mul (r^(j+1)))

private lemma trunc_bound (hd : 0 < d) (A : Sample n) {x : ℂ} (hx : ‖x‖ ≤ r) :
    ‖wpoly (scaledMatrix d (d/n) A) k x-pathPoly d A k x‖ ≤ discrepancy d r k ⟨n,A⟩ := by
  rw [wpoly,pathPoly,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [← mul_sub,norm_mul,norm_pow,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,wcoef_eq hd.ne']
  gcongr

private lemma quotient {B : ℝ} {K : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (h : Bounds S R B K k) (hn : 0 < n) (hr : 0 < r) (hR : r < R)
    (hK : (B*Real.exp B+1)*(r/R)^(K+1) ≤ 1/2) {x : ℂ} (hx : ‖x‖ ≤ r) :
    cdet S x ≠ 0 ∧ ‖response S x-wpoly S k x‖ ≤
      (B+B*B)*(r/R)^(k+1)/(Real.exp (-B)/2) := by
  have l := h.lower hr hR hK hx
  have u : cdet S x ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) l)
  have a : (1-x•cx S).adjugate = cdet S x•(1-x•cx S)⁻¹ := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', smul_smul, cdet,
      mul_inv_cancel₀ (show (1-x•cx S).det ≠ 0 from u), one_smul]
  have id : cdet S x*(response S x-wpoly S k x) =
      cwalk S x/(√n:ℝ)-cdet S x*wpoly S k x := by
    rw [response,cwalk,a,ctotal_smul]; ring
  refine ⟨u,(le_div_iff₀' (by positivity)).2 ?_⟩
  exact (mul_le_mul_of_nonneg_right l (norm_nonneg _)).trans (by
    rw [← norm_mul,id]; exact h.tail hn hr hR hx)

/-- The exceptional probability tends to zero for the entire closed disk
at once. Both invertibility and approximation hold on its complement. -/
theorem path_division (hd : 1 < d) (hr : 1 < r) (hrd : r < √d)
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => (graph d n).real {A | ¬∀ x : ℂ, ‖x‖ ≤ r →
      cdet (scaledMatrix d (d/n) A) x ≠ 0 ∧
      ‖response (scaledMatrix d (d/n) A) x-pathPoly d A n x‖ ≤ ε}) atTop (𝓝 0) := by
  obtain ⟨R,hR,hRd⟩ := exists_between hrd
  have d0 : 0 < d := by linarith
  have r0 : 0 < r := by linarith
  have R0 := r0.trans hR
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun _ => ha.trans_le measureReal_nonneg,fun η hη => ?_⟩
  have η0 : 0 < η/4 := by positivity
  obtain ⟨B,B1,likely⟩ := bounds_likely hd R0 hRd η0
  obtain ⟨C,C0,bd⟩ := budget_bound hd R0 hRd η0
  obtain ⟨K,hK⟩ := exists_order r0 hR B
  have pow := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg r0.le R0.le)
    ((div_lt_one R0).2 hR)).comp (tendsto_add_atTop_nat 1)
  have t : Tendsto (fun k : ℕ => (B+B*B)*(r/R)^(k+1)/(Real.exp (-B)/2)+(r/R)^(k+1)*C)
      atTop (𝓝 0) := by
    simpa using (((pow.const_mul (B+B*B)).div_const (Real.exp (-B)/2)).add (pow.mul_const C))
  obtain ⟨k,hk⟩ := (t.eventually_le_const (half_pos he)).exists
  have mid := eventually_inProbability.1 ((truncation d0 r k).eventually_lt_const (half_pos he))
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop k,likely K k,bd,mid.eventually_le_const η0]
    with n hn kn h1 h2 h3
  let U := {A : Sample n | ¬Bounds (scaledMatrix d (d/n) A) R B K k}
  let V := {A : Sample n | C < budget d R A}
  let W := {A : Sample n | ¬discrepancy d r k ⟨n,A⟩ < ε/2}
  have u : (graph d n).real U ≤ η/4 := h1
  have v : (graph d n).real V ≤ η/4 := h2
  have w : (graph d n).real W ≤ η/4 := h3
  refine lt_of_le_of_lt (measureReal_mono (s₂ := U ∪ V ∪ W) ?_) ((measureReal_union_le _ _).trans_lt ?_)
  · intro A hA
    by_contra bad
    simp only [U,V,W,Set.mem_union,Set.mem_ofPred_eq,not_or,not_not,not_lt] at bad
    apply hA
    intro x hx
    obtain ⟨ne,l⟩ := quotient bad.1.1 hn r0 hR hK hx
    have z := (tail_budget d r0 hR A kn hx).trans (mul_le_mul_of_nonneg_left bad.1.2 (by positivity))
    rw [norm_sub_rev] at z
    have a := (trunc_bound (k := k) d0 A hx).trans (lt_of_not_ge bad.2).le
    refine ⟨ne, (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add l ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add a z))).trans ?_)⟩
    linarith
  · linarith [measureReal_union_le (μ := graph d n) U V]

end SparseEdge.Perron
