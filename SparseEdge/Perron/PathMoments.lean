module

public import SparseEdge.Perron.PathSequence

@[expose] public section


/-! # All fixed mixed moments of the walk coordinates

In a product of 2k walks every source must start at least two walks.
This gives uniform integrability without identifying any leading diagrams.
The distributional input is the connected-triple estimate in PathCLT. -/
open MeasureTheory Filter Topology Finset
open scoped BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Perron.WalkLimit
open Walks Walks.PathCoupling SingularValues PathTransfer

variable {n k j : ℕ}
private abbrev Family (n k j : ℕ) := Fin (2*k) → Fin (j+2) → Fin n
private def verts (v : Family n k j) := univ.biUnion fun i => vertices (v i)
private def arcs (v : Family n k j) := univ.biUnion fun i => edges (v i)

private lemma sources (v : Family n k j)
    (h : ∀ e, (∑ i, uses (v i) e) ≠ 1) : #(verts v) ≤ #(arcs v)+k := by
  let S := verts v \ (arcs v).image Prod.snd
  have b (a) (ha : a ∈ S) : 2 ≤ ∑ i, if v i 0 = a then 1 else 0 := by
    obtain ⟨va,na⟩ := mem_sdiff.1 ha
    have start (i) (l : Fin (j+2)) (hl : v i l = a) : l = 0 := by
      cases l using Fin.cases with
      | zero => rfl
      | succ l =>
        exact (na (mem_image.2 ⟨edge (v i) l, mem_biUnion.2 ⟨i,mem_univ _,mem_image_of_mem _ (mem_univ l)⟩,hl⟩)).elim
    obtain ⟨i,-,hi⟩ := mem_biUnion.1 va
    obtain ⟨l,-,hl⟩ := mem_image.1 hi
    rw [start i l hl] at hl
    let e := edge (v i) 0
    have he : e.1 = a := hl
    have pos : 0 < ∑ r, uses (v r) e :=
      lt_of_lt_of_le (Nat.pos_of_ne_zero (fun z => uses_eq_zero.1 z (mem_image_of_mem _ (mem_univ 0))))
        (single_le_sum (f := fun r => uses (v r) e) (fun _ _ => Nat.zero_le _) (mem_univ i))
    refine le_trans (show 2 ≤ ∑ r, uses (v r) e by have := h e; omega) (sum_le_sum fun r _ => ?_)
    have t (l : Fin (j+1)) (el : edge (v r) l = e) : l = 0 ∧ v r 0 = a := by
      have t : v r l.castSucc = a := (congrArg Prod.fst el).trans he
      rw [start r _ t] at t
      exact ⟨Fin.castSucc_injective _ ((start r _ ((congrArg Prod.fst el).trans he)).trans Fin.castSucc_zero.symm),t⟩
    split_ifs with u
    · exact card_le_one.2 fun x hx y hy => (t x (mem_filter.1 hx).2).1.trans (t y (mem_filter.1 hy).2).1.symm
    · exact le_of_eq (uses_eq_zero.2 fun q => by obtain ⟨l,-,el⟩ := mem_image.1 q; exact u (t l el).2)
  have c := sum_le_sum b
  rw [sum_comm] at c
  simp only [sum_ite_eq, sum_const, smul_eq_mul] at c
  have u : ∑ i, (if v i 0 ∈ S then 1 else 0 : ℕ) ≤ 2*k := by
    simpa using sum_le_sum (s := univ) (fun i _ => show (if v i 0 ∈ S then 1 else 0 : ℕ) ≤ 1 by split <;> simp)
  have sub : verts v ⊆ S ∪ (arcs v).image Prod.snd := by
    unfold S; rw [sdiff_union_self_eq_union]; exact subset_union_left
  exact (card_le_card sub).trans ((card_union_le _ _).trans (by have := card_image_le (f := Prod.snd) (s := arcs v); omega))

private lemma vertex_sum (hn : 0 < n) (k j : ℕ) :
    ∑ v : Family n k j, (n:ℝ)⁻¹^#(verts v) ≤ ((2*k*(j+2):ℕ)+1:ℝ)^(2*k*(j+2)) := by
  let l := 2*k*(j+2)
  let e : Family n k j ≃ (Fin l → Fin n) :=
    (Equiv.curry _ _ _).symm.trans (finProdFinEquiv.arrowCongr (Equiv.refl _))
  have eq (v : Family n k j) : verts v = vertices (e v) := by
    ext a
    simp only [verts, vertices, mem_biUnion, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i,t,rfl⟩
      exact ⟨finProdFinEquiv (i,t), by simp [e]⟩
    · rintro ⟨t,rfl⟩
      exact ⟨(finProdFinEquiv.symm t : Fin (2*k) × Fin (j+2)).1,
        (finProdFinEquiv.symm t : Fin (2*k) × Fin (j+2)).2,rfl⟩
  have t := sum_vertices_le (n := n) (r := (n:ℝ)⁻¹) (by positivity)
    (by rw [mul_inv_cancel₀ (by positivity)]) (K := l) l ∅ (by simp)
  simp only [empty_union, card_empty, pow_zero, mul_one] at t
  exact (Fintype.sum_equiv e _ _ (fun v => by rw [eq])).trans_le t

private lemma term_bound (v : Family n k j) {C : ℝ} (hc : 1 ≤ C)
    (p : unitInterval) (hp : 2*(p:ℝ) ≤ C/n) (hn : 0 < n) :
    ∫ A, ∏ i, weight (Walks.centered p A) (v i) ∂bernoulliMatrix n p ≤
      C^(2*k*(j+1))*n^k*(n:ℝ)⁻¹^#(verts v) := by
  let m := fun e => ∑ i, uses (v i) e
  have z (e) : m e = 0 ↔ e ∉ arcs v := by
    simp only [m, sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _), uses_eq_zero, arcs, mem_biUnion, not_exists, not_and]
  have eq (A : Sample n) : (∏ i, weight (Walks.centered p A) (v i)) =
      ∏ e, Walks.centered p A e.1 e.2^m e := by
    simp only [weight_eq,m]
    rw [Finset.prod_comm]
    exact prod_congr rfl fun _ _ => prod_pow_eq_pow_sum _ _ _
  simp only [eq,mean_monomial]
  have c0 : 0 < C := by linarith
  by_cases h : ∀ e, m e ≠ 1
  · have b : #(arcs v) ≤ 2*k*(j+1) := by
      refine card_biUnion_le.trans ?_
      simpa using sum_le_sum (s := univ) (fun i _ => show #(edges (v i)) ≤ j+1 from card_image_le.trans (by simp))
    have b1 : (n:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
    refine (le_abs_self _).trans ?_
    rw [abs_prod, ← prod_subset (subset_univ (arcs v)) fun e _ he => by rw [(z e).2 he, entry_zero, abs_one]]
    calc _ ≤ ∏ _ ∈ arcs v, C*(n:ℝ)⁻¹ := prod_le_prod₀ (fun _ _ => abs_nonneg _) fun e he =>
            (entry_le p (mt (z e).1 (not_not.2 he))).trans (by rwa [← div_eq_mul_inv])
      _ = C^#(arcs v)*n^k*(n:ℝ)⁻¹^(#(arcs v)+k) := by rw [prod_const, mul_pow, pow_add, inv_pow]; field_simp; rw [← mul_pow, mul_one_div_cancel (by positivity), one_pow]
      _ ≤ _ := mul_le_mul (by gcongr) (pow_le_pow_of_le_one (by positivity) b1 (sources v h))
        (by positivity) (by positivity)
  · push Not at h
    obtain ⟨e,he⟩ := h
    rw [prod_eq_zero (mem_univ e) (by rw [he, entry_one])]
    positivity

theorem even_bound {C : ℝ} (hc : 1 ≤ C) (p : unitInterval) (hp : 2*(p:ℝ) ≤ C/n)
    (hn : 0 < n) (j k : ℕ) :
    ∫ A, total (Walks.centered p A^(j+1))^(2*k) ∂bernoulliMatrix n p ≤
      C^(2*k*(j+1))*n^k*((2*k*(j+2):ℕ)+1:ℝ)^(2*k*(j+2)) := by
  have c0 : 0 < C := by linarith
  have eq (A : Sample n) : total (Walks.centered p A^(j+1))^(2*k) =
      ∑ v : Family n k j, ∏ i, weight (Walks.centered p A) (v i) := by
    rw [← Fintype.prod_sum (fun (_ : Fin (2*k)) (w : Fin (j+2) → Fin n) => weight (Walks.centered p A) w)]
    simp [total_pow]
  simp only [eq,FiniteMean.sum]
  refine (sum_le_sum fun v _ => term_bound v hc p hp hn).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (vertex_sum hn k j) (by positivity)

variable {d : ℝ} {q : ℕ → unitInterval} {μ : ProbabilityMeasure WalkVector}

private def terms (d : ℝ) (p : unitInterval) (A : Sample n) (j : ℕ) :=
  √n*walkMean d p (j+1) A

private lemma coordinate (hd : 1 < d) (hq : Tendsto (fun n : ℕ => (n:ℝ)*q n) atTop (𝓝 d))
    (j k : ℕ) : ∃ B : ℝ, ∀ᶠ n in atTop,
      ∫ A, terms d (q n) A j^(2*k) ∂bernoulliMatrix n (q n) ≤ B := by
  let C := 2*(d+1)
  let K := ((2*k*(j+2):ℕ)+1:ℝ)^(2*k*(j+2))
  have d0 : 0 < d := by linarith
  refine ⟨C^(2*k*(j+1))*K/(d^(j+1))^(2*k),?_⟩
  filter_upwards [hq.eventually_le_const (lt_add_one d), eventually_gt_atTop 0] with n hn hn0
  have hp : 2*(q n:ℝ) ≤ C/n := by rw [le_div_iff₀ (by positivity : (0:ℝ) < n)]; unfold C; linarith
  have h := even_bound (show 1 ≤ C by unfold C; linarith) (q n) hp hn0 j k
  simp only [terms,walkMean,mul_pow,div_pow,integral_const_mul,integral_div]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h (by positivity)) (by positivity)).trans_eq ?_
  rw [pow_mul, Real.sq_sqrt (by positivity), pow_mul (n:ℝ) 2 k]
  unfold K
  field_simp
  ring

private lemma mixed (hd : 1 < d) (hq : Tendsto (fun n : ℕ => (n:ℝ)*q n) atTop (𝓝 d))
    (a : Fin k → ℕ) : ∃ B : ℝ, ∀ᶠ n in atTop,
      ∫ A, (∏ i, terms d (q n) A (a i))^2 ∂bernoulliMatrix n (q n) ≤ B := by
  choose B hB using fun i => coordinate hd hq (a i) k
  refine ⟨1+∑ i, B i, ?_⟩
  filter_upwards [eventually_all.2 hB] with n hn
  have b (x : Fin k → ℝ) : (∏ i, x i)^2 ≤ 1+∑ i, x i^(2*k) := by
    simp only [pow_mul, ← prod_pow]
    rcases isEmpty_or_nonempty (Fin k) with he|he
    · simp
    obtain ⟨i,hi,h⟩ := exists_max_image univ (fun r => x r ^ 2) univ_nonempty
    refine (prod_le_prod₀ (fun r _ => sq_nonneg _) h).trans ?_
    rw [prod_const,card_univ,Fintype.card_fin]
    exact (single_le_sum (f := fun r => (x r ^ 2)^k) (fun _ _ => by positivity) hi).trans (by linarith)
  refine (FiniteMean.mono (fun A => b (fun i => terms d (q n) A (a i)))).trans ?_
  rw [FiniteMean.add,FiniteMean.const,FiniteMean.sum]
  exact add_le_add le_rfl (sum_le_sum fun i _ => hn i)

set_option maxHeartbeats 600000 in
private lemma walk_law (h : WalkLimit d id μ)
    (hq : Tendsto (fun n : ℕ => (n:ℝ)*q n) atTop (𝓝 d))
    (nest : ∀ᶠ n in atTop, q n ≤ edgeProb d.toNNReal n) :
    Tendsto (distLaw (fun n => bernoulliMatrix n (q n)) (fun n => terms d (q n)))
      atTop (𝓝 (μ.map Prod.snd)) := by
  let p := fun n => edgeProb d.toNNReal n
  let P := fun n => joint n (p n) (q n)
  have hd : 0 < d := by linarith [h.degree]
  have orig : Tendsto (distLaw (graph d) (fun n A => fun j => coeff d (p n) j A))
      atTop (𝓝 (μ.map Prod.snd)) := by
    have t : Tendsto (distLaw (graph d) (walkVector d)) atTop (𝓝 μ) := h.conv
    exact transfer (push t continuous_snd) (tendsto_pi_nhds.2 fun j => simple_near_walk hd j)
  have first : Tendsto (distLaw P (fun n A => fun j => coeff d (p n) j A.1))
      atTop (𝓝 (μ.map Prod.snd)) := by
    refine orig.congr fun n => Subtype.ext ?_
    change (bernoulliMatrix n (p n)).map _ = (P n).map _
    rw [← fst_map _ (q n),Measure.map_map .of_discrete measurable_fst]
    rfl
  have second : Tendsto (distLaw (fun n => bernoulliMatrix n (q n))
      (fun n A => fun j => coeff d (q n) j A)) atTop (𝓝 (μ.map Prod.snd)) := by
    have t := transfer (Y := fun n A => fun j => coeff d (q n) j A.2) first
      (tendsto_pi_nhds.2 fun j => vanish (P := P) (f := fun w => coeff d (p w.1) j w.2.1 - coeff d (q w.1) j w.2.2) (coeff_limit hd (edgeProb_degree hd) hq nest j))
    refine t.congr fun n => Subtype.ext ?_
    change (P n).map _ = (bernoulliMatrix n (q n)).map _
    rw [← snd_map (p n) _,Measure.map_map .of_discrete measurable_snd]
    rfl
  refine transfer second (tendsto_pi_nhds.2 fun j => ?_)
  have r := (returning_vanish hd hq j).neg
  rw [neg_zero] at r
  refine r.congr fun w => ?_
  change _ = coeff d (q w.1) j w.2 - terms d (q w.1) w.2 j
  rw [terms,walkMean,total_split,Walks.PathCoupling.coeff,Walks.PathCoupling.scale]
  ring

private lemma approx {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ} {B t : ℝ} (ht : 0 < t) (hf : MemLp f 2 P) (b : ∫ x, f x^2 ∂P ≤ B) :
    dist (∫ x, f x ∂P) (∫ x, f x/(1+t*|f x|) ∂P) ≤ t*B := by
  have a := hf.integrable one_le_two
  have u (x) : 1 ≤ 1+t*|f x| := by have := abs_nonneg (f x); nlinarith
  have g : Integrable (fun x => f x/(1+t*|f x|)) P :=
    a.mono ((show Continuous (fun y : ℝ => y/(1+t*|y|)) from continuous_id.div
      (continuous_const.add (continuous_const.mul continuous_id.abs)) (fun x => by change 1+t*|x| ≠ 0; positivity)).comp_aestronglyMeasurable hf.aestronglyMeasurable)
      (by filter_upwards with x
          rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_of_pos (show 0 < 1+t*|f x| by positivity)]
          exact div_le_self (abs_nonneg _) (u x))
  rw [dist_eq_norm, ← integral_sub a g]
  refine (norm_integral_le_of_norm_le (hf.integrable_sq.const_mul t) (.of_forall fun x => ?_)).trans ?_
  · rw [Real.norm_eq_abs, show f x-f x/(1+t*|f x|) = f x*t*|f x|/(1+t*|f x|) by
        field_simp; ring, abs_div,abs_mul,abs_mul,abs_abs,abs_of_pos ht,abs_of_pos (show 0 < 1+t*|f x| by positivity)]
    refine (div_le_self (by positivity) (u x)).trans_eq ?_
    rw [mul_right_comm,← sq,sq_abs,mul_comm]
  · rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left b ht.le

/-- Joint moments at any fixed list of positive lengths (entry i means i+1).
The length list may be empty or repeat lengths. The edge probability may
be any eventual thinning with the same limiting mean degree. -/
theorem path_moments (h : WalkLimit d id μ)
    (hq : Tendsto (fun n : ℕ => (n:ℝ)*q n) atTop (𝓝 d))
    (nest : ∀ᶠ n in atTop, q n ≤ edgeProb d.toNNReal n) (a : Fin k → ℕ) :
    Integrable (fun x => ∏ i, X (a i) x) (μ : Measure WalkVector) ∧
    Tendsto (fun n => ∫ A, ∏ i, √n*walkMean d (q n) (a i+1) A ∂bernoulliMatrix n (q n))
      atTop (𝓝 (∫ x, ∏ i, X (a i) x ∂(μ : Measure WalkVector))) := by
  let f (x : ℕ → ℝ) := ∏ i, x (a i)
  have cf : Continuous f := by unfold f; fun_prop
  have c : Continuous (fun x : WalkVector => f x.2) := cf.comp continuous_snd
  have hd : 0 < d := by linarith [h.degree]
  obtain ⟨B,b⟩ := mixed h.degree (edgeProb_degree hd) a
  obtain ⟨D,u⟩ := mixed h.degree hq a
  have s := h.lower (f := fun x => (f x.2)^2) (c.pow 2) (fun _ => sq_nonneg _)
    (tendsto_const_nhds (x := B)) (by
      filter_upwards [b,tendsto_natCast_atTop_atTop.eventually_ge_atTop d] with n bn hn
      simpa only [terms,walkVector,walkTerm,edgeProb_eq hd hn,f,graph] using bn)
  have lp := (memLp_two_iff_integrable_sq c.aestronglyMeasurable).2 s.1
  refine ⟨lp.integrable one_le_two,Metric.tendsto_nhds.2 fun ε he => ?_⟩
  let t := ε/(3*(1+|B|+|D|))
  have ht : 0 < t := by unfold t; positivity
  let g : (ℕ → ℝ) →ᵇ ℝ := .ofNormedAddCommGroup (fun x => f x/(1+t*|f x|))
    (cf.div (continuous_const.add (continuous_const.mul cf.abs)) fun _ => by positivity)
    (1/t) (fun x => by
      rw [Real.norm_eq_abs,abs_div,abs_of_pos (show 0 < 1+t*|f x| by positivity),div_le_div_iff₀ (by positivity) ht]
      linarith)
  have w := weak_iff.1 (walk_law h hq nest) g
  rw [ProbabilityMeasure.toMeasure_map,integral_map measurable_snd.aemeasurable g.continuous.aestronglyMeasurable] at w
  filter_upwards [u,Metric.tendsto_nhds.1 w (ε/3) (by positivity)] with n un wn
  have i := approx ht lp s.2
  have j := approx ht (f := fun A => f (terms d (q n) A))
    ((memLp_two_iff_integrable_sq (measurable_of_finite _).aestronglyMeasurable).2 .of_finite) un
  rw [dist_comm] at i
  refine (dist_triangle4 _ _ _ _).trans_lt ((add_le_add (add_le_add j wn.le) i).trans_lt ?_)
  have eq : t*(3*(1+|B|+|D|)) = ε := div_mul_cancel₀ _ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left (le_abs_self B) ht.le, mul_le_mul_of_nonneg_left (le_abs_self D) ht.le]

end SparseEdge.Perron.WalkLimit

namespace SparseEdge.Perron.PathCoupling
open Walks Walks.PathCoupling SingularValues MicroLaw.Drift MicroLaw.Closing PathTransfer
variable {d : ℝ} {μ : ProbabilityMeasure WalkVector}

def pathVector (d : ℝ) (q : ℕ → unitInterval) (n : ℕ) (A : Sample n) : WalkVector :=
  (Z d (q n) A,fun j => coeff d (q n) j A)

/-- Under any thinning of order o(√n) the entire path record is close
to the unthinned one on the common uniforms. -/
private lemma vector_near (hd : 1 < d) {s : ℕ → ℝ}
    (hs : ∀ᶠ n in atTop, 0 ≤ s n) (slow : Tendsto (fun n : ℕ => s n/√n) atTop (𝓝 0)) :
    let p := fun n => edgeProb d.toNNReal n
    let q := fun n => tilt d (s n) n
    Tendsto (fun w : Pair => pathVector d p w.1 w.2.1-pathVector d q w.1 w.2.2)
      (inProbability (fun n => joint n (p n) (q n)) atTop) (𝓝 0) := by
  intro p q
  have d0 : 0 < d := by linarith
  have b := tendsto_natCast_atTop_atTop.eventually_ge_atTop d
  have nest : ∀ᶠ n in atTop, q n ≤ p n := by
    filter_upwards [hs,b] with n sn dn
    exact (show (q n:ℝ) ≤ p n from (tilt_le d0 dn sn).trans_eq (edgeProb_eq d0 dn).symm)
  refine Tendsto.prodMk_nhds ?_ (tendsto_pi_nhds.2 fun j => ?_)
  · apply vanish (f := fun w : Pair => Z d (p w.1) w.2.1-Z d (q w.1) w.2.2)
    have t := slow.const_mul (rate d)
    rw [mul_zero] at t
    refine squeeze_zero' (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_ t
    filter_upwards [hs,b] with n sn dn
    exact Z_rate hd dn sn
  · exact vanish (f := fun w : Pair => coeff d (p w.1) j w.2.1-coeff d (q w.1) j w.2.2)
      (coeff_limit d0 (edgeProb_degree d0) (tilt_degree d0 slow) nest j)

private lemma original_paths (h : WalkLimit d id μ) :
    Tendsto (distLaw (graph d) (pathVector d (fun n => edgeProb d.toNNReal n))) atTop (𝓝 μ) := by
  have t : Tendsto (distLaw (law d) (fun n A => vector d n A.2)) atTop (𝓝 μ) := by
    rw [project_snd]; exact retained_limit h
  rw [← project_fst]
  refine transfer t ?_
  have a := (vector_near (s := time) h.degree (.of_forall fun n => (time_pos n).le) time_slow).neg
  rw [neg_zero] at a
  refine a.congr fun w => ?_
  exact neg_sub _ _


/-- The full polynomial at one and all of its coefficients, jointly
for every nonnegative sequence s=o(√n), including s=0. -/
theorem paths_slow (h : WalkLimit d id μ) {s : ℕ → ℝ}
    (hs : ∀ᶠ n in atTop, 0 ≤ s n) (slow : Tendsto (fun n : ℕ => s n/√n) atTop (𝓝 0)) :
    Tendsto (distLaw (tiltedLaw d s) (pathVector d (fun n => tilt d (s n) n))) atTop (𝓝 μ) := by
  let p := fun n => edgeProb d.toNNReal n
  let q := fun n => tilt d (s n) n
  let P := fun n => joint n (p n) (q n)
  have u := original_paths h
  have v : Tendsto (distLaw P (fun n A => pathVector d p n A.1)) atTop (𝓝 μ) := by
    refine u.congr fun n => Subtype.ext ?_
    change (bernoulliMatrix n (p n)).map _ = (P n).map _
    rw [← fst_map _ (q n),Measure.map_map .of_discrete measurable_fst]
    rfl
  have a : Tendsto (distLaw P (fun n A => pathVector d q n A.2)) atTop (𝓝 μ) :=
    transfer v (vector_near (s := s) h.degree hs slow)
  refine a.congr fun n => Subtype.ext ?_
  change (P n).map _ = (bernoulliMatrix n (q n)).map _
  rw [← snd_map (p n) _,Measure.map_map .of_discrete measurable_snd]
  rfl

end SparseEdge.Perron.PathCoupling
