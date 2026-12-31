module

public import SparseEdge.Noise.FlowTotal

@[expose] public section


/-! # Conditional interpolation for a retained graph

Fill each vacant bit independently. In differentiating this kernel we keep the
retained bit, so the correction to the ordinary generator depends only on that
bit. Its mean absolute coefficient is twice the retention probability. -/

open MeasureTheory ProbabilityTheory Finset Function
noncomputable section
namespace SparseEdge.MicroLaw.Replace
open Loss (wsum wsum_prod bitWeight)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The conditional law at density p given the retained bits A of density r. -/
def filling (r p : ℝ) (A : ι → Bool) (f : (ι → Bool) → ℝ) : ℝ :=
  avg ((p-r)/(1-r)) fun B => f fun k => A k || B k

lemma filling_self (r : ℝ) (A : ι → Bool) (f : (ι → Bool) → ℝ) : filling r r A f = f A := by
  simp only [filling, sub_self, zero_div, avg, wsum]
  rw [sum_eq_single (fun _ => false)]
  · simp [bitWeight]
  · intro B _ h
    obtain ⟨k,hk⟩ := Function.ne_iff.mp h
    rw [prod_eq_zero (mem_univ k) (by simp [bitWeight, show B k = true by simpa using hk]), zero_mul]
  · simp

lemma avg_filling {r : ℝ} (hr : r < 1) (p : ℝ) (f : (ι → Bool) → ℝ) :
    avg r (fun A => filling r p A f) = avg p f := by
  let t := (p-r)/(1-r)
  have expand (x : ι → Bool) : f x = ∑ b, f b * ∏ i, if x i = b i then 1 else 0 := by
    simp only [prod_boole, mem_univ, true_implies, ← funext_iff (f := x)]
    simp
  unfold filling
  conv_lhs =>
    enter [2, x, 2, y]
    rw [expand]
  simp_rw [avg_sum, avg_mul]
  unfold avg
  conv_rhs => unfold wsum
  refine sum_congr rfl fun b _ => ?_
  rw [mul_comm (∏ i, bitWeight p (b i))]
  congr 1
  have inner (x : ι → Bool) := wsum_prod (w := fun _ => bitWeight t)
    (fun i c => if (x i || c) = b i then 1 else 0)
  unfold t at inner
  simp_rw [inner]
  rw [wsum_prod (fun i a => ∑ c, bitWeight t c * (if (a || c) = b i then 1 else 0))]
  refine prod_congr rfl fun i _ => ?_
  have h := sub_pos.mpr hr
  cases b i <;> simp [bitWeight, t] <;> field_simp <;> ring

private def surcharge (r : ℝ) (b : Bool) : ℝ := if b then 1 else r/(1-r)

private lemma surcharge_mean {r : ℝ} (hr : r < 1) :
    avg r (fun A : ι → Bool => ∑ k, surcharge r (A k)) = 2*Fintype.card ι*r := by
  have eq (A : ι → Bool) : ∑ k, surcharge r (A k) =
      (1-r/(1-r))*(∑ k, if A k then (1:ℝ) else 0)+Fintype.card ι*(r/(1-r)) := by
    rw [mul_sum, ← nsmul_eq_mul, ← card_univ, ← sum_const, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    cases A k <;> simp [surcharge]
  simp_rw [eq]
  rw [avg_add, avg_mul, avg_occupied, avg_const]
  have h := sub_pos.mpr hr
  field_simp
  ring

omit [Fintype ι] in
private lemma across_fill (f : (ι → Bool) → ℝ) (A B : ι → Bool) (k : ι) :
    across (fun x => f fun j => A j || x j) k B =
      if A k then 0 else across f k (fun j => A j || B j) := by
  have h (b : Bool) : (fun j => A j || update B k b j) =
      update (fun j => A j || B j) k (A k || b) := by
    funext j
    by_cases e : j = k <;> simp [e]
  unfold across
  simp only [h]
  cases A k <;> simp

private lemma local_error {r γ L : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) (g0 : 0 ≤ γ)
    {f : (ι → Bool) → ℝ} (hf : ∀ A, |f A| ≤ L) (A B : ι → Bool) (z : ℝ) :
    |z + γ * ∑ k, across f k (fun j => A j || B j) +
       -γ/(1-r) * ∑ k, across (fun x => f fun j => A j || x j) k B| ≤
      |z| + (γ*(2*L))*∑ k, surcharge r (A k) := by
  rw [add_assoc]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [across_fill]
  let x := across f k (fun j => A j || B j)
  have hx : |x| ≤ 2*L := (abs_sub _ _).trans ((add_le_add (hf _) (hf _)).trans_eq (two_mul L).symm)
  change |γ*x + -γ/(1-r)*(if A k then 0 else x)| ≤ _
  have hr := sub_pos.mpr r1
  cases A k
  · simp only [Bool.false_eq_true, ite_false, surcharge]
    rw [show γ*x + -γ/(1-r)*x = -(γ*x*(r/(1-r))) by field_simp; ring,
      abs_neg, abs_mul, abs_mul, abs_of_nonneg g0, abs_of_nonneg (div_nonneg r0 hr.le)]
    gcongr
  · simp [surcharge, abs_mul, abs_of_nonneg g0]
    exact mul_le_mul_of_nonneg_left hx g0

/-- Conditional interpolation for general observables. The generator d is the
fixed-bit time derivative minus the sum of jumps scaled by γ. -/
theorem filling_total {P γ : ℝ → ℝ} {T L K D : ℝ} {v d : ℝ → (ι → Bool) → ℝ}
    (hT : 0 < T) (cont : ContinuousOn P (Set.Icc 0 T))
    (deriv : ∀ s ∈ Set.Ioo 0 T, HasDerivAt P (-γ s) s)
    (r0 : 0 ≤ P T) (r1 : P T < 1)
    (range : ∀ s ∈ Set.Ioo 0 T, P T ≤ P s ∧ P s ≤ 1 ∧ 0 ≤ γ s)
    (hc : ∀ A, ContinuousOn (fun s => v s A) (Set.Icc 0 T))
    (hd : ∀ s ∈ Set.Ioo 0 T, ∀ A, HasDerivAt (fun t => v t A)
      (d s A + γ s * ∑ k, across (v s) k A) s)
    (hv : ∀ s A, |v s A| ≤ L)
    (mean : ∀ s ∈ Set.Ioo 0 T, avg (P s) (fun A => |d s A|) ≤ K)
    (err : ∀ s ∈ Set.Ioo 0 T, 4*L*Fintype.card ι*γ s*P s ≤ D) :
    avg (P T) (fun A => |filling (P T) (P 0) A (v 0) - v T A|) ≤ T*(K+D) := by
  let r := P T
  let y t A := filling r (P t) A (v t)
  let w A : ℝ := if y 0 A < y T A then -1 else 1
  have hw (A) : |w A| = 1 := by unfold w; split <;> simp
  let F t := avg r fun A => w A*y t A
  have fc : ContinuousOn F (Set.Icc 0 T) := by
    refine avg_continuousOn (h := fun t A => w A*y t A) continuousOn_const fun A =>
      continuousOn_const.mul ?_
    exact avg_continuousOn (h := fun t B => v t (fun j => A j || B j))
      ((cont.sub continuousOn_const).div_const _) fun _ => hc _
  let δ s (A B : ι → Bool) := d s (fun j => A j || B j) +
    γ s * ∑ k, across (v s) k (fun j => A j || B j) +
    -γ s/(1-r) * ∑ k, across (fun x => v s fun j => A j || x j) k B
  let J s := avg r fun A => w A * avg ((P s-r)/(1-r)) (δ s A)
  have fd (s) (hs : s ∈ Set.Ioo 0 T) : HasDerivAt F (J s) s := by
    have h (A) : HasDerivAt (fun t => y t A) (avg ((P s-r)/(1-r)) (δ s A)) s :=
      avg_deriv_moving (((deriv s hs).sub_const r).div_const (1-r))
        (h := fun t B => v t (fun j => A j || B j))
        (h' := fun B => d s (fun j => A j || B j) +
          γ s * ∑ k, across (v s) k (fun j => A j || B j)) fun _ => hd s hs _
    simpa only [zero_mul, add_zero] using avg_deriv_moving (hasDerivAt_const s r)
      (h := fun t A => w A*y t A) (h' := fun A => w A * avg ((P s-r)/(1-r)) (δ s A))
      (fun A => (h A).const_mul (w A))
  obtain ⟨s, hs, eq⟩ := exists_hasDerivAt_eq_slope F J hT fc fd
  have e : avg r (fun A => |filling r (P 0) A (v 0) - v T A|) = F 0-F T := by
    unfold F
    rw [← avg_sub]
    congr 1
    funext A
    change |y 0 A - v T A| = _
    have yy : y T A = v T A := filling_self _ _ _
    rw [← yy, ← mul_sub]
    unfold w
    split
    · rw [abs_of_neg (sub_neg.mpr ‹_›), neg_one_mul]
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt ‹_›)), one_mul]
  rw [sub_zero, eq_div_iff hT.ne'] at eq
  rw [e]
  refine (le_abs_self _).trans ?_
  rw [abs_sub_comm, ← eq, abs_mul, abs_of_pos hT, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ hT.le
  obtain ⟨lo,hi,g0⟩ := range s hs
  have t0 := div_nonneg (sub_nonneg.mpr lo) (sub_pos.mpr r1).le
  have t1 := (div_le_one (sub_pos.mpr r1)).mpr (sub_le_sub hi le_rfl)
  refine (avg_abs r0 r1.le _).trans ((avg_mono r0 r1.le (g := fun A =>
    filling r (P s) A (fun B => |d s B|) + (γ s*(2*L))*∑ k, surcharge r (A k)) fun A => ?_).trans ?_)
  · rw [abs_mul, hw, one_mul]
    refine (avg_abs t0 t1 _).trans ((avg_mono t0 t1 (fun B =>
      local_error r0 r1 g0 (hv s) A B (d s (fun j => A j || B j)))).trans_eq ?_)
    rw [avg_add, avg_const]
    rfl
  · rw [avg_add, avg_filling r1, avg_mul, surcharge_mean r1]
    refine add_le_add (mean s hs) (le_trans ?_ (err s hs))
    have L0 := (abs_nonneg _).trans (hv s fun _ => false)
    calc _ = 4*L*Fintype.card ι*γ s*P T := by ring
         _ ≤ _ := by gcongr

variable {I : Type*} [Fintype I] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : I → E) (u : ι → E) (m : E) {f : E → ℝ} {q : E → E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {C : ℝ}

/-- The fixed-bit derivative decomposes into the Gaussian mean of the defect
and the jumps of the Gaussian mean. -/
lemma point_generator (hf : Expansion f q C) {P : ℝ → ℝ} {γ s : ℝ} (hs : 0 < s)
    (hP : HasDerivAt P (-γ) s) (A : ι → Bool) :
    HasDerivAt (fun t => heat e f (coins u m (P t) A, √t))
      ((∫ g, defect e u f q γ A (point e u m (P s) s A g) ∂std I) +
        γ * ∑ k, across (fun B => heat e f (coins u m (P s) B, √s)) k A) s := by
  have fine : Fine e u m (P s) s f := .of_cont hf.smooth.continuous hf.bound
  obtain ⟨int, h⟩ := point_deriv e u m hf hs hP A
  have jumps (k : ι) (g : I → ℝ) : jump f (u k) (A k) (point e u m (P s) s A g) =
      f (point e u m (P s) s (update A k true) g)-f (point e u m (P s) s (update A k false) g) := by
    have hv := point_true e u m (p := P s) (s := s) A k g
    cases b : A k
    · rw [show update A k false = A by rw [← b, update_eq_self]] at hv ⊢
      simp [jump, hv]
    · rw [show update A k true = A by rw [← b, update_eq_self]] at hv ⊢
      simp [jump, hv]
  let J k g := jump f (u k) (A k) (point e u m (P s) s A g)
  have ij (k : ι) : Integrable (J k) (std I) := by
    simp only [J, jumps]
    exact (fine _).sub (fine _)
  have aj (k : ι) : across (fun B => heat e f (coins u m (P s) B, √s)) k A =
      ∫ g, J k g ∂std I := by
    simp only [J, jumps]
    exact (integral_sub (fine _) (fine _)).symm
  refine h.congr_deriv ?_
  simp_rw [aj]
  rw [← sub_eq_iff_eq_add, ← integral_finsetSum _ fun k _ => ij k, ← integral_const_mul,
    ← integral_sub int ((integrable_finsetSum _ fun k _ => ij k).const_mul _)]
  exact integral_congr_ae (.of_forall fun g => by simp only [defect, J]; ring)

/-- Integrated conditional comparison from an L¹ generator estimate at each time.
The two endpoints retain the same graph A inside the absolute value. -/
theorem flow_total_conditional (hf : Expansion f q C) {P γ : ℝ → ℝ} {T L K D : ℝ}
    (hT : 0 < T) (cont : ContinuousOn P (Set.Icc 0 T))
    (deriv : ∀ s ∈ Set.Ioo 0 T, HasDerivAt P (-γ s) s)
    (r0 : 0 ≤ P T) (r1 : P T < 1)
    (range : ∀ s ∈ Set.Ioo 0 T, P T ≤ P s ∧ P s ≤ 1 ∧ 0 ≤ γ s)
    (hL : ∀ Q, |f Q| ≤ L)
    (mean : ∀ s ∈ Set.Ioo 0 T, avg (P s) (fun A =>
      |∫ g, defect e u f q (γ s) A (point e u m (P s) s A g) ∂std I|) ≤ K)
    (err : ∀ s ∈ Set.Ioo 0 T, 4*L*Fintype.card ι*γ s*P s ≤ D) :
    avg (P T) (fun A => |filling (P T) (P 0) A (fun B => f (coins u m (P 0) B)) -
      ∫ g, f (point e u m (P T) T A g) ∂std I|) ≤ T*(K+D) := by
  let v t A := heat e f (coins u m (P t) A, √t)
  have zero : (fun B => f (coins u m (P 0) B)) = v 0 := by
    funext B
    simp [v, heat]
  rw [zero]
  refine filling_total (v := v) (d := fun s A =>
    ∫ g, defect e u f q (γ s) A (point e u m (P s) s A g) ∂std I)
    hT cont deriv r0 r1 range ?_ (fun s hs => point_generator e u m hf hs.1 (deriv s hs)) ?_ mean err
  · intro A
    have h : Continuous (heat e f) := continuous_iff_continuousAt.2 fun p =>
      (heat_deriv e hf.smooth hf.slope hf.bound p).choose_spec.1.continuousAt
    have path : ContinuousOn (fun t => coins u m (P t) A) (Set.Icc 0 T) := by unfold coins; fun_prop
    exact h.comp_continuousOn (path.prodMk Real.continuous_sqrt.continuousOn)
  · intro s A
    have h := norm_integral_le_of_norm_le (integrable_const (μ := std I) L)
      (f := fun g => f (point e u m (P s) s A g))
      (.of_forall fun g => by rw [Real.norm_eq_abs]; exact hL _)
    simpa [v, heat, point] using h

end SparseEdge.MicroLaw.Replace
