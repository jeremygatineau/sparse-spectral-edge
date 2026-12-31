module

public import SparseEdge.TraceLaw.Vertex

@[expose] public section


/-! # Means over the two lists of a vertex, and rare events

Given the minor, the incoming and the outgoing list of the vertex `k` are independent. The forms `A` and `C` have the
mean `μ`. The mixed forms are centered, and by the Ward identity their squares have mean at most `2C/(nη)`, given the
minor and the incoming list. The theorem `list_mean` contains both facts for weights which depend on the minor and the
incoming list. The diagonal bound fails with probability `O(L/n)` (`bad_prob`), and a list is long with probability
at most `n^(-20)` (`long_prob`). -/
noncomputable section
open MeasureTheory Matrix Finset Filter Topology Real
open scoped NNReal
namespace SparseEdge.TraceLaw
open MicroLaw Resolvent
open MicroLaw.Signed MicroLaw.Signed.NoisyClose MicroLaw.Drift Green Green.Micro SingularValues
open MicroLaw.Balance.Site.Data (listDeg listDeg_nonneg listDeg_tail)

/-- The indicator of an event is a nonnegative weight. -/
lemma ind_nonneg {α : Type*} (V : Set α) (y : α) : 0 ≤ V.indicator (1 : α → ℝ) y :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) y

namespace Stage
variable {d : ℝ≥0} {n : ℕ} {L : ℝ} {S : Stage d n L} {M : Sample n} {k : Fin (n+1)}

lemma inc_nonneg (y : Fin n → Bool) : 0 ≤ S.inc M y := by
  rw [inc,← inCol_input]; exact S.ηp.le.trans (le_schurInput (herm_isHermitian _) S.ηp _ _)

/-- The second diagonal block of the resolvent has the trace of the first. -/
lemma right_trace (Q : Matrix (Fin n) (Fin n) ℂ) {w : ℝ} (hw : 0 < w) :
    ∑ i, imagBlock (herm Q) w Sum.inr i i = size n*normTrace (size n) w Q := by
  have := size_pos n
  rw [normTrace,reg_diag' hw,mul_comm (size n) w,mul_div_mul_left _ _ hw.ne',mul_div_cancel₀ _ this.ne']; rfl

/-- The mean of the outgoing form, given the minor. -/
lemma out_mean : ∫ x, outForm d S.p (herm (core d S.p S.z M)) S.η x.2 ∂Green.Micro.fresh n S.p = S.μ M := by
  rw [Green.Micro.fresh,integral_prod _ .of_finite]
  simp only [outForm,quadratic_mean,FiniteMean.const,quadMean,right_trace _ S.ηp]
  unfold μ alpha; ring

/-- The mixed forms are centered. -/
lemma mixed_zero (a b : ℂ) (y : Fin n → Bool) :
    ∫ x, (a*errTerm d S.p (herm (core d S.p S.z M)) S.η y x+
      b*errDot d S.p (herm (core d S.p S.z M)) S.η y x).re ∂Green.Micro.fresh n S.p = 0 := by
  have re (f : Bool × (Fin n → Bool) → ℂ) :
      ∫ x, (f x).re ∂Green.Micro.fresh n S.p = (∫ x, f x ∂Green.Micro.fresh n S.p).re :=
    Complex.reCLM.integral_comp_comm .of_finite
  rw [re]
  rw [FiniteMean.add,integral_const_mul,integral_const_mul,errTerm,errDot,withLoop_mean,withLoop_mean]
  simp

/-- **The Ward identity for the mixed forms.** Given the minor and the incoming list, their squares have mean at most
`2/(nw)` times the incoming form. -/
lemma mixed_mean {w : ℝ} (hw : 0 < w) (y : Fin n → Bool) :
    ∫ x, ‖errTerm d S.p (herm (core d S.p S.z M)) w y x‖^2+
      ‖errDot d S.p (herm (core d S.p S.z M)) w y x‖^2 ∂Green.Micro.fresh n S.p ≤
      2*(1/(size n*w))*inForm d S.p (herm (core d S.p S.z M)) w y := by
  have np := size_pos n
  have v0 := bitVar_nonneg d S.p
  have v : bitVar d S.p ≤ 1/size n := (le_div_iff₀' np).2 S.variance.1.2
  have hM := herm_isHermitian (core d S.p S.z M)
  obtain ⟨a,b⟩ := ward_subset hM hw (inCol d S.p y) () (a := Sum.inr) Sum.inr_injective
  have i0 := hw.le.trans (le_schurInput hM hw (inCol d S.p y) ())
  rw [inCol_input] at a b i0
  rw [FiniteMean.add]
  simp only [errTerm,errDot]
  rw [withLoop_second,withLoop_second]
  simp only [norm_one,one_pow,norm_zero,norm_neg]
  rw [mul_comm,← le_div_iff₀ hw,sub_div,div_self hw.ne'] at a b
  have e := mul_le_mul_of_nonneg_left (add_le_add a b) v0
  rw [mul_add] at e
  refine (by linarith : _ ≤ bitVar d S.p*(2*(inForm d S.p (herm (core d S.p S.z M)) w y/w))).trans ?_
  calc _ ≤ 1/size n*(2*(inForm d S.p (herm (core d S.p S.z M)) w y/w)) := by gcongr
    _ = _ := by field_simp

variable (S k) in
/-- The mean of a combination of the squared mixed forms, the outgoing form and a function of the minor. The
weights depend on the minor and the incoming list. -/
theorem list_mean {f g : Sample n → (Fin n → Bool) → ℝ} {c : Sample n → ℝ} (f0 : ∀ M y, 0 ≤ f M y)
    (h : ∀ M, ∫ y, f M y*(2*S.h*S.inc M y)+g M y*S.μ M ∂bitLaw (Fin n) S.p ≤ c M) :
    ∫ x, f (cutBits k x) (NoisyClose.low k x)*S.W k x+g (cutBits k x) (NoisyClose.low k x)*S.A k x ∂S.law ≤
      ∫ M, c M ∂S.minorLaw := by
  refine (vertex_split d S.s k fun M y x => f M y*(‖errTerm d S.p (herm (core d S.p S.z M)) S.η y x‖^2+
    ‖errDot d S.p (herm (core d S.p S.z M)) S.η y x‖^2)+
      g M y*outForm d S.p (herm (core d S.p S.z M)) S.η x.2).trans_le ?_
  refine FiniteMean.mono fun M => (FiniteMean.mono fun y => ?_).trans (h M)
  rw [FiniteMean.add,integral_const_mul,integral_const_mul,out_mean]
  exact add_le_add (mul_le_mul_of_nonneg_left (mixed_mean S.ηp y) (f0 M y)) le_rfl

variable (S k) in
/-- The squared mixed forms at the larger width, for a weight of the minor. -/
theorem wide_mean {f : Sample n → ℝ} (f0 : ∀ M, 0 ≤ f M) : ∫ x, f (cutBits k x)*S.W₀ k x ∂S.law ≤
    ∫ M, f M*(2*S.h₀*(S.u+S.B₀ M)) ∂S.minorLaw := by
  have h0 := S.h₀_pos
  refine (vertex_split d S.s k fun M y x => f M*(‖errTerm d S.p (herm (core d S.p S.z M)) S.u y x‖^2+
    ‖errDot d S.p (herm (core d S.p S.z M)) S.u y x‖^2)).trans_le (FiniteMean.mono fun M => ?_)
  refine (FiniteMean.mono fun y => (integral_const_mul _ _).trans_le
    (mul_le_mul_of_nonneg_left (mixed_mean S.up y) (f0 M))).trans ?_
  mean_simp [in_mean d S.p S.up]
  have := f0 M
  gcongr
  exact mul_le_of_le_one_left (normTrace_nonneg S.up _ (size_pos n).le) S.variance.1.2

/-! ### Rare events -/

variable (S) in
/-- A diagonal bound fails, for the minor or for the full matrix. -/
def bad (k : Fin (n+1)) : Set (Sample (n+1)) := {x | cutBits k x ∉ S.good ∨ x ∉ S.whole}

/-- One of the two lists is long. -/
def long (d : ℝ≥0) (L : ℝ) (k : Fin (n+1)) : Set (Sample (n+1)) := {x | ¬Short (d := d) k x L}

/-- The probability of an event for the minor. -/
lemma minor_real (s : ℝ) (k : Fin (n+1)) (V : Set (Sample n)) :
    (fullLaw n d s).real {x | cutBits k x ∈ V} = (bernoulliMatrix n (tilt d s (n+1))).real V := by
  have e : ∫ x, {x | cutBits k x ∈ V}.indicator (1 : Sample (n+1) → ℝ) x ∂fullLaw n d s = _ :=
    split_minor d s k (V.indicator 1)
  simpa only [integral_indicator_one (Set.toFinite _).measurableSet] using e

/-- A bound on an event passes to the means over it. -/
lemma set_mean_le {V : Set (Sample n)} {f g : Sample n → ℝ} {c : ℝ} (c0 : 0 ≤ c) (h : ∀ M ∈ V, f M ≤ c+g M) :
    ∫ M in V, f M ∂S.minorLaw ≤ c+∫ M in V, g M ∂S.minorLaw := by
  have fin {W : Set (Sample n)} : W.Finite := Set.toFinite _
  refine (setIntegral_mono_on (.of_finite fin) (.of_finite fin) fin.measurableSet h).trans ?_
  rw [FiniteMean.add,setIntegral_const,smul_eq_mul]
  gcongr
  exact mul_le_of_le_one_left c0 measureReal_le_one

lemma bad_prob : S.law.real (S.bad k) ≤ 6*L/size n := by
  have hp := edges (S := S)
  have cap {m : ℕ} (hm : m ≤ n+1) {w : ℝ} (hw : 0 < w) := S.caps m hm S.p hp w hw
  have a : (bernoulliMatrix n S.p).real S.goodᶜ ≤ 4*L/size n := by
    refine (measureReal_mono fun M hM => ?_).trans ((measureReal_union_le _ _).trans
      ((add_le_add (cap n.le_succ S.ηp) (cap n.le_succ S.up)).trans_eq (by unfold size; ring)))
    simp only [good,Set.mem_compl_iff,Set.mem_ofPred_eq,not_and_or,not_forall,not_le] at hM
    refine hM.imp ?_ ?_ <;> rintro ⟨i,hi⟩ <;> refine ⟨i,lt_of_eq_of_lt ?_ hi⟩ <;>
      simp only [h,h₀,normTrace,size] <;> ring
  have b : S.law.real S.wholeᶜ ≤ 2*L/size n := by
    refine (measureReal_mono fun x hx => ?_).trans (cap le_rfl S.ηp)
    simp only [whole,Set.mem_compl_iff,Set.mem_ofPred_eq,not_forall,not_le] at hx
    obtain ⟨i,hi⟩ := hx
    refine ⟨.inl i,lt_of_eq_of_lt ?_ hi⟩
    simp only [h,b,trace,normTrace,size]; ring
  refine (measureReal_union_le {x | cutBits k x ∈ S.goodᶜ} S.wholeᶜ).trans ?_
  rw [minor_real]
  exact (add_le_add a b).trans_eq (by ring)

lemma long_prob (S : Stage d n L) (k : Fin (n+1)) : ∫ x, (long d L k).indicator 1 x ∂S.law ≤ 1/size n^20 := by
  have np := size_pos n
  have hp : n*S.p.val ≤ d :=
    (mul_le_mul_of_nonneg_right (by unfold size; push_cast; linarith) S.p.2.1).trans (edges (S := S))
  let t (y : Fin n → Bool) : ℝ := if S.l < listDeg y then 1 else 0
  have t0 (y) : 0 ≤ t y := by simp only [t]; split <;> norm_num
  have le (x : Sample (n+1)) : (long d L k).indicator (1 : Sample (n+1) → ℝ) x ≤
      t (NoisyClose.low k x)+t (out k x).2 := by
    have short {y : Fin n → Bool} (h : ¬(listDeg y+d)^2 ≤ L) : t y = 1 := ite_eq_left (by
      by_contra! l
      have := listDeg_nonneg y
      exact h (le_trans (by gcongr) S.l_le))
    refine Set.indicator_apply_le' (fun hx => ?_) fun _ => add_nonneg (t0 _) (t0 _)
    rcases not_and_or.1 (show ¬(_ ∧ _) from hx) with h | h <;> rw [short h]
    · exact le_add_of_nonneg_right (t0 _)
    · exact le_add_of_nonneg_left (t0 _)
  refine (FiniteMean.mono le).trans ?_
  rw [vertex_split d S.s k fun _ y x => t y+t x.2]
  have inner (y : Fin n → Bool) : ∫ x, (t y+t x.2) ∂Green.Micro.fresh n S.p = t y+∫ x, t x ∂bitLaw (Fin n) S.p := by
    rw [FiniteMean.add,Green.Micro.fresh,integral_prod _ .of_finite,integral_prod _ .of_finite]; simp
  mean_simp [inner]
  rw [le_div_iff₀' (by positivity)]
  have tail : ∫ y, t y ∂bitLaw (Fin n) S.p ≤ exp (2*d-S.l) := listDeg_tail hp S.l
  exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans S.tail

end Stage
end SparseEdge.TraceLaw
