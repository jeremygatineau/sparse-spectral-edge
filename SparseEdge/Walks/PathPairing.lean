module

public import SparseEdge.Walks.PathColumn

@[expose] public section


/-! # The full path pairing

The same minor test, including its path argument, is used throughout.
The unknown returns with multiplier x/d. Solving the recursion costs
at most d/(d-1), uniformly on the whole interval [-1,1].
-/
open MeasureTheory Finset Real
noncomputable section
namespace SparseEdge.MicroLaw.Balance.Site
open Drift Signed Signed.NoisyClose SingularValues Green Green.Micro Resolvent Walks Walks.PathPolynomial
variable {Γ : Type*} [Fintype Γ] {n : ℕ} {S : Site Γ n} {x : ℝ}

def hitSum (S : Site Γ n) (x : ℝ) (ℓ : ℕ) (w : Sample (n+1)) :=
  series S.p (x/S.d) ℓ allPaths w - series S.p (x/S.d) ℓ allPaths (cutBits 0 w)

lemma hit_second (h : S.PathArg x) (ℓ : ℕ) :
    (∫ w, S.hitSum x ℓ w^2 ∂S.law) ≤ S.M/100 := by
  simp_rw [hitSum,delete_series _ _ _ _ _ allPaths allPaths (fun _ _ => Iff.rfl)]
  exact (rooted_second S.deg (S.site_prob le_rfl n.succ_pos) h.unit _ 0 _ (fun _ _ h => h.1)).trans (path_budget h)

lemma project_raw (S : Site Γ n) (x : ℝ) (ℓ : ℕ) (F : Pt (Idx Γ) → ℂ) (α : Idx Γ) :
    S.raw F (fun w => (S.vertex.C α w-S.vertex.B α w)*S.hitSum x ℓ w) =
    S.raw F (fun w => (S.vertex.C α w-S.vertex.B α w)*(S.J x ℓ w 0-1)) := by
  let W (b : Sample n) (y : Fin n → Bool) := S.active b * (S.c α b y-S.tr α b)
  have e (f : Pt (Idx Γ) → ℝ) := project S.p (x/S.d) ℓ 0 (fun b y => f (S.pt b)*W b y)
  have i (f : Sample (n+1) → ℂ) : Integrable f S.law := .of_finite
  change (∫ _, _ ∂S.law) = ∫ _, _ ∂S.law
  refine Complex.ext ?_ ?_
  · refine (Complex.reCLM.integral_comp_comm (i _)).symm.trans (Eq.trans ?_ (Complex.reCLM.integral_comp_comm (i _)))
    simpa only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      W, mul_assoc] using! e (fun p => (F p).re)
  · refine (Complex.imCLM.integral_comp_comm (i _)).symm.trans (Eq.trans ?_ (Complex.imCLM.integral_comp_comm (i _)))
    simpa only [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
      W, mul_assoc] using! e (fun p => (F p).im)

lemma avg_ungate (h : S.PathArg x) (ℓ : ℕ) (α : Idx Γ) {F : Pt (Idx Γ) → ℂ} {L : ℝ} (hF : Test S.T F L) :
    ‖ex S.law S.vertex F (fun w => S.pathAvg α x ℓ (cutBits 0 w)) -
      S.raw F (fun w => S.pathAvg α x ℓ (cutBits 0 w))‖ ≤ L*(S.ν/S.T) := by
  obtain ⟨p,m,d1,dm,r,s⟩ := S.facts
  refine ungate hF (W := fun w => S.mag x ℓ (cutBits 0 w)) ?_ ?_
  · exact (split_minor S.d S.T 0 (fun b => S.mag x ℓ b^2)).trans_le ((mag_second h ℓ n.le_succ).trans (by scale))
  intro w g
  have u : S.M*S.ν ≤ 4*(size n)^3 := by rw [S.size_inv]; scale
  have m0 : 0 ≤ S.mag x ℓ (cutBits 0 w) := by unfold mag; positivity
  rw [abs_of_nonneg m0]
  exact (S.pathAvg_le n.le_succ α x ℓ _ (fun i => g.2.1 α (.inl i))).trans (by gcongr)

lemma raw_column (h : S.PathArg x) (ℓ : ℕ) (α : Idx Γ) (u : Sample n → ℝ)
    {F : Pt (Idx Γ) → ℂ} {L : ℝ} (hF : Test S.T F L) :
    ‖S.raw F (fun w => (S.vertex.C α w-u (cutBits 0 w))*(S.J x (ℓ+1) w 0-1)) -
      (x/(S.d:ℝ)) • S.raw F (fun w => S.pathAvg α x ℓ (cutBits 0 w))‖ ≤ L*(S.M^2*(S.ν/S.T)) := by
  obtain ⟨p,m,d1,dm,r,s⟩ := S.facts
  have t := S.Tp; have l := hF.nonneg
  let f (b : Sample n) (y : Fin n → Bool) :=
    (S.c α b y-u b)*(x*S.lastEdge x ℓ b y) - (x/(S.d:ℝ))*S.pathAvg α x ℓ b
  have e : S.raw F (fun w => (S.vertex.C α w-u (cutBits 0 w))*(S.J x (ℓ+1) w 0-1)) -
      (x/(S.d:ℝ)) • S.raw F (fun w => S.pathAvg α x ℓ (cutBits 0 w)) =
      ∫ b, F (S.pt b)*((S.active b*(∫ y, f b y ∂bitLaw (Fin n) S.p) : ℝ) : ℂ) ∂S.minorLaw := by
    unfold raw
    rw [Complex.real_smul, ← integral_const_mul, ← FiniteMean.sub]
    refine Eq.trans ?_ ((S.split (fun b y _ => F (S.pt b)*((S.active b*f b y : ℝ) : ℂ))).trans ?_)
    · congr 1; funext w
      dsimp only
      rw [S.J_recursion]
      change F (S.pt (cutBits 0 w))*↑(S.active (cutBits 0 w)*
        ((S.c α (cutBits 0 w) (low 0 w)-u (cutBits 0 w))*(x*S.lastEdge x ℓ (cutBits 0 w) (low 0 w))))-
        ↑(x/(S.d:ℝ))*(F (S.pt (cutBits 0 w))*↑(S.active (cutBits 0 w)*S.pathAvg α x ℓ (cutBits 0 w))) = _
      unfold f; push_cast; ring
    · simp only [FiniteMean.const, integral_const_mul, integral_complex_ofReal]
  have pt (b) : ‖F (S.pt b)*((S.active b*(∫ y, f b y ∂bitLaw (Fin n) S.p) : ℝ) : ℂ)‖ ≤
      L*((S.mag x ℓ b^2+1)*(S.M*(S.ν/S.T))) := by
    by_cases g : S.Good b
    · have e' : (∫ y, f b y ∂bitLaw (Fin n) S.p) =
          x*((∫ y, S.c α b y*S.lastEdge x ℓ b y ∂bitLaw (Fin n) S.p)-S.pathAvg α x ℓ b/S.d) := by
        have a (y) : f b y = x*(S.c α b y*S.lastEdge x ℓ b y)-x*u b*S.lastEdge x ℓ b y-x/S.d*S.pathAvg α x ℓ b := by
          unfold f; ring
        mean_simp [a, lastEdge_mean]
        ring
      rw [active, ite_eq_left g, one_mul, e']
      exact Size.norm_mul (hF.val _) ((Complex.norm_real _).trans_le
        ((Size.mul h.unit (column_mean g α x ℓ)).trans (by
          rw [one_mul]; gcongr; nlinarith [sq_nonneg (S.mag x ℓ b-1)])))
    · rw [active, ite_eq_right g, zero_mul, Complex.ofReal_zero, mul_zero, norm_zero]; positivity
  rw [e]
  integrate pt
  grw [show (∫ b, S.mag x ℓ b^2 ∂S.minorLaw) ≤ S.M/10 from mag_second h ℓ n.le_succ]
  refine mul_le_mul_of_nonneg_left ?_ l
  rw [← mul_assoc]
  gcongr; nlinarith

lemma pair_aux (h : S.PathArg x) (ℓ : ℕ) (α : Idx Γ) (u : Sample n → ℝ) (f : Sample (n+1) → ℝ)
    (sq : ∫ w, f w^2 ∂S.law ≤ S.M/100)
    (bound : ∀ w, S.Good (cutBits 0 w) → |S.vertex.C α w-u (cutBits 0 w)| ≤ 4*size n^3)
    (proj : ∀ F, S.raw F (fun w => (S.vertex.C α w-u (cutBits 0 w))*f w) =
      S.raw F (fun w => (S.vertex.C α w-u (cutBits 0 w))*(S.J x (ℓ+1) w 0-1))) :
    Small S.law S.vertex S.T (fun w => (S.vertex.C α w-u (cutBits 0 w))*f w -
      x/S.d*S.pathAvg α x ℓ (cutBits 0 w)) (3*S.M^2*(S.ν/S.T)) := by
  intro F L hF
  obtain ⟨p,m,d1,dm,r,s⟩ := S.facts
  have t := S.Tp; have l := hF.nonneg
  have a := ungate hF (f := fun w => (S.vertex.C α w-u (cutBits 0 w))*f w)
    (W := f) (sq.trans (by scale)) (fun w g => Size.mul (bound w g) le_rfl)
  rw [proj] at a
  have b := raw_column h ℓ α u hF
  have c := avg_ungate h ℓ α hF
  let y := x/(S.d:ℝ)
  have y1 : ‖y‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos S.dp]; exact (div_le_self (abs_nonneg _) d1).trans h.unit
  have t' := norm_sub_le_of_le (norm_add_le_of_le a b)
    ((norm_smul y _).trans_le (mul_le_mul y1 c (norm_nonneg _) zero_le_one))
  rw [sub_add_sub_cancel, smul_sub, sub_sub_sub_cancel_right] at t'
  have e : (fun w => (S.vertex.C α w-u (cutBits 0 w))*f w - x/S.d*S.pathAvg α x ℓ (cutBits 0 w)) =
      (fun w => (S.vertex.C α w-u (cutBits 0 w))*f w) - y • (fun w => S.pathAvg α x ℓ (cutBits 0 w)) := rfl
  rw [e,map_sub,map_smul]
  refine t'.trans ?_
  have j : S.ν/S.T ≤ S.M^2*(S.ν/S.T) := by scale
  linarith [mul_le_mul_of_nonneg_left j l]


lemma ratio_bound (h : S.PathArg x) : |x/((S.d:ℝ)-x)| ≤ 1/((S.d:ℝ)-1) ∧
    |(S.d:ℝ)/(S.d-x)| ≤ S.M := by
  have d := S.deg
  have x1 := (le_abs_self x).trans h.unit
  have p : 0 < (S.d:ℝ)-x := by linarith
  rw [abs_div, abs_div, abs_of_pos p, abs_of_pos S.dp]
  constructor
  · gcongr; exact h.unit
  · exact le_trans (by gcongr) S.M_large.2.2.1

/-- The path increment of a prefix projects to the previous endpoint average. -/
lemma hit_projection (h : S.PathArg x) (α : Idx Γ) (j : ℕ) :
    Small S.law S.vertex S.T
      (fun w => (S.vertex.C α w-S.vertex.B α w)*S.hitSum x (j+1) w-
        x/S.d*S.pathAvg α x j (cutBits 0 w)) (3*S.M^2*(S.ν/S.T)) := by
  have n0 := S.size_large
  have one : 1 ≤ (size n)^3 := one_le_pow₀ (by linarith)
  exact pair_aux h j α (S.tr α) (S.hitSum x (j+1)) (hit_second h _)
    (fun w g => by
      obtain ⟨_,c,b,_⟩ := S.crude g α (low 0 w) (out 0 w)
      exact (abs_sub _ _).trans ((add_le_add c b).trans (by linarith))) (fun F => S.project_raw x (j+1) F α)

/-- The unknown average returns one degree lower. The test of the minor is unchanged. -/
lemma avg_return (H : S.Ready) (h : S.PathArg x) (α : Idx Γ) (j : ℕ) :
    Small S.law S.vertex S.T
      (fun w => S.pathAvg α x (j+1) (cutBits 0 w)-x/S.d*S.pathAvg α x j (cutBits 0 w)-S.vertex.B α w)
      (16*S.M^6*(S.ν/S.T)) := by
  obtain ⟨p,m,d1,dm,r,s⟩ := S.facts
  have t := S.Tp
  have z := size_pos n
  have b := pair_aux h j α (fun _ => 0) (fun w => S.J x (j+1) w 0-1)
    ((endpoint_second S.deg (S.site_prob le_rfl n.succ_pos) h.unit (j+1) 0).trans (path_budget h))
    (fun w g => by
      rw [sub_zero]; exact (S.crude g α (low 0 w) (out 0 w)).2.1.trans (by linarith [pow_pos z 3])) (fun _ => rfl)
  refine (((path_bridge H h (j+1) α).add b).add (H.pair_small α α).1).congr ?_ ?_
  · intro w _
    simp only [Pi.add_apply,sub_zero]; ring
  · have w1 : 3*S.M^2*(S.ν/S.T) ≤ 3*S.M^6*(S.ν/S.T) := by scale
    have w2 : 9*(S.M^4*(S.ν^2/S.T)) ≤ 9*S.M^6*(S.ν/S.T) := by scale
    linarith

/-- The contribution of one summand. The site statistic that determines
the test of the full matrix and the minor may contain many summands. -/
def Matches (S : Site Γ n) (δ : Sample (n+1) → ℝ) (ρ : ℝ) : Prop :=
  ∀ α, Small S.law S.vertex S.T
    (fun w => δ w*(S.vertex.C α w-S.vertex.B α w)-S.ν^2*(ρ*S.vertex.B α w))
    (S.M^9*(S.ν^3/S.T))

lemma polynomial_match (H : S.Ready) (h : S.PathArg x) :
    S.Matches (fun w => S.ν^2*S.hitSum x (n+1) w) (x/(S.d-x)) := by
  intro α
  obtain ⟨p,m,d1,dm,r,s⟩ := S.facts
  have t := S.Tp
  have dp := S.dp
  have dx : 0 < (S.d:ℝ)-x := by linarith [S.deg, h.unit, le_abs_self x]
  have h1 : |x/(S.d:ℝ)| ≤ 1 := by
    rw [abs_div, abs_of_pos dp]
    exact (div_le_self (abs_nonneg _) d1).trans h.unit
  have same (b : Sample n) : S.pathAvg α x (n+1) b = S.pathAvg α x n b := by
    have e (i : Fin n) : paths (ends i) n = ∅ := eq_empty_of_forall_notMem fun v hv => by
      have h := Fintype.card_le_of_injective v (mem_paths.mp hv).1
      simp only [Fintype.card_fin] at h
      omega
    simp [pathAvg,J,endpoint,series,sum_range_succ,e]
  have q := ((avg_return H h α n).smul (c := (S.d:ℝ)/(S.d-x)) (ratio_bound h).2).smul h1
  refine (((hit_projection h α n).add q).smul (c := S.ν^2) (abs_of_pos (by positivity)).le).congr ?_ ?_
  · intro w _
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,same]
    field_simp; ring
  · have w1 : 3*S.M^2*(S.ν/S.T) ≤ 3*S.M^7*(S.ν/S.T) := by scale
    have w3 : 20*S.M^7*(S.ν/S.T)*S.ν^2 ≤ S.M^9*(S.ν^3/S.T) := by scale
    linarith [mul_le_mul_of_nonneg_left w1 (sq_nonneg S.ν), show 0 ≤ S.M^7*(S.ν/S.T)*S.ν^2 by positivity]

lemma stat_increment (S : Site Γ n) (x : ℝ) (w : Sample (n+1)) :
    PathPolynomial.stat S.d x S.p (n+1) w-PathPolynomial.stat S.d x S.p (n+1) (cutBits 0 w) =
      S.ν^2*S.hitSum x (n+1) w := by
  have p := S.νp
  rw [PathPolynomial.stat, PathPolynomial.stat, ← mul_sub,
    show ((n+1:ℕ):ℝ) = size n from rfl, S.root_size, S.size_inv]
  unfold hitSum
  field_simp

/-- The solution of the covariance recursion including the full geometric denominator. -/
theorem path_paired (H : S.Ready) (h : S.PathArg x)
    (stat : ∀ {m : ℕ} (b : Sample m), S.stat b = PathPolynomial.stat S.d x S.p (n+1) b) :
    Paired S.law S.vertex S.T S.ν ((S.M^4)^3) (x/(S.d-x)) := by
  intro α
  obtain ⟨p,m,d1,dm,r,s⟩ := S.facts
  refine (polynomial_match H h α).congr ?_ (by scale)
  intro w _
  have e : (S.vertex.x w).2-(S.vertex.y w).2 = S.ν^2*S.hitSum x (n+1) w := by
    change S.stat w-S.stat (cutBits 0 w) = _
    rw [stat,stat,S.stat_increment]
  rw [e]

end SparseEdge.MicroLaw.Balance.Site
