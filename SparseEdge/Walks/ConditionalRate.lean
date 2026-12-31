module

public import SparseEdge.Rate.Replacement
public import SparseEdge.Walks.PathCouplFill
public import SparseEdge.Walks.PathCouplRate
public import SparseEdge.Walks.PathCouplReturn

@[expose] public section


/-! # Conditional replacement with Lipschitz weights of finitely many walks

For each walk length j+1 subtract adjacent partial sums of simple paths and
pay separately for paths with repeated vertices. Conditional filling then
moves the weight to the retained graph before applying the generator bound. -/
open MeasureTheory Filter Finset
open scoped NNReal
noncomputable section
namespace SparseEdge.Walks.PathCoupling
open SingularValues MicroLaw MicroLaw.Drift MicroLaw.Replace

variable {n : ℕ} {d T : ℝ} {p q : unitInterval}

/-- The centered walk of length j+1, including paths that revisit vertices. -/
def centeredWalk (d : ℝ) (p : unitInterval) (j : ℕ) (A : Sample n) :=
  √n * walkMean d p (j+1) A

def returnCost (d : ℝ) (j : ℕ) :=
  ((2*(d+1))^(2*(j+1))*(2*(j+1:ℕ)+3)^(2*(j+1)+2))/(d^(j+1))^2

private lemma first_moment {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} {M : ℝ} (h : ∫ x, (f x)^2 ∂P ≤ M) :
    ∫ x, |f x| ∂P ≤ √M := by
  let m := ∫ x, |f x| ∂P
  have a : 0 ≤ ∫ x, (f x)^2-2*m*|f x|+m^2 ∂P :=
    integral_nonneg fun x => by change (0:ℝ) ≤ _; nlinarith [sq_nonneg (|f x|-m), sq_abs (f x)]
  mean_simp at a
  apply Real.le_sqrt_of_sq_le
  unfold m at a
  nlinarith

private lemma returns (hd : 1 < d) (hn : d ≤ n) (hp : (p:ℝ) ≤ d/n) (j : ℕ) :
    ∫ A, |centeredWalk d p j A-coeff d p j A| ∂bernoulliMatrix n p ≤ √(returnCost d j/n) := by
  have np : (0:ℝ) < n := by linarith
  have d0 : 0 < d := by linarith
  have n0 : 0 < n := by exact_mod_cast np
  have h2 : 2*(p:ℝ) ≤ 2*(d+1)/n := by
    rw [le_div_iff₀ np] at hp ⊢; linarith
  have b := returning_second_moment (show 1 ≤ 2*(d+1) by linarith) p h2 n0 (j+1)
  have e (A : Sample n) : centeredWalk d p j A-coeff d p j A = scale d n j * returning p (j+1) A := by
    simp only [centeredWalk, walkMean, total_split, coeff, scale]; ring
  simp_rw [e]
  apply first_moment
  simp only [mul_pow,integral_const_mul]
  refine (mul_le_mul_of_nonneg_left b (sq_nonneg (scale d n j))).trans_eq ?_
  unfold returnCost scale
  rw [div_pow,Real.sq_sqrt np.le]
  field_simp

/-- The two terms have orders √T n^(-1/4) and n^(-1/2), respectively. -/
def movement (d T : ℝ) (n j : ℕ) :=
  2*√(rate d*(T/√n)) + 2*√(returnCost d j/n)

theorem centeredWalk_change (hd : 1 < d) (hn : d ≤ n) (hT : 0 ≤ T) (j : ℕ) :
    ∫ A, |centeredWalk d (tilt d 0 n) j A.1 - centeredWalk d (tilt d T n) j A.2|
      ∂joint n (tilt d 0 n) (tilt d T n) ≤ movement d T n j := by
  have d0 : 0 < d := by linarith
  have e : tilt d 0 n = edgeProb d.toNNReal n := by
    apply Subtype.ext
    rw [edgeProb_eq d0 hn]; simp [tilt_formula d0 hn]
  rw [e]
  let p := edgeProb d.toNNReal n
  let q := tilt d T n
  let diff (k : ℕ) (A : Sample n × Sample n) := partialSum d p k A.1 - partialSum d q k A.2
  let ret (r : unitInterval) (A : Sample n) := centeredWalk d r j A - coeff d r j A
  have hp : (p:ℝ) ≤ d/n := (edgeProb_eq d0 hn).le
  have hq : (q:ℝ) ≤ d/n := tilt_le d0 hn hT
  have f := integral_map (μ := joint n p q) measurable_fst.aemeasurable
    (f := fun A => |ret p A|) (measurable_of_finite _).aestronglyMeasurable
  have g := integral_map (μ := joint n p q) measurable_snd.aemeasurable
    (f := fun A => |ret q A|) (measurable_of_finite _).aestronglyMeasurable
  rw [fst_map] at f
  rw [snd_map] at g
  have u (k : ℕ) : ∫ A, |diff k A| ∂joint n p q ≤ √(rate d*(T/√n)) :=
    first_moment (f := diff k) (partial_rate hd hn hT k)
  have a (A : Sample n × Sample n) :
      |centeredWalk d p j A.1 - centeredWalk d q j A.2| ≤
      (|diff (j+1) A| + |diff j A|) + (|ret p A.1| + |ret q A.2|) := by
    rw [show centeredWalk d p j A.1 - centeredWalk d q j A.2 =
        diff (j+1) A - diff j A + (ret p A.1 - ret q A.2) by
          simp only [diff,partialSum,sum_range_succ,ret]; ring]
    exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) (abs_sub _ _))
  refine (FiniteMean.mono (P := joint n p q) a).trans ?_
  rw [FiniteMean.add,FiniteMean.add,FiniteMean.add,← f,← g]
  refine (add_le_add (add_le_add (u _) (u _)) (add_le_add (returns hd hn hp j) (returns hd hn hq j))).trans_eq ?_
  unfold movement; ring


private abbrev Bit (n : ℕ) := Fin n × Fin n → Bool

private def sampleOf (A : Bit n) : Sample n := fun i j => A (i,j)

/-- The sign of the conditional difference witnesses its L¹ norm. -/
private lemma move_cost (h : q ≤ p) (hq : (q:ℝ) < 1) (U V f : Sample n → ℝ) {L : ℝ}
    (hf : ∀ A, |f A| ≤ L) :
    avg q (fun A : Bit n => |filling q p A (fun B => U (sampleOf B)*f (sampleOf B)) -
      V (sampleOf A)*filling q p A (fun B => f (sampleOf B))|) ≤
    L * ∫ A, |U A.1 - V A.2| ∂joint n p q := by
  let err (A : Bit n) := filling q p A (fun B => U (sampleOf B)*f (sampleOf B)) -
      V (sampleOf A)*filling q p A (fun B => f (sampleOf B))
  let S (A : Sample n) : ℝ := if 0 ≤ err (fun e => A e.1 e.2) then 1 else -1
  have eq (A : Bit n) : |err A| = S (sampleOf A)*filling q p A (fun B => U (sampleOf B)*f (sampleOf B)) -
      (S (sampleOf A)*V (sampleOf A))*filling q p A (fun B => f (sampleOf B)) := by
    rw [mul_assoc, ← mul_sub]
    change |err A| = (if 0 ≤ err A then (1:ℝ) else -1)*err A
    split_ifs with a
    · rw [abs_of_nonneg a,one_mul]
    · rw [abs_of_neg (not_le.1 a),neg_one_mul]
  change avg q (fun A => |err A|) ≤ _
  simp_rw [eq]
  rw [avg_sub]
  unfold sampleOf
  rw [← joint_filling h hq S (fun A => U A*f A), ← joint_filling h hq (fun A => S A*V A) f,
    ← FiniteMean.sub, ← integral_const_mul]
  apply FiniteMean.mono
  intro A
  rw [show S A.2*(U A.1*f A.1)-S A.2*V A.2*f A.1 = S A.2*f A.1*(U A.1-V A.2) by ring]
  refine (le_abs_self _).trans ?_
  have one : |S A.2| = 1 := by unfold S; split <;> simp
  rw [abs_mul,abs_mul,one,one_mul]
  exact mul_le_mul_of_nonneg_right (hf _) (abs_nonneg _)

variable {I : Type*} [Fintype I]

def walkVector (d : ℝ) (p : unitInterval) (length : I → ℕ) (A : Sample n) :=
  fun i => centeredWalk d p (length i) A

set_option maxHeartbeats 400000 in
lemma weight_change (hd : 1 < d) (hn : d ≤ n) (hT : 0 ≤ T) (length : I → ℕ)
    {W : (I → ℝ) → ℝ} {K : ℝ≥0} (lip : LipschitzWith K W) :
    ∫ A, |W (walkVector d (tilt d 0 n) length A.1) - W (walkVector d (tilt d T n) length A.2)|
      ∂joint n (tilt d 0 n) (tilt d T n) ≤ (K:ℝ) * ∑ i, movement d T n (length i) := by
  have a (x y : I → ℝ) : |W x-W y| ≤ (K:ℝ) * ∑ i, |x i-y i| := by
    rw [← Real.dist_eq]
    refine (lip.dist_le_mul x y).trans (mul_le_mul_of_nonneg_left ?_ K.2)
    rw [dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i
    rw [Pi.sub_apply,Real.norm_eq_abs]
    exact single_le_sum (f := fun j => |x j-y j|) (fun _ _ => abs_nonneg _) (mem_univ i)
  refine (FiniteMean.mono (P := joint n (tilt d 0 n) (tilt d T n)) fun A => a (walkVector d (tilt d 0 n) length A.1)
    (walkVector d (tilt d T n) length A.2)).trans ?_
  rw [integral_const_mul,FiniteMean.sum]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => centeredWalk_change hd hn hT (length i)) K.2


private lemma move_bound (h : q ≤ p) (hq : (q:ℝ) < 1) (U V f : Sample n → ℝ) (Y : Bit n → ℝ)
    {L M : ℝ} (hf : ∀ A, |f A| ≤ L) (hv : ∀ A, |V A| ≤ M) :
    avg q (fun A : Bit n => |filling q p A (fun B => U (sampleOf B)*f (sampleOf B)) - V (sampleOf A)*Y A|) ≤
    L * (∫ A, |U A.1 - V A.2| ∂joint n p q) +
      M * avg q (fun A : Bit n => |filling q p A (fun B => f (sampleOf B))-Y A|) := by
  refine le_trans ?_ (add_le_add (move_cost h hq U V f hf) le_rfl)
  rw [← avg_mul, ← avg_add]
  apply avg_mono q.2.1 q.2.2
  intro A
  refine (abs_sub_le _ (V (sampleOf A)*filling q p A (fun B => f (sampleOf B))) _).trans (add_le_add le_rfl ?_)
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_right (hv _) (abs_nonneg _)

open MicroLaw.Replace.Decor MicroLaw.Closing Resolvent

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {J : Γ → Type*} [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)]

/-- Put the initial walk weight inside conditional filling and the retained
walk weight outside the Gaussian average. Length i is indexed by i-1. -/
def weightedError (d a T : ℝ) (z : Γ → ℂ) (Z : Γ → Noise) (n : ℕ)
    (η : ∀ r, J r → ℝ) (F : (Replace.Slot J → ℝ) → ℝ) (length : I → ℕ) (W : (I → ℝ) → ℝ) : ℝ :=
  avg (tilt d T n) fun A : Fin n × Fin n → Bool =>
    |filling (tilt d T n) (tilt d 0 n) A (fun B =>
      W (walkVector d (tilt d 0 n) length (fun i j => B (i,j))) *
      F (coords η (draw d a z Z n 0 (fun i j => B (i,j)) 0))) -
      W (walkVector d (tilt d T n) length (fun i j => A (i,j))) * noisyMean d a z Z n η F T A|

set_option maxHeartbeats 600000 in
/-- Conditional comparison for a bounded Lipschitz function of the walks
of lengths length(i)+1. The additional moving cost is uniform in test width. -/
theorem conditional_walk_rate {d : ℝ≥0} (hd : 1 < (d:ℝ)) {z : Γ → ℕ → ℂ} {o : Γ → ℕ → ℝ}
    {O : ℝ} (ho : ∀ r n, |o r n| ≤ O) (rad : ∀ᶠ n : ℕ in atTop, ∀ r, ‖z r n‖^2 = 1+o r n/√n)
    {α g : ℝ} {Z : Γ → Noise} (A : Apart z Z α g)
    {η : ∀ r, J r → ℝ} (he : ∀ r j, 0 < η r j)
    {F : (Replace.Slot J → ℝ) → ℝ} {L ρ : ℝ} (hρ : 0 ≤ ρ) (tame : Tame F L ρ)
    {ζ : ℝ} (ζ0 : 0 < ζ) (ζ1 : ζ ≤ 1/1000)
    (length : I → ℕ) {W : (I → ℝ) → ℝ} {K : ℝ≥0} (lip : LipschitzWith K W)
    {M : ℝ} (bd : ∀ x, |W x| ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ T : ℝ, 0 < T → T ≤ (n:ℝ)^(1/8:ℝ) → ∀ t,
      (n:ℝ)^(-(1/64):ℝ) ≤ t → t ≤ 1 →
      weightedError d (MicroLaw.Closing.scale n) T (fun r => z r n) Z n (fun r j => t*η r j) F length W ≤
        L*((K:ℝ)*∑ i, movement d T n (length i)) + M*(C/t^2*(T*Rate.unitError n t ((n:ℝ)^ζ))) := by
  obtain ⟨C,C0,H⟩ := Rate.conditional_generator_rate hd ho rad A he hρ tame ζ0 ζ1
  refine ⟨C,C0,?_⟩
  filter_upwards [H,tendsto_natCast_atTop_atTop.eventually_gt_atTop (d:ℝ)]
    with n H dn T T0 T8 t t0 t1
  have d0 : 0 < (d:ℝ) := by linarith
  have M0 := (abs_nonneg _).trans (bd 0)
  have q := tilt_le d0 dn.le T0.le
  have hq := q.trans_lt ((div_lt_one (d0.trans dn)).2 dn)
  have h : tilt d T n ≤ tilt d 0 n := by
    change (tilt d T n:ℝ) ≤ (tilt d 0 n:ℝ)
    simpa [tilt_formula d0 dn.le] using q
  let U (p : unitInterval) (A : Sample n) := W (walkVector d p length A)
  let f (A : Sample n) := F (coords (fun r j => t*η r j)
    (draw d (MicroLaw.Closing.scale n) (fun r => z r n) Z n 0 A 0))
  let Y := noisyMean d (MicroLaw.Closing.scale n) (fun r => z r n) Z n (fun r j => t*η r j) F T
  exact (move_bound h hq (U (tilt d 0 n)) (U (tilt d T n)) f Y (fun _ => tame.bound _) (fun _ => bd _)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (weight_change hd dn.le T0.le length lip) tame.nonneg)
      (mul_le_mul_of_nonneg_left (H T T0 T8 t t0 t1).1 M0))

end SparseEdge.Walks.PathCoupling
