module

public import SparseEdge.Gauss.Heat
public import SparseEdge.Gauss.TestTaylor
public import SparseEdge.Noise.GaussianControl
public import SparseEdge.Noise.Sums
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section


/-! # Gaussian noise and the upper tail of the count

Fix a width `u` and a matrix `A`. Write R(t) for the regularized count of `A + tG` with a Gaussian matrix G.

The mean of φ(R(t)) solves a heat equation in t². Its second-order term is a sum over the entries,
and Ward's identity bounds it by (2|φ''| + 6|φ'|)(R+1)²/u². The test

  excess k M x = ((x+1)²/((x+1)²+M²))^(k+1)

is a smooth version of the event M ≤ x for which this expression is at most (k+1)(8k+18)M · excess k M x.
So as long as t²M/u² is small, the noise at most doubles the mean of the test (`excess_noise`).
Since excess k M is tiny far below M, a count which is well below M stays below M with
polynomially small failure probability, of any order. This is the main result `noise_tail`. -/
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff Matrix.Norms.Frobenius
noncomputable section
namespace SparseEdge.MicroLaw.Replace
open Green Drift Resolvent

section test
variable {M x : ℝ}

/-- A smooth version of the event M ≤ x, small as ((x+1)/M)^(2k+2) far below M. -/
def excess (k : ℕ) (M x : ℝ) : ℝ := ((x+1)^2/((x+1)^2+M^2))^(k+1)

lemma excess_nonneg {k : ℕ} : 0 ≤ excess k M x := by unfold excess; positivity

lemma excess_den (hM : 0 < M) (x : ℝ) : (x+1)^2+M^2 ≠ 0 := by positivity

lemma excess_smooth (k : ℕ) (hM : 0 < M) : ContDiff ℝ ∞ (excess k M) :=
  (ContDiff.div (by fun_prop) (by fun_prop) (excess_den hM)).pow _

/-- The two derivatives of the test. -/
lemma excess_deriv (k : ℕ) (hM : 0 < M) :
    deriv (excess k M) = (fun x => (k+1)*((x+1)^2/((x+1)^2+M^2))^k*(2*M^2*(x+1)/((x+1)^2+M^2)^2)) ∧
    deriv (deriv (excess k M)) x = (k+1)*((x+1)^2/((x+1)^2+M^2))^k*
      ((4*k*M^4+2*M^2*(M^2-3*(x+1)^2))/((x+1)^2+M^2)^3) := by
  have v (x : ℝ) : HasDerivAt (fun x : ℝ => x+1) 1 x := (hasDerivAt_id' x).add_const 1
  have g (x : ℝ) : HasDerivAt (fun x : ℝ => (x+1)^2/((x+1)^2+M^2)) (2*M^2*(x+1)/((x+1)^2+M^2)^2) x :=
    (((v x).fun_pow 2).fun_div (((v x).fun_pow 2).add_const (M^2)) (excess_den hM x)).congr_deriv (by
      push_cast; ring)
  have g' (x : ℝ) : HasDerivAt (fun x : ℝ => 2*M^2*(x+1)/((x+1)^2+M^2)^2)
      (2*M^2*(M^2-3*(x+1)^2)/((x+1)^2+M^2)^3) x :=
    (((v x).const_mul (2*M^2)).fun_div ((((v x).fun_pow 2).add_const (M^2)).fun_pow 2)
      (pow_ne_zero 2 (excess_den hM x))).congr_deriv (by have := excess_den hM x; field_simp; push_cast; ring)
  have d1 : deriv (excess k M) = fun x => (k+1)*((x+1)^2/((x+1)^2+M^2))^k*(2*M^2*(x+1)/((x+1)^2+M^2)^2) :=
    funext fun x => by
      rw [show excess k M = fun x => ((x+1)^2/((x+1)^2+M^2))^(k+1) from rfl, ((g x).fun_pow (k+1)).deriv]
      push_cast; simp
  refine ⟨d1, ?_⟩
  rw [d1, ((((g x).fun_pow k).const_mul ((k:ℝ)+1)).fun_mul (g' x)).deriv]
  have := excess_den hM x
  rcases k with _ | k
  · simp
  · rw [Nat.add_sub_cancel, pow_succ _ k]; push_cast; field_simp; ring

/-- The scale-invariant derivatives of the test are bounded by the test itself. -/
lemma excess_cost (k : ℕ) (hM : 1 ≤ M) (hx : 0 ≤ x) :
    (2*|deriv (deriv (excess k M)) x|+6*|deriv (excess k M) x|)*(x+1)^2 ≤ (k+1)*(8*k+18)*M*excess k M x := by
  have M0 : 0 < M := by linarith
  rw [(excess_deriv k M0).2, (excess_deriv (x := x) k M0).1, excess, pow_succ _ k]
  dsimp only
  set v := x+1
  have v0 : 0 < v := by unfold v; linarith
  set D := v^2+M^2 with hD
  have D0 : 0 < D := by positivity
  set G := (v^2/D)^k
  have G0 : 0 ≤ G := by positivity
  have MD : M^2/D ≤ 1 := (div_le_one D0).2 (by rw [hD]; linarith [sq_nonneg v])
  have vD : 2*(M*v)/D ≤ 1 := (div_le_one D0).2 (by linarith [sq_nonneg (M-v)])
  have num : |4*k*M^4+2*M^2*(M^2-3*v^2)| ≤ (4*k+6)*(M^2*D) := by
    have : 0 ≤ (k:ℝ)*(M^2*v^2) := by positivity
    have : 0 ≤ (k:ℝ)*M^4 := by positivity
    have : 0 ≤ M^2*v^2 := by positivity
    have : 0 ≤ M^4 := by positivity
    rw [hD, abs_le]; constructor <;> nlinarith
  have k0 : (0:ℝ) ≤ k := by positivity
  rw [abs_mul (((k:ℝ)+1)*G), abs_mul (((k:ℝ)+1)*G), abs_div, abs_of_pos (by positivity : 0 < D^3),
    abs_of_nonneg (by positivity : 0 ≤ ((k:ℝ)+1)*G), abs_of_nonneg (by positivity : 0 ≤ 2*M^2*v/D^2)]
  calc _ ≤ (2*((k+1)*G*((4*k+6)*(M^2*D)/D^3))+6*((k+1)*G*(2*M^2*v/D^2)))*v^2 := by gcongr
    _ = (k+1)*(G*(v^2/D))*((8*k+12)*(M^2/D)+6*M*(2*(M*v)/D)) := by field_simp; ring
    _ ≤ (k+1)*(G*(v^2/D))*((8*k+12)*1+6*M*1) := by gcongr
    _ ≤ (k+1)*(G*(v^2/D))*((8*k+18)*M) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      nlinarith [mul_nonneg k0 (sub_nonneg.2 hM)]
    _ = _ := by ring

end test

section entries
variable {n : ℕ} {u : ℝ} (hu : 0 < u) (Q : Matrix (Fin n) (Fin n) ℂ) (Z : Noise)
include hu

/-- The first two terms of the count along a complex direction at one entry. -/
lemma entry_direction (i j : Fin n) (z : ℂ) :
    d₁ u Q (single i j z)^2 ≤ ‖z‖^2*sizeX u Q i j^2 ∧
    |d₂ u Q (single i j z) (single i j z)| ≤ ‖z‖^2*((sizeT u Q i j^2+3*sizeX u Q i j^2)/2) := by
  have size (a : Fin n ⊕ Fin n) : ‖res u Q a a‖ = (res u Q a a).im := by
    conv_lhs => rw [res_diag Q hu]
    simp [abs_of_pos (diag_pos Q hu a)]
  have cross := square_entry Q hu (.inr j) (.inl i)
  rw [mul_comm (Complex.im _)] at cross
  change _ ≤ sizeX u Q i j at cross
  have left := square_entry Q hu (.inl i) (.inl i)
  have right := square_entry Q hu (.inr j) (.inr j)
  have a0 := diag_pos Q hu (.inl i)
  have b0 := diag_pos Q hu (.inr j)
  rw [Real.sqrt_mul_self a0.le] at left
  rw [Real.sqrt_mul_self b0.le] at right
  constructor
  · rw [slope_entry _ _ _ hu,← mul_pow,← sq_abs,abs_mul,abs_neg,abs_of_pos hu]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    calc _ ≤ u*(‖z‖*‖(res u Q*res u Q) (.inr j) (.inl i)‖) := by
          rw [← norm_mul]; gcongr; exact Complex.abs_im_le_norm _
      _ = ‖z‖*(u*‖(res u Q*res u Q) (.inr j) (.inl i)‖) := by ring
      _ ≤ _ := by gcongr
  rw [curve_entry _ _ _ hu]
  set C := res u Q*res u Q
  have X := sizeX_sq Q i j hu
  set a := (res u Q (.inl i) (.inl i)).im
  set b := (res u Q (.inr j) (.inr j)).im
  have first : |u*(z^2*(res u Q (.inr j) (.inl i)*C (.inr j) (.inl i))).im| ≤
      ‖z‖^2*(sizeT u Q i j*sizeX u Q i j) := by
    rw [abs_mul,abs_of_pos hu]
    calc _ ≤ u*(‖z‖^2*(sizeT u Q i j*‖C (.inr j) (.inl i)‖)) := by
          gcongr
          exact (Complex.abs_im_le_norm _).trans_eq (by rw [norm_mul,norm_mul,norm_pow]; rfl)
      _ = ‖z‖^2*(sizeT u Q i j*(u*‖C (.inr j) (.inl i)‖)) := by ring
      _ ≤ _ := by have := sizeT_nonneg (η := u) Q i j; gcongr
  have second : |u/2*(res u Q (.inr j) (.inr j)*C (.inl i) (.inl i)
      +res u Q (.inl i) (.inl i)*C (.inr j) (.inr j)).im| ≤ sizeX u Q i j^2 := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < u/2),X]
    have t := (Complex.abs_im_le_norm (res u Q (.inr j) (.inr j)*C (.inl i) (.inl i)
      +res u Q (.inl i) (.inl i)*C (.inr j) (.inr j))).trans (norm_add_le _ _)
    rw [norm_mul,norm_mul,size,size] at t
    calc _ ≤ u/2*(b*‖C (.inl i) (.inl i)‖+a*‖C (.inr j) (.inr j)‖) := by gcongr
      _ = (b*(u*‖C (.inl i) (.inl i)‖)+a*(u*‖C (.inr j) (.inr j)‖))/2 := by ring
      _ ≤ (b*a+a*b)/2 := by gcongr
      _ = _ := by ring
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (‖z‖^2),abs_of_nonneg (sq_nonneg ‖z‖)]
  refine (add_le_add first (mul_le_mul_of_nonneg_left second (sq_nonneg _))).trans ?_
  rw [← mul_add]
  gcongr
  linarith [sq_nonneg (sizeT u Q i j-sizeX u Q i j)]

/-- The second-order terms of all Gaussian coordinates together, by Ward's identity. -/
lemma curvature_sum {α β : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β) :
    ∑ p : Fin n × Fin n × Fin Z.c, (1/2*(α*d₁ u Q (single p.1 p.2.1 (Z.e p.2.2))^2)+
        β*|d₂ u Q (single p.1 p.2.1 (Z.e p.2.2)) (single p.1 p.2.1 (Z.e p.2.2))|) ≤
      (2*α+6*β)*(reg u Q+1)^2/u^2 := by
  have entry (i j : Fin n) : ∑ c : Fin Z.c, (1/2*(α*d₁ u Q (single i j (Z.e c))^2)+
      β*|d₂ u Q (single i j (Z.e c)) (single i j (Z.e c))|) ≤
      (α+3*β)/2*sizeX u Q i j^2+β/2*sizeT u Q i j^2 := by
    refine (sum_le_sum (g := fun c => ‖Z.e c‖^2*((α+3*β)/2*sizeX u Q i j^2+β/2*sizeT u Q i j^2))
      fun c _ => ?_).trans_eq (by rw [← sum_mul,Z.unit,one_mul])
    obtain ⟨first,second⟩ := entry_direction hu Q i j (Z.e c)
    linarith [mul_le_mul_of_nonneg_left first ha,mul_le_mul_of_nonneg_left second hb]
  have R := reg_nonneg hu Q
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type (α₂ := Fin Z.c)]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => entry i j).trans ?_
  rw [← Fintype.sum_prod_type (f := fun k : Fin n × Fin n =>
    (α+3*β)/2*sizeX u Q k.1 k.2^2+β/2*sizeT u Q k.1 k.2^2),sum_add_distrib,← mul_sum,← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left (sum_X Q hu) (by positivity))
    (mul_le_mul_of_nonneg_left (sum_T Q hu) (by positivity))).trans ?_
  rw [← sub_nonneg]
  have e : (2*α+6*β)*(reg u Q+1)^2/u^2-((α+3*β)/2*(2*reg u Q/u)^2+β/2*(2*reg u Q/u^2)) =
      (2*α*(2*reg u Q+1)+β*(11*reg u Q+6))/u^2 := by field_simp; ring
  rw [e]
  positivity

end entries

/-- The mean of f under noise of size t is differentiable in t, for a function with a second-order
expansion l + q. -/
lemma noise_size {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    {l : E → E →ₗ[ℝ] ℝ} {q : E → E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {B C : ℝ} (e : I → E) (hf : ContDiff ℝ 1 f)
    (hB : ∀ Q, ‖f Q‖ ≤ B) (C0 : 0 ≤ C)
    (h : ∀ Q X, |l Q X| ≤ C*‖X‖ ∧ |q Q X X| ≤ C*‖X‖^2 ∧ |f (Q+X)-f Q-l Q X-q Q X X| ≤ C*‖X‖^3) (A : E) :
    Continuous (fun t : ℝ => heat e f (A,t)) ∧ ∀ t, 0 < t →
      Integrable (fun g => ∑ i, q (A+t • noise e g) (e i) (e i)) (std I) ∧
      HasDerivAt (fun t : ℝ => heat e f (A,t))
        (2*t*∫ g, ∑ i, q (A+t • noise e g) (e i) (e i) ∂std I) t := by
  have first (Q) := fderiv_expand C0 (fun X => (h Q X).1) (fun X => (h Q X).2.1) fun X => (h Q X).2.2
  have line (t : ℝ) : HasDerivAt (fun t : ℝ => (A,t)) ((0:E),(1:ℝ)) t :=
    (hasDerivAt_const t A).prodMk (hasDerivAt_id t)
  choose D hD _ using fun t : ℝ => heat_deriv e hf (fun Q => (first Q).2) hB (A,t)
  refine ⟨continuous_iff_continuousAt.mpr fun t => ((hD t).comp_hasDerivAt t (line t)).continuousAt,
    fun t ht => ?_⟩
  obtain ⟨int,time⟩ := heat_time e hf hB (fun Q X => by rw [(first Q).1]; exact (h Q X).2.2)
    (fun Q => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (h Q (e i)).2.1)) ht (hD t)
  exact ⟨int,((hD t).comp_hasDerivAt t (line t)).congr_deriv time⟩

section flow
variable {n : ℕ} (Z : Noise) {u : ℝ} (A : Matrix (Fin n) (Fin n) ℂ)

/-- Derivatives of a function of a single count. -/
lemma single_count {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (r a : Unit → ℝ) :
    fderiv ℝ (fun r : Unit → ℝ => φ (r ())) r a = deriv φ (r ())*a () ∧
    hess (fun r : Unit → ℝ => φ (r ())) r a a = 1/2*(deriv (deriv φ) (r ())*a ()^2) := by
  let P : (Unit → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ()
  have chain {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (r : Unit → ℝ) :
      HasFDerivAt (fun r : Unit → ℝ => ψ (r ())) (deriv ψ (r ()) • P) r :=
    ((hψ.differentiable (by simp) (r ())).hasDerivAt).comp_hasFDerivAt r P.hasFDerivAt
  have d : fderiv ℝ (fun r : Unit → ℝ => φ (r ())) = fun r => deriv φ (r ()) • P :=
    funext fun r => (chain hφ r).fderiv
  have dd := (chain (contDiff_infty_iff_deriv.1 hφ).2 r).smul_const P
  constructor
  · rw [d]; rfl
  · rw [hess_apply,d,dd.fderiv]
    simp [P]; ring

/-- The mean of a test of the count under noise of size t. -/
def noiseMean (u : ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ g : Gauss n Z, φ (reg u (A+perturb Z t g)) ∂std _

/-- **Heat equation for a test of the count.** -/
lemma noiseMean_deriv (hu : 0 < u) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    Continuous (noiseMean Z A u φ) ∧ ∀ t, 0 < t → ∃ D, HasDerivAt (noiseMean Z A u φ) D t ∧
      ∀ c, (∀ x, 0 ≤ x → (2*|deriv (deriv φ) x|+6*|deriv φ x|)*(x+1)^2 ≤ c*φ x) →
        D ≤ 2*t*(c/u^2)*noiseMean Z A u φ t := by
  -- A cutoff above n makes the test compactly supported and is not seen by the counts.
  let β : ContDiffBump (0:ℝ) := ⟨n+1,n+2,by positivity,by linarith⟩
  let ψ := fun x => φ x*β x
  have hψ : ContDiff ℝ ∞ ψ := hφ.mul β.contDiff
  have near (Q : Matrix (Fin n) (Fin n) ℂ) : ψ =ᶠ[𝓝 (reg u Q)] φ := by
    have r0 := reg_nonneg hu Q
    have r1 : reg u Q ≤ n := (reg_le_card hu Q).trans_eq (by simp)
    filter_upwards [Ioo_mem_nhds (by linarith : -1 < reg u Q) (by linarith : reg u Q < n+1)] with y hy
    have one : β y = 1 := β.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_le]
      change -((n:ℝ)+1) ≤ y ∧ y ≤ n+1
      constructor <;> linarith [hy.1,hy.2])
    simp only [ψ,one,mul_one]
  let F : (Unit → ℝ) → ℝ := fun r => ψ (r ())
  have hF : ContDiff ℝ ∞ F := hψ.comp (contDiff_apply ℝ (fun _ : Unit => ℝ) ())
  have cF : HasCompactSupport F :=
    (β.hasCompactSupport.mul_left (f := φ)).comp_homeomorph (Homeomorph.funUnique Unit ℝ)
  let η : Unit → ℝ := fun _ => u
  obtain ⟨C,C0,hC⟩ := test_matrix (n := Fin n) (η := η) (fun _ => hu) hF cF
  let f : Matrix (Fin n) (Fin n) ℂ → ℝ := fun Q => F (regs η Q)
  have val (Q) : f Q = φ (reg u Q) := (near Q).self_of_nhds
  have sf : ContDiff ℝ 1 f := (hψ.comp (reg_smooth hu)).of_le (by simp)
  obtain ⟨B,-,hB⟩ := iter_bound hF cF 0
  have bound (Q) : ‖f Q‖ ≤ B := by simpa using hB (regs η Q)
  let e : Fin n × Fin n × Fin Z.c → Matrix (Fin n) (Fin n) ℂ := fun p => single p.1 p.2.1 (Z.e p.2.2)
  have shift (t : ℝ) (g : Gauss n Z) : A+t • noise e g = A+perturb Z t g := by
    rw [perturb,mat_basis,Complex.coe_smul]; rfl
  have mean (t : ℝ) : heat e f (A,t) = noiseMean Z A u φ t :=
    integral_congr_ae (Eventually.of_forall fun g => by dsimp only; rw [shift,val])
  obtain ⟨cont,diff⟩ := noise_size (l := fun Q => (fderiv ℝ F (regs η Q)).toLinearMap ∘ₗ slope η Q)
    (q := quadForm η F) e sf bound C0 hC A
  rw [show (fun t => heat e f (A,t)) = noiseMean Z A u φ from funext mean] at cont diff
  refine ⟨cont,fun t ht => ?_⟩
  obtain ⟨int,time⟩ := diff t ht
  refine ⟨_,time,fun c hc => ?_⟩
  have diag (Q) : ∑ p, quadForm η F Q (e p) (e p) ≤
      (2*|deriv (deriv φ) (reg u Q)|+6*|deriv φ (reg u Q)|)*(reg u Q+1)^2/u^2 := by
    refine le_trans (sum_le_sum fun p _ => ?_) (curvature_sum hu Q Z (abs_nonneg _) (abs_nonneg _))
    rw [quadForm_apply]
    obtain ⟨-,h2⟩ := single_count hψ (regs η Q) (slope η Q (e p))
    obtain ⟨h1,-⟩ := single_count hψ (regs η Q) (fun j => d₂ (η j) Q (e p) (e p))
    rw [h1,h2]
    change 1/2*(deriv (deriv ψ) (reg u Q)*d₁ u Q (e p)^2)+deriv ψ (reg u Q)*d₂ u Q (e p) (e p) ≤ _
    rw [(near Q).deriv.deriv_eq,(near Q).deriv_eq]
    refine add_le_add ?_ ?_
    · gcongr; exact le_abs_self _
    · exact (le_abs_self _).trans_eq (abs_mul _ _)
  rw [mul_assoc (2*t)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← mean,heat,← integral_const_mul]
  have cont : Continuous fun g : Gauss n Z => f (A+t • noise e g) :=
    sf.continuous.comp (continuous_const.add ((noise_continuous e).const_smul t))
  refine integral_mono int ((Integrable.of_bound cont.aestronglyMeasurable B
    (Eventually.of_forall fun g => bound _)).const_mul _) fun g => ?_
  refine (diag _).trans ?_
  dsimp only
  rw [val]
  exact (div_le_div_of_nonneg_right (hc _ (reg_nonneg hu _)) (by positivity)).trans_eq (by ring)

/-- **Noise at most doubles the test** when its variance is small against u²/M. -/
theorem excess_noise (k : ℕ) (hu : 0 < u) {M : ℝ} (hM : 1 ≤ M) {t : ℝ} (ht : 0 ≤ t)
    (small : 4*((k+1)*(8*k+18))*M*t^2 ≤ u^2) : noiseMean Z A u (excess k M) t ≤ 2*excess k M (reg u A) := by
  obtain ⟨cont,heat⟩ := noiseMean_deriv Z A hu (excess_smooth k (by linarith : 0 < M))
  set f := noiseMean Z A u (excess k M)
  set K : ℝ := (k+1)*(8*k+18)
  have K0 : 0 ≤ K := by positivity
  have f0 : f 0 = excess k M (reg u A) := by simp [f,noiseMean,perturb]
  obtain ⟨s,hs,top⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr ht) cont.continuousOn
  have pos : 0 ≤ f s := integral_nonneg fun g => excess_nonneg
  suffices f s ≤ 2*f 0 from (top ⟨ht,le_rfl⟩).trans (this.trans_eq (by rw [f0]))
  rcases hs.1.eq_or_lt with rfl|s0
  · linarith
  choose! D hD using heat
  obtain ⟨r,hr,slope⟩ := exists_hasDerivAt_eq_slope f D s0 cont.continuousOn fun r hr => (hD r hr.1).1
  have up := (hD r hr.1).2 (K*M) fun x hx => excess_cost k hM hx
  have fr : f r ≤ f s := top ⟨hr.1.le,hr.2.le.trans hs.2⟩
  have rs : 2*r*(K*M/u^2)*s ≤ 1/2 := by
    calc _ ≤ 2*t*(K*M/u^2)*t := by
          have := hr.2.le.trans hs.2; have := hs.2; have := hr.1.le; gcongr
      _ = 4*K*M*t^2/u^2/2 := by ring
      _ ≤ 1/2 := by gcongr; exact (div_le_one (by positivity)).mpr small
  rw [slope,sub_zero,div_le_iff₀ s0] at up
  have r0 := hr.1
  have : 2*r*(K*M/u^2)*f r*s ≤ 1/2*f s := by
    calc _ = 2*r*(K*M/u^2)*s*f r := by ring
      _ ≤ 1/2*f s := mul_le_mul rs fr (integral_nonneg fun g => excess_nonneg) (by norm_num)
  linarith

/-- **Noise tail of the count.** Gaussian noise of variance t² ≤ c_k u²/M lifts a count far below M to M only with small
probability. The power k is free. -/
theorem noise_tail (k : ℕ) (hu : 0 < u) {M : ℝ} (hM : 1 ≤ M) {t : ℝ} (ht : 0 ≤ t)
    (small : 4*((k+1)*(8*k+18))*M*t^2 ≤ u^2) :
    (std (Fin n × Fin n × Fin Z.c)).real {g : Gauss n Z | M ≤ reg u (A+perturb Z t g)} ≤
      2^(k+2)*((reg u A+1)/M)^(2*(k+1)) := by
  have M0 : 0 < M := by linarith
  have mr : Measurable fun g : Gauss n Z => reg u (A+perturb Z t g) :=
    measurable_reg fun i j => measurable_const.add (perturb_meas Z t i j)
  have le_one (x : ℝ) : excess k M x ≤ 1 :=
    pow_le_one₀ (by positivity) ((div_le_one (by positivity)).2 (by linarith [sq_nonneg M]))
  have int : Integrable (fun g : Gauss n Z => excess k M (reg u (A+perturb Z t g))) (std _) :=
    Integrable.of_bound ((excess_smooth k M0).continuous.measurable.comp mr).aestronglyMeasurable 1
      (Eventually.of_forall fun g => (Real.norm_of_nonneg excess_nonneg).trans_le (le_one _))
  have markov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun g : Gauss n Z => excess_nonneg) int ((1/2)^(k+1))
  have incl : {g : Gauss n Z | M ≤ reg u (A+perturb Z t g)} ⊆
      {g | (1/2)^(k+1) ≤ excess k M (reg u (A+perturb Z t g))} := fun g (hg : M ≤ _) => by
    set x := reg u (A+perturb Z t g)
    change _ ≤ ((x+1)^2/((x+1)^2+M^2))^(k+1)
    refine pow_le_pow_left₀ (by norm_num) ?_ _
    rw [div_le_div_iff₀ two_pos (by positivity),one_mul]
    have : M^2 ≤ (x+1)^2 := by gcongr; linarith
    linarith
  have start : excess k M (reg u A) ≤ ((reg u A+1)/M)^(2*(k+1)) := by
    rw [excess, pow_mul, div_pow _ M]
    gcongr
    linarith [sq_nonneg (reg u A+1)]
  have mono := measureReal_mono (μ := std (Fin n × Fin n × Fin Z.c)) incl
  have up := (excess_noise Z A k hu hM ht small).trans (mul_le_mul_of_nonneg_left start zero_le_two)
  change ∫ g : Gauss n Z, _ ∂std _ ≤ _ at up
  have h := mono.trans ((le_div_iff₀' (by positivity : (0:ℝ) < (1/2)^(k+1))).2 (markov.trans up))
  refine h.trans_eq ?_
  rw [one_div, inv_pow, div_inv_eq_mul]; ring

end flow
end SparseEdge.MicroLaw.Replace
