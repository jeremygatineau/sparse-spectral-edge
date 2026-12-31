module

public import SparseEdge.Noise.TraceTrial

@[expose] public section


/-! # The conditional Bernoulli second moment at a noisy minor

The Gaussian part of a newly inserted list is retained exactly in
the first moment. The reference second moment uses only the bits of
the inserted list, with the full noisy resolvent of the minor. -/
noncomputable section
open MeasureTheory Matrix Finset Filter Real
open scoped NNReal
namespace SparseEdge.TraceLaw.Noisy.Trial
open MicroLaw MicroLaw.Drift MicroLaw.Signed MicroLaw.Signed.NoisyClose Green Green.Micro Resolvent SingularValues
variable {n : ℕ} {d : ℝ≥0} {L : ℝ} (S : Trial d n L)

abbrev σ (M : Draw n S.F) := S.B M + S.r
abbrev D (M : Draw n S.F) := diagSq (size n) S.η (S.mat M)
abbrev inc (M : Draw n S.F) := inForm d S.p (herm (S.mat M)) S.η
abbrev sq (M : Draw n S.F) := ∫ y, S.inc M y^2 ∂bitLaw (Fin n) S.p
abbrev bitMean (M : Draw n S.F) := S.η+alpha n d S.p*S.B M
abbrev varianceSum := alpha n d S.p+S.intensity/√(size n)
abbrev mean (M : Draw n S.F) := S.η+S.varianceSum*S.B M
include S

/-- The variance of an entry is close to `1/n`, and the fourth moment of an entry to `1/(dn)`. -/
lemma variance : alpha n d S.p ∈ Set.Icc 0 1 ∧ 1-alpha n d S.p ≤ 1/L^10 ∧
    gamma n d S.p ≤ 1/d ∧ 1/d-gamma n d S.p ≤ 1/L^10 := by
  have np := size_pos n; have L1 := S.L1; have dp := zero_lt_one.trans S.deg
  have dL := S.d_le; have big := S.size_le; have room := S.room
  obtain ⟨s0,s1⟩ := S.window
  have hn : (d:ℝ) ≤ size n := by scale
  obtain ⟨a0,a1,a2,g0,g1,g2⟩ := coeffs S.deg hn s0
  have x : S.s/√(size n) ≤ 1/L^12 := by
    refine (div_le_div_of_nonneg_right s1 (by positivity)).trans ?_
    scale
  have y : S.s^2/size n ≤ 1/L^12 := by
    refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ s0 s1 2) np.le).trans ?_
    scale
  have w : (d:ℝ)/size n ≤ 1/L^12 := by scale
  have fine : 10*(1/L^12) ≤ 1/L^10 := by scale
  have := (abs_le.1 a2).1
  rw [add_div,mul_div_assoc] at this
  refine ⟨⟨a0,a1⟩,by linarith,g1,g2.trans ((div_le_self (by positivity) S.deg.le).trans ?_)⟩
  rw [mul_div_assoc]; linarith

lemma extra : 0 ≤ S.intensity/√(size n) ∧ S.intensity/√(size n) ≤ 1/L^10 := by
  have := size_pos n
  refine ⟨div_nonneg S.admissible.1 (sqrt_nonneg _),?_⟩
  refine (div_le_div_of_nonneg_right S.admissible.2 (sqrt_nonneg _)).trans ?_
  have := S.room; have := S.L1
  scale

lemma variance_close : |1-S.varianceSum| ≤ 1/L^10 := by
  rw [varianceSum,abs_le]
  constructor <;> linarith [S.extra.1,S.extra.2,S.variance.1.2,S.variance.2.1]

lemma drift_eq : S.ω = 1-S.varianceSum/‖S.z‖^2 := by
  unfold ω drift TraceLaw.drift varianceSum p
  rw [add_div,sub_add_eq_sub_sub]

variable {S} {M : Draw n S.F}

lemma B0 : 0 ≤ S.B M := normTrace_nonneg S.ηp _ (size_pos n).le
lemma σ_pos : 0 < S.σ M := add_pos_of_nonneg_of_pos B0 S.rp
lemma r_le : S.r ≤ S.σ M := le_add_of_nonneg_left B0
lemma B_le : S.B M ≤ S.σ M := le_add_of_nonneg_right S.rp.le
lemma h_le : S.h ≤ S.σ M := by linarith [S.order.2.1,S.rp,r_le (S := S) (M := M)]
lemma θ_σ : S.h ≤ S.θ*S.σ M := by rw [S.h_eq]; have := S.θ_pos; gcongr; exact r_le
lemma η_le : S.η ≤ 1/L^10*S.σ M := by
  have := S.L0; have := S.fine; have := S.rp
  calc _ ≤ S.r/L^100 := S.order.1
    _ = 1/L^100*S.r := by ring
    _ ≤ 1/L^10*S.r := by gcongr
    _ ≤ _ := by gcongr; exact r_le

lemma η_r : S.η ≤ S.r/1024 := by
  have := S.rp; have := S.L1
  refine S.order.1.trans ?_
  scale


lemma diag_le (hM : M ∈ S.good) (i : Copy n) :
    (res S.η (S.mat M) i i).im ≤ L*S.σ M := by
  have h : (res S.η (S.mat M) i i).im ≤ L*((1+reg S.η (S.mat M))/(size n*S.η)+S.η) :=
    le_of_not_gt fun hi => hM.1 ⟨i,hi⟩
  rw [add_div] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ S.L0.le)
  change S.h+S.B M+S.η ≤ _
  linarith [S.order.2.1,S.rp,η_r (S := S)]

lemma D_le (hM : M ∈ S.good) : 0 ≤ S.D M ∧ S.D M ≤ (L*S.σ M)^2 :=
  square_bound S.ηp _ (size_pos n) (by unfold size; push_cast; linarith) fun i => diag_le hM (.inl i)

/-- **The Ward identity** for the second moment of the incoming form, with the exact variances. -/
lemma second_ward (M : Draw n S.F) :
    0 ≤ S.sq M-(S.bitMean M^2+gamma n d S.p*S.D M) ∧ S.sq M-(S.bitMean M^2+gamma n d S.p*S.D M) ≤ 2*(S.h*S.B M) := by
  have np := size_pos n; have ηp := S.ηp
  let Q := S.mat M
  have t : ∑ i, imagBlock (herm Q) S.η Sum.inl i i = size n*S.B M := by
    rw [B,normTrace_diag ηp,mul_div_cancel₀ _ np.ne']; rfl
  have e : quadMean d S.p (imagBlock (herm Q) S.η Sum.inl) S.η = S.bitMean M := by
    rw [quadMean,t]; unfold bitMean alpha; ring
  have f : gamma n d S.p*S.D M = bitVar d S.p*bitSlope d S.p^2*(∑ i, imagBlock (herm Q) S.η Sum.inl i i^2) := by
    unfold D diagSq gamma; field_simp; rfl
  have q : S.sq M = ∫ x, quadratic d S.p (imagBlock (herm Q) S.η Sum.inl) S.η x^2 ∂bitLaw (Fin n) S.p := rfl
  rw [q,quadratic_second,e,f,add_sub_cancel_left]
  refine ⟨integral_nonneg fun _ => sq_nonneg _,(cross_bound d S.p _).trans ?_⟩
  have a : bitVar d S.p ≤ 1/size n := (le_div_iff₀' np).2 S.variance.1.2
  have z : (∑ i, ∑ j, imagBlock (herm Q) S.η Sum.inl i j^2) ≤ size n*S.B M/S.η := by
    rw [le_div_iff₀' ηp,← t]
    exact imagBlock_frobenius (herm_isHermitian Q) ηp Sum.inl_injective
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (bitVar_nonneg _ _) a 2)
    zero_le_two) z (by positivity) (by positivity)).trans_eq ?_
  unfold h; field_simp

/-- The Ward identity up to small multiples of the squared scale. -/
lemma ward (hM : M ∈ S.good) : |S.sq M-(S.B M^2+S.D M/d)| ≤ (2*S.θ+1/L^2)*S.σ M^2 := by
  have L1 := S.L1; have L0 := S.L0; have dp := zero_lt_one.trans S.deg; have ηp := S.ηp
  have s0 := σ_pos (S := S) (M := M)
  have B0 : 0 ≤ S.B M := B0
  have Bs := B_le (S := S) (M := M)
  obtain ⟨⟨a0,a1⟩,a2,g1,g2⟩ := S.variance
  obtain ⟨w0,w1⟩ := second_ward (S := S) M
  have D := D_le hM
  have hθ : S.h*S.B M ≤ S.θ*S.σ M^2 :=
    (mul_le_mul θ_σ Bs B0 (mul_pos S.θ_pos s0).le).trans_eq (by ring)
  have hη := η_le (S := S) (M := M)
  have l0 : 0 < 1/L^10 := by positivity
  set l := 1/L^10
  have mean : |S.bitMean M^2-S.B M^2| ≤ l*S.σ M*(3*S.σ M) := by
    have x : (1-alpha n d S.p)*S.B M ≤ l*S.σ M := mul_le_mul a2 Bs B0 (by positivity)
    have x0 : 0 ≤ (1-alpha n d S.p)*S.B M := mul_nonneg (by linarith) B0
    have y := mul_le_of_le_one_left B0 a1
    have y0 := mul_nonneg a0 B0
    have z : l*S.σ M ≤ S.σ M := by scale
    rw [sq_sub_sq,mul_comm]
    exact Size.mul (abs_le.2 ⟨by linarith,by linarith⟩) (abs_le.2 ⟨by linarith,by linarith⟩)
  have diag : |(1/(d:ℝ)-gamma n d S.p)*S.D M| ≤ l*(L*S.σ M)^2 :=
    Size.mul (abs_le.2 ⟨by linarith [l0],g2⟩) ((abs_of_nonneg D.1).trans_le D.2)
  have fine : l*S.σ M*(3*S.σ M)+l*(L*S.σ M)^2 ≤ 1/L^2*S.σ M^2 := by
    calc _ = l*(3+L^2)*S.σ M^2 := by ring
      _ ≤ l*(3*L^2+L^2)*S.σ M^2 := by gcongr; nlinarith
      _ = 4*L^2*l*S.σ M^2 := by ring
      _ ≤ _ := by gcongr ?_*_; scale
  have m := abs_le.1 mean
  have dg := abs_le.1 diag
  have : S.D M/d = 1/d*S.D M := by ring
  rw [abs_le]; constructor <;> linarith

/-- The mean of the squared incoming form at a good minor. -/
lemma second_crude (hM : M ∈ S.good) : 0 ≤ S.sq M ∧ S.sq M ≤ L^3*S.σ M^2 := by
  have L1 := S.L1; have L0 := S.L0; have s0 := σ_pos (S := S) (M := M)
  refine ⟨integral_nonneg fun _ => sq_nonneg _,?_⟩
  have D := D_le hM
  have w := (abs_le.1 (ward hM)).2
  have B2 := pow_le_pow_left₀ B0 (B_le (S := S) (M := M)) 2
  have dD : S.D M/d ≤ S.D M := div_le_self D.1 S.deg.le
  have t : 2*S.θ+1/L^2 ≤ 1 := by
    have := S.θ_le; have : 1/L^2 ≤ 1/2 := by scale
    linarith
  have := mul_le_mul_of_nonneg_right t (sq_nonneg (S.σ M))
  calc _ ≤ (2+L^2)*S.σ M^2 := by linarith
    _ ≤ L^3*S.σ M^2 := by gcongr; nlinarith

/-- The integrand of `exchange` is the cubic one, up to small multiples of the sizes of the tests. -/
lemma integrand (hM : M ∈ S.good) (F G : ℝ) :
    |(F*(S.η-S.ω*S.B M-S.B M*S.sq M)+G*(S.sq M-coeff d*S.B M^2))-
      (F*(S.mean M/‖S.z‖^2-S.B M-S.mean M*S.sq M/(‖S.z‖^2)^2)+G/(d-1)*(S.D M-S.sq M))| ≤
      1/L*(|F| *(S.η+S.σ M^3))+coeff d*(|G| *((2*S.θ+1/L^2)*S.σ M^2)) := by
  have L1 := S.L1; have L0 := S.L0; have ηp := S.ηp; have s0 := σ_pos (S := S) (M := M)
  have dp := zero_lt_one.trans S.deg
  have d1 : (d:ℝ)-1 ≠ 0 := by linarith [S.deg]
  have c0 := zero_lt_one.trans_le (one_le_coeff S.deg)
  have B0 : 0 ≤ S.B M := B0
  have Bs := B_le (S := S) (M := M)
  have hη := η_le (S := S) (M := M)
  have a2 := abs_le.mp S.variance_close
  obtain ⟨Q0,Q1⟩ := second_crude hM
  have shift := S.shift.trans S.fine
  have z := abs_le.1 shift
  set q := ‖S.z‖^2
  have l0 : 0 < 1/L^10 := by positivity
  set l := 1/L^10
  have l1 : l ≤ 1/100 := by scale
  have q0 : 1/2 ≤ q := by linarith
  have q2 : 1/4 ≤ q^2 := by nlinarith
  have i₁ : |1-1/q| ≤ 2*l := by
    rw [show 1-1/q = (q-1)/q by field_simp,abs_div,abs_of_pos (by linarith : 0 < q),div_le_iff₀ (by linarith)]
    nlinarith [shift]
  have i₂ : |S.mean M/q^2-S.B M| ≤ 20*l*S.σ M := by
    have m : |S.mean M-q^2*S.B M| ≤ 5*l*S.σ M := by
      have x : |1-q^2| ≤ l*3 := by
        rw [show 1-q^2 = -((q-1)*(1+q)) by ring,abs_neg]
        exact Size.mul shift (abs_le.2 ⟨by linarith,by linarith⟩)
      have y : |(1-q^2)*S.B M| ≤ l*3*S.σ M := Size.mul x ((abs_of_nonneg B0).trans_le Bs)
      have w : (1-S.varianceSum)*S.B M ≤ l*S.σ M := mul_le_mul a2.2 Bs B0 l0.le
      have w0 : -l*S.σ M ≤ (1-S.varianceSum)*S.B M := by
        have := mul_le_mul_of_nonneg_right a2.1 B0
        linarith [mul_le_mul_of_nonneg_left Bs l0.le]
      unfold mean
      have := abs_le.1 y
      rw [abs_le]; constructor <;> linarith
    rw [show S.mean M/q^2-S.B M = (S.mean M-q^2*S.B M)/q^2 by field_simp,abs_div,abs_of_pos (by positivity : 0 < q^2),
      div_le_iff₀ (by positivity)]
    nlinarith [mul_pos l0 s0]
  have e : S.ω = 1-S.varianceSum/q := S.drift_eq
  have split : (F*(S.η-S.ω*S.B M-S.B M*S.sq M)+G*(S.sq M-coeff d*S.B M^2))-
      (F*(S.mean M/q-S.B M-S.mean M*S.sq M/q^2)+G/(d-1)*(S.D M-S.sq M)) =
      F*(S.η*(1-1/q)+(S.mean M/q^2-S.B M)*S.sq M)+coeff d*(G*(S.sq M-(S.B M^2+S.D M/d))) := by
    rw [e]; unfold coeff mean; field_simp; ring
  rw [split]
  refine Size.add ?_ (Size.mul (abs_of_pos c0).le (Size.mul le_rfl (ward hM)))
  refine (Size.mul le_rfl (Size.add (Size.mul (abs_of_pos ηp).le i₁)
    (Size.mul i₂ ((abs_of_nonneg Q0).trans_le Q1)))).trans ?_
  have x : S.η*(2*l) ≤ 1/L*S.η := by scale
  have y : 20*l*S.σ M*(L^3*S.σ M^2) ≤ 1/L*S.σ M^3 := by scale
  calc _ ≤ |F| *(1/L*S.η+1/L*S.σ M^3) := by gcongr
    _ = _ := by ring

end SparseEdge.TraceLaw.Noisy.Trial
