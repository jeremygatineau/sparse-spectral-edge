module

public import SparseEdge.TraceLaw.Exchange

@[expose] public section


/-! # The cubic balance

The Ward identity expresses the mean `𝖰` of the squared incoming form by the trace and the mean square of the
diagonal: `𝖰 = B² + D/d + O((θ+L⁻²)σ²)` (`ward`). So `D` disappears from `exchange`, and with `c = d/(d-1)` it reads

  `E f(B) (η - ω B - B 𝖰) + E g(B) (𝖰 - c B²) = O(θ)`

up to a small multiple of `E |f(B)| (η+σ³) + E |g(B)| σ²` (`balance`). It is used twice. For `f = 0` it bounds
`E 𝖰/σ²` by a constant (`second_le`). For `g(t) = t f(t)` the unknown `𝖰` cancels, and only the cubic
`η - ω B - c B³` remains (`cubic`). -/
noncomputable section
open MeasureTheory Matrix Finset Filter Topology Real
open scoped NNReal
namespace SparseEdge.TraceLaw
open MicroLaw Resolvent
open MicroLaw.Signed MicroLaw.Signed.NoisyClose MicroLaw.Drift Green Green.Micro SingularValues
namespace Stage
variable {d : ℝ≥0} {n : ℕ} {L a T : ℝ} {S : Stage d n L} {f g : ℝ → ℝ} {M : Sample n}

/-- **The Ward identity** for the second moment of the incoming form, with the exact variances. -/
lemma second_ward (M : Sample n) :
    0 ≤ S.sq M-(S.μ M^2+gamma n d S.p*S.D M) ∧ S.sq M-(S.μ M^2+gamma n d S.p*S.D M) ≤ 2*(S.h*S.B M) := by
  have np := size_pos n; have ηp := S.ηp
  let Q := core d S.p S.z M
  have t : ∑ i, imagBlock (herm Q) S.η Sum.inl i i = size n*S.B M := by
    rw [B,normTrace_diag ηp,mul_div_cancel₀ _ np.ne']; rfl
  have e : quadMean d S.p (imagBlock (herm Q) S.η Sum.inl) S.η = S.μ M := by
    rw [quadMean,t]; unfold μ alpha; ring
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
  have mean : |S.μ M^2-S.B M^2| ≤ l*S.σ M*(3*S.σ M) := by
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
      (F*(S.μ M/‖S.z‖^2-S.B M-S.μ M*S.sq M/(‖S.z‖^2)^2)+G/(d-1)*(S.D M-S.sq M))| ≤
      1/L*(|F| *(S.η+S.σ M^3))+coeff d*(|G| *((2*S.θ+1/L^2)*S.σ M^2)) := by
  have L1 := S.L1; have L0 := S.L0; have ηp := S.ηp; have s0 := σ_pos (S := S) (M := M)
  have dp := zero_lt_one.trans S.deg
  have d1 : (d:ℝ)-1 ≠ 0 := by linarith [S.deg]
  have c0 := zero_lt_one.trans_le (one_le_coeff S.deg)
  have B0 : 0 ≤ S.B M := B0
  have Bs := B_le (S := S) (M := M)
  have hη := η_le (S := S) (M := M)
  obtain ⟨⟨a0,a1⟩,a2,-⟩ := S.variance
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
  have i₂ : |S.μ M/q^2-S.B M| ≤ 20*l*S.σ M := by
    have m : |S.μ M-q^2*S.B M| ≤ 5*l*S.σ M := by
      have x : |1-q^2| ≤ l*3 := by
        rw [show 1-q^2 = -((q-1)*(1+q)) by ring,abs_neg]
        exact Size.mul shift (abs_le.2 ⟨by linarith,by linarith⟩)
      have y : |(1-q^2)*S.B M| ≤ l*3*S.σ M := Size.mul x ((abs_of_nonneg B0).trans_le Bs)
      have w : (1-alpha n d S.p)*S.B M ≤ l*S.σ M := mul_le_mul a2 Bs B0 l0.le
      have w0 : 0 ≤ (1-alpha n d S.p)*S.B M := mul_nonneg (by linarith) B0
      have := abs_le.1 y
      rw [abs_le]; constructor <;> linarith
    rw [show S.μ M/q^2-S.B M = (S.μ M-q^2*S.B M)/q^2 by field_simp,abs_div,abs_of_pos (by positivity : 0 < q^2),
      div_le_iff₀ (by positivity)]
    nlinarith [mul_pos l0 s0]
  have e : S.ω = 1-alpha n d S.p/q := rfl
  have split : (F*(S.η-S.ω*S.B M-S.B M*S.sq M)+G*(S.sq M-coeff d*S.B M^2))-
      (F*(S.μ M/q-S.B M-S.μ M*S.sq M/q^2)+G/(d-1)*(S.D M-S.sq M)) =
      F*(S.η*(1-1/q)+(S.μ M/q^2-S.B M)*S.sq M)+coeff d*(G*(S.sq M-(S.B M^2+S.D M/d))) := by
    rw [e]; unfold coeff μ; field_simp; ring
  rw [split]
  refine Size.add ?_ (Size.mul (abs_of_pos c0).le (Size.mul le_rfl (ward hM)))
  refine (Size.mul le_rfl (Size.add (Size.mul (abs_of_pos ηp).le i₁)
    (Size.mul i₂ ((abs_of_nonneg Q0).trans_le Q1)))).trans ?_
  have x : S.η*(2*l) ≤ 1/L*S.η := by scale
  have y : 20*l*S.σ M*(L^3*S.σ M^2) ≤ 1/L*S.σ M^3 := by scale
  calc _ ≤ |F| *(1/L*S.η+1/L*S.σ M^3) := by gcongr
    _ = _ := by ring

/-- **The balance.** -/
theorem balance (upper : S.Upper) {b : ℝ} (E : S.Tests a T f fun t => g t/(d-1)) (hg : ∀ t, 0 ≤ t → |g t| ≤ b/(t+S.r)^2) :
    |∫ M in S.good, f (S.B M)*(S.η-S.ω*S.B M-S.B M*S.sq M)+g (S.B M)*(S.sq M-coeff d*S.B M^2) ∂S.minorLaw| ≤
      S.θ*(1600*a*(1+∫ M in S.near T, S.sq M/S.σ M^2 ∂S.minorLaw)+4+2*coeff d*b)+
        2*coeff d/L*∫ M in S.good, |f (S.B M)| *(S.η+S.σ M^3)+|g (S.B M)| *S.σ M^2 ∂S.minorLaw := by
  have L1 := S.L1; have L0 := S.L0; have θ0 := S.θ_pos; have ηp := S.ηp
  have c1 := one_le_coeff S.deg
  have d1 : 0 < (d:ℝ)-1 := by linarith [S.deg]
  have b0 : 0 ≤ b := by
    have := (abs_nonneg _).trans (hg 0 le_rfl)
    rwa [le_div_iff₀ (by have := S.rp; positivity),zero_mul] at this
  have X := E.exchange upper
  set N := ∫ M in S.near T, S.sq M/S.σ M^2 ∂S.minorLaw
  let I (M : Sample n) := f (S.B M)*(S.η-S.ω*S.B M-S.B M*S.sq M)+g (S.B M)*(S.sq M-coeff d*S.B M^2)
  let I' (M : Sample n) := f (S.B M)*(S.μ M/‖S.z‖^2-S.B M-S.μ M*S.sq M/(‖S.z‖^2)^2)+g (S.B M)/(d-1)*(S.D M-S.sq M)
  let J (M : Sample n) := |f (S.B M)| *(S.η+S.σ M^3)+|g (S.B M)| *S.σ M^2
  have key : ∫ M in S.good, |I M-I' M|+1/L*S.load f (fun t => g t/(d-1)) M ∂S.minorLaw ≤
      2*coeff d*b*S.θ+∫ M in S.good, 2*coeff d/L*J M ∂S.minorLaw := by
    refine set_mean_le (by positivity) fun M hM => ?_
    have s0 := σ_pos (S := S) (M := M)
    have G : |g (S.B M)| *S.σ M^2 ≤ b := (le_div_iff₀ (by positivity)).1 (hg _ B0)
    have e : |g (S.B M)/((d:ℝ)-1)| ≤ coeff d*|g (S.B M)| := by
      rw [abs_div,abs_of_pos d1,div_eq_mul_one_div,mul_comm]
      gcongr
      exact S.inv_le
    refine (add_le_add (integrand hM (f (S.B M)) (g (S.B M))) (le_refl _)).trans ?_
    have g1 := mul_le_mul_of_nonneg_right e (sq_nonneg (S.σ M))
    have k1 : 1/L^2 ≤ 1/L := by scale
    unfold load
    have F0 : 0 ≤ |f (S.B M)| := abs_nonneg _
    have G0 : 0 ≤ |g (S.B M)| := abs_nonneg _
    calc _ = 1/L*(|f (S.B M)| *(S.η+S.σ M^3))+1/L*(|f (S.B M)| *S.σ M^3)+2*coeff d*S.θ*(|g (S.B M)| *S.σ M^2)+
          coeff d*(1/L^2*(|g (S.B M)| *S.σ M^2))+1/L*(|g (S.B M)/((d:ℝ)-1)| *S.σ M^2) := by ring
      _ ≤ 1/L*(|f (S.B M)| *(S.η+S.σ M^3))+1/L*(|f (S.B M)| *(S.η+S.σ M^3))+2*coeff d*S.θ*b+
          coeff d*(1/L*(|g (S.B M)| *S.σ M^2))+1/L*(coeff d*|g (S.B M)| *S.σ M^2) := by
        gcongr; linarith
      _ = 2/L*(|f (S.B M)| *(S.η+S.σ M^3))+2*coeff d*b*S.θ+2*coeff d/L*(|g (S.B M)| *S.σ M^2) := by ring
      _ ≤ 2*coeff d/L*(|f (S.B M)| *(S.η+S.σ M^3))+2*coeff d*b*S.θ+2*coeff d/L*(|g (S.B M)| *S.σ M^2) := by
        gcongr; linarith
      _ = _ := by ring
  rw [FiniteMean.add,integral_const_mul,integral_const_mul] at key
  have diff : |∫ M in S.good, I M ∂S.minorLaw| ≤
      |∫ M in S.good, I' M ∂S.minorLaw|+∫ M in S.good, |I M-I' M| ∂S.minorLaw := by
    have := FiniteMean.abs_le (P := S.minorLaw.restrict S.good) fun M => le_refl |I M-I' M|
    rw [FiniteMean.sub] at this
    linarith [abs_sub_abs_le_abs_sub (∫ M in S.good, I M ∂S.minorLaw) (∫ M in S.good, I' M ∂S.minorLaw)]
  change |∫ M in S.good, I M ∂S.minorLaw| ≤ _
  change |∫ M in S.good, I' M ∂S.minorLaw| ≤ _ at X
  linarith

/-! ### The two applications -/

/-- **The second moment.** On good minors with a small trace, `𝖰/σ²` has a bounded mean. -/
theorem second_le (upper : S.Upper) (hL : 4752*coeff d ≤ L) (hr : S.r ≤ T) (hT : 4*T ≤ 1/L^39) :
    ∫ M in S.near T, S.sq M/S.σ M^2 ∂S.minorLaw ≤ 72*coeff d := by
  have L1 := S.L1; have L0 := S.L0; have θ0 := S.θ_pos; have rp := S.rp
  have T0 := rp.trans_le hr
  have c1 := one_le_coeff S.deg
  have d1 : 0 < (d:ℝ)-1 := by linarith [S.deg]
  have g1 (t : ℝ) (t0 : 0 ≤ t) : |weight (2*T) S.r t| ≤ 1/(t+S.r)^2 := by
    rw [abs_of_nonneg weight_nonneg,weight,← one_mul (1/(t+S.r)^2)]
    exact mul_le_mul (cut_le (by positivity) t0) (by field_simp; rfl) (mul_self_nonneg _) zero_le_one
  have E : S.Tests 0 (4*T) 0 fun t => weight (2*T) S.r t/(d-1) := by
    refine ⟨fun t t0 => ⟨by positivity,by simp,0,by simp⟩,fun t t0 => ?_,fun t ht => ⟨rfl,by
      rw [(test_zero (δ := 0) (T := 2*T) (by positivity) (by linarith)).1,zero_div]⟩,le_rfl,L0.le,by linarith,hT⟩
    have := (weight_jet rp (by linarith : S.r ≤ 2*T) t0).affine (1/(d-1)) 0
    simp only [add_zero,one_div_mul_eq_div] at this
    refine this.mono ?_ this.pos le_rfl
    rw [abs_zero,add_zero,abs_of_pos (by positivity),
      show 1/((d:ℝ)-1)*(4752/(t+S.r)^2) = 4752*(1/((d:ℝ)-1))/(t+S.r)^2 by ring]
    gcongr
    exact (mul_le_mul_of_nonneg_left S.inv_le (by norm_num)).trans hL
  have X := (le_abs_self _).trans (balance upper E g1)
  simp only [Pi.zero_apply,zero_mul,abs_zero,zero_add,mul_zero] at X
  have J : ∫ M in S.good, |weight (2*T) S.r (S.B M)| *S.σ M^2 ∂S.minorLaw ≤ 1 := by
    refine (set_mean_le (g := 0) zero_le_one fun M _ => ?_).trans_eq (by simp)
    have s0 := σ_pos (S := S) (M := M)
    simpa using (le_div_iff₀ (by positivity)).1 (g1 _ B0)
  have low : ∫ M in S.near T, S.sq M/S.σ M^2 ∂S.minorLaw ≤ 36*coeff d+
      ∫ M in S.good, 36*(weight (2*T) S.r (S.B M)*(S.sq M-coeff d*S.B M^2)) ∂S.minorLaw := by
    have sub : S.good ∩ S.near T = S.near T := Set.inter_eq_right.2 Set.inter_subset_left
    rw [← sub,← setIntegral_indicator (Set.toFinite _).measurableSet]
    refine set_mean_le (by positivity) fun M hM => ?_
    have s0 := σ_pos (S := S) (M := M)
    have Q0 := (second_crude hM).1
    have w : weight (2*T) S.r (S.B M)*S.B M^2 ≤ 1 := by
      have := (le_div_iff₀ (by positivity)).1 (g1 _ (B0 (S := S) (M := M)))
      rw [abs_of_nonneg weight_nonneg] at this
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ B0 B_le 2) weight_nonneg).trans this
    have : (S.near T).indicator (fun M => S.sq M/S.σ M^2) M ≤ 36*(weight (2*T) S.r (S.B M)*S.sq M) := by
      refine Set.indicator_apply_le' (fun hM => ?_) fun _ => mul_nonneg (by norm_num) (mul_nonneg weight_nonneg Q0)
      have := le_cut (by positivity : 0 < 2*T) B0 hM.2
      calc _ = 36*(1/36*(1/S.σ M*(1/S.σ M))*S.sq M) := by field_simp
        _ ≤ _ := by unfold weight; gcongr
    linarith [mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ 36*coeff d)]
  rw [integral_const_mul] at low
  have t₁ : S.θ*(4+2*coeff d*1) ≤ 1/1024*(6*coeff d) := by gcongr; exacts [S.θ_le,by linarith]
  have t₂ : 2*coeff d/L*∫ M in S.good, |weight (2*T) S.r (S.B M)| *S.σ M^2 ∂S.minorLaw ≤ 2*coeff d/100*1 := by gcongr
  linarith

/-- Allowing the root cube bound to grow by a factor of `A` reduces the coercivity by the same factor. -/
lemma coercive_scaled {A : ℝ} (A1 : 1 ≤ A) (root : Root d S.η S.ω S.r)
    (cube : S.r^3 ≤ 3*A*S.η) {δ t : ℝ} (δ0 : 0 < δ) (t0 : 0 ≤ t) :
    δ/(13*A)*(|test δ T S.r t| *(S.η+(t+S.r)^3)) ≤ test δ T S.r t*(S.η-S.ω*t-coeff d*t^3) := by
  have Ap := zero_lt_one.trans_le A1
  have rp := S.rp; have ηp := S.ηp; have c1 := one_le_coeff S.deg
  have w0 : 0 ≤ weight T S.r t*(1/(t+S.r)) := mul_nonneg weight_nonneg (by positivity)
  have size : 1/(13*A)*(S.η+(t+S.r)^3) ≤ (t+S.r)*(S.η/S.r+coeff d*t*(t+S.r)) := by
    have a : S.η ≤ (t+S.r)*(S.η/S.r) := by
      calc S.η = S.r*(S.η/S.r) := by field_simp
        _ ≤ _ := by gcongr; linarith
    have b : 1*(t*(t+S.r)^2) ≤ coeff d*(t*(t+S.r)^2) := by gcongr
    have x : S.r*(t+S.r)^2 ≤ t*(t+S.r)^2+12*A*S.η := by
      have : 0 ≤ A*S.η := by positivity
      rcases le_total S.r t with h | h
      · have : S.r*(t+S.r)^2 ≤ t*(t+S.r)^2 := by gcongr
        linarith
      · have : S.r*(t+S.r)^2 ≤ S.r*(S.r+S.r)^2 := by gcongr
        have : 0 ≤ t*(t+S.r)^2 := by positivity
        linarith [cube]
    rw [one_div,inv_mul_le_iff₀ (by positivity)]
    have u := mul_le_mul_of_nonneg_left a Ap.le
    have v := mul_le_mul_of_nonneg_left b Ap.le
    linarith [mul_le_mul_of_nonneg_right A1 ηp.le,
      mul_le_mul_of_nonneg_right A1 (by positivity : 0 ≤ t*(t+S.r)^2),
      show 0 ≤ A*(t*(t+S.r)^2) by positivity]
  have factor : S.η-S.ω*t-coeff d*t^3 = gap S.r t*((t+S.r)*((t+S.r)*(S.η/S.r+coeff d*t*(t+S.r)))/(t+S.r)) := by
    have e : S.η/S.r = coeff d*S.r^2+S.ω := by rw [div_eq_iff rp.ne',← root.2]; ring
    have : S.r+t ≠ 0 := by positivity
    have : t+S.r ≠ 0 := by positivity
    rw [e,gap]; field_simp
    linear_combination -(S.r+t)*root.2
  have sign := (bend_sign δ0.le (gap S.r t)).1
  have s0 : t+S.r ≠ 0 := by positivity
  have pos : 0 ≤ gap S.r t*bend δ (gap S.r t) := sign.trans' (by positivity)
  rw [factor,test,abs_mul,abs_of_nonneg w0,mul_div_cancel_left₀ _ s0]
  calc _ = δ*|bend δ (gap S.r t)| *(weight T S.r t*(1/(t+S.r)))*(1/(13*A)*(S.η+(t+S.r)^3)) := by ring
    _ ≤ gap S.r t*bend δ (gap S.r t)*(weight T S.r t*(1/(t+S.r)))*((t+S.r)*(S.η/S.r+coeff d*t*(t+S.r))) := by
      gcongr
    _ = _ := by ring

/-- The test has the sign of the cubic, which controls the width and the cube of the scale. -/
lemma coercive (H : S.Rooted) {δ t : ℝ} (δ0 : 0 < δ) (t0 : 0 ≤ t) :
    δ/13*(|test δ T S.r t| *(S.η+(t+S.r)^3)) ≤ test δ T S.r t*(S.η-S.ω*t-coeff d*t^3) := by
  simpa only [mul_one] using coercive_scaled (A := 1) le_rfl H.root (by simpa using H.cube) (T := T) δ0 t0

/-- The cubic estimate absorbs the balance error when the slack grows proportionally to `A`. -/
theorem cubic_scaled (upper : S.Upper) {A : ℝ} (A1 : 1 ≤ A) (root : Root d S.η S.ω S.r)
    (cube : S.r^3 ≤ 3*A*S.η) {δ : ℝ} (δ0 : 0 < δ) (δ1 : δ ≤ 1) (hL : 10^11*A*coeff d ≤ δ*L)
    (hr : S.r ≤ T) (hT : 8*T ≤ 1/L^39) :
    ∫ M in S.good, |test δ T S.r (S.B M)| *(S.η+S.σ M^3) ∂S.minorLaw ≤ 10^17*A*coeff d/δ*S.θ := by
  have Ap := zero_lt_one.trans_le A1
  have L1 := S.L1; have L0 := S.L0; have θ0 := S.θ_pos; have rp := S.rp; have ηp := S.ηp
  have T0 := rp.trans_le hr
  have c1 := one_le_coeff S.deg
  have d1 : 0 < (d:ℝ)-1 := by linarith [S.deg]
  have cL : 10^11*coeff d ≤ L :=
    (show 10^11*coeff d ≤ 10^11*A*coeff d by nlinarith).trans <| hL.trans (mul_le_of_le_one_left L0.le δ1)
  have jet (t : ℝ) (t0 : 0 ≤ t) := test_jet δ0.le δ1 rp hr t0
  have g1 (t : ℝ) (t0 : 0 ≤ t) : |t*test δ T S.r t| ≤ 10^9/(t+S.r)^2 := by
    refine (Size.mul (show |t| ≤ t+S.r by rw [abs_of_nonneg t0]; linarith) (jet t t0).size).trans_eq ?_
    have : t+S.r ≠ 0 := by positivity
    field_simp
  have E : S.Tests (10^9) (2*T) (test δ T S.r) fun t => t*test δ T S.r t/(d-1) := by
    refine ⟨jet,fun t t0 => ?_,fun t ht => ?_,by norm_num,by linarith,by linarith,by linarith⟩
    · have := ((Jet.id rp t0).mul (jet t t0)).affine (1/(d-1)) 0
      simp only [add_zero,one_div_mul_eq_div] at this
      refine this.mono ?_ this.pos le_rfl
      have s0 : 0 < t+S.r := by linarith
      rw [abs_zero,add_zero,abs_of_pos (by positivity),show 1/((d:ℝ)-1)*(6*((t+S.r)*(10^9/(t+S.r)^3))) =
        6*10^9*(1/((d:ℝ)-1))/(t+S.r)^2 by field_simp]
      gcongr
      exact (mul_le_mul_of_nonneg_left S.inv_le (by norm_num)).trans (by linarith)
    · have e := (test_zero (δ := δ) (r := S.r) T0 ht).2
      exact ⟨e,by rw [e,mul_zero,zero_div]⟩
  have X := (le_abs_self _).trans (balance upper E g1)
  have N := second_le upper (T := 2*T) (by linarith) (by linarith) (by linarith)
  set I := ∫ M in S.good, |test δ T S.r (S.B M)| *(S.η+S.σ M^3) ∂S.minorLaw
  have low : δ/(13*A)*I ≤ 0+∫ M in S.good, test δ T S.r (S.B M)*(S.η-S.ω*S.B M-S.B M*S.sq M)+
      S.B M*test δ T S.r (S.B M)*(S.sq M-coeff d*S.B M^2) ∂S.minorLaw := by
    rw [← integral_const_mul]
    exact set_mean_le le_rfl fun M _ => (coercive_scaled A1 root cube δ0 B0).trans_eq (by ring)
  have J : ∫ M in S.good, |test δ T S.r (S.B M)| *(S.η+S.σ M^3)+|S.B M*test δ T S.r (S.B M)| *S.σ M^2 ∂S.minorLaw ≤
      0+2*I := by
    rw [← integral_const_mul]
    refine set_mean_le le_rfl fun M _ => ?_
    have s0 := σ_pos (S := S) (M := M)
    have B0 : 0 ≤ S.B M := B0
    have : |S.B M*test δ T S.r (S.B M)| *S.σ M^2 ≤ |test δ T S.r (S.B M)| *(S.η+S.σ M^3) := by
      rw [abs_mul,abs_of_nonneg B0]
      calc _ ≤ S.σ M*|test δ T S.r (S.B M)| *S.σ M^2 := by gcongr; exact B_le
        _ = |test δ T S.r (S.B M)| *(0+S.σ M^3) := by ring
        _ ≤ _ := by gcongr
    linarith
  have I0 : 0 ≤ I := setIntegral_nonneg (Set.toFinite _).measurableSet fun M _ => by
    have := σ_pos (S := S) (M := M); positivity
  have t₁ : S.θ*(1600*10^9*(1+∫ M in S.near (2*T), S.sq M/S.σ M^2 ∂S.minorLaw)+4+2*coeff d*10^9) ≤
      S.θ*(1600*10^9*(1*coeff d+72*coeff d)+4*coeff d+2*coeff d*10^9) := by gcongr <;> linarith
  have t₂ : 2*coeff d/L*(0+2*I) ≤ δ/(26*A)*I := by
    have : 4*coeff d/L ≤ δ/(26*A) := by
      rw [div_le_div_iff₀ L0 (by positivity)]
      linarith only [hL, mul_pos δ0 L0]
    calc _ = 4*coeff d/L*I := by ring
      _ ≤ _ := by gcongr
  have t₃ := mul_le_mul_of_nonneg_left J (by positivity : 0 ≤ 2*coeff d/L)
  have : δ/(26*A)*I ≤ 10^17/26*coeff d*S.θ := by
    rw [show δ/(13*A) = 2*(δ/(26*A)) by ring] at low
    linarith [mul_pos (zero_lt_one.trans_le c1) θ0]
  rw [div_mul_eq_mul_div,le_div_iff₀ δ0]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at this
  linarith

/-- **The cubic.** The test of a trace away from the root has a small mean. -/
theorem cubic (upper : S.Upper) (H : S.Rooted) {δ : ℝ} (δ0 : 0 < δ) (δ1 : δ ≤ 1) (hL : 10^11*coeff d ≤ δ*L) (hr : S.r ≤ T) (hT : 8*T ≤ 1/L^39) :
    ∫ M in S.good, |test δ T S.r (S.B M)| *(S.η+S.σ M^3) ∂S.minorLaw ≤ 10^17*coeff d/δ*S.θ := by
  simpa only [mul_one] using cubic_scaled upper (A := 1) le_rfl H.root (by simpa using H.cube) δ0 δ1 (by simpa using hL) hr hT

end Stage
end SparseEdge.TraceLaw
