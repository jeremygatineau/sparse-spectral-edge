module

public import SparseEdge.Nearby.TailExchange
public import SparseEdge.Nearby.TailTest

@[expose] public section


/-! # The tail of the trace of a minor

Let `p(r,T)` be the probability that the trace `B` of the minor lies in `[r,T]`. The balance is used twice, as for the trace
law. With `f = 0` and `g = bump` it bounds the mean of `𝖰/σ²` by a multiple of `P(B ≥ r/3)` (`second_tail`). With
`f = -press` and `g = t f` only the cubic `N(t) = η - ω t - c t³` remains. Above the threshold `-N(t)` controls `η` and
`t³` by assumption (`Steep`), so (`press_tail`, `one_step`)

  `p(r,T) ≤ K (h/r · p(r/9,16T) + Δ/r²)`,  `h = 1/(nη)`,

where `Δ/r²` bounds the rare events. Three iterations give `p(r,T) ≤ C ((h/r)³ + Δ/r²)` (`three_steps`). -/
noncomputable section
open MeasureTheory Matrix Finset Filter Topology Real
open scoped NNReal
namespace SparseEdge.Nearby.Tail
open MicroLaw Resolvent TraceLaw TraceLaw.Stage
open MicroLaw.Signed MicroLaw.Signed.NoisyClose MicroLaw.Drift Green Green.Micro SingularValues
variable {d : ℝ≥0} {n : ℕ} {L T : ℝ} (S : Stage d n L)

/-- The probability that the trace of the minor lies in `[r,T]`. -/
def mass (r T : ℝ) : ℝ := S.minorLaw.real {M | r ≤ S.B M ∧ S.B M ≤ T}

/-- Above `r/2` the cubic is negative and controls the width and the cube. -/
def Steep (r : ℝ) : Prop := ∀ t, r/2 ≤ t → S.η+27*t^3 ≤ 108*(S.ω*t+coeff d*t^3-S.η)

variable {S}

lemma mass_nonneg {r : ℝ} : 0 ≤ mass S r T := measureReal_nonneg
lemma mass_le_one {r : ℝ} : mass S r T ≤ 1 := measureReal_le_one
lemma mass_mono {r r' T' : ℝ} (hr : r' ≤ r) (hT : T ≤ T') : mass S r T ≤ mass S r' T' :=
  measureReal_mono fun _ h => ⟨hr.trans h.1,h.2.trans hT⟩

lemma not_good : S.minorLaw.real S.goodᶜ ≤ 6*L/size n := by
  rw [← minor_real S.s 0]
  exact (measureReal_mono fun x hx => show x ∈ S.bad 0 from .inl hx).trans (bad_prob (k := 0))

/-- **The second moment.** -/
theorem second_tail (hL : 10^7*coeff d ≤ L) (hr : S.r ≤ T) (hT : 4*T ≤ 1/L^39) :
    ∫ M in S.good ∩ {M | S.r ≤ S.B M ∧ S.B M ≤ 2*T}, S.sq M/S.σ M^2 ∂S.minorLaw ≤
      1296*(2*coeff d*S.minorLaw.real (band S (4*T))+rare S) := by
  have L1 := S.L1; have L0 := S.L0; have θ0 := S.θ_pos; have rp := S.rp
  have T0 := rp.trans_le hr
  have c1 := one_le_coeff S.deg
  have d1 : 0 < (d:ℝ)-1 := by linarith [S.deg]
  have R0 := rare_nonneg S
  set P := S.minorLaw.real (band S (4*T)) with hP
  have P0 : 0 ≤ P := measureReal_nonneg
  have g1 (t : ℝ) (t0 : 0 ≤ t) : |bump (2*T) S.r t| ≤ 1/(t+S.r)^2 := by
    rw [abs_of_nonneg bump_nonneg]; exact bump_le (by positivity) rp t0
  have E : S.Tests 0 (4*T) 0 fun t => bump (2*T) S.r t/(d-1) := by
    refine ⟨fun t t0 => ⟨by positivity,by simp,0,by simp⟩,fun t t0 => ?_,fun t ht => ⟨rfl,by
      rw [(bump_high (T := 2*T) (by positivity) (by linarith)).1,zero_div]⟩,le_rfl,L0.le,by linarith,hT⟩
    have := (bump_jet rp (by linarith : S.r ≤ 2*T) t0).affine (1/(d-1)) 0
    simp only [add_zero,one_div_mul_eq_div] at this
    refine this.mono ?_ this.pos le_rfl
    rw [abs_zero,add_zero,abs_of_pos (by positivity),
      show 1/((d:ℝ)-1)*(2*10^6/(t+S.r)^2) = 2*10^6*(1/((d:ℝ)-1))/(t+S.r)^2 by ring]
    gcongr
    exact (mul_le_mul_of_nonneg_left S.inv_le (by norm_num)).trans (by linarith)
  have X := (le_abs_self _).trans (balance E g1 fun t t0 h => ⟨rfl,(bump_low rp t0 h).1⟩)
  simp only [Pi.zero_apply,zero_mul,abs_zero,zero_add,mul_zero,mul_one] at X
  have w (M : Sample n) : bump (2*T) S.r (S.B M)*S.σ M^2 ≤ (band S (4*T)).indicator 1 M := by
    have s0 := σ_pos (S := S) (M := M)
    have B0 : 0 ≤ S.B M := B0
    by_cases h : M ∈ band S (4*T)
    · rw [Set.indicator_of_mem h]; exact (le_div_iff₀ (by positivity)).1 (bump_le (by positivity) rp B0)
    · have : bump (2*T) S.r (S.B M) = 0 := by
        rcases not_and_or.1 (show ¬(_ ∧ _) from h) with h | h <;> rw [not_le] at h
        · exact (bump_low rp B0 (by linarith)).1
        · exact (bump_high (by positivity) (by linarith)).1
      rw [this,Set.indicator_of_notMem h,zero_mul]
  have J : ∫ M in S.good, |bump (2*T) S.r (S.B M)| *S.σ M^2 ∂S.minorLaw ≤ P := by
    refine (mean_le (S := S) (H := 0) (W := band S (4*T)) zero_le_one fun M _ => ?_).trans_eq (by simp [hP])
    rw [abs_of_nonneg bump_nonneg]; simpa using w M
  have low : ∫ M in S.good ∩ {M | S.r ≤ S.B M ∧ S.B M ≤ 2*T}, S.sq M/S.σ M^2 ∂S.minorLaw ≤ 1296*coeff d*P+
      ∫ M in S.good, 1296*(bump (2*T) S.r (S.B M)*(S.sq M-coeff d*S.B M^2)) ∂S.minorLaw := by
    rw [← setIntegral_indicator (Set.toFinite _).measurableSet]
    refine mean_le (by positivity) fun M hM => ?_
    have s0 := σ_pos (S := S) (M := M)
    have B0 : 0 ≤ S.B M := B0
    have Q0 := (second_crude hM).1
    have v : bump (2*T) S.r (S.B M)*S.B M^2 ≤ (band S (4*T)).indicator 1 M :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ B0 B_le 2) bump_nonneg).trans (w M)
    have : {M | S.r ≤ S.B M ∧ S.B M ≤ 2*T}.indicator (fun M => S.sq M/S.σ M^2) M ≤
        1296*(bump (2*T) S.r (S.B M)*S.sq M) := by
      refine Set.indicator_apply_le' (fun h => ?_) fun _ => mul_nonneg (by norm_num) (mul_nonneg bump_nonneg Q0)
      calc _ = 1296*(1/1296*(1/S.σ M^2)*S.sq M) := by field_simp
        _ ≤ _ := by gcongr; exact le_bump rp h.1 h.2
    linarith [mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ 1296*coeff d)]
  rw [integral_const_mul] at low
  have t₁ : S.θ*((2+2*coeff d)*P) ≤ 1/1024*((4*coeff d)*P) := by gcongr; exacts [S.θ_le,by linarith]
  have t₂ : 2*coeff d/L*∫ M in S.good, |bump (2*T) S.r (S.B M)| *S.σ M^2 ∂S.minorLaw ≤ 2*coeff d/100*P := by gcongr
  have : 0 ≤ coeff d*P := by positivity
  linarith

/-- **The cubic for a large trace.** -/
theorem press_tail (steep : Steep S S.r) (hL : 10^9*coeff d ≤ L) (hr : S.r ≤ T) (hT : 2*T ≤ 1/L^39) :
    mass S S.r T ≤ 279936*(S.θ*(16*10^10*(S.minorLaw.real (band S (2*T))+second S (2*T))+
      3*10^8*coeff d*S.minorLaw.real (band S (2*T)))+rare S)+6*L/size n := by
  have L1 := S.L1; have L0 := S.L0; have θ0 := S.θ_pos; have rp := S.rp; have ηp := S.ηp; have np := size_pos n
  have T0 := rp.trans_le hr
  have c1 := one_le_coeff S.deg
  have d1 : 0 < (d:ℝ)-1 := by linarith [S.deg]
  set P := S.minorLaw.real (band S (2*T)) with hP
  have P0 : 0 ≤ P := measureReal_nonneg
  let f (t : ℝ) := -1*press T S.r t+0
  have jet (t : ℝ) (t0 : 0 ≤ t) : Jet (10^8/(t+S.r)^3) (t+S.r) f t :=
    ((press_jet rp hr t0).affine (-1) 0).mono (by simp) (by linarith) le_rfl
  have fe (t : ℝ) (t0 : 0 ≤ t) : |f t| = press T S.r t := by
    simp only [f,neg_mul,one_mul,add_zero,abs_neg,abs_of_nonneg (press_nonneg rp t0)]
  have f0 (t : ℝ) (h : press T S.r t = 0) : f t = 0 := by simp [f,h]
  have g1 (t : ℝ) (t0 : 0 ≤ t) : |t*f t| ≤ 10^8/(t+S.r)^2 := by
    refine (Size.mul (show |t| ≤ t+S.r by rw [abs_of_nonneg t0]; linarith) (jet t t0).size).trans_eq ?_
    have : t+S.r ≠ 0 := by positivity
    field_simp
  have E : S.Tests (10^8) (2*T) f fun t => t*f t/(d-1) := by
    refine ⟨jet,fun t t0 => ?_,fun t ht => ?_,by norm_num,by linarith,by linarith,by linarith⟩
    · have := ((Jet.id rp t0).mul (jet t t0)).affine (1/(d-1)) 0
      simp only [add_zero,one_div_mul_eq_div] at this
      refine this.mono ?_ this.pos le_rfl
      have s0 : 0 < t+S.r := by linarith
      rw [abs_zero,add_zero,abs_of_pos (by positivity),show 1/((d:ℝ)-1)*(6*((t+S.r)*(10^8/(t+S.r)^3))) =
        6*10^8*(1/((d:ℝ)-1))/(t+S.r)^2 by field_simp]
      gcongr
      exact (mul_le_mul_of_nonneg_left S.inv_le (by norm_num)).trans (by linarith)
    · have e := f0 t (bump_high T0 ht).2
      exact ⟨e,by rw [e,mul_zero,zero_div]⟩
  have X := (le_abs_self _).trans (balance E g1 fun t t0 h => by
    have e := f0 t (bump_low rp t0 h).2
    exact ⟨e,by rw [e,mul_zero]⟩)
  set I := ∫ M in S.good, |f (S.B M)| *(S.η+S.σ M^3) ∂S.minorLaw with hI
  have low : 1/108*I ≤ 0+∫ M in S.good, f (S.B M)*(S.η-S.ω*S.B M-S.B M*S.sq M)+
      S.B M*f (S.B M)*(S.sq M-coeff d*S.B M^2) ∂S.minorLaw := by
    rw [← integral_const_mul]
    refine set_mean_le le_rfl fun M _ => ?_
    have B0 : 0 ≤ S.B M := B0
    have q0 := press_nonneg (T := T) rp B0
    rw [fe _ B0,show f (S.B M) = -press T S.r (S.B M) by simp [f]]
    rcases le_total (S.B M) (S.r/2) with h | h
    · rw [(bump_low rp B0 h).2]; simp
    have s := steep _ h
    have cube : S.σ M^3 ≤ 27*S.B M^3 := by
      calc _ ≤ (3*S.B M)^3 := by have := σ_pos (S := S) (M := M); gcongr; linarith
        _ = _ := by ring
    have := mul_le_mul_of_nonneg_left (show 1/108*(S.η+S.σ M^3) ≤ S.ω*S.B M+coeff d*S.B M^3-S.η by linarith) q0
    linarith
  have J : ∫ M in S.good, |f (S.B M)| *(S.η+S.σ M^3)+|S.B M*f (S.B M)| *S.σ M^2 ∂S.minorLaw ≤ 0+2*I := by
    rw [← integral_const_mul]
    refine set_mean_le le_rfl fun M _ => ?_
    have s0 := σ_pos (S := S) (M := M)
    have B0 : 0 ≤ S.B M := B0
    have : |S.B M*f (S.B M)| *S.σ M^2 ≤ |f (S.B M)| *(S.η+S.σ M^3) := by
      rw [abs_mul,abs_of_nonneg B0]
      calc _ ≤ S.σ M*|f (S.B M)| *S.σ M^2 := by gcongr; exact B_le
        _ = |f (S.B M)| *(0+S.σ M^3) := by ring
        _ ≤ _ := by gcongr
    linarith
  have I0 : 0 ≤ I := setIntegral_nonneg (Set.toFinite _).measurableSet fun M _ => by
    have := σ_pos (S := S) (M := M); positivity
  have t₂ : 2*coeff d/L*(0+2*I) ≤ 1/216*I := by
    have : 4*coeff d/L ≤ 1/216 := by rw [div_le_div_iff₀ L0 (by norm_num)]; linarith
    calc _ = 4*coeff d/L*I := by ring
      _ ≤ _ := by gcongr
  have t₃ := mul_le_mul_of_nonneg_left J (by positivity : 0 ≤ 2*coeff d/L)
  -- the test is large on the event
  have event : mass S S.r T ≤ 6*L/size n+1296*I := by
    have cover : {M | S.r ≤ S.B M ∧ S.B M ≤ T} ⊆ S.goodᶜ ∪ S.good ∩ {M | S.r ≤ S.B M ∧ S.B M ≤ T} := fun M h => by
      by_cases g : M ∈ S.good
      exacts [.inr ⟨g,h⟩,.inl g]
    refine (measureReal_mono cover).trans ((measureReal_union_le _ _).trans (add_le_add not_good ?_))
    rw [← integral_indicator_one (Set.toFinite _).measurableSet,hI,← integral_const_mul,
      ← integral_indicator (Set.toFinite _).measurableSet]
    refine FiniteMean.mono fun M => ?_
    have s0 := σ_pos (S := S) (M := M)
    have B0 : 0 ≤ S.B M := B0
    refine Set.indicator_apply_le' (fun h => ?_) fun _ => Set.indicator_nonneg (fun M _ => by
      have := σ_pos (S := S) (M := M); positivity) _
    rw [Set.indicator_of_mem h.1,fe _ B0,press]
    have b := le_bump rp h.2.1 h.2.2
    have b0 : 0 ≤ bump T S.r (S.B M) := bump_nonneg
    calc (1:ℝ) = 1296*(1/1296*(1/S.σ M^2)*(1/S.σ M)*(0+S.σ M^3)) := by field_simp; ring
      _ ≤ _ := by gcongr
  have : S.θ*((2+2*coeff d*10^8)*P) ≤ S.θ*(3*10^8*coeff d*P) := by gcongr; linarith
  linarith

/-! ### Iteration -/

/-- The same stage with a larger threshold. -/
def raise (S : Stage d n L) (r : ℝ) (hr : S.r ≤ r) : Stage d n L :=
  { S with
    r := r
    rp := S.rp.trans_le hr
    width := S.width.trans (by have := S.L0; gcongr)
    mass := S.mass.trans (by have := size_pos n; have := S.ηp; gcongr) }

/-- The number `Δ/r²` bounds the rare events at all thresholds `r ≤ T`. -/
def Rare (S : Stage d n L) (T Δ : ℝ) : Prop :=
  4*L^12*(S.h₀*S.R)+6*L^13/size n+2*L^10*(S.h*T)*S.minorLaw.real S.tameᶜ+1/size n ≤ Δ

lemma rare_raise {r Δ : ℝ} (hr : S.r ≤ r) (rT : r ≤ T) (T1 : T ≤ 1) (hΔ : Rare S T Δ) :
    rare (raise S r hr) ≤ Δ/r^2 := by
  have L0 := S.L0; have := S.h_pos; have np := size_pos n
  have rp : 0 < r := S.rp.trans_le hr
  have : 0 ≤ S.minorLaw.real S.tameᶜ := measureReal_nonneg
  have one : 1/size n ≤ 1/size n/r^2 := le_div_self (by positivity) (by positivity) (pow_le_one₀ rp.le (rT.trans T1))
  calc rare (raise S r hr) = (4*L^12*(S.h₀*S.R)+6*L^13/size n+2*L^10*(S.h*r)*S.minorLaw.real S.tameᶜ)/r^2+1/size n := rfl
    _ ≤ (4*L^12*(S.h₀*S.R)+6*L^13/size n+2*L^10*(S.h*T)*S.minorLaw.real S.tameᶜ)/r^2+1/size n/r^2 := by gcongr
    _ = (4*L^12*(S.h₀*S.R)+6*L^13/size n+2*L^10*(S.h*T)*S.minorLaw.real S.tameᶜ+1/size n)/r^2 := by ring
    _ ≤ _ := by gcongr; exact hΔ

/-- **One step.** The threshold falls by the factor 9, and the probability gains the factor `h/r`. -/
theorem one_step {r T₁ Δ : ℝ} (steep : ∀ r, S.r ≤ r → Steep S r) (hL : 10^9*coeff d ≤ L) (hr : 3*S.r ≤ r) (rT : r ≤ T)
    (hT : 8*T ≤ T₁) (hT₁ : T₁ ≤ 1/L^39) (hΔ : Rare S T₁ Δ) :
    mass S r T ≤ 10^21*coeff d*(S.h/r*mass S (r/9) (16*T)+Δ/r^2) := by
  have L1 := S.L1; have L0 := S.L0; have r0 := S.rp; have h0 := S.h_pos; have np := size_pos n
  have rp : 0 < r := by linarith
  have T1 : T₁ ≤ 1 := hT₁.trans (by scale)
  have c1 := one_le_coeff S.deg
  have hr₁ : S.r ≤ r := by linarith
  have hr₂ : S.r ≤ r/3 := by linarith
  let S₁ := raise S r hr₁
  let S₂ := raise S (r/3) hr₂
  have a := press_tail (S := S₁) (T := T) (steep r hr₁) hL rT (by linarith)
  have b := second_tail (S := S₂) (T := 2*T) (by linarith) (show r/3 ≤ 2*T by linarith) (by linarith)
  have ra := rare_raise hr₁ (by linarith) T1 hΔ
  have rb := rare_raise hr₂ (by linarith) T1 hΔ
  have Δ0 : 0 ≤ Δ/r^2 := (rare_nonneg S₁).trans ra
  set p := mass S (r/9) (16*T)
  have p0 : 0 ≤ p := mass_nonneg
  have P₁ : S₁.minorLaw.real (band S₁ (2*T)) ≤ p :=
    measureReal_mono fun M (h : r/3 ≤ S.B M ∧ S.B M ≤ 2*(2*T)) => ⟨by linarith [h.1],by linarith [h.2]⟩
  have P₂ : S₂.minorLaw.real (band S₂ (4*(2*T))) ≤ p :=
    measureReal_mono fun M (h : r/3/3 ≤ S.B M ∧ S.B M ≤ 2*(4*(2*T))) => ⟨by linarith [h.1],by linarith [h.2]⟩
  have N : second S₁ (2*T) ≤ ∫ M in S₂.good ∩ {M | S₂.r ≤ S₂.B M ∧ S₂.B M ≤ 2*(2*T)}, S₂.sq M/S₂.σ M^2 ∂S₂.minorLaw := by
    have fin {W : Set (Sample n)} : W.Finite := Set.toFinite _
    unfold second
    rw [← integral_indicator fin.measurableSet,← integral_indicator fin.measurableSet]
    refine FiniteMean.mono fun M => ?_
    have s2 := σ_pos (S := S₂) (M := M)
    have Q0 : 0 ≤ S.sq M := integral_nonneg fun _ => sq_nonneg _
    refine Set.indicator_apply_le' (fun h => ?_) fun _ => Set.indicator_nonneg (fun M _ => by
      have Q0 : 0 ≤ S.sq M := integral_nonneg fun _ => sq_nonneg _
      exact div_nonneg Q0 (sq_nonneg _)) _
    have h : (M ∈ S.good ∧ S.B M ≤ 2*(2*T)) ∧ r/3 ≤ S.B M ∧ S.B M ≤ 2*(2*T) := h
    rw [Set.indicator_of_mem (show M ∈ S₂.good ∩ {M | S₂.r ≤ S₂.B M ∧ S₂.B M ≤ 2*(2*T)} from ⟨h.1.1,h.2⟩)]
    change S.sq M/(S.B M+r)^2 ≤ S.sq M/(S.B M+r/3)^2
    have s2 : 0 < S.B M+r/3 := s2
    gcongr; linarith
  have rare2 : Δ/(r/3)^2 = 9*(Δ/r^2) := by field_simp; norm_num
  rw [rare2] at rb
  have crude : 6*L/size n ≤ Δ/r^2 := by
    have : 6*L/size n ≤ 6*L^13/size n := by gcongr; exact le_self_pow₀ (by linarith) (by decide)
    have r1 : r^2 ≤ 1 := pow_le_one₀ rp.le (by linarith)
    have hΔ : _ ≤ Δ := hΔ
    have t0 : 0 ≤ S.minorLaw.real S.tameᶜ := measureReal_nonneg
    have := S.h₀_pos; have := S.Rp
    have T₁0 : 0 ≤ T₁ := by linarith
    have p1 : 0 ≤ 4*L^12*(S.h₀*S.R) := by positivity
    have p2 : 0 ≤ 2*L^10*(S.h*T₁)*S.minorLaw.real S.tameᶜ := by positivity
    have p3 : 0 ≤ 1/size n := by positivity
    have p4 : 0 ≤ 6*L/size n := by positivity
    rw [le_div_iff₀ (by positivity)]
    calc _ ≤ 6*L/size n*1 := by gcongr
      _ ≤ _ := by linarith
  have θ0 := S₁.θ_pos
  have θ1 := S₁.θ_le
  have θe : S₁.θ = S.h/r := rfl
  rw [θe] at θ0 θ1
  have a : mass S r T ≤ 279936*(S.h/r*(16*10^10*(S₁.minorLaw.real (band S₁ (2*T))+second S₁ (2*T))+
      3*10^8*coeff d*S₁.minorLaw.real (band S₁ (2*T)))+rare S₁)+6*L/size n := a
  set θ := S.h/r
  set D := Δ/r^2
  have N : second S₁ (2*T) ≤ 1296*(2*coeff d*p+9*D) := N.trans (b.trans (by gcongr))
  have a : mass S r T ≤ 279936*(θ*(16*10^10*(p+1296*(2*coeff d*p+9*D))+3*10^8*coeff d*p)+D)+D :=
    a.trans (by gcongr)
  have cp : p ≤ coeff d*p := le_mul_of_one_le_left p0 c1
  have cD : D ≤ coeff d*D := le_mul_of_one_le_left Δ0 c1
  have m1 := mul_le_mul_of_nonneg_left cp θ0.le
  have m2 := mul_le_mul_of_nonneg_right θ1 Δ0
  have m3 : 0 ≤ θ*(coeff d*p) := by positivity
  linear_combination a+279936*16*10^10*m1+279936*16*10^10*1296*9*m2+10^18*cD+
    (10^21-279936*(16*10^10*2593+3*10^8))*m3+(10^18-279937-279936*16*10^10*1296*9/1024)*Δ0+(10^21-10^18)*(mul_nonneg
      (zero_le_one.trans c1) Δ0)

/-- **The tail of the trace of the minor.** -/
theorem three_steps {r T₁ Δ : ℝ} (steep : ∀ r, S.r ≤ r → Steep S r) (hL : 10^9*coeff d ≤ L) (hr : 243*S.r ≤ r) (T0 : 0 ≤ T)
    (hT : 2048*T ≤ T₁) (hT₁ : T₁ ≤ 1/L^39) (hΔ : Rare S T₁ Δ) :
    mass S r T ≤ 10^5*(10^21*coeff d)^3*((S.h/r)^3+Δ/r^2) := by
  have L0 := S.L0; have r0 := S.rp; have h0 := S.h_pos; have np := size_pos n; have := S.h₀_pos; have := S.Rp
  have rp : 0 < r := by linarith
  have c1 := one_le_coeff S.deg
  have t0 : 0 ≤ S.minorLaw.real S.tameᶜ := measureReal_nonneg
  have T₁0 : 0 ≤ T₁ := by linarith
  have Δ0 : 0 ≤ Δ := le_trans (by positivity) hΔ
  rcases lt_or_ge T r with e | rT
  · have empty : mass S r T = 0 := by
      rw [mass,show {M | r ≤ S.B M ∧ S.B M ≤ T} = ∅ from Set.eq_empty_of_forall_notMem fun M h =>
        absurd (h.1.trans h.2) (not_le.2 e),measureReal_empty]
    rw [empty]; positivity
  set K := 10^21*coeff d with hK
  have K1 : 1 ≤ K := by linarith
  have s₁ := one_step (T := T) (r := r) steep hL (by linarith) rT (by linarith) hT₁ hΔ
  have s₂ := one_step (T := 16*T) (r := r/9) steep hL (by linarith) (by linarith) (by linarith) hT₁ hΔ
  have s₃ := one_step (T := 16*(16*T)) (r := r/9/9) steep hL (by linarith) (by linarith) (by linarith) hT₁ hΔ
  have top := mass_le_one (S := S) (r := r/9/9/9) (T := 16*(16*(16*T)))
  set θ := S.h/r with hθ
  set D := Δ/r^2 with hD
  have D0 : 0 ≤ D := by positivity
  have θ0 : 0 < θ := by positivity
  have θ1 : θ ≤ 1 := (div_le_one rp).2 (by linarith [S.order.2.1])
  rw [show S.h/(r/9) = 9*θ by rw [hθ]; field_simp,show Δ/(r/9)^2 = 81*D by rw [hD]; field_simp; norm_num] at s₂
  rw [show S.h/(r/9/9) = 81*θ by rw [hθ]; field_simp; norm_num,
    show Δ/(r/9/9)^2 = 6561*D by rw [hD]; field_simp; norm_num] at s₃
  have K2 : K ≤ K^3 := le_self_pow₀ K1 (by decide)
  have K3 : K^2 ≤ K^3 := pow_le_pow_right₀ K1 (by decide)
  calc _ ≤ K*(θ*(K*(9*θ*(K*(81*θ*1+6561*D))+81*D))+D) := by
        refine s₁.trans ?_
        gcongr
        refine s₂.trans ?_
        gcongr
        refine s₃.trans ?_
        gcongr
    _ = 729*K^3*θ^3+(59049*K^3*θ^2+81*K^2*θ+K)*D := by ring
    _ ≤ 729*K^3*θ^3+(59049*K^3*1+81*K^3*1+K^3)*D := by gcongr; exact pow_le_one₀ θ0.le θ1
    _ ≤ _ := by
      have : 0 ≤ K^3*θ^3 := by positivity
      have : 0 ≤ K^3*D := by positivity
      linarith

end SparseEdge.Nearby.Tail
