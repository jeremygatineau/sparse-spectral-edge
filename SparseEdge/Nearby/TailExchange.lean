module

public import SparseEdge.TraceLaw.Balance

@[expose] public section


/-! # Exchange of the vertices for a large trace

In `TraceLaw/Exchange` and `TraceLaw/Balance` the error of one vertex is `θ = 1/(n η r)`, whatever the law of the
trace. If the tests vanish for traces below `r/2`, then only traces above `r/3` contribute to this error. The exchange retains this
band restriction for the wide trace and the exceptional minors outside `tame`. Thus only the irregular vertex and
long list errors remain independent of the band probability (`balance_local`). The coarser `exchange` and `balance`
collect all exceptional terms in `rare` for use with separate tail estimates. -/
noncomputable section
open MeasureTheory Matrix Finset Filter Topology Real
open scoped NNReal
namespace SparseEdge.Nearby.Tail
open MicroLaw Resolvent TraceLaw TraceLaw.Stage
open MicroLaw.Signed MicroLaw.Signed.NoisyClose MicroLaw.Drift Green Green.Micro SingularValues
variable {d : ℝ≥0} {n : ℕ} {L a T : ℝ} (S : Stage d n L) {f g ψ : ℝ → ℝ}

/-- The minors whose trace is near the support of tests which live between `r/2` and `T`. -/
def band (T : ℝ) : Set (Sample n) := {M | S.r/3 ≤ S.B M ∧ S.B M ≤ 2*T}

/-- The mean of the second moment `𝖰/σ²` over the good minors in the band. -/
def second (T : ℝ) : ℝ := ∫ M in S.near T ∩ band S T, S.sq M/S.σ M^2 ∂S.minorLaw

/-- The cost of the rare events. -/
def rare : ℝ := (4*L^12*(S.h₀*S.R)+6*L^13/size n+2*L^10*(S.h*S.r)*S.minorLaw.real S.tameᶜ)/S.r^2+1/size n

lemma rare_nonneg : 0 ≤ rare S := by
  have := S.L0; have := S.h₀_pos; have := S.Rp; have := size_pos n; have := S.h_pos; have := S.rp
  have : 0 ≤ S.minorLaw.real S.tameᶜ := measureReal_nonneg
  unfold rare; positivity

/-- Exceptional terms with the trace restriction retained wherever possible. -/
def bandRare (T : ℝ) : ℝ :=
  4*L^12*(S.h₀*S.R)/S.r^2*S.minorLaw.real (band S T)+6*L^13/size n/S.r^2+
    S.θ*(2*L^10)*S.minorLaw.real (band S T ∩ S.tameᶜ)+1/size n

lemma bandRare_le (T : ℝ) : bandRare S T ≤ rare S := by
  have := S.L0; have := S.h₀_pos; have := S.Rp; have := S.θ_pos; have := S.rp
  unfold bandRare
  calc _ ≤ 4*L^12*(S.h₀*S.R)/S.r^2*1+6*L^13/size n/S.r^2+
        S.θ*(2*L^10)*S.minorLaw.real S.tameᶜ+1/size n := by
          gcongr _ * ?_ + _ + _ * ?_ + _
          · exact measureReal_le_one
          · exact measureReal_mono Set.inter_subset_right
    _ = rare S := by unfold rare θ; field_simp

variable {S}

/-- A bound on an event, up to a multiple of the probability of a second event. -/
lemma mean_le {V W : Set (Sample n)} {F H : Sample n → ℝ} {c : ℝ} (c0 : 0 ≤ c)
    (h : ∀ M ∈ V, F M ≤ c*W.indicator 1 M+H M) :
    ∫ M in V, F M ∂S.minorLaw ≤ c*S.minorLaw.real W+∫ M in V, H M ∂S.minorLaw := by
  have fin {W : Set (Sample n)} : W.Finite := Set.toFinite _
  refine (setIntegral_mono_on (.of_finite fin) (.of_finite fin) fin.measurableSet h).trans ?_
  rw [FiniteMean.add,integral_const_mul]
  gcongr
  rw [← integral_indicator_one fin.measurableSet]
  exact setIntegral_le_integral .of_finite (.of_forall fun M => ind_nonneg W M)

/-- A function which vanishes near `t` has the slope zero. -/
lemma slope_zero {a σ t ε p : ℝ} (hσ : 0 < σ) (ε0 : 0 < ε) (t0 : 0 ≤ t) (z : ∀ v, 0 ≤ v → v ≤ t+ε → f v = 0)
    (h : ∀ v, 0 ≤ v → |v-t| ≤ σ/2 → |f v-f t-p*(v-t)| ≤ a*(|v-t|/σ)^2) : p = 0 := by
  by_contra hp
  have p0 : 0 < |p| := abs_pos.2 hp
  have a1 : 0 < |a|+1 := by positivity
  set x := min (min ε (σ/2)) (|p| *σ^2/(2*(|a|+1))) with hx
  have x0 : 0 < x := by positivity
  have x1 : x ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have x2 : x ≤ σ/2 := (min_le_left _ _).trans (min_le_right _ _)
  have x3 : x*(2*(|a|+1)) ≤ |p| *σ^2 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have k := h (t+x) (by linarith) (by rwa [add_sub_cancel_left,abs_of_pos x0])
  rw [z _ (by linarith) (by linarith),z t t0 (by linarith),add_sub_cancel_left,sub_zero,zero_sub,abs_neg,abs_mul,
    abs_of_pos x0,div_pow,mul_div_assoc',le_div_iff₀ (by positivity)] at k
  have : a*x^2 ≤ (|a|+1)*x^2 := by gcongr; linarith [le_abs_self a]
  have k' : x*(|p| *σ^2) ≤ x*((|a|+1)*x) := by linarith
  have := le_of_mul_le_mul_left k' x0
  nlinarith [mul_pos p0 (pow_pos hσ 2)]

section tests
variable (E : S.Tests a T f ψ) (low : ∀ t, 0 ≤ t → t ≤ S.r/2 → f t = 0 ∧ ψ t = 0)
include E low

/-- **The localized defect.** Outside the band both terms of the exchange vanish. -/
lemma defect {p : Sample n → ℝ} (hp : ∀ M, S.Slope a T f p M) (p0 : ∀ M, S.B M < S.r/3 → p M = 0)
    (k : Fin (n+1)) (x : Sample (n+1)) : |S.outer f ψ k x-S.inner f ψ p k x| ≤
      ((band S T).indicator 1 (cutBits k x)*S.mixedWeight a T (cutBits k x) (NoisyClose.low k x)*S.W k x+
        (band S T).indicator 1 (cutBits k x)*S.outWeight a T (cutBits k x) (NoisyClose.low k x)*S.A k x)+
      (1/L*(S.good.indicator (S.load f ψ) (cutBits k x))+L^8*S.h*(band S T).indicator 1 (cutBits k x)+
        (band S T).indicator 1 (cutBits k x)*S.tame.indicator 1 (cutBits k x)*(L^11/S.r^2)*S.W₀ k x+L^12/S.r^2*(S.bad k).indicator 1 x+
          size n^19*(long d L k).indicator 1 x) := by
  by_cases hM : cutBits k x ∈ band S T
  · simpa only [Set.indicator_of_mem hM,Pi.one_apply,one_mul,mul_one] using E.defect hp k x
  have rp := S.rp; have L0 := S.L0; have np := size_pos n
  have gap := abs_le.1 (gap_le (S := S) (k := k) (x := x))
  have B0 : 0 ≤ S.B (cutBits k x) := B0
  have b0 : 0 ≤ S.b x := trace_nonneg S.ηp x
  have z : S.outer f ψ k x = 0 ∧ S.inner f ψ p k x = 0 := by
    rcases not_and_or.1 (show ¬(_ ∧ _) from hM) with h | h <;> rw [not_le] at h
    · obtain ⟨a₁,a₂⟩ := low (S.b x) b0 (by linarith [S.order.2.1])
      obtain ⟨b₁,b₂⟩ := low (S.B (cutBits k x)) B0 (by linarith)
      constructor
      · simp only [outer,a₁,a₂]; ring
      · simp only [Stage.inner,opening,b₁,b₂,p0 _ h]; ring
    · have := E.root
      obtain ⟨a₁,a₂⟩ := E.zero (S.b x) (by linarith [S.order.2.1])
      obtain ⟨b₁,b₂⟩ := E.zero (S.B (cutBits k x)) (by linarith)
      constructor
      · simp only [outer,a₁,a₂]; ring
      · simp only [Stage.inner,opening,b₁,b₂,(hp _).2 h]; ring
  rw [z.1,z.2,Set.indicator_of_notMem hM]
  have := ind_nonneg S.tame (cutBits k x)
  have := ind_nonneg (S.bad k) x
  have := ind_nonneg (long d L k) x
  have : 0 ≤ S.good.indicator (S.load f ψ) (cutBits k x) :=
    Set.indicator_nonneg (fun M _ => by have := σ_pos (S := S) (M := M); unfold load; positivity) _
  simp only [sub_zero,abs_zero,zero_mul,mul_zero]
  positivity

/-- Exchange retaining the band in both exceptional minor terms. -/
theorem exchange_band : |∫ M in S.good, f (S.B M)*(S.μ M/‖S.z‖^2-S.B M-S.μ M*S.sq M/(‖S.z‖^2)^2)+ψ (S.B M)*(S.D M-S.sq M)
      ∂S.minorLaw| ≤
    S.θ*(1600*a*(S.minorLaw.real (band S T)+second S T)+2*S.minorLaw.real (band S T))+bandRare S T+
      1/L*∫ M in S.good, S.load f ψ M ∂S.minorLaw := by
  have L1 := S.L1; have L0 := S.L0; have h0 := S.h_pos; have h₀0 := S.h₀_pos; have θ0 := S.θ_pos; have np := size_pos n
  have rp := S.rp; have a0 := E.pos; have Rp := S.Rp
  obtain ⟨p,hp,p0⟩ : ∃ p, (∀ M, S.Slope a T f p M) ∧ ∀ M, S.B M < S.r/3 → p M = 0 := by
    refine ⟨fun M => if S.B M ≤ 2*T then (E.first (S.B M) B0).slope.choose else 0,
      fun M => ⟨fun hM => ?_,fun hM => ite_eq_right hM.not_ge⟩,fun M hM => ?_⟩
    · have s0 := σ_pos (S := S) (M := M)
      have j := (E.first (S.B M) B0).slope.choose_spec
      simp only [ite_eq_left hM]
      exact ⟨j.1.trans_eq (by field_simp),fun v v0 hv => (j.2 v v0 hv).trans_eq (by field_simp)⟩
    · have B0 : 0 ≤ S.B M := B0
      have := E.root
      simp only [ite_eq_left (show S.B M ≤ 2*T by linarith)]
      exact slope_zero (E.first (S.B M) B0).pos (by positivity : 0 < S.r/6) B0
        (fun v v0 hv => (low v v0 (by linarith)).1) (E.first (S.B M) B0).slope.choose_spec.2
  set I := ∫ M in S.good, f (S.B M)*(S.μ M/‖S.z‖^2-S.B M-S.μ M*S.sq M/(‖S.z‖^2)^2)+ψ (S.B M)*(S.D M-S.sq M) ∂S.minorLaw
  set P := S.minorLaw.real (band S T) with hP
  set N := second S T with hN
  set E' := ∫ M in S.good, S.load f ψ M ∂S.minorLaw
  have P0 : 0 ≤ P := measureReal_nonneg
  have total : size n*I = ∑ k, ∫ x, S.inner f ψ p k x-S.outer f ψ k x ∂S.law := by
    simp only [FiniteMean.sub,S.inner_mean,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [← integral_finsetSum _ fun _ _ => .of_finite]
    simp only [outer_sum,integral_zero]
    unfold size; ring
  have one (k : Fin (n+1)) : ∫ x, |S.outer f ψ k x-S.inner f ψ p k x| ∂S.law ≤
      S.θ*(1600*a*(P+N)+2*P)+bandRare S T+1/L*E' := by
    let c (M : Sample n) : ℝ := S.θ*(1600*a)*(band S T).indicator 1 M+
      S.θ*(1600*a)*(S.near T ∩ band S T).indicator (fun M => S.sq M/S.σ M^2) M+
        S.θ*(band S T).indicator 1 M+S.θ*(2*L^10)*(band S T ∩ S.tameᶜ).indicator 1 M
    have mixed := S.list_mean k (f := fun M y => (band S T).indicator 1 M*S.mixedWeight a T M y)
      (g := fun M y => (band S T).indicator 1 M*S.outWeight a T M y) (c := c) (fun M y => by
        have := σ_pos (S := S) (M := M); have := inc_nonneg (S := S) (M := M) y; have := ind_nonneg S.tameᶜ M
        have := ind_nonneg (S.near T) M; have := ind_nonneg (band S T) M
        unfold mixedWeight; positivity) (fun M => by
        have i₂ := ind_nonneg (band S T ∩ S.tameᶜ) M
        by_cases hM : M ∈ band S T
        · have w := E.weight_mean M
          simp only [c,Set.indicator_of_mem hM,Pi.one_apply,one_mul,← Set.indicator_indicator,
            Set.inter_comm (S.near T)] at w ⊢
          refine w.trans (le_of_eq (by ring))
        · simp only [c,Set.indicator_of_notMem hM,Set.indicator_of_notMem (fun h => hM (Set.mem_of_mem_inter_right h) :
            M ∉ S.near T ∩ band S T),zero_mul,add_zero,mul_zero,integral_zero,zero_add]
          positivity)
    have w0 (M : Sample n) : 0 ≤ (band S T).indicator 1 M*S.tame.indicator 1 M*(L^11/S.r^2) :=
      mul_nonneg (mul_nonneg (ind_nonneg _ _) (ind_nonneg _ _)) (by positivity)
    have wide := S.wide_mean k w0
    have bad : ∫ x, (S.bad k).indicator 1 x ∂S.law ≤ _ :=
      (integral_indicator_one (Set.toFinite _).measurableSet).trans_le bad_prob
    have long := long_prob S k
    have large : ∫ M, (band S T ∩ S.tameᶜ).indicator 1 M ∂S.minorLaw = S.minorLaw.real (band S T ∩ S.tameᶜ) :=
      integral_indicator_one (Set.toFinite _).measurableSet
    have close : ∫ M, (band S T).indicator 1 M*S.tame.indicator 1 M*(L^11/S.r^2)*(2*S.h₀*(S.u+S.B₀ M)) ∂S.minorLaw ≤
        4*L^12*(S.h₀*S.R)/S.r^2*P := by
      refine (FiniteMean.mono fun M => show _ ≤ (band S T).indicator 1 M*(L^11/S.r^2*(2*S.h₀*(2*L*S.R))) from ?_).trans ?_
      · have := ind_nonneg (band S T) M
        rw [mul_assoc _ _ (L^11/S.r^2),mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ this
        by_cases hM : M ∈ S.tame
        · have R1 : S.R ≤ 1 := S.small.trans (by scale)
          have : S.R^3 ≤ L*S.R := by scale
          have : S.B₀ M ≤ L*S.R := hM
          rw [Set.indicator_of_mem hM,Pi.one_apply,one_mul]
          gcongr; linarith
        · rw [Set.indicator_of_notMem hM]; simp only [zero_mul]; positivity
      · rw [integral_mul_const,integral_indicator_one (Set.toFinite _).measurableSet,hP]; exact le_of_eq (by ring)
    integrate fun x => defect E low hp p0 k x
    rw [FiniteMean.add] at mixed
    have inBand : ∫ M, (band S T).indicator (1 : Sample n → ℝ) M ∂S.minorLaw = P :=
      integral_indicator_one (Set.toFinite _).measurableSet
    have inNear : ∫ M, (S.near T ∩ band S T).indicator (fun M => S.sq M/S.σ M^2) M ∂S.minorLaw = N :=
      integral_indicator (Set.toFinite _).measurableSet
    have bandx : ∫ x, (band S T).indicator (1 : Sample n → ℝ) (cutBits k x) ∂S.law = P :=
      (split_minor d S.s k _).trans inBand
    have load : ∫ x, S.good.indicator (S.load f ψ) (cutBits k x) ∂S.law = E' :=
      (split_minor d S.s k _).trans (integral_indicator (Set.toFinite _).measurableSet)
    simp only [c,integral_const_mul,FiniteMean.add,inBand,inNear,large] at mixed
    rw [load,bandx]
    have r1 : S.r ≤ 1/L^39 := E.root.trans E.small
    have t₁ : L^8*S.h ≤ S.θ := by rw [S.h_eq]; scale
    have t₂ : size n^19*(1/size n^20) = 1/size n := by field_simp
    have u₁ := mul_le_mul_of_nonneg_right t₁ P0
    have u₂ := mul_le_mul_of_nonneg_left bad (by positivity : 0 ≤ L^12/S.r^2)
    have u₃ := (mul_le_mul_of_nonneg_left long (by positivity : 0 ≤ size n^19)).trans_eq t₂
    have u₄ : L^12/S.r^2*(6*L/size n) = 6*L^13/size n/S.r^2 := by field_simp
    unfold bandRare
    linarith
  have sum : size n*|I| ≤ size n*(S.θ*(1600*a*(P+N)+2*P)+bandRare S T+1/L*E') := by
    rw [← abs_of_pos np,← abs_mul,total,abs_of_pos np]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => (abs_integral_le_integral_abs.trans ?_)).trans_eq
      (b := ∑ _ : Fin (n+1), (S.θ*(1600*a*(P+N)+2*P)+bandRare S T+1/L*E')) (by simp [size]; ring))
    simpa only [abs_sub_comm] using one k
  exact le_of_mul_le_mul_left sum np

/-- **Exchange of the vertices for a large trace.** -/
theorem exchange : |∫ M in S.good, f (S.B M)*(S.μ M/‖S.z‖^2-S.B M-S.μ M*S.sq M/(‖S.z‖^2)^2)+ψ (S.B M)*(S.D M-S.sq M)
      ∂S.minorLaw| ≤
    S.θ*(1600*a*(S.minorLaw.real (band S T)+second S T)+2*S.minorLaw.real (band S T))+rare S+
      1/L*∫ M in S.good, S.load f ψ M ∂S.minorLaw := by
  exact (exchange_band E low).trans (add_le_add (add_le_add le_rfl (bandRare_le S T)) le_rfl)
end tests

private lemma test_bound_nonneg {b : ℝ} (hg : ∀ t, 0 ≤ t → |g t| ≤ b/(t+S.r)^2) : 0 ≤ b := by
  have rp := S.rp
  have := (abs_nonneg _).trans (hg 0 le_rfl)
  rwa [le_div_iff₀ (by positivity),zero_mul] at this

/-- Trace balance retaining both exceptional minor terms on the band. -/
theorem balance_band {b : ℝ} (E : S.Tests a T f fun t => g t/(d-1)) (hg : ∀ t, 0 ≤ t → |g t| ≤ b/(t+S.r)^2)
    (low : ∀ t, 0 ≤ t → t ≤ S.r/2 → f t = 0 ∧ g t = 0) :
    |∫ M in S.good, f (S.B M)*(S.η-S.ω*S.B M-S.B M*S.sq M)+g (S.B M)*(S.sq M-coeff d*S.B M^2) ∂S.minorLaw| ≤
      S.θ*(1600*a*(S.minorLaw.real (band S T)+second S T)+(2+2*coeff d*b)*S.minorLaw.real (band S T))+bandRare S T+
        2*coeff d/L*∫ M in S.good, |f (S.B M)| *(S.η+S.σ M^3)+|g (S.B M)| *S.σ M^2 ∂S.minorLaw := by
  have L1 := S.L1; have L0 := S.L0; have θ0 := S.θ_pos; have ηp := S.ηp; have rp := S.rp
  have c1 := one_le_coeff S.deg
  have d1 : 0 < (d:ℝ)-1 := by linarith [S.deg]
  have b0 := test_bound_nonneg hg
  have X := exchange_band E fun t t0 h => ⟨(low t t0 h).1,by rw [(low t t0 h).2,zero_div]⟩
  let I (M : Sample n) := f (S.B M)*(S.η-S.ω*S.B M-S.B M*S.sq M)+g (S.B M)*(S.sq M-coeff d*S.B M^2)
  let I' (M : Sample n) := f (S.B M)*(S.μ M/‖S.z‖^2-S.B M-S.μ M*S.sq M/(‖S.z‖^2)^2)+g (S.B M)/(d-1)*(S.D M-S.sq M)
  let J (M : Sample n) := |f (S.B M)| *(S.η+S.σ M^3)+|g (S.B M)| *S.σ M^2
  have key : ∫ M in S.good, |I M-I' M|+1/L*S.load f (fun t => g t/(d-1)) M ∂S.minorLaw ≤
      2*coeff d*b*S.θ*S.minorLaw.real (band S T)+∫ M in S.good, 2*coeff d/L*J M ∂S.minorLaw := by
    refine mean_le (by positivity) fun M hM => ?_
    have s0 := σ_pos (S := S) (M := M)
    have B0 : 0 ≤ S.B M := B0
    have G : |g (S.B M)| *S.σ M^2 ≤ b*(band S T).indicator 1 M := by
      by_cases h : M ∈ band S T
      · rw [Set.indicator_of_mem h,Pi.one_apply,mul_one]; exact (le_div_iff₀ (by positivity)).1 (hg _ B0)
      · have : g (S.B M) = 0 := by
          rcases not_and_or.1 (show ¬(_ ∧ _) from h) with h | h <;> rw [not_le] at h
          · exact (low _ B0 (by linarith)).2
          · have := E.root
            exact (div_eq_zero_iff.1 (E.zero (S.B M) (by linarith)).2).resolve_right d1.ne'
        rw [this,Set.indicator_of_notMem h]; simp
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
      _ ≤ 1/L*(|f (S.B M)| *(S.η+S.σ M^3))+1/L*(|f (S.B M)| *(S.η+S.σ M^3))+
          2*coeff d*S.θ*(b*(band S T).indicator 1 M)+
          coeff d*(1/L*(|g (S.B M)| *S.σ M^2))+1/L*(coeff d*|g (S.B M)| *S.σ M^2) := by
        gcongr; linarith
      _ = 2/L*(|f (S.B M)| *(S.η+S.σ M^3))+2*coeff d*b*S.θ*(band S T).indicator 1 M+
          2*coeff d/L*(|g (S.B M)| *S.σ M^2) := by ring
      _ ≤ 2*coeff d/L*(|f (S.B M)| *(S.η+S.σ M^3))+2*coeff d*b*S.θ*(band S T).indicator 1 M+
          2*coeff d/L*(|g (S.B M)| *S.σ M^2) := by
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

/-- **The balance for a large trace.** This is `Stage.balance` with the probability of the band in the error. -/
theorem balance {b : ℝ} (E : S.Tests a T f fun t => g t/(d-1)) (hg : ∀ t, 0 ≤ t → |g t| ≤ b/(t+S.r)^2)
    (low : ∀ t, 0 ≤ t → t ≤ S.r/2 → f t = 0 ∧ g t = 0) :
    |∫ M in S.good, f (S.B M)*(S.η-S.ω*S.B M-S.B M*S.sq M)+g (S.B M)*(S.sq M-coeff d*S.B M^2) ∂S.minorLaw| ≤
      S.θ*(1600*a*(S.minorLaw.real (band S T)+second S T)+(2+2*coeff d*b)*S.minorLaw.real (band S T))+rare S+
        2*coeff d/L*∫ M in S.good, |f (S.B M)| *(S.η+S.σ M^3)+|g (S.B M)| *S.σ M^2 ∂S.minorLaw := by
  exact (balance_band E hg low).trans (add_le_add (add_le_add le_rfl (bandRare_le S T)) le_rfl)

/-- On the band the crude second moment estimate costs only a power of the slack. -/
lemma second_band_le : second S T ≤ L^3*S.minorLaw.real (band S T) := by
  have := S.L0
  refine (mean_le (S := S) (V := S.near T ∩ band S T) (W := band S T) (H := 0)
    (F := fun M => S.sq M/S.σ M^2) (by positivity : 0 ≤ L^3) fun M hM => ?_).trans_eq (by simp)
  have := σ_pos (S := S) (M := M)
  rw [Set.indicator_of_mem hM.2,Pi.one_apply,mul_one,Pi.zero_apply,add_zero]
  exact (div_le_iff₀ (by positivity)).2 (second_crude hM.1.1).2

/-- **Weighted localized trace balance.** Only the diagonal failure and long list errors
remain when the band has zero probability. -/
theorem balance_local_weight {b : ℝ} (E : S.Tests a T f fun t => g t/(d-1)) (hg : ∀ t, 0 ≤ t → |g t| ≤ b/(t+S.r)^2)
    (low : ∀ t, 0 ≤ t → t ≤ S.r/2 → f t = 0 ∧ g t = 0) (hb : b ≤ L)
    {W : ℝ} (w1 : 1 ≤ W) (wide : S.h₀*S.R/S.r^2 ≤ W*S.θ) :
    |∫ M in S.good, f (S.B M)*(S.η-S.ω*S.B M-S.B M*S.sq M)+g (S.B M)*(S.sq M-coeff d*S.B M^2) ∂S.minorLaw| ≤
      L^20*(W*S.θ)*S.minorLaw.real (band S T)+L^20/(size n*S.r^2)+
        2*coeff d/L*∫ M in S.good, |f (S.B M)| *(S.η+S.σ M^3)+|g (S.B M)| *S.σ M^2 ∂S.minorLaw := by
  have L1 := S.L1; have L0 := S.L0; have θ0 := S.θ_pos; have rp := S.rp; have np := size_pos n
  have a0 := E.pos; have c0 := zero_lt_one.trans_le (one_le_coeff S.deg)
  have r1 : S.r ≤ 1 := E.root.trans (E.small.trans (by scale))
  have θW : S.θ ≤ W*S.θ := le_mul_of_one_le_left θ0.le w1
  have W0 : 0 < W := zero_lt_one.trans_le w1
  have poly : 1600*L*(1+L^3)+(2+2*L*L)+4*L^12+2*L^10 ≤ L^20 := by
    linarith only [show 1600*L ≤ L^20/6 by scale, show 1600*L^4 ≤ L^20/6 by scale,
      show 2 ≤ L^20/6 by scale, show 2*L^2 ≤ L^20/6 by scale,
      show 4*L^12 ≤ L^20/6 by scale, show 2*L^10 ≤ L^20/6 by scale]
  have finite : 6*L^13/size n/S.r^2+1/size n ≤ L^20/(size n*S.r^2) := by
    field_simp
    linarith [show 6*L^13 ≤ L^20/2 by scale, show 1 ≤ L^20/2 by scale, pow_le_one₀ rp.le r1 (n := 2)]
  refine (balance_band E hg low).trans (add_le_add ?_ le_rfl)
  set P := S.minorLaw.real (band S T)
  have P0 : 0 ≤ P := measureReal_nonneg
  unfold bandRare
  rw [mul_div_assoc (4*L^12)]
  calc _ ≤ (W*S.θ)*(1600*L*(P+L^3*P)+(2+2*L*L)*P)+
        (4*L^12*(W*S.θ)*P+6*L^13/size n/S.r^2+(W*S.θ)*(2*L^10)*P+1/size n) := by
          have moment := second_band_le (S := S) (T := T)
          have moment0 : 0 ≤ second S T := by
            refine setIntegral_nonneg (Set.toFinite _).measurableSet fun M hM => ?_
            exact div_nonneg (second_crude hM.1.1).1 (sq_nonneg _)
          have b0 := test_bound_nonneg hg
          have := E.le; have := S.c_le
          have mixed : S.minorLaw.real (band S T ∩ S.tameᶜ) ≤ P := measureReal_mono Set.inter_subset_left
          gcongr ?_ *(1600*?_ *(P+?_)+(2+2*?_ *?_)*P)+(4*L^12*?_ *P+_+?_ *(2*L^10)*?_+_)
    _ = (1600*L*(1+L^3)+(2+2*L*L)+4*L^12+2*L^10)*(W*S.θ)*P+
        (6*L^13/size n/S.r^2+1/size n) := by ring
    _ ≤ _ := add_le_add (by gcongr) finite

/-- **Localized trace balance.** Only the diagonal failure and long list errors
remain when the band has zero probability. -/
theorem balance_local {b : ℝ} (E : S.Tests a T f fun t => g t/(d-1)) (hg : ∀ t, 0 ≤ t → |g t| ≤ b/(t+S.r)^2)
    (low : ∀ t, 0 ≤ t → t ≤ S.r/2 → f t = 0 ∧ g t = 0) (hb : b ≤ L) (sep : S.Spaced) :
    |∫ M in S.good, f (S.B M)*(S.η-S.ω*S.B M-S.B M*S.sq M)+g (S.B M)*(S.sq M-coeff d*S.B M^2) ∂S.minorLaw| ≤
      L^20*S.θ*S.minorLaw.real (band S T)+L^20/(size n*S.r^2)+
        2*coeff d/L*∫ M in S.good, |f (S.B M)| *(S.η+S.σ M^3)+|g (S.B M)| *S.σ M^2 ∂S.minorLaw := by
  have := S.L1
  have := S.θ_pos
  simpa only [one_mul] using balance_local_weight E hg low hb (W := 1) le_rfl
    ((S.wide_cost sep).trans (by rw [one_mul]; scale))

end SparseEdge.Nearby.Tail
