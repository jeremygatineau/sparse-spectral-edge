module

public import SparseEdge.Noise.TraceVertex

@[expose] public section


/-! # A pointwise defect estimate on the full noisy sample

At a regular vertex the error is quadratic in the mixed terms.
An exceptional vertex is paid for at the larger width. P is a
separate cost for exceptionally large incident quadratic forms. -/
noncomputable section
open MeasureTheory Matrix Finset Filter Real
open scoped NNReal ComplexConjugate
namespace SparseEdge.TraceLaw.Noisy.Trial
open MicroLaw MicroLaw.Drift MicroLaw.Signed MicroLaw.Signed.NoisyClose Green Green.Micro Resolvent SingularValues
variable {n : ℕ} {d : ℝ≥0} {L a T : ℝ} (S : Trial d n L) {f ψ : ℝ → ℝ}

def bad (k : Fin (n+1)) : Set (Draw (n+1) S.F) := {x | remove S.F k x ∉ S.good ∨ x ∉ S.whole}

/-- The good minors with a trace near the support of the tests. -/
def near (T : ℝ) : Set (Draw n S.F) := S.good ∩ {M | S.B M ≤ 2*T}

/-- The exchangeable sum at the vertex `k` of the full matrix. -/
def outer (f ψ : ℝ → ℝ) (k : Fin (n+1)) (x : Draw (n+1) S.F) : ℝ :=
  S.whole.indicator 1 x*(f (S.b x)*(S.X k x-S.b x)+ψ (S.b x)*(S.D' x-S.X k x^2))

/-- Its expansion at the minor. The function `p` is the slope of `f` at the trace of the minor. -/
def inner (f ψ : ℝ → ℝ) (p : Draw n S.F → ℝ) (k : Fin (n+1)) (x : Draw (n+1) S.F) : ℝ :=
  let M := remove S.F k x
  S.good.indicator 1 M*(opening S.z S.h (S.B M) (f (S.B M)) (p M) (S.A k x) (S.C k x) (S.e k x) (S.v k x)+
    ψ (S.B M)*(S.D M-S.C k x^2))

lemma outer_sum (x : Draw (n+1) S.F) : ∑ k, S.outer f ψ k x = 0 := by
  have np := size_pos n; have ηp := S.ηp
  have e₁ : ∑ k, S.X k x = size n*S.b x := by
    rw [b,Noisy.trace,normTrace_diag ηp,mul_div_cancel₀ _ np.ne']
  have e₂ : ∑ k, S.X k x^2 = size n*S.D' x := by
    change _ = size n*((∑ k, S.X k x^2)/size n); field_simp
  simp only [outer,← mul_sum,sum_add_distrib,sum_sub_distrib,e₁,e₂,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  unfold size; ring

/-- The minors whose trace at the larger width has the size `R`. -/
def tame : Set (Draw n S.F) := {M | S.B₀ M ≤ L*S.R}

/-- An irregular vertex is recognized at the larger width, unless the trace is large there. -/
lemma irregular {k : Fin (n+1)} {x : Draw (n+1) S.F} (small : S.σ (remove S.F k x) ≤ 1)
    (short : S.shortAt k x L) (he : 1/4 < ‖S.e k x‖) : ‖S.e k x‖^2 ≤
      S.tame.indicator 1 (remove S.F k x)*(4*S.W₀ k x)+S.tameᶜ.indicator 1 (remove S.F k x)*S.W k x := by
  by_cases tame : remove S.F k x ∈ S.tame
  · have near := S.mixed_near tame small short
    rw [Set.indicator_of_mem tame,Set.indicator_of_notMem (not_not.2 tame),Pi.one_apply]
    have := norm_sub_norm_le (S.e k x) (S.e₀ k x)
    rw [norm_sub_rev (S.e k x) (S.e₀ k x)] at this
    nlinarith [sq_nonneg ‖dotE k (S.full x) S.u‖,norm_nonneg (S.e₀ k x)]
  · rw [Set.indicator_of_notMem tame,Set.indicator_of_mem (show _ ∈ S.tameᶜ from tame),Pi.one_apply]
    linarith [sq_nonneg ‖S.v k x‖]

/-- The number `p M` is the slope of `f` at the trace of the minor `M`, near the support of the test. -/
def Slope (a T : ℝ) (f : ℝ → ℝ) (p : Draw n S.F → ℝ) (M : Draw n S.F) : Prop :=
  (S.B M ≤ 2*T → |p M| ≤ a/S.σ M^4 ∧ ∀ v, 0 ≤ v → |v-S.B M| ≤ S.σ M/2 →
    |f v-f (S.B M)-p M*(v-S.B M)| ≤ a/S.σ M^4*(|v-S.B M|^2/S.σ M)) ∧ (2*T < S.B M → p M = 0)

/-- The weight of the squared mixed forms in the defect. -/
def mixedWeight (a T : ℝ) (M : Draw n S.F) (y : ℝ) : ℝ :=
  (S.near T).indicator 1 M*(a/S.σ M^3*(200*y+1100*(S.θ*(y+S.σ M)))+
    (L^18+S.tameᶜ.indicator 1 M*(L^10/S.σ M^2)))

/-- The weight of the outgoing form in the defect. -/
def outWeight (a T : ℝ) (M : Draw n S.F) (y : ℝ) : ℝ :=
  (S.near T).indicator 1 M*(a/S.σ M^3*(1100*(S.θ*((y+S.σ M)*y))))

namespace Tests
variable {S} (E : S.Tests a T f ψ) {p : Draw n S.F → ℝ} {M : Draw n S.F} {k : Fin (n+1)} {x : Draw (n+1) S.F}
include E

/-- The scale is small near the support of the tests. -/
lemma σ_small (hM : S.B M ≤ 2*T) : S.σ M ≤ 1/L^38 := by
  have L1 := S.L1
  calc S.σ M ≤ 3*T := by linarith [E.root]
    _ ≤ 3*(1/L^39) := by gcongr; exact E.small
    _ ≤ _ := by scale

/-- The two sizes in terms of `a` and `L`. -/
lemma sizes (hM : 0 ≤ S.B M) : |f (S.B M)| ≤ a/S.σ M^3 ∧ |ψ (S.B M)| ≤ L/S.σ M^2 :=
  ⟨(E.first _ hM).size,(E.second _ hM).size⟩

/-- **The defect at a regular vertex.** -/
lemma regular (hp : S.Slope a T f p (remove S.F k x)) (hM : remove S.F k x ∈ S.good) (near : S.B (remove S.F k x) ≤ 2*T)
    (hx : x ∈ S.whole) (short : S.shortAt k x L) (he : ‖S.e k x‖ ≤ 1/4) :
    |S.outer f ψ k x-S.inner f ψ p k x| ≤
      a/S.σ (remove S.F k x)^3*(200*(S.C k x*S.W k x)+
        1100*(S.θ*((S.C k x+S.σ (remove S.F k x))*(S.W k x+S.A k x*S.C k x))))+
          1/L*S.load f ψ (remove S.F k x)+L^17*S.W k x+L^8*S.h := by
  obtain ⟨hp,rem⟩ := hp.1 near
  have L1 := S.L1; have L0 := S.L0; have h0 := S.h_pos; have θ0 := S.θ_pos; have ηp := S.ηp
  have s0 := σ_pos (S := S) (M := remove S.F k x)
  have small := E.σ_small near
  have hs := h_le (S := S) (M := remove S.F k x)
  have hθ := θ_σ (S := S) (M := remove S.F k x)
  have b0 : 0 ≤ S.b x := S.b0 (x := x)
  have B0 : 0 ≤ S.B (remove S.F k x) := B0
  have Bs := B_le (S := S) (M := remove S.F k x)
  obtain ⟨f1,ψ1⟩ := E.sizes B0
  obtain ⟨A0,C0⟩ := forms_nonneg (S := S) (k := k) (x := x)
  obtain ⟨A1,C1⟩ := forms_short short
  have v2 := mixed_deriv (S := S) (k := k) (x := x)
  obtain ⟨Θ,hΘ,hb⟩ := jump (S := S) (k := k) (x := x)
  have gap := gap_le (S := S) (k := k) (x := x)
  have gap' : |S.b x-S.B (remove S.F k x)| ≤ S.σ (remove S.F k x)/2 := by
    linarith [S.order.2.1,r_le (S := S) (M := remove S.F k x),S.rp]
  have z4 : 1/L^100 ≤ 1/4 := by scale
  have X := site_root (S := S) (k := k) (x := x)
  have X1 := full_le (k := k) hx k
  have D1 := D'_le (k := k) hx
  have D2 := D_change hM hx short (by scale) he
  have lip := (E.second _ B0).lip b0 gap'
  have a0 := E.pos
  rw [outer,inner,load,Set.indicator_of_mem hx,Set.indicator_of_mem hM]
  simp only [Pi.one_apply,one_mul]
  have rem := rem _ b0 gap'
  set s := S.σ (remove S.F k x)
  set A := S.A k x
  set C := S.C k x
  set X' := S.X k x
  set F := f (S.B (remove S.F k x))
  set Ψ := ψ (S.B (remove S.F k x))
  set e := S.e k x
  set v := S.v k x
  have tiny : L^6*s^2 ≤ L^3*s ∧ L^6*s^2 ≤ 1 := by constructor <;> scale
  have P2 : A*C ≤ L^6*s^2 := (mul_le_mul A1 C1 C0 (by positivity)).trans_eq (by ring)
  have P0 : 0 ≤ A*C := mul_nonneg A0 C0
  have first := (opening_error (F := F) (a := a/s^4) (S.shift.trans z4) he A0 C0 (P2.trans tiny.2) hΘ X hb h0 hs B0
    Bs gap' (f1.trans_eq (by field_simp)) hp rem).trans
      (first_small L1 s0 small C0 C1 E.pos hθ A0 A1 (sq_nonneg ‖e‖) (sq_nonneg ‖v‖) f1)
  have δ : |S.b x-S.B (remove S.F k x)| ≤ 12*L^3*S.h*s := by
    have v1 : ‖v‖ ≤ L^3*s := le_of_sq_le_sq (v2.trans (P2.trans_eq (by ring))) (by positivity)
    rw [hb]
    calc _ ≤ S.h*(6*(L^3*s+L^3*s)) := Size.mul (abs_of_pos h0).le
          ((MicroLaw.Balance.jump_bounds (S.shift.trans z4) he P0 hΘ).1.trans (by linarith only [P2,tiny.1,v1]))
      _ = _ := by ring
  have cap : |S.D' x-X'^2| ≤ (L*s)^2 := by
    have := pow_le_pow_left₀ (imagDiag_nonneg ηp _ k) X1 2
    exact abs_le.2 ⟨by linarith [D1.1],by linarith [D1.2,sq_nonneg X']⟩
  have second := second_small L1 s0 small C0 C1 (norm_nonneg e) P0 (by positivity) ψ1 δ h0.le lip cap D2 le_rfl P2
    (square_error S.shift z4 he A0 C0 X)
  rw [add_sub_add_comm]
  refine (Size.add first second).trans ?_
  have : L^17*‖e‖^2 ≤ L^17*S.W k x := by gcongr; exact le_add_of_nonneg_right (sq_nonneg _)
  linarith only [this]

/-- The full matrix at any vertex. -/
lemma outer_crude (near : S.B (remove S.F k x) ≤ 2*T) : |S.outer f ψ k x| ≤ L^4/S.σ (remove S.F k x)^2 := by
  have L1 := S.L1; have L0 := S.L0; have ηp := S.ηp
  have s0 := σ_pos (S := S) (M := remove S.F k x)
  have small := E.σ_small near
  by_cases hx : x ∈ S.whole
  swap
  · rw [outer,Set.indicator_of_notMem hx,zero_mul,abs_zero]; positivity
  have b0 : 0 ≤ S.b x := S.b0 (x := x)
  have gap := abs_le.1 (gap_le (S := S) (k := k) (x := x))
  have half : S.σ (remove S.F k x)/2 ≤ S.b x+S.r := by
    change (S.B _+S.r)/2 ≤ _
    linarith [S.order.2.1,S.rp,B0 (S := S) (M := remove S.F k x)]
  have X0 : 0 ≤ S.X k x := imagDiag_nonneg ηp _ k
  have X1 := full_le (k := k) hx k
  have D1 := D'_le (k := k) hx
  have top : S.b x ≤ L*S.σ (remove S.F k x) := by
    have : S.b x ≤ 1*S.σ (remove S.F k x) := by linarith [S.order.2.1,S.rp]
    refine this.trans ?_; gcongr; linarith
  have f1 := (E.first _ b0).size
  have ψ1 := (E.second _ b0).size
  have aL := E.le
  rw [outer,Set.indicator_of_mem hx,Pi.one_apply,one_mul]
  set s := S.σ (remove S.F k x)
  have X2 := pow_le_pow_left₀ X0 X1 2
  have p1 : |f (S.b x)*(S.X k x-S.b x)| ≤ L/(s/2)^3*(L*s) := Size.mul (f1.trans (by gcongr))
    (abs_le.2 ⟨by linarith,by linarith⟩)
  have p2 : |ψ (S.b x)*(S.D' x-S.X k x^2)| ≤ L/(s/2)^2*(L*s)^2 := Size.mul (ψ1.trans (by gcongr))
    (abs_le.2 ⟨by linarith [D1.1],by linarith [D1.2,sq_nonneg (S.X k x)]⟩)
  refine (Size.add p1 p2).trans ?_
  calc _ = (8*L^2+4*L^3*s^2)/s^2 := by field_simp; ring
    _ ≤ (8*L^2+4*L^3*1)/s^2 := by gcongr; exact pow_le_one₀ s0.le (small.trans (by scale))
    _ ≤ _ := by gcongr; nlinarith [pow_pos L0 2,pow_pos L0 3]

/-- The expansion at any vertex, for lists of any length. -/
lemma inner_crude {m : ℝ} (hM : remove S.F k x ∈ S.good) (near : S.B (remove S.F k x) ≤ 2*T)
    (hp : |p (remove S.F k x)| ≤ a/S.σ (remove S.F k x)^4) (m1 : 1 ≤ m) (short : S.A k x ≤ 2*m*L*S.σ (remove S.F k x) ∧ S.C k x ≤ 2*m*L*S.σ (remove S.F k x)) :
    |S.inner f ψ p k x| ≤ L^6*m^3*(1+‖S.e k x‖)/S.σ (remove S.F k x)^2 := by
  have L1 := S.L1; have L0 := S.L0; have ηp := S.ηp
  have s0 := σ_pos (S := S) (M := remove S.F k x)
  have small := E.σ_small near
  have hs := h_le (S := S) (M := remove S.F k x)
  have B0 : 0 ≤ S.B (remove S.F k x) := B0
  have Bs := B_le (S := S) (M := remove S.F k x)
  obtain ⟨f1,ψ1⟩ := E.sizes B0
  obtain ⟨A0,C0⟩ := forms_nonneg (S := S) (k := k) (x := x)
  obtain ⟨A1,C1⟩ := short
  have v2 := mixed_deriv (S := S) (k := k) (x := x)
  have D1 := D_le hM
  have aL := E.le
  have a0 := E.pos
  have N1 : 1 ≤ 2*m*L := by nlinarith
  rw [inner,Set.indicator_of_mem hM,Pi.one_apply,one_mul]
  set s := S.σ (remove S.F k x)
  have s1 : s ≤ 1 := small.trans (by scale)
  have v1 : ‖S.v k x‖ ≤ 2*m*L*s :=
    le_of_sq_le_sq (v2.trans ((mul_le_mul A1 C1 C0 (by positivity)).trans_eq (by ring))) (by positivity)
  have p1 := opening_crude (e := S.e k x) (a := a/s^4) (S.shift.trans (by scale)) N1 s0 s1 A0 A1 C0 C1 v1 S.h_pos.le
    hs B0 Bs (f1.trans_eq (by field_simp)) hp
  have p2 : |ψ (S.B (remove S.F k x))*(S.D (remove S.F k x)-S.C k x^2)| ≤ L/s^2*((L*1)^2+(2*m*L*1)^2) := by
    refine Size.mul ψ1 (Size.sub ?_ ?_)
    · rw [abs_of_nonneg D1.1]; exact D1.2.trans (by gcongr)
    · rw [abs_of_nonneg (by positivity)]; gcongr; exact C1.trans (by gcongr)
  refine (Size.add p1 p2).trans ?_
  have e0 := norm_nonneg (S.e k x)
  have m2 : m^2 ≤ m^3 := pow_le_pow_right₀ m1 (by decide)
  have m3 : 1 ≤ m^3 := one_le_pow₀ m1
  have big : 245*L^4 ≤ L^6 := by
    calc _ ≤ L^2*L^4 := by gcongr; nlinarith
      _ = _ := by ring
  calc _ = (240*a*L^3*m^3*(1+‖S.e k x‖)+L^3*(1+4*m^2)*1)/s^2 := by field_simp; ring
    _ ≤ (240*L*L^3*m^3*(1+‖S.e k x‖)+L^4*(m^3+4*m^3)*(1+‖S.e k x‖))/s^2 := by gcongr <;> linarith
    _ = 245*L^4*m^3*(1+‖S.e k x‖)/s^2 := by ring
    _ ≤ _ := by gcongr

/-- **The defect at every vertex.** The weights of the mixed and of the outgoing form contain the regular vertices. The
irregular vertices are recognized at the larger width, unless the trace is large there. The last two terms are rare
events. -/
lemma defect (hp : ∀ M, S.Slope a T f p M) (k : Fin (n+1)) (x : Draw (n+1) S.F)
    {P : ℝ} (P0 : 0 ≤ P) (large : remove S.F k x ∈ S.good → ¬ S.shortAt k x L →
      ∃ m : ℝ, 1 ≤ m ∧ (S.A k x ≤ 2*m*L*S.σ (remove S.F k x) ∧ S.C k x ≤ 2*m*L*S.σ (remove S.F k x)) ∧
        2*L^6*m^3*(1+‖S.e k x‖)/S.σ (remove S.F k x)^2 ≤ P+S.W k x) :
    |S.outer f ψ k x-S.inner f ψ p k x| ≤
      (S.mixedWeight a T (remove S.F k x) (S.C k x)*S.W k x+
        S.outWeight a T (remove S.F k x) (S.C k x)*S.A k x)+
      (1/L*(S.good.indicator (S.load f ψ) (remove S.F k x))+L^8*S.h+
        S.tame.indicator 1 (remove S.F k x)*(L^11/S.r^2)*S.W₀ k x+L^12/S.r^2*(S.bad k).indicator 1 x+
          P) := by
  have L1 := S.L1; have L0 := S.L0; have h0 := S.h_pos; have θ0 := S.θ_pos; have np := size_pos n
  have rp := S.rp; have a0 := E.pos
  have s0 := σ_pos (S := S) (M := remove S.F k x)
  have rs := r_le (S := S) (M := remove S.F k x)
  obtain ⟨A0,C0⟩ := forms_nonneg (S := S) (k := k) (x := x)
  have W0 : 0 ≤ S.W k x := by positivity
  have W₀0 : 0 ≤ S.W₀ k x := by positivity
  have load0 : 0 ≤ S.good.indicator (S.load f ψ) (remove S.F k x) :=
    Set.indicator_nonneg (fun M _ => by have := σ_pos (S := S) (M := M); unfold load; positivity) _
  have i₁ := ind_nonneg S.tame (remove S.F k x)
  have i₂ := ind_nonneg S.tameᶜ (remove S.F k x)
  have i₃ := ind_nonneg (S.bad k) x
  have i₅ := ind_nonneg (S.near T) (remove S.F k x)
  have c0 : 0 ≤ S.C k x := C0
  have mix0 : 0 ≤ S.mixedWeight a T (remove S.F k x) (S.C k x)*S.W k x := by unfold mixedWeight; positivity
  have out0 : 0 ≤ S.outWeight a T (remove S.F k x) (S.C k x)*S.A k x := by unfold outWeight; positivity
  have gap := abs_le.1 (gap_le (S := S) (k := k) (x := x))
  by_cases near : S.B (remove S.F k x) ≤ 2*T
  swap
  · push Not at near
    have hT := E.root
    have e₁ := E.zero (S.b x) (by linarith [S.order.2.1])
    have e₂ := E.zero (S.B (remove S.F k x)) (by linarith)
    rw [outer,inner,opening,e₁.1,e₁.2,e₂.1,e₂.2,(hp _).2 near]
    simp only [zero_mul,add_zero,mul_zero,sub_zero,abs_zero]
    positivity
  have full := E.outer_crude (k := k) (x := x) near
  have small := E.σ_small near
  by_cases hM : remove S.F k x ∈ S.good
  swap
  · have : |S.outer f ψ k x-S.inner f ψ p k x| ≤ L^12/S.r^2 := by
      rw [inner,Set.indicator_of_notMem hM,zero_mul,sub_zero]
      refine full.trans (div_le_div₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by decide)) (by positivity)
        (by gcongr))
    rw [Set.indicator_of_mem (show x ∈ S.bad k from .inl hM),Pi.one_apply,mul_one]
    linarith [show 0 ≤ 1/L*(S.good.indicator (S.load f ψ) (remove S.F k x))+L^8*S.h+
      S.tame.indicator 1 (remove S.F k x)*(L^11/S.r^2)*S.W₀ k x by positivity,
      P0]
  have one : (S.near T).indicator 1 (remove S.F k x) = (1:ℝ) :=
    Set.indicator_of_mem (show _ ∈ S.near T from ⟨hM,near⟩) _
  have e0 := norm_nonneg (S.e k x)
  have crude {m : ℝ} (m1 : 1 ≤ m) (short : S.A k x ≤ 2*m*L*S.σ (remove S.F k x) ∧ S.C k x ≤ 2*m*L*S.σ (remove S.F k x)) :
      |S.outer f ψ k x-S.inner f ψ p k x| ≤ 2*L^6*m^3*(1+‖S.e k x‖)/S.σ (remove S.F k x)^2 := by
    refine (Size.sub full (E.inner_crude hM near ((hp _).1 near).1 m1 short)).trans ?_
    have : L^4 ≤ L^6*m^3*(1+‖S.e k x‖) := by
      calc L^4 = L^4*1*(1+0) := by ring
        _ ≤ _ := by gcongr; exacts [by linarith,by decide,one_le_pow₀ m1]
    rw [← add_div]; gcongr; linarith
  -- the weight of the squared mixed forms is at least `L^18`
  have weight : (L^18+S.tameᶜ.indicator 1 (remove S.F k x)*(L^10/S.σ (remove S.F k x)^2))*S.W k x ≤
      S.mixedWeight a T (remove S.F k x) (S.C k x)*S.W k x := by
    rw [mixedWeight,one,one_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) W0
  have t₁ : 0 ≤ 1/L*(S.good.indicator (S.load f ψ) (remove S.F k x))+L^8*S.h := by positivity
  have t₂ : 0 ≤ S.tame.indicator 1 (remove S.F k x)*(L^11/S.r^2)*S.W₀ k x := by positivity
  have t₃ : 0 ≤ L^12/S.r^2*(S.bad k).indicator 1 x := by positivity
  have t₄ : 0 ≤ P := by positivity
  have ew : ‖S.e k x‖^2 ≤ S.W k x := le_add_of_nonneg_right (sq_nonneg _)
  by_cases short : S.shortAt k x L
  swap
  · -- a long list
    obtain ⟨m,m1,hm,mb⟩ := large hM short
    have total := (crude m1 hm).trans mb
    have : 1*S.W k x ≤ S.mixedWeight a T (remove S.F k x) (S.C k x)*S.W k x := by
      refine le_trans ?_ weight
      gcongr
      exact (one_le_pow₀ (by linarith)).trans (le_add_of_nonneg_right (by positivity))
    linarith only [total,this,out0,t₁,t₂,t₃]
  have crude := crude (by linarith) (forms_le short)
  by_cases he : ‖S.e k x‖ ≤ 1/4
  · by_cases hx : x ∈ S.whole
    · -- a regular vertex
      have main := E.regular (hp _) hM near hx short he
      rw [Set.indicator_of_mem hM]
      have : a/S.σ (remove S.F k x)^3*(200*(S.C k x*S.W k x)+1100*(S.θ*((S.C k x+S.σ (remove S.F k x))*
          (S.W k x+S.A k x*S.C k x))))+L^17*S.W k x ≤
          S.mixedWeight a T (remove S.F k x) (S.C k x)*S.W k x+
            S.outWeight a T (remove S.F k x) (S.C k x)*S.A k x := by
        have pow : L^17*S.W k x ≤ (L^18+S.tameᶜ.indicator 1 (remove S.F k x)*(L^10/S.σ (remove S.F k x)^2))*S.W k x := by
          gcongr
          exact (pow_le_pow_right₀ (by linarith) (by decide)).trans (le_add_of_nonneg_right (by positivity))
        rw [mixedWeight,outWeight,one]
        change _ ≤ 1*(a/_*(200*S.C k x+1100*(S.θ*(S.C k x+_)))+_)*_+1*(a/_*(1100*(S.θ*((S.C k x+_)*S.C k x))))*_
        linear_combination pow
      linarith only [main,this,t₂,t₃,t₄]
    · -- the diagonal bound fails for the full matrix
      rw [Set.indicator_of_mem (show x ∈ S.bad k from .inr hx),Pi.one_apply,mul_one] at t₃ ⊢
      have : 2*L^6*L^3*(1+‖S.e k x‖)/S.σ (remove S.F k x)^2 ≤ L^12/S.r^2 := by
        gcongr
        calc _ ≤ 2*L^6*L^3*(1+1/4) := by gcongr
          _ = 5/2*L^9 := by ring
          _ ≤ L^12 := by scale
      linarith only [crude,this,mix0,out0,t₁,t₂,t₄]
  -- an irregular vertex
  have seen := S.irregular (small.trans (by scale)) short (not_le.1 he)
  have : 2*L^6*L^3*(1+‖S.e k x‖)/S.σ (remove S.F k x)^2 ≤
      S.tame.indicator 1 (remove S.F k x)*(L^11/S.r^2)*S.W₀ k x+
        S.tameᶜ.indicator 1 (remove S.F k x)*(L^10/S.σ (remove S.F k x)^2)*S.W k x := by
    calc _ ≤ 2*L^6*L^3*(20*‖S.e k x‖^2)/S.σ (remove S.F k x)^2 := by gcongr; nlinarith
      _ = 40*L^9*‖S.e k x‖^2/S.σ (remove S.F k x)^2 := by ring
      _ ≤ 40*L^9*(S.tame.indicator 1 (remove S.F k x)*(4*S.W₀ k x)+S.tameᶜ.indicator 1 (remove S.F k x)*S.W k x)/
          S.σ (remove S.F k x)^2 := by gcongr
      _ = S.tame.indicator 1 (remove S.F k x)*(160*L^9/S.σ (remove S.F k x)^2)*S.W₀ k x+
          S.tameᶜ.indicator 1 (remove S.F k x)*(40*L^9/S.σ (remove S.F k x)^2)*S.W k x := by ring
      _ ≤ _ := by gcongr <;> scale
  linarith only [crude,this,weight,out0,t₁,t₃,t₄,(by positivity : 0 ≤ L^18*S.W k x)]

end Tests
end SparseEdge.TraceLaw.Noisy.Trial
