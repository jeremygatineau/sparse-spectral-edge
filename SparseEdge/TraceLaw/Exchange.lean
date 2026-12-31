module

public import SparseEdge.TraceLaw.Expansion
public import SparseEdge.TraceLaw.Lists
public import SparseEdge.TraceLaw.Test

@[expose] public section


/-! # Exchange of the vertices

For all functions `f` and `ψ` the sum over the vertices `k` of

  `Φ_k = f(b) (X_k-b) + ψ(b) (D'-X_k²)`

is zero. Here `X_k` are the diagonal entries of the full matrix, `b` is their mean and `D'` the mean of their squares.
The labels are exchangeable, so `Φ_k` has mean zero in the sum. Deleting the vertex `k` replaces `Φ_k` by its
expansion `Y_k` at the minor, whose mean does not depend on `k`. This proves `exchange`:

  `E f(B) (μ/|z|² - B - μ 𝖰/|z|⁴) + E ψ(B) (D-𝖰) = O(1/(n η r))`

up to a small multiple of `E |f(B)| σ³ + E |ψ(B)| σ²`. No logarithm is lost, because at a regular vertex the error is
quadratic in the mixed forms and only its mean enters. A vertex is irregular if its mixed form is not small. This is
seen at the larger width `u`, where it has a much smaller probability (`defect`). -/
noncomputable section
open MeasureTheory Matrix Finset Filter Topology Real
open scoped NNReal ComplexConjugate
namespace SparseEdge.TraceLaw
open MicroLaw Resolvent
open MicroLaw.Balance.Site.Data (listDeg listDeg_nonneg)
open MicroLaw.Signed MicroLaw.Signed.NoisyClose MicroLaw.Drift Green Green.Micro SingularValues
namespace Stage
variable {d : ℝ≥0} {n : ℕ} {L a T : ℝ} (S : Stage d n L) {f ψ : ℝ → ℝ}

/-- A pair of tests which vanish for traces above `T`. Their sizes are `a (t+r)⁻³` and `L (t+r)⁻²`. -/
structure Tests (a T : ℝ) (f ψ : ℝ → ℝ) : Prop where
  first : ∀ t, 0 ≤ t → Jet (a/(t+S.r)^3) (t+S.r) f t
  second : ∀ t, 0 ≤ t → Jet (L/(t+S.r)^2) (t+S.r) ψ t
  zero : ∀ t, T ≤ t → f t = 0 ∧ ψ t = 0
  pos : 0 ≤ a
  le : a ≤ L
  root : S.r ≤ T
  small : T ≤ 1/L^39

/-- The good minors with a trace near the support of the tests. -/
def near (T : ℝ) : Set (Sample n) := S.good ∩ {M | S.B M ≤ 2*T}

/-- The exchangeable sum at the vertex `k` of the full matrix. -/
def outer (f ψ : ℝ → ℝ) (k : Fin (n+1)) (x : Sample (n+1)) : ℝ :=
  S.whole.indicator 1 x*(f (S.b x)*(S.X k x-S.b x)+ψ (S.b x)*(S.D' x-S.X k x^2))

/-- Its expansion at the minor. The function `p` is the slope of `f` at the trace of the minor. -/
def inner (f ψ : ℝ → ℝ) (p : Sample n → ℝ) (k : Fin (n+1)) (x : Sample (n+1)) : ℝ :=
  let M := cutBits k x
  S.good.indicator 1 M*(opening S.z S.h (S.B M) (f (S.B M)) (p M) (S.A k x) (S.C k x) (S.e k x) (S.v k x)+
    ψ (S.B M)*(S.D M-S.C k x^2))

lemma outer_sum (x : Sample (n+1)) : ∑ k, S.outer f ψ k x = 0 := by
  have np := size_pos n; have ηp := S.ηp
  have e₁ : ∑ k, S.X k x = size n*S.b x := by
    rw [b,trace,normTrace_diag ηp,mul_div_cancel₀ _ np.ne']
  have e₂ : ∑ k, S.X k x^2 = size n*S.D' x := by
    change _ = size n*((∑ k, S.X k x^2)/size n); field_simp
  simp only [outer,← mul_sum,sum_add_distrib,sum_sub_distrib,e₁,e₂,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  unfold size; ring

/-- The mean of the expansion. The terms linear in the mixed forms vanish. -/
lemma inner_mean (p : Sample n → ℝ) (k : Fin (n+1)) : ∫ x, S.inner f ψ p k x ∂S.law =
    ∫ M in S.good, f (S.B M)*(S.μ M/‖S.z‖^2-S.B M-S.μ M*S.sq M/(‖S.z‖^2)^2)+ψ (S.B M)*(S.D M-S.sq M) ∂S.minorLaw := by
  let H (M : Sample n) := herm (core d S.p S.z M)
  let i (M : Sample n) : ℝ := S.good.indicator 1 M
  let q := ‖S.z‖^2
  refine (vertex_split d S.s k fun M y x => i M*(opening S.z S.h (S.B M) (f (S.B M)) (p M)
    (outForm d S.p (H M) S.η x.2) (S.inc M y) (errTerm d S.p (H M) S.η y x) (errDot d S.p (H M) S.η y x)+
      ψ (S.B M)*(S.D M-S.inc M y^2))).trans ?_
  rw [← integral_indicator (Set.toFinite _).measurableSet]
  refine integral_congr_ae (.of_forall fun M => ?_)
  have row (y : Fin n → Bool) : ∫ x, i M*(opening S.z S.h (S.B M) (f (S.B M)) (p M)
      (outForm d S.p (H M) S.η x.2) (S.inc M y) (errTerm d S.p (H M) S.η y x) (errDot d S.p (H M) S.η y x)+
        ψ (S.B M)*(S.D M-S.inc M y^2)) ∂Green.Micro.fresh n S.p =
      i M*(f (S.B M)*(S.inc M y/q-S.B M-S.inc M y^2/q^2*S.μ M)+ψ (S.B M)*(S.D M-S.inc M y^2)) := by
    have e (x) : i M*(opening S.z S.h (S.B M) (f (S.B M)) (p M) (outForm d S.p (H M) S.η x.2) (S.inc M y)
        (errTerm d S.p (H M) S.η y x) (errDot d S.p (H M) S.η y x)+ψ (S.B M)*(S.D M-S.inc M y^2)) =
        i M*(f (S.B M)*(S.inc M y/q-S.B M)+ψ (S.B M)*(S.D M-S.inc M y^2))-
          i M*f (S.B M)*(S.inc M y^2/q^2)*outForm d S.p (H M) S.η x.2+
          (((i M*f (S.B M)*S.inc M y*2/q^2:ℝ)*conj S.z)*errTerm d S.p (H M) S.η y x+
            ((i M*(S.h/q)*(f (S.B M)-p M*(S.inc M y/q-S.B M)):ℝ)*conj S.z)*errDot d S.p (H M) S.η y x).re := by
      simp only [opening,mul_assoc,Complex.add_re,Complex.re_ofReal_mul]
      ring
    simp only [e]
    rw [FiniteMean.add,FiniteMean.sub,FiniteMean.const,integral_const_mul,out_mean,mixed_zero]
    ring
  simp only [row]
  have cm : ∫ y, S.inc M y ∂bitLaw (Fin n) S.p = S.μ M := in_mean d S.p S.ηp _
  have cs : ∫ y, S.inc M y^2 ∂bitLaw (Fin n) S.p = S.sq M := rfl
  mean_simp [cm,cs]
  by_cases hM : M ∈ S.good
  · simp only [i,Set.indicator_of_mem hM,Pi.one_apply]; ring
  · simp only [i,Set.indicator_of_notMem hM,zero_mul]

/-- The minors whose trace at the larger width has the size `R`. -/
def tame : Set (Sample n) := {M | S.B₀ M ≤ L*S.R}

/-- An irregular vertex is recognized at the larger width, unless the trace is large there. -/
lemma irregular {k : Fin (n+1)} {x : Sample (n+1)} (hM : cutBits k x ∈ S.good) (small : S.σ (cutBits k x) ≤ 1)
    (short : Short (d := d) k x L) (he : 1/4 < ‖S.e k x‖) : ‖S.e k x‖^2 ≤
      S.tame.indicator 1 (cutBits k x)*(4*S.W₀ k x)+S.tameᶜ.indicator 1 (cutBits k x)*S.W k x := by
  by_cases tame : cutBits k x ∈ S.tame
  · have near := S.mixed_near hM tame small short
    rw [Set.indicator_of_mem tame,Set.indicator_of_notMem (not_not.2 tame),Pi.one_apply]
    have := norm_sub_norm_le (S.e k x) (S.e₀ k x)
    rw [norm_sub_rev] at this
    nlinarith [sq_nonneg ‖cV d S.p S.z k x S.u‖,norm_nonneg (S.e₀ k x)]
  · rw [Set.indicator_of_notMem tame,Set.indicator_of_mem (show _ ∈ S.tameᶜ from tame),Pi.one_apply]
    linarith [sq_nonneg ‖S.v k x‖]

include S in
/-- Every list has at most `n` bits. -/
lemma short_size {k : Fin (n+1)} {x : Sample (n+1)} : Short (d := d) k x ((2*size n)^2) := by
  have dn : (d:ℝ) ≤ size n := by have := S.L1; have := S.d_le; have := S.size_le; have := S.deg; scale
  have deg (y : Fin n → Bool) : (listDeg y+d)^2 ≤ (2*size n)^2 := by
    have : listDeg y ≤ (n:ℝ) := by
      unfold Balance.Site.Data.listDeg
      refine (sum_le_sum fun j _ => show (if y j then (1:ℝ) else 0) ≤ 1 by split <;> norm_num).trans (by simp)
    have : (n:ℝ) ≤ size n := by unfold size; push_cast; linarith
    have := listDeg_nonneg y
    gcongr; linarith
  exact ⟨deg _,deg _⟩

/-- For a long list a power of `n` pays for the crude bound of `defect`. -/
lemma long_cost {σ t : ℝ} (hσ : S.r ≤ σ) (t0 : 0 ≤ t) :
    2*L^6*((2*size n)^2)^3*(1+t)/σ^2 ≤ size n^19+t^2 := by
  have L1 := S.L1; have np := size_pos n; have rp := S.rp; have N1 := one_le_size n
  have r2 : 1/σ^2 ≤ size n := by
    have := S.diag_cost; have := S.θ_le
    exact (by gcongr : 1/σ^2 ≤ 1/S.r^2).trans (by scale)
  have big : 128*L^6 ≤ size n := by have := S.size_le; scale
  calc _ = 128*L^6*size n^6*(1+t)*(1/σ^2) := by ring
    _ ≤ size n*size n^6*(1+t)*size n := by gcongr
    _ = size n^8*1+size n^8*t := by ring
    _ ≤ size n^8*size n^8+(size n^8*size n^8+t^2) := by
      gcongr
      · exact one_le_pow₀ N1
      · linarith [sq_nonneg (size n^8-t),sq_nonneg (size n^8),sq_nonneg t]
    _ = 2*size n^16+t^2 := by ring
    _ ≤ size n^19+t^2 := by gcongr; have : 2 ≤ size n := by {have := S.size_le; scale}
                            scale

/-- The size of the tests at the minor. -/
def load (f ψ : ℝ → ℝ) (M : Sample n) : ℝ := |f (S.B M)| *S.σ M^3+|ψ (S.B M)| *S.σ M^2

/-- The number `p M` is the slope of `f` at the trace of the minor `M`, near the support of the test. -/
def Slope (a T : ℝ) (f : ℝ → ℝ) (p : Sample n → ℝ) (M : Sample n) : Prop :=
  (S.B M ≤ 2*T → |p M| ≤ a/S.σ M^4 ∧ ∀ v, 0 ≤ v → |v-S.B M| ≤ S.σ M/2 →
    |f v-f (S.B M)-p M*(v-S.B M)| ≤ a/S.σ M^4*(|v-S.B M|^2/S.σ M)) ∧ (2*T < S.B M → p M = 0)

/-- The weight of the squared mixed forms in the defect. -/
def mixedWeight (a T : ℝ) (M : Sample n) (y : Fin n → Bool) : ℝ :=
  (S.near T).indicator 1 M*(a/S.σ M^3*(200*S.inc M y+1100*(S.θ*(S.inc M y+S.σ M)))+
    (L^18+S.tameᶜ.indicator 1 M*(L^10/S.σ M^2)))

/-- The weight of the outgoing form in the defect. -/
def outWeight (a T : ℝ) (M : Sample n) (y : Fin n → Bool) : ℝ :=
  (S.near T).indicator 1 M*(a/S.σ M^3*(1100*(S.θ*((S.inc M y+S.σ M)*S.inc M y))))

namespace Tests
variable {S} (E : S.Tests a T f ψ) {p : Sample n → ℝ} {M : Sample n} {k : Fin (n+1)} {x : Sample (n+1)}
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
lemma regular (hp : S.Slope a T f p (cutBits k x)) (hM : cutBits k x ∈ S.good) (near : S.B (cutBits k x) ≤ 2*T)
    (hx : x ∈ S.whole) (short : Short (d := d) k x L) (he : ‖S.e k x‖ ≤ 1/4) :
    |S.outer f ψ k x-S.inner f ψ p k x| ≤
      a/S.σ (cutBits k x)^3*(200*(S.C k x*S.W k x)+
        1100*(S.θ*((S.C k x+S.σ (cutBits k x))*(S.W k x+S.A k x*S.C k x))))+
          1/L*S.load f ψ (cutBits k x)+L^17*S.W k x+L^8*S.h := by
  obtain ⟨hp,rem⟩ := hp.1 near
  have L1 := S.L1; have L0 := S.L0; have h0 := S.h_pos; have θ0 := S.θ_pos; have ηp := S.ηp
  have s0 := σ_pos (S := S) (M := cutBits k x)
  have small := E.σ_small near
  have hs := h_le (S := S) (M := cutBits k x)
  have hθ := θ_σ (S := S) (M := cutBits k x)
  have b0 : 0 ≤ S.b x := trace_nonneg ηp x
  have B0 : 0 ≤ S.B (cutBits k x) := B0
  have Bs := B_le (S := S) (M := cutBits k x)
  obtain ⟨f1,ψ1⟩ := E.sizes B0
  obtain ⟨A0,C0⟩ := forms_nonneg (S := S) (k := k) (x := x)
  obtain ⟨A1,C1⟩ := forms_short hM short
  have v2 := mixed_deriv (S := S) (k := k) (x := x)
  obtain ⟨Θ,hΘ,hb⟩ := jump (S := S) (k := k) (x := x)
  have gap := gap_le (S := S) (k := k) (x := x)
  have gap' : |S.b x-S.B (cutBits k x)| ≤ S.σ (cutBits k x)/2 := by
    linarith [S.order.2.1,r_le (S := S) (M := cutBits k x),S.rp]
  have z4 : 1/L^100 ≤ 1/4 := by scale
  have X := site_root d S.p S.z k x ηp
  have X1 := full_le (k := k) hx k
  have D1 := D'_le (k := k) hx
  have D2 := D_change hM hx short (by scale) he
  have lip := (E.second _ B0).lip b0 gap'
  have a0 := E.pos
  rw [outer,inner,load,Set.indicator_of_mem hx,Set.indicator_of_mem hM]
  simp only [Pi.one_apply,one_mul]
  have rem := rem _ b0 gap'
  set s := S.σ (cutBits k x)
  set A := S.A k x
  set C := S.C k x
  set X' := S.X k x
  set F := f (S.B (cutBits k x))
  set Ψ := ψ (S.B (cutBits k x))
  set e := S.e k x
  set v := S.v k x
  have tiny : L^6*s^2 ≤ L^3*s ∧ L^6*s^2 ≤ 1 := by constructor <;> scale
  have P2 : A*C ≤ L^6*s^2 := (mul_le_mul A1 C1 C0 (by positivity)).trans_eq (by ring)
  have P0 : 0 ≤ A*C := mul_nonneg A0 C0
  have first := (opening_error (F := F) (a := a/s^4) (S.shift.trans z4) he A0 C0 (P2.trans tiny.2) hΘ X hb h0 hs B0
    Bs gap' (f1.trans_eq (by field_simp)) hp rem).trans
      (first_small L1 s0 small C0 C1 E.pos hθ A0 A1 (sq_nonneg ‖e‖) (sq_nonneg ‖v‖) f1)
  have δ : |S.b x-S.B (cutBits k x)| ≤ 12*L^3*S.h*s := by
    have v1 : ‖v‖ ≤ L^3*s := le_of_sq_le_sq (v2.trans (P2.trans_eq (by ring))) (by positivity)
    rw [hb]
    calc _ ≤ S.h*(6*(L^3*s+L^3*s)) := Size.mul (abs_of_pos h0).le
          ((Balance.jump_bounds (S.shift.trans z4) he P0 hΘ).1.trans (by linarith only [P2,tiny.1,v1]))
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
lemma outer_crude (near : S.B (cutBits k x) ≤ 2*T) : |S.outer f ψ k x| ≤ L^4/S.σ (cutBits k x)^2 := by
  have L1 := S.L1; have L0 := S.L0; have ηp := S.ηp
  have s0 := σ_pos (S := S) (M := cutBits k x)
  have small := E.σ_small near
  by_cases hx : x ∈ S.whole
  swap
  · rw [outer,Set.indicator_of_notMem hx,zero_mul,abs_zero]; positivity
  have b0 : 0 ≤ S.b x := trace_nonneg ηp x
  have gap := abs_le.1 (gap_le (S := S) (k := k) (x := x))
  have half : S.σ (cutBits k x)/2 ≤ S.b x+S.r := by
    change (S.B _+S.r)/2 ≤ _
    linarith [S.order.2.1,S.rp,B0 (S := S) (M := cutBits k x)]
  have X0 : 0 ≤ S.X k x := imagDiag_nonneg ηp _ k
  have X1 := full_le (k := k) hx k
  have D1 := D'_le (k := k) hx
  have top : S.b x ≤ L*S.σ (cutBits k x) := by
    have : S.b x ≤ 1*S.σ (cutBits k x) := by linarith [S.order.2.1,S.rp]
    refine this.trans ?_; gcongr; linarith
  have f1 := (E.first _ b0).size
  have ψ1 := (E.second _ b0).size
  have aL := E.le
  rw [outer,Set.indicator_of_mem hx,Pi.one_apply,one_mul]
  set s := S.σ (cutBits k x)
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
lemma inner_crude {m : ℝ} (hM : cutBits k x ∈ S.good) (near : S.B (cutBits k x) ≤ 2*T)
    (hp : |p (cutBits k x)| ≤ a/S.σ (cutBits k x)^4) (m1 : 1 ≤ m) (short : Short (d := d) k x m) :
    |S.inner f ψ p k x| ≤ L^6*m^3*(1+‖S.e k x‖)/S.σ (cutBits k x)^2 := by
  have L1 := S.L1; have L0 := S.L0; have ηp := S.ηp
  have s0 := σ_pos (S := S) (M := cutBits k x)
  have small := E.σ_small near
  have hs := h_le (S := S) (M := cutBits k x)
  have B0 : 0 ≤ S.B (cutBits k x) := B0
  have Bs := B_le (S := S) (M := cutBits k x)
  obtain ⟨f1,ψ1⟩ := E.sizes B0
  obtain ⟨A0,C0⟩ := forms_nonneg (S := S) (k := k) (x := x)
  obtain ⟨A1,C1⟩ := forms_le hM m1 short
  have v2 := mixed_deriv (S := S) (k := k) (x := x)
  have D1 := D_le hM
  have aL := E.le
  have a0 := E.pos
  have N1 : 1 ≤ 2*m*L := by nlinarith
  rw [inner,Set.indicator_of_mem hM,Pi.one_apply,one_mul]
  set s := S.σ (cutBits k x)
  have s1 : s ≤ 1 := small.trans (by scale)
  have v1 : ‖S.v k x‖ ≤ 2*m*L*s :=
    le_of_sq_le_sq (v2.trans ((mul_le_mul A1 C1 C0 (by positivity)).trans_eq (by ring))) (by positivity)
  have p1 := opening_crude (e := S.e k x) (a := a/s^4) (S.shift.trans (by scale)) N1 s0 s1 A0 A1 C0 C1 v1 S.h_pos.le
    hs B0 Bs (f1.trans_eq (by field_simp)) hp
  have p2 : |ψ (S.B (cutBits k x))*(S.D (cutBits k x)-S.C k x^2)| ≤ L/s^2*((L*1)^2+(2*m*L*1)^2) := by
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
lemma defect (hp : ∀ M, S.Slope a T f p M) (k : Fin (n+1)) (x : Sample (n+1)) :
    |S.outer f ψ k x-S.inner f ψ p k x| ≤
      (S.mixedWeight a T (cutBits k x) (NoisyClose.low k x)*S.W k x+
        S.outWeight a T (cutBits k x) (NoisyClose.low k x)*S.A k x)+
      (1/L*(S.good.indicator (S.load f ψ) (cutBits k x))+L^8*S.h+
        S.tame.indicator 1 (cutBits k x)*(L^11/S.r^2)*S.W₀ k x+L^12/S.r^2*(S.bad k).indicator 1 x+
          size n^19*(long d L k).indicator 1 x) := by
  have L1 := S.L1; have L0 := S.L0; have h0 := S.h_pos; have θ0 := S.θ_pos; have np := size_pos n
  have rp := S.rp; have a0 := E.pos
  have s0 := σ_pos (S := S) (M := cutBits k x)
  have rs := r_le (S := S) (M := cutBits k x)
  obtain ⟨A0,C0⟩ := forms_nonneg (S := S) (k := k) (x := x)
  have W0 : 0 ≤ S.W k x := by positivity
  have W₀0 : 0 ≤ S.W₀ k x := by positivity
  have load0 : 0 ≤ S.good.indicator (S.load f ψ) (cutBits k x) :=
    Set.indicator_nonneg (fun M _ => by have := σ_pos (S := S) (M := M); unfold load; positivity) _
  have i₁ := ind_nonneg S.tame (cutBits k x)
  have i₂ := ind_nonneg S.tameᶜ (cutBits k x)
  have i₃ := ind_nonneg (S.bad k) x
  have i₄ := ind_nonneg (long d L k) x
  have i₅ := ind_nonneg (S.near T) (cutBits k x)
  have c0 : 0 ≤ S.inc (cutBits k x) (NoisyClose.low k x) := C0
  have mix0 : 0 ≤ S.mixedWeight a T (cutBits k x) (NoisyClose.low k x)*S.W k x := by unfold mixedWeight; positivity
  have out0 : 0 ≤ S.outWeight a T (cutBits k x) (NoisyClose.low k x)*S.A k x := by unfold outWeight; positivity
  have gap := abs_le.1 (gap_le (S := S) (k := k) (x := x))
  by_cases near : S.B (cutBits k x) ≤ 2*T
  swap
  · push Not at near
    have hT := E.root
    have e₁ := E.zero (S.b x) (by linarith [S.order.2.1])
    have e₂ := E.zero (S.B (cutBits k x)) (by linarith)
    rw [outer,inner,opening,e₁.1,e₁.2,e₂.1,e₂.2,(hp _).2 near]
    simp only [zero_mul,add_zero,mul_zero,sub_zero,abs_zero]
    positivity
  have full := E.outer_crude (k := k) (x := x) near
  have small := E.σ_small near
  by_cases hM : cutBits k x ∈ S.good
  swap
  · have : |S.outer f ψ k x-S.inner f ψ p k x| ≤ L^12/S.r^2 := by
      rw [inner,Set.indicator_of_notMem hM,zero_mul,sub_zero]
      refine full.trans (div_le_div₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by decide)) (by positivity)
        (by gcongr))
    rw [Set.indicator_of_mem (show x ∈ S.bad k from .inl hM),Pi.one_apply,mul_one]
    linarith [show 0 ≤ 1/L*(S.good.indicator (S.load f ψ) (cutBits k x))+L^8*S.h+
      S.tame.indicator 1 (cutBits k x)*(L^11/S.r^2)*S.W₀ k x by positivity,
      show 0 ≤ size n^19*(long d L k).indicator 1 x by positivity]
  have one : (S.near T).indicator 1 (cutBits k x) = (1:ℝ) :=
    Set.indicator_of_mem (show _ ∈ S.near T from ⟨hM,near⟩) _
  have e0 := norm_nonneg (S.e k x)
  have crude {m : ℝ} (m1 : 1 ≤ m) (short : Short (d := d) k x m) :
      |S.outer f ψ k x-S.inner f ψ p k x| ≤ 2*L^6*m^3*(1+‖S.e k x‖)/S.σ (cutBits k x)^2 := by
    refine (Size.sub full (E.inner_crude hM near ((hp _).1 near).1 m1 short)).trans ?_
    have : L^4 ≤ L^6*m^3*(1+‖S.e k x‖) := by
      calc L^4 = L^4*1*(1+0) := by ring
        _ ≤ _ := by gcongr; exacts [by linarith,by decide,one_le_pow₀ m1]
    rw [← add_div]; gcongr; linarith
  -- the weight of the squared mixed forms is at least `L^18`
  have weight : (L^18+S.tameᶜ.indicator 1 (cutBits k x)*(L^10/S.σ (cutBits k x)^2))*S.W k x ≤
      S.mixedWeight a T (cutBits k x) (NoisyClose.low k x)*S.W k x := by
    rw [mixedWeight,one,one_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) W0
  have t₁ : 0 ≤ 1/L*(S.good.indicator (S.load f ψ) (cutBits k x))+L^8*S.h := by positivity
  have t₂ : 0 ≤ S.tame.indicator 1 (cutBits k x)*(L^11/S.r^2)*S.W₀ k x := by positivity
  have t₃ : 0 ≤ L^12/S.r^2*(S.bad k).indicator 1 x := by positivity
  have t₄ : 0 ≤ size n^19*(long d L k).indicator 1 x := by positivity
  have ew : ‖S.e k x‖^2 ≤ S.W k x := le_add_of_nonneg_right (sq_nonneg _)
  by_cases short : Short (d := d) k x L
  swap
  · -- a long list
    rw [Set.indicator_of_mem (show x ∈ long d L k from short),Pi.one_apply,mul_one] at t₄ ⊢
    have total : |S.outer f ψ k x-S.inner f ψ p k x| ≤ size n^19+S.W k x :=
      (crude (one_le_pow₀ (by linarith [one_le_size n])) S.short_size).trans
        ((S.long_cost rs e0).trans (add_le_add_right ew _))
    have : 1*S.W k x ≤ S.mixedWeight a T (cutBits k x) (NoisyClose.low k x)*S.W k x := by
      refine le_trans ?_ weight
      gcongr
      exact (one_le_pow₀ (by linarith)).trans (le_add_of_nonneg_right (by positivity))
    linarith only [total,this,out0,t₁,t₂,t₃]
  have crude := crude (by linarith) short
  by_cases he : ‖S.e k x‖ ≤ 1/4
  · by_cases hx : x ∈ S.whole
    · -- a regular vertex
      have main := E.regular (hp _) hM near hx short he
      rw [Set.indicator_of_mem hM]
      have : a/S.σ (cutBits k x)^3*(200*(S.C k x*S.W k x)+1100*(S.θ*((S.C k x+S.σ (cutBits k x))*
          (S.W k x+S.A k x*S.C k x))))+L^17*S.W k x ≤
          S.mixedWeight a T (cutBits k x) (NoisyClose.low k x)*S.W k x+
            S.outWeight a T (cutBits k x) (NoisyClose.low k x)*S.A k x := by
        have pow : L^17*S.W k x ≤ (L^18+S.tameᶜ.indicator 1 (cutBits k x)*(L^10/S.σ (cutBits k x)^2))*S.W k x := by
          gcongr
          exact (pow_le_pow_right₀ (by linarith) (by decide)).trans (le_add_of_nonneg_right (by positivity))
        rw [mixedWeight,outWeight,one]
        change _ ≤ 1*(a/_*(200*S.C k x+1100*(S.θ*(S.C k x+_)))+_)*_+1*(a/_*(1100*(S.θ*((S.C k x+_)*S.C k x))))*_
        linear_combination pow
      linarith only [main,this,t₂,t₃,t₄]
    · -- the diagonal bound fails for the full matrix
      rw [Set.indicator_of_mem (show x ∈ S.bad k from .inr hx),Pi.one_apply,mul_one] at t₃ ⊢
      have : 2*L^6*L^3*(1+‖S.e k x‖)/S.σ (cutBits k x)^2 ≤ L^12/S.r^2 := by
        gcongr
        calc _ ≤ 2*L^6*L^3*(1+1/4) := by gcongr
          _ = 5/2*L^9 := by ring
          _ ≤ L^12 := by scale
      linarith only [crude,this,mix0,out0,t₁,t₂,t₄]
  -- an irregular vertex
  have seen := S.irregular hM (small.trans (by scale)) short (not_le.1 he)
  have : 2*L^6*L^3*(1+‖S.e k x‖)/S.σ (cutBits k x)^2 ≤
      S.tame.indicator 1 (cutBits k x)*(L^11/S.r^2)*S.W₀ k x+
        S.tameᶜ.indicator 1 (cutBits k x)*(L^10/S.σ (cutBits k x)^2)*S.W k x := by
    calc _ ≤ 2*L^6*L^3*(20*‖S.e k x‖^2)/S.σ (cutBits k x)^2 := by gcongr; nlinarith
      _ = 40*L^9*‖S.e k x‖^2/S.σ (cutBits k x)^2 := by ring
      _ ≤ 40*L^9*(S.tame.indicator 1 (cutBits k x)*(4*S.W₀ k x)+S.tameᶜ.indicator 1 (cutBits k x)*S.W k x)/
          S.σ (cutBits k x)^2 := by gcongr
      _ = S.tame.indicator 1 (cutBits k x)*(160*L^9/S.σ (cutBits k x)^2)*S.W₀ k x+
          S.tameᶜ.indicator 1 (cutBits k x)*(40*L^9/S.σ (cutBits k x)^2)*S.W k x := by ring
      _ ≤ _ := by gcongr <;> scale
  linarith only [crude,this,weight,out0,t₁,t₃,t₄,(by positivity : 0 ≤ L^18*S.W k x)]

/-- The mean of the weights of `defect` over the incoming list. -/
lemma weight_mean (M : Sample n) :
    ∫ y, S.mixedWeight a T M y*(2*S.h*S.inc M y)+S.outWeight a T M y*S.μ M ∂bitLaw (Fin n) S.p ≤
      S.θ*(1600*a*(1+(S.near T).indicator (fun M => S.sq M/S.σ M^2) M)+1+2*L^10*S.tameᶜ.indicator 1 M) := by
  have L1 := S.L1; have L0 := S.L0; have h0 := S.h_pos; have θ0 := S.θ_pos; have a0 := E.pos
  have s0 := σ_pos (S := S) (M := M)
  have i₂ := ind_nonneg S.tameᶜ M
  by_cases near : M ∈ S.near T
  swap
  · simp only [mixedWeight,outWeight,Set.indicator_of_notMem near,zero_mul,add_zero,integral_zero]
    positivity
  have small := E.σ_small near.2
  have hθ := θ_σ (S := S) (M := M)
  have μ1 : S.μ M ≤ S.σ M := by
    linarith [mul_le_of_le_one_left (B0 (S := S) (M := M)) S.variance.1.2,S.order.1,
      (by have := S.rp; scale : S.r/L^100 ≤ S.r)]
  have μ0 : 0 ≤ S.μ M := add_nonneg S.ηp.le (mul_nonneg S.variance.1.1 B0)
  have cm : ∫ y, S.inc M y ∂bitLaw (Fin n) S.p = S.μ M := in_mean d S.p S.ηp _
  have cs : ∫ y, S.inc M y^2 ∂bitLaw (Fin n) S.p = S.sq M := rfl
  have Q0 : 0 ≤ S.sq M := integral_nonneg fun _ => sq_nonneg _
  simp only [mixedWeight,outWeight,Set.indicator_of_mem near,Pi.one_apply,one_mul]
  have e (y) : (a/S.σ M^3*(200*S.inc M y+1100*(S.θ*(S.inc M y+S.σ M)))+(L^18+S.tameᶜ.indicator 1 M*(L^10/S.σ M^2)))*
      (2*S.h*S.inc M y)+a/S.σ M^3*(1100*(S.θ*((S.inc M y+S.σ M)*S.inc M y)))*S.μ M =
      a/S.σ M^3*(400*S.h+2200*S.h*S.θ+1100*S.θ*S.μ M)*S.inc M y^2+
        (a/S.σ M^3*(2200*S.h*S.θ*S.σ M+1100*S.θ*S.σ M*S.μ M)+
          (L^18+S.tameᶜ.indicator 1 M*(L^10/S.σ M^2))*(2*S.h))*S.inc M y := by ring
  simp only [e]
  mean_simp [cm,cs]
  set s := S.σ M
  set t := S.tameᶜ.indicator (1 : Sample n → ℝ) M
  have θ1 := S.θ_le
  have h1 : 400*S.h+2200*S.h*S.θ+1100*S.θ*S.μ M ≤ 1600*(S.θ*s) := by
    linarith [mul_le_mul hθ θ1 θ0.le (by positivity),mul_le_mul_of_nonneg_left μ1 θ0.le,mul_pos θ0 s0]
  have h2 : 2200*S.h*S.θ*s+1100*S.θ*s*S.μ M ≤ 1600*(S.θ*s^2) := by
    linear_combination s*(2200*mul_le_mul hθ θ1 θ0.le (by positivity : 0 ≤ S.θ*s))+
      s*(1100*mul_le_mul_of_nonneg_left μ1 θ0.le)
      +(500-2200/1024)*(by positivity : 0 ≤ S.θ*s^2)
  have h3 : L^18*(2*S.h)*S.μ M ≤ S.θ := by
    calc _ ≤ L^18*(2*(S.θ*(1/L^38)))*(1/L^38) := by gcongr; exacts [hθ.trans (by gcongr),μ1.trans small]
      _ ≤ S.θ := by scale
  calc _ = a/s^3*(400*S.h+2200*S.h*S.θ+1100*S.θ*S.μ M)*S.sq M+a/s^3*(2200*S.h*S.θ*s+1100*S.θ*s*S.μ M)*S.μ M+
        L^18*(2*S.h)*S.μ M+t*(L^10/s^2)*(2*S.h)*S.μ M := by ring
    _ ≤ a/s^3*(1600*(S.θ*s))*S.sq M+a/s^3*(1600*(S.θ*s^2))*s+S.θ+t*(L^10/s^2)*(2*(S.θ*s))*s := by gcongr
    _ = _ := by field_simp; ring

/-- Exchange with the cost at the larger width and the probability of a large minor left explicit. -/
theorem exchange_raw : |∫ M in S.good, f (S.B M)*(S.μ M/‖S.z‖^2-S.B M-S.μ M*S.sq M/(‖S.z‖^2)^2)+ψ (S.B M)*(S.D M-S.sq M)
      ∂S.minorLaw| ≤
    S.θ*(1600*a*(1+∫ M in S.near T, S.sq M/S.σ M^2 ∂S.minorLaw)+3+2*L^10*S.minorLaw.real S.tameᶜ)+
      4*L^12*(S.h₀*S.R/S.r^2)+1/L*∫ M in S.good, S.load f ψ M ∂S.minorLaw := by
  have L1 := S.L1; have L0 := S.L0; have h0 := S.h_pos; have h₀0 := S.h₀_pos; have θ0 := S.θ_pos; have np := size_pos n
  have rp := S.rp; have a0 := E.pos; have Rp := S.Rp
  obtain ⟨p,hp⟩ : ∃ p, ∀ M, S.Slope a T f p M := by
    refine ⟨fun M => if S.B M ≤ 2*T then (E.first (S.B M) B0).slope.choose else 0,fun M => ⟨fun hM => ?_,fun hM => ?_⟩⟩
    · have s0 := σ_pos (S := S) (M := M)
      have j := (E.first (S.B M) B0).slope.choose_spec
      simp only [ite_eq_left hM]
      refine ⟨j.1.trans_eq (by field_simp),fun v v0 hv => (j.2 v v0 hv).trans_eq (by field_simp)⟩
    · exact ite_eq_right hM.not_ge
  set I := ∫ M in S.good, f (S.B M)*(S.μ M/‖S.z‖^2-S.B M-S.μ M*S.sq M/(‖S.z‖^2)^2)+ψ (S.B M)*(S.D M-S.sq M) ∂S.minorLaw
  set N := ∫ M in S.near T, S.sq M/S.σ M^2 ∂S.minorLaw
  set E' := ∫ M in S.good, S.load f ψ M ∂S.minorLaw
  -- the expansion has the same mean at every vertex, and the exchangeable sum vanishes
  have total : size n*I = ∑ k, ∫ x, S.inner f ψ p k x-S.outer f ψ k x ∂S.law := by
    simp only [FiniteMean.sub,S.inner_mean,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [← integral_finsetSum _ fun _ _ => .of_finite]
    simp only [outer_sum,integral_zero]
    unfold size; ring
  let bound := S.θ*(1600*a*(1+N)+3+2*L^10*S.minorLaw.real S.tameᶜ)+4*L^12*(S.h₀*S.R/S.r^2)+1/L*E'
  -- the defect of one vertex
  have one (k : Fin (n+1)) : ∫ x, |S.outer f ψ k x-S.inner f ψ p k x| ∂S.law ≤ bound := by
    have w0 (M : Sample n) : 0 ≤ S.tame.indicator 1 M*(L^11/S.r^2) := mul_nonneg (ind_nonneg _ _) (by positivity)
    have mixed := (S.list_mean k (fun M y => by
      have := σ_pos (S := S) (M := M); have := inc_nonneg (S := S) (M := M) y; have := ind_nonneg S.tameᶜ M
      have := ind_nonneg (S.near T) M
      unfold mixedWeight; positivity) E.weight_mean)
    have wide := S.wide_mean k w0
    have bad : ∫ x, (S.bad k).indicator 1 x ∂S.law ≤ _ :=
      (integral_indicator_one (Set.toFinite _).measurableSet).trans_le bad_prob
    have long := long_prob S k
    have large : ∫ M, S.tameᶜ.indicator 1 M ∂S.minorLaw = S.minorLaw.real S.tameᶜ :=
      integral_indicator_one (Set.toFinite _).measurableSet
    have close : ∫ M, S.tame.indicator 1 M*(L^11/S.r^2)*(2*S.h₀*(S.u+S.B₀ M)) ∂S.minorLaw ≤
        4*L^12*(S.h₀*S.R/S.r^2) := by
      refine (FiniteMean.mono fun M => show _ ≤ L^11/S.r^2*(2*S.h₀*(2*L*S.R)) from ?_).trans ?_
      · by_cases hM : M ∈ S.tame
        · have R1 : S.R ≤ 1 := S.small.trans (by scale)
          have : S.R^3 ≤ L*S.R := by scale
          have : S.B₀ M ≤ L*S.R := hM
          rw [Set.indicator_of_mem hM,Pi.one_apply,one_mul]
          gcongr; linarith
        · rw [Set.indicator_of_notMem hM]; simp only [zero_mul]; positivity
      · rw [FiniteMean.const]
        exact le_of_eq (by ring)
    integrate fun x => E.defect hp k x
    rw [FiniteMean.add] at mixed
    have near : ∫ M, (S.near T).indicator (fun M => S.sq M/S.σ M^2) M ∂S.minorLaw = N :=
      integral_indicator (Set.toFinite _).measurableSet
    have load : ∫ x, S.good.indicator (S.load f ψ) (cutBits k x) ∂S.law = E' :=
      (split_minor d S.s k _).trans (integral_indicator (Set.toFinite _).measurableSet)
    simp only [integral_const_mul,FiniteMean.add,FiniteMean.const,near,large] at mixed
    rw [load]
    have r1 : S.r ≤ 1/L^39 := E.root.trans E.small
    have t₁ : L^8*S.h ≤ S.θ/L := by rw [S.h_eq]; scale
    have t₂ : L^12/S.r^2*(6*L/size n) ≤ S.θ/L := by
      calc _ = 6*L^13*(1/(size n*S.r^2)) := by field_simp
        _ ≤ 6*L^13*(S.θ/L^100) := mul_le_mul_of_nonneg_left S.diag_cost (by positivity)
        _ ≤ _ := by scale
    have t₃ : size n^19*(1/size n^20) ≤ S.θ := by
      have e1 := S.order.1
      rw [S.θ_eq]; have := S.ηp; scale
    have := mul_le_mul_of_nonneg_left bad (by positivity : 0 ≤ L^12/S.r^2)
    have := mul_le_mul_of_nonneg_left long (by positivity : 0 ≤ size n^19)
    have : S.θ/L ≤ S.θ/100 := by gcongr
    unfold bound
    linarith
  have sum : size n*|I| ≤ size n*bound := by
    rw [← abs_of_pos np,← abs_mul,total,abs_of_pos np]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => (abs_integral_le_integral_abs.trans ?_)).trans_eq
      (b := ∑ _ : Fin (n+1), bound) (by simp [size]))
    simpa only [abs_sub_comm] using one k
  exact le_of_mul_le_mul_left sum np

/-- Strong spacing and the upper tail estimate absorb both errors into a fixed constant. -/
theorem exchange (upper : S.Upper) : |∫ M in S.good, f (S.B M)*(S.μ M/‖S.z‖^2-S.B M-S.μ M*S.sq M/(‖S.z‖^2)^2)+ψ (S.B M)*(S.D M-S.sq M)
      ∂S.minorLaw| ≤
    S.θ*(1600*a*(1+∫ M in S.near T, S.sq M/S.σ M^2 ∂S.minorLaw)+4)+1/L*∫ M in S.good, S.load f ψ M ∂S.minorLaw := by
  have L1 := S.L1; have L0 := S.L0; have θ0 := S.θ_pos
  have large : S.minorLaw.real S.tameᶜ ≤ 1/L^100 := by
    simpa only [tame,Set.compl_ofPred,not_le] using upper.2
  have tail : 2*L^10*S.minorLaw.real S.tameᶜ ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left large (by positivity : 0 ≤ 2*L^10)).trans (by scale)
  have wide : 4*L^12*(S.h₀*S.R/S.r^2) ≤ S.θ/2 :=
    (mul_le_mul_of_nonneg_left (S.wide_cost upper.1) (by positivity : 0 ≤ 4*L^12)).trans (by scale)
  refine E.exchange_raw.trans ?_
  linarith only [wide,mul_le_mul_of_nonneg_left tail θ0.le]

end Tests

end Stage
end SparseEdge.TraceLaw
