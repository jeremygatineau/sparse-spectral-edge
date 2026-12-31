module

public import SparseEdge.Walks.PathMeanIdentity

@[expose] public section


/-! # Integrated bounds for the Bernoulli model

The input on exceptional sets and the directional estimate are taken
from the site with zero statistic. The conditional estimates depend on
the test of the minor only via its absolute bound. The statistic itself
enters through its mean square change under deletion. -/
noncomputable section
open MeasureTheory Matrix Finset Real Filter
open scoped NNReal
namespace SparseEdge.MicroLaw.Balance.Site
open Drift Signed Signed.NoisyClose SingularValues Green Green.Micro Replace.Direction Resolvent
open Balance.Site.Data (listDeg listDeg_nonneg)
variable {Γ : Type*} [Fintype Γ] {n : ℕ} {S : Site Γ n}

open scoped ComplexConjugate

def bare (S : Site Γ n) : Site Γ n := { S with
  stat := fun _ => 0
  symm := fun _ _ => rfl }

variable (S)
/-- **One field.** -/
lemma small_of_bare (H : S.bare.Inputs) {φ : Sample n → (Fin n → Bool) → Bool × (Fin n → Bool) → ℝ}
    (hφ : ∀ b, S.Good b → ∀ y x, |φ b y x| ≤ 8*size n^9) (α : Idx Γ) {A B ε : ℝ} (A0 : 0 ≤ A) (B0 : 0 ≤ B)
    (est : ∀ b, S.Good b → |∫ y, ∫ x, φ b y x ∂Green.Micro.fresh n S.p ∂bitLaw (Fin n) S.p| ≤ A+B*S.charge α b)
    (room : A+B*(S.M*(S.ν^3/S.T))+S.ν^16 ≤ ε) :
    Small S.law S.vertex S.T (fun w => φ (cutBits 0 w) (low 0 w) (out 0 w)) ε := by
  classical
  intro F L hF
  have p := S.νp
  have L0 := hF.nonneg
  let I (b : Sample n) := ∫ y, ∫ x, S.gate b y x*φ b y x ∂Green.Micro.fresh n S.p ∂bitLaw (Fin n) S.p
  have e : ex S.law S.vertex F (fun w => φ (cutBits 0 w) (low 0 w) (out 0 w)) =
      ∫ b, F (S.pt b)*(I b:ℂ) ∂S.minorLaw := by
    refine (S.split fun b y x => F (S.pt b)*((S.gate b y x*φ b y x : ℝ) : ℂ)).trans ?_
    simp only [integral_const_mul, integral_complex_ofReal, I]
  rw [e]
  have pt (b : Sample n) : ‖F (S.pt b)*(I b:ℂ)‖ ≤ L*(A+S.ν^16+B*{b | S.Good b}.indicator (S.charge α) b) := by
    refine Size.norm_mul (hF.val _) ((Complex.norm_real _).trans_le ?_)
    by_cases h : S.Good b
    · rw [Set.indicator_of_mem (show b ∈ {b | S.Good b} from h)]
      have a := S.gate_mean h (hφ b h)
      have c := est b h
      rw [Real.norm_eq_abs]
      have := abs_add_le (I b-∫ y, ∫ x, φ b y x ∂Green.Micro.fresh n S.p ∂bitLaw (Fin n) S.p)
        (∫ y, ∫ x, φ b y x ∂Green.Micro.fresh n S.p ∂bitLaw (Fin n) S.p)
      rw [sub_add_cancel] at this
      linarith
    · rw [Set.indicator_of_notMem (show b ∉ {b | S.Good b} from h)]
      have : I b = 0 := by simp [I, gate, h]
      rw [this, norm_zero]; positivity
  integrate pt
  gcongr
  have dir : ∫ b, {b | S.Good b}.indicator (S.charge α) b ∂S.minorLaw ≤ S.M*(S.ν^3/S.T) := H.direction α
  linarith [mul_le_mul_of_nonneg_left dir B0]

variable {S}

/-- **The moments of the balance.** -/
theorem bare_moments (H : S.bare.Inputs) :
    Moments S.law S.vertex (fun α => S.z α.1) wd aux prim S.T S.ν (S.M^4) S.d := by
  obtain ⟨p, m, d1, dm, r, s⟩ := S.facts
  have t := S.Tp; have dp := S.dp; have M0 : 0 < S.M := by linarith
  have N := S.size_large
  have n0 : 0 ≤ size n := by linarith
  have near {b} (h : S.Good b) (α) := (S.mean_near h α).2
  have nearA {b} (h : S.Good b) (α) := (S.mean_near h α).1
  -- the crude bounds
  have cc {b} (h : S.Good b) (α) (y) : |S.c α b y| ≤ size n^3 := (S.crude h α y (false, y)).2.1
  have ca {b} (h : S.Good b) (α) (y) : |S.a α b y| ≤ size n^3 := (S.crude h α y (false, y)).1
  have ct {b} (h : S.Good b) (α) : |S.tr α b| ≤ 1 := (S.crude h α (fun _ => false) (false, fun _ => false)).2.2.1
  have cm {b} (h : S.Good b) (i α y x) : |(conj (S.z α.1)*S.mix i α b y x).re| ≤ 2*size n^5 :=
    (re_conj_le _ _).trans (mul_le_mul (S.shift_le _) ((S.crude h α y x).2.2.2 i) (norm_nonneg _) two_pos.le)
  -- the last error in `small_of_bare`
  have rest : S.ν^16 ≤ S.M^4*(S.ν^4/S.T)/4 := by scale
  have up : S.ν^4/S.T ≤ S.ν^3/S.T ∧ S.ν^3/S.T ≤ S.ν^2/S.T := by constructor <;> scale
  have M4 : 0 < S.M^4 := by positivity
  have rest3 : S.ν^16 ≤ S.M^4*(S.ν^3/S.T)/4 := rest.trans (by linarith [mul_le_mul_of_nonneg_left up.1 M4.le])
  have rest2 : S.ν^16 ≤ S.M^4*(S.ν^2/S.T)/4 := rest3.trans (by linarith [mul_le_mul_of_nonneg_left up.2 M4.le])
  have P4 : 0 ≤ S.M^4*(S.ν^4/S.T) := by positivity
  have P2 : 0 ≤ S.M^4*(S.ν^2/S.T) := by positivity
  have P3 : 0 ≤ S.M^4*(S.ν^3/S.T) := by positivity
  have linear (i : Fin 2) (α β : Idx Γ) : Small S.law S.vertex S.T (fun w => S.vertex.C α w*
      (conj (S.z β.1)*S.mix i β (cutBits 0 w) (low 0 w) (out 0 w)).re) (S.M^4*(S.ν^3/S.T)) := by
    refine S.small_of_bare H (φ := fun b y x => S.c α b y*(conj (S.z β.1)*S.mix i β b y x).re) (fun b h y x => ?_) β
      (A := S.ν/S.T*(S.M^2*S.ν^2)+2*(S.d*S.ν^8)/(S.ν/S.T)) (B := 16*S.d) (by positivity) (by positivity)
      (fun b h => ?_) ?_
    · size [cc h α y, cm h i β y x]; ladder N
    · refine (S.mix_linear i β b (S.c α b) (l := S.ν/S.T) (by positivity)).trans ?_
      have := (abs_le.1 (S.mean_mul h α α).2).2
      simp only [← sq] at this
      have e : S.meanSq β b/(S.ν/S.T) = 2*(S.d*S.ν^8)/(S.ν/S.T)+16*S.d*S.charge β b := by
        unfold meanSq; field_simp
      rw [e, ← add_assoc]
      gcongr
    · have w₁ : S.ν/S.T*(S.M^2*S.ν^2) ≤ S.M^4*(S.ν^3/S.T)/4 := by scale
      have w₂ : 2*(S.d*S.ν^8)/(S.ν/S.T) ≤ S.M^4*(S.ν^3/S.T)/4 := by scale
      have w₃ : 16*S.d*(S.M*(S.ν^3/S.T)) ≤ S.M^4*(S.ν^3/S.T)/4 := by scale
      linarith
  refine ⟨H.lost.1, H.lost.2, H.ward, fun α β => ?_, fun α => ?_, fun β γ => ?_, fun α β γ => ?_, fun β => ?_,
    fun α β => linear 1 α β, fun α β => linear 0 α β, fun W hW α hα => S.half W hW α hα⟩
  · -- the product of two forms
    refine S.small_of_bare H (φ := fun b y _ => S.c α b y*S.c β b y-S.tr α b*S.tr β b-S.overlap α β b/S.d)
      (fun b h y x => ?_) α (A := S.M^2*(S.ν^2/S.T)) (B := 0) (by positivity) le_rfl (fun b h => ?_) ?_
    · obtain ⟨o0, o1⟩ := S.overlap_le (Nat.le_succ n) (fun α k => h.2.1 α (.inl k)) α β
      have o : |S.overlap α β b/S.d| ≤ 1 := by
        rw [abs_of_nonneg (by positivity), div_le_one dp]
        exact o1.trans (le_trans (by scale) d1)
      size [cc h α y, cc h β y, ct h α, ct h β, o]; ladder N
    · mean_simp
      linarith [(S.mean_mul h α β).1]
    · have w : S.M^2*(S.ν^2/S.T) ≤ S.M^4*(S.ν^2/S.T)/2 := by scale
      linarith
  · -- the mean of a form
    have r0 : 0 < √(wd α) := sqrt_pos.2 (wd_bound α).1
    have η1 : √(wd α)*S.T*S.ν^3 ≤ 1 := (S.η_bounds α).2.2.trans (by scale)
    refine S.small_of_bare H (φ := fun b y _ => S.c α b y-S.tr α b-S.ν^3*√(wd α)*S.T+S.T*S.ν^2*S.tr α b)
      (fun b h y x => ?_) α (A := S.ν^3/S.T) (B := 1) (by positivity) zero_le_one (fun b h => ?_) ?_
    · have w : S.T*S.ν^2 ≤ 1 := by scale
      have w' : |S.ν^3*√(wd α)*S.T| ≤ 1 := by rw [abs_of_pos (by positivity)]; linarith
      size [cc h α y, ct h α, w', (abs_of_pos (by positivity : 0 < S.T*S.ν^2)).trans_le w]; ladder N
    · mean_simp
      rw [one_mul]
      refine le_trans (le_of_eq (congrArg _ ?_)) (near h α).1
      rw [η]; ring
    · have w : S.M*(S.ν^3/S.T) ≤ S.M^4*(S.ν^3/S.T)/4 := by scale
      have w' : S.ν^3/S.T ≤ S.M^4*(S.ν^3/S.T)/4 := by scale
      linarith
  · -- a centered form of the outgoing list and a form of the incoming list
    refine S.small_of_bare H (φ := fun b y x => (S.a β b x.2-S.tr β b)*S.c γ b y) (fun b h y x => ?_) β
      (A := 42*(S.T*S.ν^3)*(11*S.ν)) (B := 11*S.ν) (by positivity) (by positivity) (fun b h => ?_) ?_
    · size [ca h β x.2, ct h β, cc h γ y]; ladder N
    · mean_simp [S.fresh_snd]
      obtain ⟨-, -, -, c0, c1⟩ := near h γ
      exact (Size.mul (nearA h β).2.1 ((abs_of_nonneg c0).trans_le c1)).trans_eq (by ring)
    · have w : 42*(S.T*S.ν^3)*(11*S.ν) ≤ S.M^4*(S.ν^3/S.T)/4 := by scale
      have w' : 11*S.ν*(S.M*(S.ν^3/S.T)) ≤ S.M^4*(S.ν^3/S.T)/4 := by scale
      linarith
  · refine S.small_of_bare H (φ := fun b y x => (S.a β b x.2-S.tr β b)*(S.c α b y*S.c γ b y)) (fun b h y x => ?_) β
      (A := 42*(S.T*S.ν^3)*(S.M^2*S.ν^2)) (B := S.M^2*S.ν^2) (by positivity) (by positivity) (fun b h => ?_) ?_
    · size [ca h β x.2, ct h β, cc h γ y, cc h α y]; ladder N
    · mean_simp [S.fresh_snd]
      exact (Size.mul (nearA h β).2.1 (S.mean_mul h α γ).2).trans_eq (by ring)
    · have w : 42*(S.T*S.ν^3)*(S.M^2*S.ν^2) ≤ S.M^4*(S.ν^4/S.T)/4 := by scale
      have w' : S.M^2*S.ν^2*(S.M*(S.ν^3/S.T)) ≤ S.M^4*(S.ν^4/S.T)/4 := by scale
      linarith
  · -- a linear term without a factor
    refine S.small_of_bare H (φ := fun b y x => (conj (S.z β.1)*S.mix 1 β b y x).re) (fun b h y x => ?_) β
      (A := S.ν^2/S.T+2*(S.d*S.ν^8)/(S.ν^2/S.T)) (B := 16*S.d/S.ν) (by positivity) (by positivity)
      (fun b h => ?_) ?_
    · refine (cm h 1 β y x).trans ?_; ladder N
    · have := S.mix_linear 1 β b (fun _ => 1) (l := S.ν^2/S.T) (by positivity)
      simp only [one_mul, one_pow, FiniteMean.const, mul_one] at this
      refine this.trans (le_of_eq ?_)
      unfold meanSq; field_simp; ring
    · have w₁ : S.ν^2/S.T ≤ S.M^4*(S.ν^2/S.T)/4 := by scale
      have w₂ : 2*(S.d*S.ν^8)/(S.ν^2/S.T) ≤ S.M^4*(S.ν^2/S.T)/4 := by scale
      have w₃ : 16*S.d/S.ν*(S.M*(S.ν^3/S.T)) ≤ S.M^4*(S.ν^2/S.T)/4 := by scale
      linarith

/-- **All facts which enter the balance.** -/
theorem mean_bounds_gated (H : S.bare.Inputs)
    (step : (∫ w, (S.vertex.g w*(S.stat w - S.stat (cutBits 0 w)))^2 ∂S.law) ≤ S.M^4*S.ν^4) : MeanBounds S.law S.vertex (fun α => S.z α.1) wd (fun α => S.o α.1) aux prim
    S.T S.ν (S.M^4) S.d := by
  classical
  obtain ⟨p, m, d1, dm, r, s⟩ := S.facts
  obtain ⟨-, -, m1, m2, m3⟩ := S.M_large
  have t := S.Tp
  have M1 : 1 ≤ S.M := by linarith
  have M0 : 0 < S.M := by linarith
  have up : S.M ≤ S.M^4 := le_self_pow₀ M1 (by decide)
  have up2 : (S.M*S.ν)^2 ≤ (S.M^4)^2*S.ν^2 := by rw [mul_pow]; gcongr
  have card : (0:ℝ) ≤ Fintype.card (Idx Γ) := by positivity
  have good (w) (g : S.vertex.g w = 1) := S.good_of_gate g
  have capped (w) (h : S.vertex.s w = 1) : ∀ α k, S.diag α w k ≤ S.M*S.ν := by
    by_contra q
    exact zero_ne_one ((ite_eq_right q).symm.trans h)
  have form (α) : S.η α+S.M*(S.M*S.ν) ≤ S.M^4*S.ν := by
    have w1 : 2*(S.T*S.ν^3) ≤ S.M^4*S.ν/2 := by scale
    have w2 : S.M*(S.M*S.ν) ≤ S.M^4*S.ν/2 := by scale
    linarith [(S.η_bounds α).2.2]
  have cap0 : 0 ≤ S.M*S.ν := by positivity
  refine
    { bare_moments H with
      large := by scale
      pos := p
      small := by scale
      one := M1.trans up
      fine := by scale
      hd := S.deg
      hc := m1.trans up
      card := by linarith
      off := fun α => (S.off α.1).trans up
      width := fun α => ⟨(width α).1, (wd_bound α).2⟩
      shift := fun α => S.shift α.1
      full_trace := fun α w => S.tr_eq α w
      minor_trace := fun α w => S.tr_eq α (cutBits 0 w)
      near := fun α w => S.near w α
      g01 := fun w => (ite_eq_or_eq _ _ _).symm
      s01 := fun w => (ite_eq_or_eq _ _ _).symm
      big := fun w g => (good w g).1.1
      goodA := fun w g α => ⟨S.form_nonneg _, ((S.form_le (good w g).1.2.1 α _).1.trans ?_).trans (form α)⟩
      goodC := fun w g α => ⟨S.form_nonneg _, ((S.form_le (good w g).1.2.1 α _).2.trans ?_).trans (form α)⟩
      goodB := fun w g α => ⟨(S.big_tr (good w g).1.1 α).1, (S.big_tr (good w g).1.1 α).2.trans (by scale)⟩
      goodΘ := fun w α => (S.count w α).1
      stepSq := step
      goodΔ := fun w g α β => ?_
      fullX := fun w h α => ⟨S.diag_nonneg α w (.inl 0), (capped w h α 0).trans (by gcongr)⟩
      fullΔ := fun w h α β => ?_
      root := fun w α => S.root w α
      incr := fun w α => S.incr w α
      exch := fun F α => S.exch α F
      exch₂ := fun F α β => S.exch₂ α β F
      trans := fun w g h α β => (S.trans w α β (fun α k => (good w g).1.2.1 α (.inl k)) (capped w h)).trans (by scale) }
  · gcongr; exact (S.short_le (good w g).2.2).1
  · gcongr; exact (S.short_le (good w g).2.1).1
  · obtain ⟨a, b⟩ := S.overlap_le (Nat.le_succ n) (fun α k => (good w g).1.2.1 α (.inl k)) α β
    exact (abs_of_nonneg a).trans_le (b.trans up2)
  · obtain ⟨a, b⟩ := S.overlap_le le_rfl (capped w h) α β
    exact (abs_of_nonneg a).trans_le (b.trans up2)

theorem mean_bounds (H : S.bare.Inputs)
    (step : (∫ w, (S.stat w - S.stat (cutBits 0 w))^2 ∂S.law) ≤ S.M^4*S.ν^4) :
    MeanBounds S.law S.vertex (fun α => S.z α.1) wd (fun α => S.o α.1) aux prim S.T S.ν (S.M^4) S.d := by
  classical
  apply mean_bounds_gated H
  refine (FiniteMean.mono fun w => ?_).trans step
  have g : S.vertex.g w = 0 ∨ S.vertex.g w = 1 := (ite_eq_or_eq _ _ _).symm
  rcases g with g|g
  · rw [g,zero_mul]; simpa using sq_nonneg (S.stat w-S.stat (cutBits 0 w))
  · rw [g,one_mul]

end SparseEdge.MicroLaw.Balance.Site
