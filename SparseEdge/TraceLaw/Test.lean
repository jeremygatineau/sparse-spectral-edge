module

public import SparseEdge.Tools.Size

@[expose] public section


/-! # Test functions of the trace

The trace law is proved with explicit test functions `f` of the trace `t`. Deleting a vertex changes the trace by
much less than `σ = t+r`, where `r` is the predicted value. So a test enters only through its first-order
expansion at the scale `σ`: `Jet a σ f t` says that near `t` the function `f` has size `a`, slope `a/σ` and a
quadratic remainder. Products, differences and the function `max(·,0)²` preserve jets with explicit constants, so
the jets of the tests follow from those of `1/(t+l)`.

The test of the law is `test δ T r t = bend δ (gap r t) · cut T t / (t+r)³`. Its first factor has the sign of `r-t`
and vanishes if `|r-t| ≤ δ (r+t)`. The factor `cut` vanishes for `t ≥ 2T`. -/
noncomputable section
namespace SparseEdge.TraceLaw

/-- The function `f` has at `t` and at the scale `σ` the size `a`, a slope `p` and a quadratic remainder. -/
structure Jet (a σ : ℝ) (f : ℝ → ℝ) (t : ℝ) : Prop where
  pos : 0 < σ
  size : |f t| ≤ a
  slope : ∃ p, |p| ≤ a/σ ∧ ∀ v, 0 ≤ v → |v-t| ≤ σ/2 → |f v-f t-p*(v-t)| ≤ a*(|v-t|/σ)^2

/-! ### Calculus of jets -/

namespace Jet
variable {a b σ τ t : ℝ} {f g : ℝ → ℝ}

lemma nonneg (h : Jet a σ f t) : 0 ≤ a := (abs_nonneg _).trans h.size

/-- A jet persists for larger sizes and for smaller scales. -/
lemma mono (h : Jet a τ f t) (ab : a ≤ b) (hσ : 0 < σ) (le : σ ≤ τ) : Jet b σ f t := by
  have a0 := h.nonneg
  have b0 := a0.trans ab
  obtain ⟨τ0,h0,p,hp,h⟩ := h
  exact ⟨hσ,h0.trans ab,p,hp.trans (by gcongr),fun v v0 hv =>
    (h v v0 (hv.trans (by gcongr))).trans (by gcongr)⟩

/-- Jets use only nonnegative arguments. -/
lemma congr (h : Jet a σ f t) (ht : 0 ≤ t) (e : ∀ v, 0 ≤ v → f v = g v) : Jet a σ g t := by
  obtain ⟨σ0,h0,p,hp,h⟩ := h
  exact ⟨σ0,e t ht ▸ h0,p,hp,fun v v0 hv => by rw [← e v v0,← e t ht]; exact h v v0 hv⟩

/-- The increment of a function with a jet. -/
lemma lip (h : Jet a σ f t) {v : ℝ} (v0 : 0 ≤ v) (hv : |v-t| ≤ σ/2) : |f v-f t| ≤ 2*(a*(|v-t|/σ)) := by
  have a0 := h.nonneg
  obtain ⟨σ0,-,p,hp,h⟩ := h
  have x1 : |v-t|/σ ≤ 1 := (div_le_one σ0).2 (by linarith)
  calc _ = |f v-f t-p*(v-t)+p*(v-t)| := by ring_nf
    _ ≤ a*(|v-t|/σ)^2+a/σ*|v-t| := Size.add (h v v0 hv) (Size.mul hp le_rfl)
    _ ≤ a*(|v-t|/σ*1)+a/σ*|v-t| := by rw [pow_two]; gcongr
    _ = _ := by ring

lemma affine (h : Jet a σ f t) (l m : ℝ) : Jet (|l| *a+|m|) σ (fun t => l*f t+m) t := by
  obtain ⟨σ0,h0,p,hp,h⟩ := h
  refine ⟨σ0,by size; rfl,l*p,?_,fun v v0 hv => ?_⟩
  · rw [abs_mul,add_div,mul_div_assoc]
    exact le_add_of_le_of_nonneg (by gcongr) (by positivity)
  · rw [show l*f v+m-(l*f t+m)-l*p*(v-t) = l*(f v-f t-p*(v-t)) by ring,abs_mul,add_mul,mul_assoc]
    exact le_add_of_le_of_nonneg (by gcongr; exact h v v0 hv) (by positivity)

lemma sub (h : Jet a σ f t) (k : Jet b σ g t) : Jet (a+b) σ (fun t => f t-g t) t := by
  obtain ⟨σ0,h0,p,hp,h⟩ := h
  obtain ⟨-,k0,q,hq,k⟩ := k
  refine ⟨σ0,Size.sub h0 k0,p-q,(Size.sub hp hq).trans_eq (add_div ..).symm,fun v v0 hv => ?_⟩
  rw [show f v-g v-(f t-g t)-(p-q)*(v-t) = (f v-f t-p*(v-t))-(g v-g t-q*(v-t)) by ring,add_mul]
  exact Size.sub (h v v0 hv) (k v v0 hv)

lemma mul (h : Jet a σ f t) (k : Jet b σ g t) : Jet (6*(a*b)) σ (fun t => f t*g t) t := by
  have a0 := h.nonneg
  have b0 := k.nonneg
  have hl := fun v => h.lip (v := v)
  have kl := fun v => k.lip (v := v)
  obtain ⟨σ0,h0,p,hp,h⟩ := h
  obtain ⟨-,k0,q,hq,k⟩ := k
  have ab : 0 ≤ a*b := by positivity
  refine ⟨σ0,(Size.mul h0 k0).trans (by linarith),p*g t+f t*q,?_,fun v v0 hv => ?_⟩
  · size
    rw [mul_div_assoc,mul_div_assoc,← sub_nonneg]
    have : 0 ≤ a*(b/σ) := by positivity
    linear_combination 4*this
  · have x0 : 0 ≤ |v-t|/σ := by positivity
    have := hl v v0 hv
    have := kl v v0 hv
    have := h v v0 hv
    have := k v v0 hv
    rw [show f v*g v-f t*g t-(p*g t+f t*q)*(v-t) =
      (f v-f t)*(g v-g t)+(f v-f t-p*(v-t))*g t+f t*(g v-g t-q*(v-t)) by ring]
    size
    exact le_of_eq (by ring)

/-- The function `max(x,0)²` keeps the sign of a condition and is differentiable. -/
lemma square (h : Jet a σ f t) : Jet (6*a^2) σ (fun t => max (f t) 0^2) t := by
  have a0 := h.nonneg
  have hl := fun v => h.lip (v := v)
  obtain ⟨σ0,h0,p,hp,h⟩ := h
  have m0 : 0 ≤ max (f t) 0 := le_max_right _ _
  have m1 : |max (f t) 0| ≤ a := by rw [abs_of_nonneg m0]; exact max_le ((le_abs_self _).trans h0) a0
  have a2 : 0 ≤ a*a := by positivity
  refine ⟨σ0,(Size.pow m1 2).trans (by linarith),2*max (f t) 0*p,?_,fun v v0 hv => ?_⟩
  · size
    have : 0 ≤ a*(a/σ) := by positivity
    linear_combination 4*this
  · have x0 : 0 ≤ |v-t|/σ := by positivity
    have l := hl v v0 hv
    have r := h v v0 hv
    have key : |max (f v) 0^2-max (f t) 0^2-2*max (f t) 0*(f v-f t)| ≤ |f v-f t|^2 := by
      rw [sq_abs,abs_le]
      rcases max_cases (f v) 0 with ⟨e,i⟩ | ⟨e,i⟩ <;> rcases max_cases (f t) 0 with ⟨e',i'⟩ | ⟨e',i'⟩ <;>
        rw [e,e'] <;> constructor <;> nlinarith
    rw [show max (f v) 0^2-max (f t) 0^2-2*max (f t) 0*p*(v-t) = (max (f v) 0^2-max (f t) 0^2-
      2*max (f t) 0*(f v-f t))+2*max (f t) 0*(f v-f t-p*(v-t)) by ring]
    refine (Size.add (key.trans (pow_le_pow_left₀ (abs_nonneg _) l 2))
      (Size.mul (Size.mul (abs_of_pos two_pos).le m1) r)).trans (le_of_eq (by ring))

lemma id {r : ℝ} (hr : 0 < r) (ht : 0 ≤ t) : Jet (t+r) (t+r) (fun t => t) t :=
  ⟨by linarith,by rw [abs_of_nonneg ht]; linarith,1,by rw [abs_one,div_self (by linarith)],
    fun v _ _ => by rw [one_mul,sub_self,abs_zero]; positivity⟩

lemma recip {l : ℝ} (hl : 0 < l) (ht : 0 ≤ t) : Jet (2/(t+l)) (t+l) (fun t => 1/(t+l)) t := by
  have s0 : 0 < t+l := by linarith
  refine ⟨s0,?_,-(1/(t+l)^2),?_,fun v v0 hv => ?_⟩
  · rw [abs_of_pos (by positivity)]; gcongr; norm_num
  · rw [abs_neg,abs_of_pos (by positivity),div_div,← pow_two]; gcongr; norm_num
  · have v1 : (t+l)/2 ≤ v+l := by linarith [(abs_le.1 hv).1]
    have v2 : 0 < v+l := by linarith
    rw [show 1/(v+l)-1/(t+l)- -(1/(t+l)^2)*(v-t) = 1/(v+l)*(|v-t|/(t+l))^2 by
      rw [div_pow,sq_abs]; field_simp; ring,abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [div_le_div_iff₀ v2 s0]; linarith

end Jet

/-! ### The tests -/

/-- The relative distance of `t` from `r`. -/
def gap (r t : ℝ) : ℝ := (r-t)/(r+t)

/-- An odd function which vanishes on `[-δ,δ]`. -/
def bend (δ x : ℝ) : ℝ := max (x-δ) 0^2-max (-x-δ) 0^2

/-- A cutoff which is at least `1/36` for `t ≤ T` and vanishes for `t ≥ 2T`. -/
def cut (T t : ℝ) : ℝ := max (T/(t+T)-1/3) 0^2

/-- The weight of the second moment. -/
def weight (T r t : ℝ) : ℝ := cut T t*(1/(t+r)*(1/(t+r)))

/-- The test which detects a trace away from `r`. -/
def test (δ T r t : ℝ) : ℝ := bend δ (gap r t)*(weight T r t*(1/(t+r)))

section
variable {δ T r t : ℝ}

lemma cut_nonneg : 0 ≤ cut T t := sq_nonneg _

lemma weight_nonneg : 0 ≤ weight T r t := mul_nonneg cut_nonneg (mul_self_nonneg _)

lemma cut_le (hT : 0 < T) (ht : 0 ≤ t) : cut T t ≤ 1 := by
  refine pow_le_one₀ (le_max_right _ _) (max_le ?_ zero_le_one)
  have : T/(t+T) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  linarith

lemma cut_zero (hT : 0 < T) (ht : 2*T ≤ t) : cut T t = 0 := by
  have : T/(t+T) ≤ 1/3 := by rw [div_le_iff₀ (by linarith)]; linarith
  rw [cut,max_eq_right (by linarith)]; norm_num

lemma le_cut (hT : 0 < T) (h0 : 0 ≤ t) (ht : t ≤ T) : 1/36 ≤ cut T t := by
  have : 1/2 ≤ T/(t+T) := by rw [le_div_iff₀ (by linarith)]; linarith
  calc (1/36:ℝ) = (1/6)^2 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (le_max_of_le_left (by linarith)) 2

lemma cut_jet (hr : 0 < r) (hT : r ≤ T) (ht : 0 ≤ t) : Jet 33 (t+r) (cut T) t := by
  have T0 := hr.trans_le hT
  have e : cut T = fun t => max (T*(1/(t+T))+-(1/3)) 0^2 := by funext t; unfold cut; ring_nf
  rw [e]
  refine ((Jet.recip T0 ht).affine T (-(1/3))).square.mono ?_ (by linarith) (by linarith)
  have : T*(2/(t+T)) ≤ 2 := by rw [mul_div_assoc',div_le_iff₀ (by linarith)]; nlinarith
  have t0 : 0 ≤ T*(2/(t+T)) := by positivity
  rw [abs_of_pos T0,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 1/3)]
  nlinarith

/-- The jet of the weight, whose size is `(t+r)⁻²`. -/
lemma weight_jet (hr : 0 < r) (hT : r ≤ T) (ht : 0 ≤ t) : Jet (4752/(t+r)^2) (t+r) (weight T r) t := by
  have s0 : 0 < t+r := by linarith
  exact ((cut_jet hr hT ht).mul ((Jet.recip hr ht).mul (Jet.recip hr ht))).mono (by field_simp; norm_num) s0 le_rfl

/-- The jet of the test, whose size is `(t+r)⁻³`. -/
lemma test_jet (hδ : 0 ≤ δ) (h1 : δ ≤ 1) (hr : 0 < r) (hT : r ≤ T) (ht : 0 ≤ t) :
    Jet (10^9/(t+r)^3) (t+r) (test δ T r) t := by
  have s0 : 0 < t+r := by linarith
  have side (l m : ℝ) (hl : |l| = |2*r|) (hm : |m| ≤ 2) :
      Jet 216 (t+r) (fun t => max (l*(1/(t+r))+m) 0^2) t := by
    refine ((Jet.recip hr ht).affine l m).square.mono ?_ s0 le_rfl
    have two : |2*r| *(2/(t+r)) ≤ 4 := by
      rw [abs_of_pos (by linarith),mul_div_assoc',div_le_iff₀ s0]; nlinarith
    have : 0 ≤ |2*r| *(2/(t+r)) := by positivity
    rw [hl]
    nlinarith [abs_nonneg m]
  have w := (side (2*r) (-1-δ) rfl (by rw [abs_le]; constructor <;> linarith)).sub
    (side (-(2*r)) (1-δ) (abs_neg _) (by rw [abs_le]; constructor <;> linarith))
  refine ((w.mul ((weight_jet hr hT ht).mul (Jet.recip hr ht))).mono ?_ s0 le_rfl).congr ht fun v v0 => ?_
  · field_simp; norm_num
  · have : v+r ≠ 0 := by linarith
    have e : gap r v = 2*r*(1/(v+r))-1 := by rw [gap,add_comm r]; field_simp; ring
    unfold test bend
    rw [e]; congr 4 <;> ring

lemma test_zero (hT : 0 < T) (ht : 2*T ≤ t) : weight T r t = 0 ∧ test δ T r t = 0 := by
  simp [test,weight,cut_zero hT ht]

/-- The function `bend` has the sign of `x`, and it does not vanish for `|x| ≥ 2δ`. -/
lemma bend_sign (hδ : 0 ≤ δ) (x : ℝ) : δ*|bend δ x| ≤ x*bend δ x ∧ (2*δ ≤ |x| → δ^2 ≤ |bend δ x|) := by
  unfold bend
  rcases max_cases (x-δ) 0 with ⟨e,i⟩ | ⟨e,i⟩ <;> rcases max_cases (-x-δ) 0 with ⟨e',i'⟩ | ⟨e',i'⟩ <;> rw [e,e']
  · have : x = 0 := by linarith
    have : δ = 0 := by linarith
    subst x δ; simp
  · rw [zero_pow two_ne_zero,sub_zero,abs_of_nonneg (sq_nonneg _),abs_of_nonneg (by linarith : 0 ≤ x)]
    exact ⟨by gcongr; linarith,fun h => by gcongr; linarith⟩
  · rw [zero_pow two_ne_zero,zero_sub,abs_neg,abs_of_nonneg (sq_nonneg _),abs_of_nonpos (by linarith : x ≤ 0),
      mul_neg,← neg_mul]
    exact ⟨by gcongr; linarith,fun h => by gcongr; linarith⟩
  · have : |x| < δ := abs_lt.2 ⟨by linarith,by linarith⟩
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero,abs_zero,mul_zero,le_refl,true_and]
    intro h; nlinarith [abs_nonneg x]

end
end SparseEdge.TraceLaw
