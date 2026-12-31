module

public import SparseEdge.Gauss.Family

@[expose] public section


/-! # Comparison of two lists

A step keeps the excess Σb-u of a list and adds ε² to Σb². Many steps change a function m of the family by
c Q m + O(c²+cε+1/u-1/u'), where c is the change of Σb² (`Fam.steps`). A weight w may therefore be replaced by about
w²/ε² weights ε at the cost O(w³), since both lists come from the list without w (`Fam.replace`). Do this for all
weights of two lists, with the same small ε. The two results differ by a change of the time and by steps. This is
`Fam.compare`: m depends on Σb-u and Σb² only, up to O(Σb³+1/u), for all lists. -/
open Finset Filter Topology
noncomputable section
namespace SparseEdge.MicroLaw.Added

variable {B : Fn → Prop} {m : Fn}

/-- r weights ε are added to S. -/
def eps (r : ℕ) (e : ℝ) (S : Multiset ℝ) : Multiset ℝ := Multiset.replicate r e+S

lemma eps_succ (r : ℕ) (e : ℝ) (S : Multiset ℝ) : eps (r+1) e S = e ::ₘ eps r e S := by
  simp [eps, Multiset.replicate_succ]

/-- The cost of a step in the time telescopes. -/
lemma time_cost {v e : ℝ} (hv : 1 < v) (he : 0 < e) (he1 : e ≤ 1) : e/v^2 ≤ 2*(1/v-1/(v+e)) := by
  have : 0 < v := by linarith
  rw [show 2*(1/v-1/(v+e)) = 2*e/(v*(v+e)) by field_simp; ring, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos he this]

/-- The steps change m by the change of Σb² and by the cost in the time. -/
lemma Fam.steps_one (H : Base B) (h : Fam B m) : ∃ C, 0 ≤ C ∧ ∀ u e : ℝ, 1 < u → 0 < e → e ≤ 1 → ∀ S (r : ℕ),
    |m (u+r*e) (eps r e S)-m u S| ≤ C*(r*e^2+(1/u-1/(u+r*e))) := by
  obtain ⟨C₁, C10, h₁⟩ := h.step H
  obtain ⟨C₂, C20, h₂⟩ := (h.quadratic.regular H).bound
  refine ⟨2*C₁+C₂, by positivity, fun u e hu he he1 S r => ?_⟩
  induction r with
  | zero => simp [eps]
  | succ r ih =>
    have ur : 1 < u+r*e := by have : 0 ≤ r*e := by positivity
                              linarith
    have p := h₁ (u+r*e) e ur he he1 (eps r e S)
    have q := h₂ (u+r*e) ur.le (eps r e S)
    have t := time_cost ur he he1
    rw [← eps_succ, show u+r*e+e = u+((r+1:ℕ):ℝ)*e by push_cast; ring] at p
    rw [show u+r*e+e = u+((r+1:ℕ):ℝ)*e by push_cast; ring] at t
    have e3 : e^3 ≤ e^2 := pow_le_pow_of_le_one he.le he1 (by norm_num)
    have a : |e^2*quad m (u+r*e) (eps r e S)| ≤ e^2*C₂ := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg e)]; gcongr
    have s := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add p a)) ih)
    rw [show m (u+((r+1:ℕ):ℝ)*e) (eps (r+1) e S)-m (u+r*e) (eps r e S)-e^2*quad m (u+r*e) (eps r e S)
      +e^2*quad m (u+r*e) (eps r e S)+(m (u+r*e) (eps r e S)-m u S) = m (u+((r+1:ℕ):ℝ)*e) (eps (r+1) e S)-m u S by ring] at s
    refine s.trans ?_
    have c1 := mul_le_mul_of_nonneg_left (add_le_add e3 t) C10
    have c2 : 0 ≤ 2*(1/(u+r*e)-1/(u+((r+1:ℕ):ℝ)*e)) := le_trans (by positivity) t
    have c3 : 0 ≤ C₂*(1/(u+r*e)-1/(u+((r+1:ℕ):ℝ)*e)) := mul_nonneg C20 (by linarith)
    have c4 : 0 ≤ C₁*e^2 := by positivity
    push_cast at *
    linarith [show (2*C₁+C₂)*((r+1)*e^2+(1/u-1/(u+(r+1)*e))) = (2*C₁+C₂)*(r*e^2+(1/u-1/(u+r*e)))
      +(C₁*(e^2+2*(1/(u+r*e)-1/(u+(r+1)*e)))+C₁*e^2+e^2*C₂+C₂*(1/(u+r*e)-1/(u+(r+1)*e))) by ring]

/-- **Many steps.** -/
theorem Fam.steps (H : Base B) (h : Fam B m) : ∃ C, 0 ≤ C ∧ ∀ u e : ℝ, 1 < u → 0 < e → e ≤ 1 → ∀ S (r : ℕ),
    r*e^2 ≤ 1 → |m (u+r*e) (eps r e S)-m u S-r*e^2*quad m u S| ≤ C*((r*e^2)^2+r*e^2*e+(1/u-1/(u+r*e))) := by
  obtain ⟨C₁, C10, h₁⟩ := h.step H
  obtain ⟨C₂, C20, h₂⟩ := h.quadratic.steps_one H
  refine ⟨2*C₁+C₂, by positivity, fun u e hu he he1 S r hr => ?_⟩
  suffices |m (u+r*e) (eps r e S)-m u S-r*e^2*quad m u S| ≤
      C₁*(r*e^3+2*(1/u-1/(u+r*e)))+C₂*((r*e^2)^2+r*e^2*(1/u-1/(u+r*e))) by
    refine this.trans ?_
    have p : 0 ≤ 1/u-1/(u+r*e) := by
      have : u ≤ u+r*e := by have : 0 ≤ r*e := by positivity
                             linarith
      exact sub_nonneg.2 (one_div_le_one_div_of_le (by linarith) this)
    have q : C₂*(r*e^2*(1/u-1/(u+r*e))) ≤ C₂*(1*(1/u-1/(u+r*e))) := by gcongr
    have : 0 ≤ C₁*(2*(r*e^2)^2+r*e^3) := by positivity
    have : 0 ≤ C₂*(r*e^3) := by positivity
    linarith
  clear hr
  induction r with
  | zero => simp [eps]
  | succ r ih =>
    have re : 0 ≤ r*e := by positivity
    have ur : 1 < u+r*e := by linarith
    have p := h₁ (u+r*e) e ur he he1 (eps r e S)
    have q := h₂ u e hu he he1 S r
    have t := time_cost ur he he1
    rw [← eps_succ, show u+r*e+e = u+((r+1:ℕ):ℝ)*e by push_cast; ring] at p
    rw [show u+r*e+e = u+((r+1:ℕ):ℝ)*e by push_cast; ring] at t
    have a := mul_le_mul_of_nonneg_left q (sq_nonneg e)
    nth_rewrite 1 [← abs_of_nonneg (sq_nonneg e)] at a
    rw [← abs_mul] at a
    have s := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add p a)) ih)
    refine (le_of_eq (congrArg _ ?_)).trans (s.trans ?_)
    · push_cast; ring
    have c1 := mul_le_mul_of_nonneg_left (add_le_add_right t (e^3)) C10
    have c2 : 0 ≤ 1/(u+r*e)-1/(u+((r+1:ℕ):ℝ)*e) := by
      have : 0 ≤ e/(u+r*e)^2 := by positivity
      linarith
    have c3 : 0 ≤ C₂*((r+1)*e^2*(1/(u+r*e)-1/(u+((r+1:ℕ):ℝ)*e))) := by positivity
    have c4 : 0 ≤ C₂*(r*(e^2)^2+(e^2)^2) := by positivity
    push_cast at *
    linarith

/-- x ≤ y + Cε for all small ε. -/
lemma le_of_small {x y C e₀ : ℝ} (h0 : 0 < e₀) (h : ∀ e : ℝ, 0 < e → e ≤ e₀ → x ≤ y+C*e) : x ≤ y := by
  have t : Tendsto (fun e : ℝ => y+C*e) (𝓝[>] 0) (𝓝 (y+C*0)) :=
    ((continuous_const.add (continuous_const.mul continuous_id)).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [mul_zero, add_zero] at t
  exact ge_of_tendsto t (by filter_upwards [Ioc_mem_nhdsGT h0] with e he using h e he.1 he.2)

/-- **Replacing one weight** by equal weights ε. The excess is kept. -/
theorem Fam.replace (H : Base B) (h : Fam B m) : ∃ C, 0 ≤ C ∧ ∀ v w e : ℝ, 2 ≤ v → 0 < w → w ≤ 1/4 → 0 < e → e ≤ w/2 →
    ∃ r : ℕ, w^2 ≤ r*e^2 ∧ r*e^2 ≤ w^2+e^2 ∧ v+w ≤ v-w+r*e ∧ ∀ S,
      |m v (w ::ₘ S)-m (v-w+r*e) (eps r e S)| ≤ C*(w^3+e+(1/v-1/(v-w+r*e))) := by
  obtain ⟨C₁, C10, h₁⟩ := h.step H
  obtain ⟨C₂, C20, h₂⟩ := h.steps H
  obtain ⟨C₃, C30, h₃⟩ := (h.quadratic.regular H).bound
  refine ⟨5*C₁+8*C₂+C₃, by positivity, fun v w e hv hw hw1 he hew => ?_⟩
  let r := ⌈w^2/e^2⌉₊
  have r1 : w^2 ≤ r*e^2 := (div_le_iff₀ (by positivity)).1 (Nat.le_ceil _)
  have r2 : r*e^2 ≤ w^2+e^2 := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ w^2/e^2)).le
    calc (r:ℝ)*e^2 ≤ (w^2/e^2+1)*e^2 := by gcongr
      _ = _ := by field_simp
  have r3 : 2*w ≤ r*e := by
    refine le_of_mul_le_mul_right ?_ he
    calc 2*w*e ≤ 2*w*(w/2) := by gcongr
      _ = w^2 := by ring
      _ ≤ _ := r1.trans_eq (by ring)
  refine ⟨r, r1, r2, by linarith, fun S => ?_⟩
  have vw : 1 < v-w := by linarith
  have p := h₁ (v-w) w vw hw (by linarith) S
  have e1 : e ≤ 1 := by linarith
  have small : r*e^2 ≤ 1 := r2.trans (by nlinarith)
  have q := h₂ (v-w) e vw he e1 S r small
  rw [sub_add_cancel] at p
  have s : |(w^2-r*e^2)*quad m (v-w) S| ≤ e^2*C₃ := by
    rw [abs_mul, abs_sub_comm, abs_of_nonneg (by linarith)]
    have := h₃ (v-w) vw.le S
    gcongr; linarith
  rw [abs_sub_comm] at q
  have a := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add p q)) s)
  refine (le_of_eq (congrArg _ ?_)).trans (a.trans ?_)
  · ring
  -- the costs in the time
  set v' := v-w+r*e
  have v0 : 0 < v := by linarith
  have vv : v+w ≤ v' := by simp only [v']; linarith
  have t0 : 1/(v+w) ≤ 1/v-w/(2*v^2) := by
    rw [show 1/v-w/(2*v^2) = (2*v-w)/(2*v^2) by field_simp, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have t1 : w/(2*v^2) ≤ 1/v-1/v' := by
    have := one_div_le_one_div_of_le (by positivity) vv
    linarith
  have t2 : w/(v-w)^2 ≤ 4*(w/(2*v^2)) := by
    rw [show 4*(w/(2*v^2)) = w/(v^2/2) by field_simp; norm_num]
    gcongr; nlinarith
  have t3 : 1/(v-w)-1/v ≤ w/(v-w)^2 := by
    rw [show 1/(v-w)-1/v = w/((v-w)*v) by field_simp; ring, pow_two]
    gcongr; linarith
  have b1 : (r*e^2)^2 ≤ w^3+e := by
    calc _ ≤ (w^2+e^2)^2 := by gcongr
      _ = w^3*w+e*(e*(2*w^2+e^2)) := by ring
      _ ≤ w^3*1+e*1 := by gcongr; · linarith
                          · nlinarith
      _ = _ := by ring
  have b2 : r*e^2*e ≤ 1*e := by gcongr
  have b3 : e^2 ≤ e := by nlinarith
  have c1 := mul_le_mul_of_nonneg_left (add_le_add_right
    (t2.trans (mul_le_mul_of_nonneg_left t1 (by norm_num : (0:ℝ) ≤ 4))) (w^3)) C10
  have c2 : C₂*((r*e^2)^2+r*e^2*e+(1/(v-w)-1/v')) ≤ C₂*(w^3+e+1*e+(5*(1/v-1/v'))) := by
    gcongr; linarith
  have c3 := mul_le_mul_of_nonneg_right b3 C30
  have d0 : 0 ≤ 1/v-1/v' := le_trans (by positivity) t1
  have : 0 ≤ C₁*(4*w^3+5*e+(1/v-1/v'))+C₂*(7*w^3+6*e+3*(1/v-1/v'))+C₃*(w^3+(1/v-1/v')) := by positivity
  linarith

/-- The sums of a list. -/
def cube (S : Multiset ℝ) : ℝ := (S.map (·^3)).sum
/-- The sum of the squares. -/
def sq (S : Multiset ℝ) : ℝ := (S.map (·^2)).sum

/-- All weights are positive. -/
def Pos (S : Multiset ℝ) : Prop := ∀ x ∈ S, 0 < x

lemma cube_nonneg {S : Multiset ℝ} (h : Pos S) : 0 ≤ cube S :=
  Multiset.sum_nonneg fun x hx => by obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx; have := h y hy; positivity

/-- **Replacing all weights.** -/
theorem Fam.replace_all (H : Base B) (h : Fam B m) : ∃ C, 0 ≤ C ∧ ∀ e : ℝ, 0 < e → ∀ S : Multiset ℝ,
    (∀ x ∈ S, 2*e ≤ x ∧ x ≤ 1/4) → ∀ v, 2 ≤ v → ∀ S₀, ∃ r : ℕ, v ≤ v-S.sum+r*e ∧ |r*e^2-sq S| ≤ S.card*e^2 ∧
      |m v (S+S₀)-m (v-S.sum+r*e) (eps r e S₀)| ≤ C*(cube S+S.card*e+(1/v-1/(v-S.sum+r*e))) := by
  obtain ⟨C, C0, h⟩ := h.replace H
  refine ⟨C, C0, fun e he S => ?_⟩
  induction S using Multiset.induction_on with
  | empty => intro _ v _ S₀; exact ⟨0, by simp [eps, sq, cube]⟩
  | cons w S ih =>
    intro hS v hv S₀
    obtain ⟨w1, w2⟩ := hS w (Multiset.mem_cons_self w S)
    obtain ⟨r, r1, r2, r3, hr⟩ := h v w e hv (by linarith) w2 he (by linarith)
    obtain ⟨k, k1, k2, hk⟩ := ih (fun x hx => hS x (Multiset.mem_cons_of_mem hx)) (v-w+r*e) (by linarith) (eps r e S₀)
    have t : v-(w ::ₘ S).sum+((k+r:ℕ):ℝ)*e = v-w+r*e-S.sum+k*e := by rw [Multiset.sum_cons]; push_cast; ring
    have ee : eps k e (eps r e S₀) = eps (k+r) e S₀ := by simp [eps, Multiset.replicate_add, add_assoc]
    have es : S+eps r e S₀ = eps r e (S+S₀) := by simp [eps, add_left_comm]
    refine ⟨k+r, by rw [t]; linarith, ?_, ?_⟩
    · rw [abs_le] at k2 ⊢
      simp only [sq, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons] at *
      push_cast
      have := sq_nonneg e
      constructor <;> linarith
    · rw [t, ← ee]
      have p := hr (S+S₀)
      rw [← Multiset.cons_add, ← es] at p
      refine (abs_sub_le _ _ _).trans ((add_le_add p hk).trans (le_of_eq ?_))
      simp only [cube, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
      push_cast; ring

/-- **Comparison of two lists**, for all lists of positive weights and all times. -/
theorem Fam.compare (H : Base B) (h : Fam B m) : ∃ C, 0 ≤ C ∧ ∀ (S S' : Multiset ℝ) (u u' : ℝ), Pos S → Pos S' →
    1 ≤ u → 1 ≤ u' → |m u S-m u' S'| ≤ C*(|(S.sum-u)-(S'.sum-u')|+|sq S-sq S'|+cube S+cube S'+1/u+1/u') := by
  obtain ⟨A, A0, bd⟩ := (h.regular H).bound
  obtain ⟨C₁, C10, h₁⟩ := h.replace_all H
  obtain ⟨C₂, C20, h₂⟩ := h.steps_one H
  obtain ⟨C₃, C30, h₃⟩ := h.lipschitz H
  -- small weights and large times, where the second list has the larger sum of squares after the replacement
  have main : ∀ (S S' : Multiset ℝ) (u u' : ℝ), Pos S → Pos S' → (∀ x ∈ S, x ≤ 1/4) → (∀ x ∈ S', x ≤ 1/4) → 2 ≤ u →
      2 ≤ u' → |m u S-m u' S'| ≤
        (C₁+C₂+C₃)*(|(S.sum-u)-(S'.sum-u')|+|sq S-sq S'|+cube S+cube S'+1/u+1/u') := by
    intro S S' u u' p p' q q' hu hu'
    have small : ∃ e₀ : ℝ, 0 < e₀ ∧ e₀ ≤ 1 ∧ ∀ x ∈ S+S', 2*e₀ ≤ x := by
      have : ∀ T : Multiset ℝ, Pos T → ∃ e₀ : ℝ, 0 < e₀ ∧ e₀ ≤ 1 ∧ ∀ x ∈ T, 2*e₀ ≤ x := fun T => by
        induction T using Multiset.induction_on with
        | empty => exact fun _ => ⟨1, by simp⟩
        | cons a T ih =>
          intro hT
          obtain ⟨e, e0, e1, he⟩ := ih fun x hx => hT x (Multiset.mem_cons_of_mem hx)
          have a0 := hT a (Multiset.mem_cons_self a T)
          refine ⟨min e (a/2), by positivity, (min_le_left _ _).trans e1, fun x hx => ?_⟩
          rcases Multiset.mem_cons.1 hx with rfl | hx
          · linarith [min_le_right e (x/2)]
          · linarith [he x hx, min_le_left e (a/2)]
      exact this _ fun x hx => (Multiset.mem_add.1 hx).elim (p x) (p' x)
    obtain ⟨e₀, e00, e01, he₀⟩ := small
    let n : ℝ := S.card+S'.card
    have n0 : 0 ≤ n := by positivity
    refine le_of_small (C := (C₁+C₂)*n) e00 fun e he hee => ?_
    have e1 : e ≤ 1 := hee.trans e01
    obtain ⟨r, r1, r2, r3⟩ := h₁ e he S (fun x hx => ⟨by linarith [he₀ x (Multiset.mem_add.2 (.inl hx))], q x hx⟩) u hu 0
    obtain ⟨k, k1, k2, k3⟩ := h₁ e he S' (fun x hx => ⟨by linarith [he₀ x (Multiset.mem_add.2 (.inr hx))], q' x hx⟩) u' hu' 0
    rw [add_zero] at r3 k3
    set v := u-S.sum+r*e
    set v' := u'-S'.sum+k*e
    have pv : 0 ≤ 1/v := by have : 0 < v := by linarith
                            positivity
    have pv' : 0 ≤ 1/v' := by have : 0 < v' := by linarith
                              positivity
    have iv : 1/v ≤ 1/u := one_div_le_one_div_of_le (by linarith) r1
    have iv' : 1/v' ≤ 1/u' := one_div_le_one_div_of_le (by linarith) k1
    have ee : e^2 ≤ e := by nlinarith
    -- steps from the shorter list to the longer one
    have mid : ∀ (a b : ℕ) (x y : ℝ), a ≤ b → 2 ≤ x → 2 ≤ y → |m x (eps a e 0)-m y (eps b e 0)| ≤
        C₂*((b-a)*e^2+1/x)+C₃*|(a*e-x)-(b*e-y)| := by
      intro a b x y hab hx hy
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hab
      have s := h₂ x e (by linarith) he e1 (eps a e 0) j
      have je : 0 ≤ j*e := by positivity
      have t := h₃ (x+j*e) y (by linarith) (by linarith) (eps (a+j) e 0)
      rw [show eps j e (eps a e 0) = eps (a+j) e 0 by simp [eps, Multiset.replicate_add, add_comm], abs_sub_comm] at s
      rw [abs_sub_comm (m y _)] at t
      have : 0 ≤ 1/(x+j*e) := by positivity
      refine (abs_sub_le _ _ _).trans (add_le_add (s.trans ?_) (t.trans_eq ?_))
      · push_cast
        rw [add_sub_cancel_left]
        exact mul_le_mul_of_nonneg_left (by linarith) C20
      · congr 2; push_cast; ring
    have sqs : |(r:ℝ)*e^2-k*e^2| ≤ |sq S-sq S'|+n*e := by
      have := abs_sub_le (r*e^2) (sq S) (k*e^2)
      have := abs_sub_le (sq S) (sq S') (k*e^2)
      rw [abs_sub_comm (sq S') _] at this
      have : n*e^2 ≤ n*e := by gcongr
      simp only [n] at *; linarith
    have mm : |m v (eps r e 0)-m v' (eps k e 0)| ≤ C₂*(|(r:ℝ)*e^2-k*e^2|+1/v+1/v')+
        C₃*|(S.sum-u)-(S'.sum-u')| := by
      have x1 : (r*e-v)-(k*e-v') = (S.sum-u)-(S'.sum-u') := by simp only [v, v']; ring
      rcases le_total r k with l | l
      · have := mid r k v v' l (by linarith) (by linarith)
        rw [x1] at this
        refine this.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ C20) le_rfl)
        have : ((k:ℝ)-r)*e^2 ≤ |(r:ℝ)*e^2-k*e^2| := by rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
        linarith
      · have := mid k r v' v l (by linarith) (by linarith)
        rw [abs_sub_comm (k*e-v') _, x1, abs_sub_comm (m v' _)] at this
        refine this.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ C20) le_rfl)
        have : ((r:ℝ)-k)*e^2 ≤ |(r:ℝ)*e^2-k*e^2| := le_trans (by linarith) (le_abs_self _)
        linarith
    rw [abs_sub_comm] at k3
    have t := (abs_sub_le (m u S) (m v (eps r e 0)) (m u' S')).trans (add_le_add r3
      ((abs_sub_le _ (m v' (eps k e 0)) _).trans (add_le_add mm k3)))
    have c0 := cube_nonneg p
    have c0' := cube_nonneg p'
    have pu : 0 ≤ 1/u := by positivity
    have pu' : 0 ≤ 1/u' := by positivity
    have a1 : C₁*(cube S+S.card*e+(1/u-1/v)) ≤ C₁*(cube S+S.card*e+1/u) := by gcongr; linarith
    have a2 : C₁*(cube S'+S'.card*e+(1/u'-1/v')) ≤ C₁*(cube S'+S'.card*e+1/u') := by gcongr; linarith
    have a3 : C₂*(|(r:ℝ)*e^2-k*e^2|+1/v+1/v') ≤ C₂*(|sq S-sq S'|+n*e+1/u+1/u') := by gcongr
    have p1 := abs_nonneg ((S.sum-u)-(S'.sum-u'))
    have p2 := abs_nonneg (sq S-sq S')
    have : 0 ≤ C₁*(|(S.sum-u)-(S'.sum-u')|+|sq S-sq S'|)+C₂*(|(S.sum-u)-(S'.sum-u')|+cube S+cube S')
      +C₃*(|sq S-sq S'|+cube S+cube S'+1/u+1/u') := by positivity
    simp only [n] at *
    linarith
  -- the other cases are trivial
  refine ⟨C₁+C₂+C₃+128*A, by positivity, fun S S' u u' p p' hu hu' => ?_⟩
  have c0 := cube_nonneg p
  have c0' := cube_nonneg p'
  set x := |(S.sum-u)-(S'.sum-u')|
  have p1 : 0 ≤ x := abs_nonneg _
  have p2 := abs_nonneg (sq S-sq S')
  have pu : 0 ≤ 1/u := by positivity
  have pu' : 0 ≤ 1/u' := by positivity
  set R := x+|sq S-sq S'|+cube S+cube S'+1/u+1/u' with hR
  have R0 : 0 ≤ R := by positivity
  have big : 1/64 ≤ R → |m u S-m u' S'| ≤ (C₁+C₂+C₃+128*A)*R := fun r => by
    have := (abs_sub _ _).trans (add_le_add (bd u hu S) (bd u' hu' S'))
    have : 128*A*(1/64) ≤ 128*A*R := by gcongr
    have : 0 ≤ (C₁+C₂+C₃)*R := by positivity
    linarith
  have cubes : ∀ T, Pos T → ∀ y ∈ T, y^3 ≤ cube T := fun T hT y hy =>
    Multiset.single_le_sum (fun z hz => by obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz; have := hT y hy; positivity) _
      (Multiset.mem_map_of_mem _ hy)
  by_cases h1 : ∀ y ∈ S, y ≤ 1/4
  swap
  · push Not at h1
    obtain ⟨y, hy, h1⟩ := h1
    refine big (le_trans ?_ (by linarith [cubes S p y hy] : y^3 ≤ R))
    calc (1/64:ℝ) = (1/4)^3 := by norm_num
      _ ≤ _ := by gcongr
  by_cases h2 : ∀ y ∈ S', y ≤ 1/4
  swap
  · push Not at h2
    obtain ⟨y, hy, h2⟩ := h2
    refine big (le_trans ?_ (by linarith [cubes S' p' y hy] : y^3 ≤ R))
    calc (1/64:ℝ) = (1/4)^3 := by norm_num
      _ ≤ _ := by gcongr
  by_cases h3 : 2 ≤ u
  swap
  · refine big (le_trans ?_ (by linarith : 1/u ≤ R))
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  by_cases h4 : 2 ≤ u'
  swap
  · refine big (le_trans ?_ (by linarith : 1/u' ≤ R))
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  refine (main S S' u u' p p' h1 h2 h3 h4).trans ?_
  have : 0 ≤ 128*A*R := by positivity
  linarith

end SparseEdge.MicroLaw.Added
