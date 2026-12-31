module

public import SparseEdge.Gauss.Compare

@[expose] public section


/-! # The limit for lists of equal weights is smooth

Let `lim m p c` be the limit of m over the lists of equal weights with excess p and with Σb² → c. By `Fam.compare`
it exists, and m(u,S) = lim m (Σb-u) (Σb²) + O(Σb³+1/u) for every list (`Fam.near`). A change of the time and a
change of the number of weights give the two partial derivatives lim (L m) and lim (Q m), with an error of second
order (`Fam.taylor`). They are limits of functions of the same family. So all derivatives exist and are bounded. -/
open Finset Filter Topology
noncomputable section
namespace SparseEdge.MicroLaw.Added

variable {B : Fn → Prop} {m : Fn}

/-- The weight of the k-th list. -/
def cw (c : ℝ) (k : ℕ) : ℝ := √(c+1/4^k)/4^k
/-- The time of the k-th list. -/
def ct (p c : ℝ) (k : ℕ) : ℝ := 4^k*√(c+1/4^k)-p
/-- The k-th list of equal weights. -/
def cl (c : ℝ) (k : ℕ) : Multiset ℝ := Multiset.replicate (16^k) (cw c k)

/-- The limit for equal weights with excess p and Σb² = c. -/
def lim (m : Fn) (p c : ℝ) : ℝ := limUnder atTop fun k => m (ct p c k) (cl c k)

lemma sum_replicate_map (r : ℕ) (x : ℝ) (f : ℝ → ℝ) : ((Multiset.replicate r x).map f).sum = r*f x := by
  simp [Multiset.map_replicate, Multiset.sum_replicate]

variable {c p : ℝ}

lemma cl_facts (hc : 0 ≤ c) (k : ℕ) : 0 < cw c k ∧ Pos (cl c k) ∧ (cl c k).sum-ct p c k = p ∧
    sq (cl c k) = c+1/4^k ∧ cube (cl c k) = (c+1/4^k)*cw c k := by
  have z : 0 < c+1/4^k := by positivity
  have w0 : 0 < cw c k := by unfold cw; positivity
  have ss := Real.mul_self_sqrt z.le
  have tt : (16:ℝ)^k = 4^k*4^k := by rw [← mul_pow]; norm_num
  have q : (16:ℝ)^k*cw c k^2 = c+1/4^k := by
    rw [tt, cw, div_pow, pow_two √_, ss]; field_simp
  refine ⟨w0, fun x hx => Multiset.eq_of_mem_replicate hx ▸ w0, ?_, ?_, ?_⟩
  · rw [cl, Multiset.sum_replicate, nsmul_eq_mul, ct, cw]; push_cast; rw [tt]; field_simp; ring
  · rw [sq, cl, sum_replicate_map]; push_cast; exact q
  · rw [cube, cl, sum_replicate_map, ← q]; push_cast; ring

lemma quarter_tendsto : Tendsto (fun k : ℕ => (1:ℝ)/4^k) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

lemma cw_tendsto (c : ℝ) : Tendsto (cw c) atTop (𝓝 0) := by
  have : Tendsto (fun k : ℕ => √(c+1/4^k)*(1/4^k)) atTop (𝓝 (√(c+0)*0)) :=
    ((quarter_tendsto.const_add c).sqrt).mul quarter_tendsto
  rw [mul_zero] at this
  exact this.congr fun k => by rw [cw]; ring

lemma ct_tendsto (p : ℝ) (hc : 0 ≤ c) : Tendsto (ct p c) atTop atTop := by
  have : Tendsto (fun k : ℕ => (2:ℝ)^k-p) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  refine tendsto_atTop_mono (fun k => ?_) this
  have e : (4:ℝ)^k = 2^k*2^k := by rw [← mul_pow]; norm_num
  have s : 1/2^k ≤ √(c+1/4^k) := Real.le_sqrt_of_sq_le (by rw [div_pow, one_pow, pow_two, ← e]; linarith)
  have := mul_le_mul_of_nonneg_left s (by positivity : (0:ℝ) ≤ 4^k)
  rw [show (4:ℝ)^k*(1/2^k) = 2^k by rw [e]; field_simp] at this
  unfold ct; linarith

/-- The errors of the lists of equal weights. -/
def ce (p c : ℝ) (k : ℕ) : ℝ := 1/4^k+cube (cl c k)+1/ct p c k

lemma ce_tendsto (p : ℝ) (hc : 0 ≤ c) : Tendsto (ce p c) atTop (𝓝 0) := by
  have a : Tendsto (fun k => cube (cl c k)) atTop (𝓝 ((c+0)*0)) :=
    ((quarter_tendsto.const_add c).mul (cw_tendsto c)).congr fun k => ((cl_facts (p := p) hc k).2.2.2.2).symm
  have := (quarter_tendsto.add a).add (tendsto_const_nhds.div_atTop (ct_tendsto p hc) (a := (1:ℝ)))
  rwa [show (0:ℝ)+(c+0)*0+0 = 0 by ring] at this

/-- **Every list is close to the limit**, with explicit parameters. -/
theorem Fam.near (H : Base B) (h : Fam B m) : ∃ C, 0 ≤ C ∧ ∀ p c, 0 ≤ c →
    Tendsto (fun k => m (ct p c k) (cl c k)) atTop (𝓝 (lim m p c)) ∧ ∀ (S : Multiset ℝ) (u : ℝ), Pos S → 1 ≤ u →
      |m u S-lim m p c| ≤ C*(|S.sum-u-p|+|sq S-c|+cube S+1/u) := by
  obtain ⟨C, C0, h⟩ := h.compare H
  refine ⟨C, C0, fun p c hc => ?_⟩
  have big : ∀ᶠ k in atTop, 1 ≤ ct p c k := (ct_tendsto p hc).eventually_ge_atTop 1
  have list : ∀ (S : Multiset ℝ) (u : ℝ), Pos S → 1 ≤ u → ∀ k, 1 ≤ ct p c k →
      |m u S-m (ct p c k) (cl c k)| ≤ C*(|S.sum-u-p|+|sq S-c|+cube S+1/u+ce p c k) := fun S u hS hu k hk => by
    obtain ⟨-, f1, f2, f3, f4⟩ := cl_facts (p := p) hc k
    have := h S (cl c k) u (ct p c k) hS f1 hu hk
    rw [f2, f3] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ C0)
    have := abs_sub_le (sq S) c (c+1/4^k)
    rw [show c-(c+1/4^k) = -(1/4^k) by ring, abs_neg, abs_of_pos (by positivity : (0:ℝ) < 1/4^k)] at this
    unfold ce; linarith
  have t : Tendsto (fun k => m (ct p c k) (cl c k)) atTop (𝓝 (lim m p c)) := by
    refine CauchySeq.tendsto_limUnder (Metric.cauchySeq_iff'.2 fun e he => ?_)
    have small : ∀ᶠ k in atTop, C*(2*ce p c k) < e/2 := by
      have := ((ce_tendsto p hc).const_mul 2).const_mul C
      rw [mul_zero, mul_zero] at this
      exact this.eventually_lt_const (by linarith)
    obtain ⟨K, hK⟩ := eventually_atTop.1 (small.and big)
    refine ⟨K, fun k hk => ?_⟩
    obtain ⟨a1, a2⟩ := hK k hk
    obtain ⟨b1, b2⟩ := hK K le_rfl
    obtain ⟨-, f1, f2, f3, f4⟩ := cl_facts (p := p) hc k
    have := list (cl c k) (ct p c k) f1 a2 K b2
    rw [f2, f3, sub_self, abs_zero, add_sub_cancel_left, abs_of_pos (by positivity : (0:ℝ) < 1/4^k)] at this
    rw [Real.dist_eq]
    unfold ce at *
    linarith
  refine ⟨t, fun S u hS hu => ?_⟩
  have r := ((ce_tendsto p hc).const_add (|S.sum-u-p|+|sq S-c|+cube S+1/u)).const_mul C
  rw [add_zero] at r
  exact le_of_tendsto_of_tendsto (t.const_sub _).abs r (big.mono fun k hk => list S u hS hu k hk)

/-- The limit is bounded. -/
lemma Fam.lim_bound (H : Base B) (h : Fam B m) : ∃ C, 0 ≤ C ∧ ∀ p c, 0 ≤ c → |lim m p c| ≤ C := by
  obtain ⟨_, -, n⟩ := h.near H
  obtain ⟨A, A0, bd⟩ := (h.regular H).bound
  exact ⟨A, A0, fun p c hc => le_of_tendsto (n p c hc).1.abs
    (((ct_tendsto p hc).eventually_ge_atTop 1).mono fun k hk => bd _ hk _)⟩

/-- The limit is Lipschitz. -/
lemma Fam.lim_lipschitz (H : Base B) (h : Fam B m) : ∃ C, 0 ≤ C ∧ ∀ p c p' c', 0 ≤ c → 0 ≤ c' →
    |lim m p' c'-lim m p c| ≤ C*(|p'-p|+|c'-c|) := by
  obtain ⟨C, C0, n⟩ := h.near H
  refine ⟨C, C0, fun p c p' c' hc hc' => ?_⟩
  have r : Tendsto (fun k => C*(|p'-p|+|c'+1/4^k-c|+ce p' c' k)) atTop (𝓝 (C*(|p'-p|+|c'+0-c|+0))) :=
    (((((quarter_tendsto.const_add c').sub_const c).abs.const_add _).add (ce_tendsto p' hc'))).const_mul C
  rw [add_zero, add_zero] at r
  refine le_of_tendsto_of_tendsto (((n p' c' hc').1).sub_const _).abs r
    (((ct_tendsto p' hc').eventually_ge_atTop 1).mono fun k hk => ?_)
  obtain ⟨-, f1, f2, f3, f4⟩ := cl_facts (p := p') hc' k
  refine ((n p c hc).2 _ _ f1 hk).trans (mul_le_mul_of_nonneg_left ?_ C0)
  rw [f2, f3]
  have : (0:ℝ) < 1/4^k := by positivity
  unfold ce; linarith

/-- A change of the excess. -/
lemma Fam.taylor_p (H : Base B) (h : Fam B m) : ∃ C, 0 ≤ C ∧ ∀ p p' c, 0 ≤ c →
    |lim m p' c-lim m p c-(p'-p)*lim (cf 1 m) p c| ≤ C*(p'-p)^2 := by
  obtain ⟨C, C0, t⟩ := h.time_one H
  obtain ⟨_, -, n⟩ := h.near H
  obtain ⟨_, -, n'⟩ := (Fam.coeff 1 h).near H
  refine ⟨C, C0, fun p p' c hc => ?_⟩
  have z (q : ℝ) : Tendsto (fun k => 1/ct q c k) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (ct_tendsto q hc)
  have r : Tendsto (fun k => C*((p'-p)^2+|p'-p| * (1/ct (max p p') c k))) atTop (𝓝 (C*((p'-p)^2+|p'-p| * 0))) :=
    (((z _).const_mul _).const_add _).const_mul C
  rw [mul_zero, add_zero] at r
  refine le_of_tendsto_of_tendsto (((n p' c hc).1.sub (n p c hc).1).sub ((n' p c hc).1.const_mul _)).abs r ?_
  filter_upwards [(ct_tendsto (max p p') hc).eventually_gt_atTop 1] with k hk
  have := t (ct p c k) (ct p' c k) (ct (max p p') c k) hk (by unfold ct; linarith [le_max_left p p'])
    (by unfold ct; linarith [le_max_right p p']) (cl c k)
  rw [show ct p' c k-ct p c k = -(p'-p) by unfold ct; ring, abs_neg, sq_abs, neg_mul, ← sub_eq_add_neg] at this
  refine this.trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) C0)
  rw [div_eq_mul_one_div]
  gcongr
  exact le_self_pow₀ hk.le two_ne_zero

/-- An increase of the sum of the squares. -/
lemma Fam.taylor_up (H : Base B) (h : Fam B m) : ∃ C, 0 ≤ C ∧ ∀ p c x, 0 ≤ c → 0 ≤ x → x ≤ 1 →
    |lim m p (c+x)-lim m p c-x*lim (quad m) p c| ≤ C*x^2 := by
  obtain ⟨C, C0, t⟩ := h.steps H
  obtain ⟨C', C0', n⟩ := h.near H
  obtain ⟨_, -, n'⟩ := h.quadratic.near H
  refine ⟨C, C0, fun p c x hc hx hx1 => ?_⟩
  -- the number of steps of size 4^(-k)
  let e : ℕ → ℝ := fun k => 1/4^k
  let r : ℕ → ℕ := fun k => ⌊x/e k^2⌋₊
  have e0 (k) : 0 < e k := by simp only [e]; positivity
  have r1 (k) : (r k:ℝ)*e k^2 ≤ x := (le_div_iff₀ (by have := e0 k; positivity)).1 (Nat.floor_le (by positivity))
  have r2 (k) : x-e k^2 ≤ (r k:ℝ)*e k^2 := by
    have := (Nat.lt_floor_add_one (x/e k^2)).le
    have p := e0 k
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have e2 : Tendsto (fun k => e k^2) atTop (𝓝 0) := by
    have := quarter_tendsto.pow 2
    rwa [zero_pow two_ne_zero] at this
  have rt : Tendsto (fun k => (r k:ℝ)*e k^2) atTop (𝓝 x) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using e2.const_sub x) tendsto_const_nhds r2 r1
  have z : Tendsto (fun k => 1/ct p c k) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (ct_tendsto p hc)
  have big := (ct_tendsto p hc).eventually_gt_atTop 1
  let v : ℕ → ℝ := fun k => ct p c k+r k*e k
  let T : ℕ → Multiset ℝ := fun k => eps (r k) (e k) (cl c k)
  have hv (k) : ct p c k ≤ v k := by simp only [v]; have := e0 k; linarith [show 0 ≤ (r k:ℝ)*e k by positivity]
  -- the lists after the steps
  have a1 : Tendsto (fun k => m (v k) (T k)) atTop (𝓝 (lim m p (c+x))) := by
    have b : Tendsto (fun k => C'*(0+|c+1/4^k+r k*e k^2-(c+x)|+(cube (cl c k)+r k*e k^2*e k)+1/ct p c k)) atTop
        (𝓝 (C'*(0+|c+0+x-(c+x)|+((c+0)*0+x*0)+0))) := by
      refine ((((((quarter_tendsto.const_add c).add rt).sub_const _).abs.const_add _).add ((?_ : Tendsto _ _ _).add
        (rt.mul quarter_tendsto))).add z).const_mul C'
      exact ((quarter_tendsto.const_add c).mul (cw_tendsto c)).congr fun k => ((cl_facts (p := p) hc k).2.2.2.2).symm
    rw [show C'*(0+|c+0+x-(c+x)|+((c+0)*0+x*0)+0) = 0 by simp] at b
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (big.mono fun k hk => ?_) b)
    obtain ⟨-, f1, f2, f3, f4⟩ := cl_facts (p := p) hc k
    have pT : Pos (T k) := fun y hy => (Multiset.mem_add.1 hy).elim
      (fun h => Multiset.eq_of_mem_replicate h ▸ e0 k) (f1 y)
    have s1 : (T k).sum-v k-p = 0 := by
      simp only [T, eps, v, Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul]; linarith
    have s2 : sq (T k) = c+1/4^k+r k*e k^2 := by
      simp only [T, eps, sq, Multiset.map_add, Multiset.sum_add, sum_replicate_map]
      rw [← f3, sq]; ring
    have s3 : cube (T k) = cube (cl c k)+r k*e k^2*e k := by
      simp only [T, eps, cube, Multiset.map_add, Multiset.sum_add, sum_replicate_map]; ring
    refine ((n p (c+x) (by linarith)).2 _ _ pT (hk.le.trans (hv k))).trans (mul_le_mul_of_nonneg_left ?_ C0')
    rw [s1, s2, s3, abs_zero]
    have : 0 < ct p c k := by linarith
    exact add_le_add_right (one_div_le_one_div_of_le this (hv k)) _
  have b : Tendsto (fun k => C*((r k*e k^2)^2+r k*e k^2*e k+1/ct p c k)) atTop (𝓝 (C*(x^2+x*0+0))) :=
    (((rt.pow 2).add (rt.mul quarter_tendsto)).add z).const_mul C
  rw [mul_zero, add_zero, add_zero] at b
  refine le_of_tendsto_of_tendsto ((a1.sub (n p c hc).1).sub (rt.mul (n' p c hc).1)).abs b (big.mono fun k hk => ?_)
  refine (t (ct p c k) (e k) hk (e0 k) (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)) (cl c k) (r k)
    ((r1 k).trans hx1)).trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) C0)
  have : 0 < v k := by linarith [hv k]
  linarith [show 0 ≤ 1/v k by positivity]

/-- **Taylor's formula for the limit.** The partial derivatives are the limits of L m and Q m. -/
theorem Fam.taylor (H : Base B) (h : Fam B m) : ∃ C, 0 ≤ C ∧ ∀ p c p' c', 0 ≤ c → 0 ≤ c' →
    |lim m p' c'-lim m p c-(p'-p)*lim (cf 1 m) p c-(c'-c)*lim (quad m) p c| ≤ C*((p'-p)^2+(c'-c)^2) := by
  obtain ⟨C₁, C10, h₁⟩ := h.taylor_p H
  obtain ⟨C₂, C20, h₂⟩ := h.taylor_up H
  obtain ⟨C₃, C30, h₃⟩ := h.quadratic.lim_lipschitz H
  obtain ⟨A, A0, hA⟩ := h.lim_bound H
  obtain ⟨A', A0', hA'⟩ := h.quadratic.lim_bound H
  refine ⟨C₁+C₂+2*C₃+2*A+A', by positivity, fun p c p' c' hc hc' => ?_⟩
  -- the change of c at the excess p'
  have two : |lim m p' c'-lim m p' c-(c'-c)*lim (quad m) p' c| ≤ (C₂+C₃+2*A+A')*(c'-c)^2 := by
    have s0 := sq_nonneg (c'-c)
    by_cases b : |c'-c| ≤ 1
    swap
    · push Not at b
      have q : |c'-c| ≤ (c'-c)^2 := by rw [← sq_abs]; nlinarith
      have q1 : 1 ≤ (c'-c)^2 := b.le.trans q
      have a1 := hA p' c' hc'
      have a2 := hA p' c hc
      have a3 : |(c'-c)*lim (quad m) p' c| ≤ (c'-c)^2*A' := by rw [abs_mul]; have := hA' p' c hc; gcongr
      have := (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add a1 a2)) a3)
      have := mul_le_mul_of_nonneg_left q1 (by positivity : 0 ≤ 2*A)
      have : 0 ≤ (C₂+C₃)*(c'-c)^2 := by positivity
      linarith
    have r : 0 ≤ (2*A+A')*(c'-c)^2 := by positivity
    rcases le_total c c' with l | l
    · have := h₂ p' c (c'-c) hc (by linarith) ((le_abs_self _).trans b)
      rw [add_sub_cancel] at this
      have : 0 ≤ C₃*(c'-c)^2 := by positivity
      linarith
    · have x := h₂ p' c' (c-c') hc' (by linarith) (by rw [abs_sub_comm] at b; exact (le_abs_self _).trans b)
      rw [add_sub_cancel, abs_sub_comm] at x
      have y := mul_le_mul_of_nonneg_left (h₃ p' c p' c' hc hc') (abs_nonneg (c-c'))
      rw [← abs_mul, sub_self, abs_zero, zero_add, abs_sub_comm c' c, mul_left_comm, abs_mul_abs_self] at y
      have := (abs_sub _ _).trans (add_le_add x y)
      refine (le_of_eq (congrArg _ ?_)).trans (this.trans ?_)
      · ring
      · linarith
  have one := h₁ p p' c hc
  have three : |(c'-c)*(lim (quad m) p' c-lim (quad m) p c)| ≤ C₃*((p'-p)^2+(c'-c)^2) := by
    have := h₃ p c p' c hc hc
    rw [sub_self, abs_zero, add_zero] at this
    rw [abs_mul]
    calc _ ≤ |c'-c| * (C₃*|p'-p|) := by gcongr
      _ = C₃*(|p'-p| * |c'-c|) := by ring
      _ ≤ _ := by
        gcongr
        rw [← sq_abs (p'-p), ← sq_abs (c'-c)]
        nlinarith [sq_nonneg (|p'-p| - |c'-c|), sq_nonneg (p'-p), sq_nonneg (c'-c), sq_abs (p'-p), sq_abs (c'-c)]
  have := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add two one)) three)
  refine (le_of_eq (congrArg _ ?_)).trans (this.trans ?_)
  · ring
  · have : 0 ≤ (C₂+C₃+2*A+A')*(p'-p)^2+(C₁)*(c'-c)^2 := by positivity
    linarith

/-- The derivative in the excess. -/
theorem Fam.lim_deriv (H : Base B) (h : Fam B m) (hc : 0 ≤ c) (p : ℝ) :
    HasDerivAt (fun p => lim m p c) (lim (cf 1 m) p c) p := by
  obtain ⟨C, C0, t⟩ := h.taylor_p H
  rw [hasDerivAt_iff_isLittleO]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun x => (x-p)^2) (.of_bound C (Eventually.of_forall fun x => ?_)) ?_
  · rw [smul_eq_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]; exact t p x c hc
  · simpa using (Asymptotics.isLittleO_pow_sub_sub p (by norm_num : 1 < 2))

end SparseEdge.MicroLaw.Added
