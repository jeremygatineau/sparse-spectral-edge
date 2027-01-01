module

public import SparseEdge.Giant.EvenLikely
public import SparseEdge.Giant.Stretch

@[expose] public section


/-! # The small singular values of the graph and of its giant component

Let d > 1, let ρ < 1 solve ρ = e^(-d(1-ρ)), and put g = 1/(1-ρ). Let H be the giant strong component and M = A/√d-z_n for one
sequence of shifts whose distance from the unit circle is at most a negative power of n. Fix β, ε > 0 and C. With high probability,
for all 0 ≤ t ≤ Cn^(-β) at once,

    N_H((g-ε)t) ≤ N_M(t) ≤ N_H((g+ε)t),

where N_M and N_H count the singular values of M and of M[H,H] up to a threshold with multiplicity (`giant_comparison`). No
matrix is assumed to be invertible, and t = 0 is included. So the k-th smallest singular value of M[H,H] is g+o(1) times the
one of M, uniformly over all values of M below Cn^(-β) (`giant_ordered_sharp`).

The proof removes first the set O of the vertices that do not reach H, then from the reversed graph the set I of those which
are not reached from H. Each step multiplies the norms of all approximate null vectors by √g+o(1) (`even_likely`). For the
inverse X of M this says that the norm of X*u is √g+o(1) times the norm of its part on the complement of O, for all vectors u
on this complement for which this part is large (`inverse_extension`). The same
holds for u supported on H and the part on H (`inverse_giant`). -/
open Finset Matrix Real MeasureTheory Filter Topology Asymptotics
open scoped NNReal ComplexConjugate
noncomputable section
namespace SparseEdge.Giant
open SingularValues Walks Green.Micro
variable {d p α β C₀ ε : ℝ} {z : ℕ → ℂ}

/-- The two sets outside the giant component, the two cuts, and the estimate for the extension. -/
structure Compared {n : ℕ} (d s τ δ a : ℝ) (z : ℂ) (A : Sample n) (O I : Finset (Fin n)) : Prop where
  outside : Outside d s A (giant A) O I
  first : Even (shifted d z A) (outer O d z A) Oᶜ τ δ a
  second : Even (shifted d (conj z) (flip A)) (outer I d (conj z) (flip A)) (giant A) τ δ a

/-- A power bound for the distance of the shifts from the unit circle. -/
lemma near_circle (hα : 0 < α) (hz : (fun n : ℕ => ‖z n‖-1) =O[atTop] fun n => (n:ℝ)^(-α)) :
    ∀ᶠ n : ℕ in atTop, |‖z n‖-1| ≤ (n:ℝ)^(-(α/2)) := by
  obtain ⟨C, hC⟩ := hz.bound
  filter_upwards [hC, power_big (half_pos hα) C, eventually_gt_atTop 0] with n h big hn
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at h
  refine h.trans ((mul_le_mul_of_nonneg_right big (by positivity)).trans_eq ?_)
  rw [← rpow_add n0]; congr 1; ring

variable (hd : 1 < d) (h : Root d p) (hα : 0 < α) (hz : (fun n : ℕ => ‖z n‖-1) =O[atTop] fun n => (n:ℝ)^(-α))
include hd h hα hz

/-- **The two steps hold with high probability.** -/
theorem compared_likely : ∃ C, 0 < C ∧ ∀ β > (0:ℝ), ∀ δ > (0:ℝ), ∀ᶠ x in sparse d, Annulus d (z x.1) ∧
    ∃ O I w, Split x.2 O w ∧ Compared d (C*log x.1) (p/(1-p)) δ ((x.1:ℝ)^(-β)) (z x.1) x.2 O I := by
  have near := near_circle hα hz
  have lim : Tendsto (fun n => ‖z n‖) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (.of_forall fun _ => norm_nonneg _) near
      ((tendsto_rpow_neg_atTop (half_pos hα)).comp tendsto_natCast_atTop_atTop)
  obtain ⟨C, C0, ho⟩ := outside_likely hd h
  refine ⟨C, C0, fun β hβ δ hδ => ?_⟩
  have ev1 := even_likely (J := fun n O _ => Oᶜ) (fun _ _ _ _ _ => rfl) (fun _ O _ => disjoint_compl_left)
    hd h (half_pos hα) near hβ C0 hδ
  have ev2 := even_likely (z := fun n => conj (z n)) (J := fun n => heart) (fun _ _ _ _ => heart_congr)
    (fun _ _ _ => heart_disjoint) hd h (half_pos hα) (by simpa using near) hβ C0 hδ
  filter_upwards [ho, ev1, eventually_flip ev2, giant_comp hd h, outer_graph hd h,
    tendsto_index.eventually (annulus_of hd lim)] with ⟨n, A⟩ ⟨O, I, w, w', s, s', o⟩ ev1 ev2 ⟨u, eu, hu⟩ gr an
  dsimp only at *
  have c := cuts_of o (by linarith) an
  -- the giant component is the heart of the reversed graph
  have eH : heart I (flip A) = giant A := by
    have same := s.same_flip (gr O w s).simple s'
    obtain ⟨b, sb, hb⟩ := (branching_iff u).1 hu
    have k : Same A u w := sb.trans (s.same (gr O w s).simple hb).symm
    rw [heart_eq s', eu]; ext i; rw [mem_comp, mem_comp, Giant.same_flip]
    exact ⟨fun h => k.trans (same.trans h), fun h => same.symm.trans (k.symm.trans h)⟩
  have e2 := ev2 I w' s'
  rw [eH] at e2
  exact ⟨an, O, I, w, s, o, ev1 O w s c.first, e2 c.second⟩

omit hd h hα hz in
/-- The errors in the factors are as small as we like. -/
private lemma exists_theta {g ε : ℝ} (hg : 1 < g) (hε : 0 < ε) : ∃ θ, 0 < θ ∧ θ < 1 ∧ 1 ≤ g-θ ∧ g-ε ≤ g-θ ∧
    (g+θ)/(1-θ)^2 ≤ g+ε := by
  have a : Tendsto (fun θ : ℝ => (g+θ)/(1-θ)^2) (𝓝[>] 0) (𝓝 g) := by
    have : ContinuousAt (fun θ : ℝ => (g+θ)/(1-θ)^2) 0 :=
      (show Continuous fun θ : ℝ => g+θ by fun_prop).continuousAt.div
        (show Continuous fun θ : ℝ => (1-θ)^2 by fun_prop).continuousAt (by norm_num)
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  have m : 0 < min (1/2) (min (g-1) ε) := by
    have : 0 < g-1 := by linarith
    positivity
  obtain ⟨θ, h1, h2, h3⟩ := ((a.eventually_le_const (show g < g+ε by linarith)).and
    ((show ∀ᶠ θ in 𝓝[>] (0:ℝ), θ ∈ Set.Ioo 0 _ from Ioo_mem_nhdsGT m).and self_mem_nhdsWithin)).exists
  have h4 := lt_min_iff.1 h2.2
  have h5 := lt_min_iff.1 h4.2
  exact ⟨θ, h3, by linarith [h4.1], by linarith [h5.1], by linarith [h5.2], h1⟩

/-- **The small singular values of the graph and of its giant component**, at all thresholds up to C₀n^(-β) at once. -/
theorem giant_comparison (hβ : 0 < β) (hε : 0 < ε) (C₀ : ℝ) : ∀ᶠ x in sparse d, ∀ t, 0 ≤ t → t ≤ C₀*(x.1:ℝ)^(-β) →
    count (shifted d (z x.1) (part x.2 (giant x.2))) ((1/(1-p)-ε)*t) ≤ count (shifted d (z x.1) x.2) t ∧
      count (shifted d (z x.1) x.2) t ≤ count (shifted d (z x.1) (part x.2 (giant x.2))) ((1/(1-p)+ε)*t) := by
  have p1 : 0 < 1-p := sub_pos.2 h.lt_one
  have τ0 : 0 < p/(1-p) := div_pos h.pos p1
  have gτ : 1/(1-p) = 1+p/(1-p) := by field_simp; ring
  rw [gτ]
  obtain ⟨g, hg⟩ : ∃ g, g = 1+p/(1-p) := ⟨_, rfl⟩
  rw [← hg]
  obtain ⟨θ, θ0, θ1, g1, g2, g3⟩ := exists_theta (show 1 < g by linarith) hε
  have θ2 : 0 < 1-θ := by linarith
  obtain ⟨f, hf⟩ : ∃ f, f = √(g+θ)/(1-θ) := ⟨_, rfl⟩
  have f0 : 0 ≤ f := by rw [hf]; positivity
  obtain ⟨C, C0, hC⟩ := compared_likely hd h hα hz
  have β2 : 0 < β/2 := half_pos hβ
  obtain ⟨K, hK⟩ : ∃ K, K = |C₀| := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by rw [hK]; positivity
  have pow (c : ℝ) (k : ℕ) {ϑ : ℝ} (hϑ : 0 < ϑ) :=
    tendsto_index (P := fun n => bernoulliMatrix n (edgeProb d.toNNReal n)).eventually (log_power c k β2 hϑ)
  filter_upwards [hC _ β2 θ θ0, pow (K*g) 0 one_pos, pow (K*f*((1+C*C)/(1-θ))) 2 one_pos, pow (C*(K*f)) 1 θ0,
    tendsto_index.eventually (eventually_gt_atTop 0),
    tendsto_index.eventually ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1)]
    with ⟨n, A⟩ ⟨an, O, I, w, _, o, e1, e2⟩ l1 l2 l3 hn L1 t t0 ht
  dsimp only [Function.comp] at *
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have d0 : 0 < d := by linarith
  have c := cuts_of o d0 an
  set l := log n
  set P := (n:ℝ)^(-(β/2)) with hP
  have P0 : 0 < P := by positivity
  have tP : t ≤ K*P*P := by
    refine ht.trans ((mul_le_mul_of_nonneg_right (hK ▸ le_abs_self C₀) (by positivity)).trans_eq ?_)
    rw [mul_assoc, hP, ← rpow_add n0]; congr 2; ring
  have L2 : 1 ≤ l^2 := one_le_pow₀ L1
  constructor
  · have up := two_up o d0 an c e1 e2 (a := (g-θ)*t) (mul_nonneg (by linarith) t0) (by
      calc _ ≤ g*(K*P*P) := by gcongr <;> linarith
        _ = K*g*l^0*P*P := by ring
        _ ≤ 1*P := by gcongr
        _ = P := one_mul P) (by rw [← hg]; exact g1)
    rw [← hg, mul_div_cancel_left₀ _ (by linarith)] at up
    exact (count_mono _ (mul_le_mul_of_nonneg_right g2 t0)).trans up
  · have down := two_down o c e1 e2 t0 θ0.le θ1 (by linarith) (by
      rw [← hg, ← hf]
      calc _ ≤ C*l*(K*P*P*f) := by have := o.one_le; gcongr
        _ = C*(K*f)*l^1*P*P := by ring
        _ ≤ θ*1 := by gcongr; exact rpow_le_one_of_one_le_of_nonpos n1 (by linarith)
        _ = θ := mul_one θ) (by
      rw [← hg, ← hf]
      have : 1+C*l*(C*l) ≤ (1+C*C)*l^2 := by nlinarith
      calc _ ≤ K*P*P*f*((1+C*C)*l^2/(1-θ)) := by gcongr
        _ = K*f*((1+C*C)/(1-θ))*l^2*P*P := by ring
        _ ≤ 1*P := by gcongr
        _ = P := one_mul P)
    rw [← hg] at down
    refine down.trans (count_mono _ ?_)
    rw [mul_comm]; gcongr

/-- **The ordered singular values.** Every value s_k ≤ C₀n^(-β) of M has a counterpart σ_k in the block, with
|σ_k-gs_k| ≤ εs_k. -/
theorem giant_ordered_sharp (hβ : 0 < β) (hε : 0 < ε) (C₀ : ℝ) : ∀ᶠ x in sparse d,
    SharpOrder (1/(1-p)) ε (C₀*(x.1:ℝ)^(-β)) (shifted d (z x.1) x.2) (shifted d (z x.1) (part x.2 (giant x.2))) := by
  have gp : 0 < 1/(1-p) := one_div_pos.2 (sub_pos.2 h.lt_one)
  filter_upwards [giant_comparison hd h hα hz hβ (lt_min hε (half_pos gp)) C₀] with x c k small
  obtain ⟨hk, b⟩ := sharpOrder_of ((min_le_right _ _).trans_lt (half_lt_self gp)) c k small
  exact ⟨hk, b.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (increasing_nonneg _ _))⟩

/-- **The rows of the inverse.** Let O be the set of the vertices that do not reach the giant component. For all vectors u
supported on the complement of O at once, ‖X*u‖² is g+o(1) times the squared norm of the part of X*u on this complement, up to
an error n^ε‖u‖². If u is supported on the giant component H, so is this part. -/
theorem inverse_extension (hε : 0 < ε) : ∀ᶠ x in sparse d, ∃ O w, (Split x.2 O w ∧ giant x.2 ⊆ Oᶜ) ∧
    ∀ X, shifted d (z x.1) x.2*X = 1 → ∀ u, lift (ind Oᶜ) u = u →
      |‖lift Xᴴ u‖^2-1/(1-p)*‖lift (ind Oᶜ) (lift Xᴴ u)‖^2| ≤ ε*‖lift (ind Oᶜ) (lift Xᴴ u)‖^2+(x.1:ℝ)^ε*‖u‖^2 ∧
        (lift (ind (giant x.2)) u = u → lift (ind Oᶜ) (lift Xᴴ u) = lift (ind (giant x.2)) (lift Xᴴ u)) := by
  have p1 : 0 < 1-p := sub_pos.2 h.lt_one
  have τ0 : 0 < p/(1-p) := div_pos h.pos p1
  have gτ : 1/(1-p) = 1+p/(1-p) := by field_simp; ring
  obtain ⟨C, C0, hC⟩ := compared_likely hd h hα hz
  filter_upwards [hC (ε/4) (by positivity) ε hε, tendsto_index.eventually (eventually_gt_atTop 0),
    tendsto_index.eventually (log_power (C^4) 4 (show 0 < ε/2 by positivity) one_pos),
    tendsto_index.eventually (log_power (p/(1-p)) 0 (show 0 < ε/2 by positivity) one_pos)]
    with ⟨n, A⟩ ⟨an, O, I, w, s, o, e1, _⟩ hn l1 l2
  dsimp only at *
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have c := (cuts_of o (by linarith) an).first
  refine ⟨O, w, ⟨s, by rw [o.heart]; exact sdiff_subset⟩, fun X inv u hu => ?_⟩
  set N := shifted d (z n) A
  set x := lift Xᴴ u
  set y := lift (ind Oᶜ) x
  have Nx : lift Nᴴ x = u := by
    rw [← lift_mul, ← conjTranspose_mul, mul_eq_one_comm.1 inv, conjTranspose_one]
    exact WithLp.ofLp_injective _ (by simp [lift])
  constructor
  swap
  · -- the part of x between O and H is a null vector of its block
    intro uH
    set R := Oᶜ \ giant A
    have H1 {i} : i ∈ giant A ↔ i ∉ O ∧ i ∉ I := by rw [o.heart, Finset.mem_sdiff, mem_compl]
    have rI : R ⊆ I := fun i hi => by
      by_contra k; exact (Finset.mem_sdiff.1 hi).2 (H1.2 ⟨mem_compl.1 (Finset.mem_sdiff.1 hi).1, k⟩)
    have d0 : 0 < d := by linarith
    have low := (o.bound'.mono (by have := rad_pos d0; have := o.one_le; positivity) rI).apriori d0
      (by linarith [o.one_le]) an.conj (lift (ind R) x) (ind_idem x)
    have zero : lift (ind R*shifted d (conj (z n)) (flip A)) (lift (ind R) x) = 0 := by
      have e : lift (ind R*shifted d (conj (z n)) (flip A)) (lift (ind R) x) = lift (ind R) u := by
        rw [← Nx, shifted_adj, ← lift_mul]
        have : ind R*Nᴴ*ind R = ind R*Nᴴ := by
          ext i j; rw [mul_ind_apply, ind_mul_apply]
          by_cases i1 : i ∈ R
          swap
          · simp [i1]
          by_cases j1 : j ∈ R
          · simp [j1]
          have : N j i = 0 := by
            by_cases jO : j ∈ O
            · exact shifted_closed o.closed j jO i (mem_compl.1 (Finset.mem_sdiff.1 i1).1)
            · have jH : j ∈ giant A := by
                by_contra k; exact j1 (Finset.mem_sdiff.2 ⟨mem_compl.2 jO, k⟩)
              have := shifted_closed (d := d) (ζ := conj (z n)) o.closed' i (rI i1) j (H1.1 jH).2
              rwa [shifted_adj, conjTranspose_apply, star_eq_zero] at this
          simp [i1, j1, conjTranspose_apply, this]
        rw [this, lift_mul]
      rw [e, ← uH, ← lift_mul, ind_disjoint sdiff_disjoint]; simp
    rw [zero, norm_zero, mul_zero] at low
    have r0 := norm_le_zero_iff.1 low
    ext i
    have := congrArg (fun v : EuclideanSpace ℂ (Fin n) => v i) r0
    simp only at this
    rw [lift_ind] at this ⊢; rw [lift_ind]
    by_cases iH : i ∈ giant A
    · rw [ite_eq_left iH, ite_eq_left (mem_compl.2 (H1.1 iH).1)]
    · rw [ite_eq_right iH]
      split_ifs with k
      · rwa [ite_eq_left (Finset.mem_sdiff.2 ⟨k, iH⟩)] at this
      · rfl
  -- the part of x on O is determined by y
  have yK : lift (ind Oᶜ) y = y := ind_idem x
  have Ny : lift (ind Oᶜ*Nᴴ) y = u := by
    rw [(c.rest (v := x) fun i i1 i2 => absurd (mem_compl.2 i2) i1).2, lift_mul, Nx, hu]
  have ex : x = y-lift (ind Oᶜ*N*outer O d (z n) A)ᴴ y := by
    have e : lift Nᴴ (y-lift (ind Oᶜ*N*outer O d (z n) A)ᴴ y) = u := (c.ext yK).trans Ny
    have back (v : EuclideanSpace ℂ (Fin n)) : lift Xᴴ (lift Nᴴ v) = v := by
      rw [← lift_mul, ← conjTranspose_mul, inv, conjTranspose_one]
      exact WithLp.ofLp_injective _ (by simp [lift])
    rw [← back (y-_), e]
  have nx : ‖x‖^2 = ‖y‖^2+‖lift (ind Oᶜ*N*outer O d (z n) A)ᴴ y‖^2 := by
    conv_lhs => rw [ex]
    exact (c.ext_norm yK).1
  rw [nx, gτ, add_mul, one_mul, add_sub_add_left_eq_sub]
  set q := lift (ind Oᶜ*N*outer O d (z n) A)ᴴ y
  by_cases le : ‖u‖ ≤ (n:ℝ)^(-(ε/4))*‖y‖
  · exact (e1 y yK (by rwa [Ny])).trans (le_add_of_nonneg_right (by positivity))
  · -- the bound for the norm of the extension
    have y1 : ‖y‖^2 ≤ (n:ℝ)^(ε/2)*‖u‖^2 := by
      have := (not_le.1 le).le
      rw [rpow_neg n0.le, inv_mul_le_iff₀ (by positivity)] at this
      refine (pow_le_pow_left₀ (norm_nonneg _) this 2).trans_eq ?_
      rw [mul_pow, ← rpow_mul_natCast n0.le]; congr 2; push_cast; ring
    have half : (n:ℝ)^ε = (n:ℝ)^(ε/2)*(n:ℝ)^(ε/2) := by rw [← rpow_add n0]; congr 1; ring
    have q1 : ‖q‖^2 ≤ (n:ℝ)^ε*‖u‖^2 := by
      rw [rpow_neg n0.le, ← div_eq_mul_inv, div_le_one (by positivity)] at l1
      calc _ ≤ (C*log n*(C*log n)*‖y‖)^2 := by gcongr; exact c.part_norm y
        _ = C^4*log n^4*‖y‖^2 := by ring
        _ ≤ (n:ℝ)^(ε/2)*((n:ℝ)^(ε/2)*‖u‖^2) := by gcongr
        _ = _ := by rw [half]; ring
    have q2 : p/(1-p)*‖y‖^2 ≤ (n:ℝ)^ε*‖u‖^2 := by
      rw [rpow_neg n0.le, ← div_eq_mul_inv, div_le_one (by positivity), pow_zero, mul_one] at l2
      calc _ ≤ (n:ℝ)^(ε/2)*((n:ℝ)^(ε/2)*‖u‖^2) := by gcongr
        _ = _ := by rw [half]; ring
    have : 0 ≤ ε*‖y‖^2 := by positivity
    have : 0 ≤ p/(1-p)*‖y‖^2 := by positivity
    rw [abs_le]; constructor <;> linarith [sq_nonneg ‖q‖]

/-- **The rows of the inverse on the giant component H.** For all vectors u supported on H at once, ‖X*u‖² is g+o(1) times the
squared norm of the part of X*u on H, up to an error n^ε‖u‖². -/
theorem inverse_giant (hε : 0 < ε) : ∀ᶠ x in sparse d, ∀ X, shifted d (z x.1) x.2*X = 1 → ∀ u, lift (ind (giant x.2)) u = u →
    |‖lift Xᴴ u‖^2-1/(1-p)*‖lift (ind (giant x.2)) (lift Xᴴ u)‖^2| ≤
      ε*‖lift (ind (giant x.2)) (lift Xᴴ u)‖^2+(x.1:ℝ)^ε*‖u‖^2 := by
  filter_upwards [inverse_extension hd h hα hz hε] with x ⟨O, w, sub, hx⟩ X inv u hu
  have e : ind Oᶜ*ind (giant x.2) = ind (giant x.2) := by
    ext i j; rw [ind_mul_apply]
    split_ifs with i1
    · rfl
    · have : i ∉ giant x.2 := fun k => i1 (sub.2 k)
      simp [ind, diagonal_apply, this]
  have uO : lift (ind Oᶜ) u = u := by rw [← hu, ← lift_mul, e]
  obtain ⟨a, b⟩ := hx X inv u uO
  rwa [b hu] at a

end SparseEdge.Giant
