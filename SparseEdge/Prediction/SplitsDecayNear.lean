module

public import SparseEdge.Prediction.SplitsDecayLaw
public import SparseEdge.Prediction.MixedGaussian

@[expose] public section


/-! # Copies at finite distances

Qualitative forms of the two comparisons of Gaussian copies. The canonical means of two large sizes are close at close
points and for close distances √m(1-C_ij) (`ginibre_near`). A family with the data of a Ginibre pencil at a large time
T has nearly the canonical means at the size ⌈T²/c⌉ for the same correlations (`data_near`). A sequence of copy families is
`Canonical` if it consists of Ginibre pencils of growing sizes with convergent points and distances. For two such sequences
with the same limits the means at times with a common finite limit have the same limit (`canonical_similar`). -/
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section
namespace SparseEdge.Prediction
open MicroLaw Pencil

variable {N : Noise} {ι I : Type} [Fintype ι] [Fintype I] {κ : I → ℝ}

/-! ### Two comparisons -/

/-- The family consists of the Ginibre pencils of one size at the points w. -/
structure IsGinibre (P : CopyFamily N I) (κ : I → ℝ) (w : I → ℂ) : Prop where
  width : P.κ = κ
  time : P.T = √(P.size:ℝ)
  levels : P.Δ = Ginibre.slopeLevels 1 √(P.size:ℝ) 0 P.size w
  zero : P.C 0 = 1

omit [Fintype I] in
lemma IsGinibre.mean_eq {P : CopyFamily N I} {w : I → ℂ} (L : IsGinibre P κ w) (h : ι → ι → ℝ≥0∞) (F : (ι × I → ℝ) → ℝ)
    (pos : 0 < P.size) : P.mean h F = canonicalMixed N κ F P.size (splitCoef P.C h) w := by
  rw [canonicalMixed_eq N κ F pos, CopyFamily.mean, L.width, L.time, L.levels]

/-- The times x and y give small distances √m(1-C) in two families, which differ by at most b. -/
structure Close (P Q : CopyFamily N I) (b : ℝ) (x y : ℝ≥0∞) : Prop where
  left : √(P.size:ℝ)*(1-P.C x) ≤ √√(P.size:ℝ)/8-1
  right : √(Q.size:ℝ)*(1-Q.C y) ≤ √√(Q.size:ℝ)/8-1
  near : |√(P.size:ℝ)*(1-P.C x)-√(Q.size:ℝ)*(1-Q.C y)| ≤ b

/-- **Ginibre pencils of two sizes** have nearly the same means at close points and distances. -/
theorem ginibre_near (hN : N = complexNoise ∨ N = realNoise) (hκ : ∀ q, 0 < κ q) {F : (ι × I → ℝ) → ℝ}
    (hF : ContDiff ℝ ∞ F ∧ HasCompactSupport F) {r : ℝ} (hr : 0 ≤ r) {ε : ℝ} (hε : 0 < ε) : ∃ b > 0, ∃ S : ℕ, 0 < S ∧
      ∀ (P Q : CopyFamily N I) (w w' : I → ℂ) (h h' : ι → ι → ℝ≥0∞), IsGinibre P κ w → IsGinibre Q κ w' →
      S ≤ P.size → S ≤ Q.size → SplitTimes h → SplitTimes h' → (∀ q, ‖w q‖ ≤ r) → (∀ q, ‖w' q‖ ≤ r) →
      (∀ q, ‖w q-w' q‖ ≤ b) → (∀ i j, Close P Q b (h i j) (h' i j)) → |P.mean h F-Q.mean h' F| ≤ ε := by
  classical
  obtain ⟨C, δ, S, C0, d0, main⟩ := mixed_canonical_close hN hκ hF.1 hF.2 hr
  have small := ((tendsto_rpow_neg_atTop d0).comp tendsto_natCast_atTop_atTop).const_mul C
  rw [mul_zero] at small
  obtain ⟨L, hL⟩ := eventually_atTop.1 (small.eventually_le_const (half_pos hε))
  let b := min 1 (ε/(2*(C+1)))
  have b0 : 0 < b := by positivity
  have b1 : b ≤ 1 := min_le_left _ _
  have cb : C*b ≤ ε/2 := by
    refine (mul_le_mul (by linarith : C ≤ C+1) (min_le_right _ _) b0.le (by positivity)).trans_eq ?_
    field_simp
  have key (P Q : CopyFamily N I) (w w' : I → ℂ) (h h' : ι → ι → ℝ≥0∞) (gP : IsGinibre P κ w) (gQ : IsGinibre Q κ w')
      (hP : max (max S L) 1 ≤ P.size) (le : P.size ≤ Q.size) (H : SplitTimes h) (H' : SplitTimes h') (hw : ∀ q, ‖w q‖ ≤ r)
      (hw' : ∀ q, ‖w' q‖ ≤ r) (dw : ∀ q, ‖w q-w' q‖ ≤ b) (cl : ∀ i j, Close P Q b (h i j) (h' i j)) :
      |P.mean h F-Q.mean h' F| ≤ ε := by
    simp only [max_le_iff] at hP
    have c (i j) := rowCorr_split H P.anti P.top i j
    have c' (i j) := rowCorr_split H' Q.anti Q.top i j
    rw [gP.mean_eq _ _ (by omega), gQ.mean_eq _ _ (by omega)]
    refine (main _ _ _ _ _ _ b w w' hP.1.1 le (fun i => by rw [c, H.self, gP.zero]) (fun i => by rw [c', H'.self, gQ.zero])
      b0.le hw hw' (fun i j => by rw [c]; linarith [(cl i j).left]) (fun i j => ?_)
      (fun i j => by rw [c, c']; exact (cl i j).near) dw).trans ?_
    · rw [c']; linarith [(abs_le.1 (cl i j).near).1, (cl i j).left]
    · have := hL _ hP.1.2
      simp only [Function.comp_apply] at this
      rw [mul_add]; linarith
  refine ⟨b, b0, max (max S L) 1, by positivity, fun P Q w w' h h' gP gQ hP hQ H H' hw hw' dw cl => ?_⟩
  rcases le_total P.size Q.size with le | le
  · exact key P Q w w' h h' gP gQ hP le H H' hw hw' dw cl
  · rw [abs_sub_comm]
    exact key Q P w' w h' h gQ gP hQ le H' H hw' hw (fun q => by rw [norm_sub_rev]; exact dw q)
      fun i j => ⟨(cl i j).right, (cl i j).left, by rw [abs_sub_comm]; exact (cl i j).near⟩

/-- **Families with the data of a Ginibre pencil** have nearly the canonical means, for the same rows. -/
theorem data_near (hN : N = complexNoise ∨ N = realNoise) (hκ : ∀ q, 0 < κ q) {F : (ι × I → ℝ) → ℝ}
    (hF : ContDiff ℝ ∞ F ∧ HasCompactSupport F) {c ε₀ r : ℝ} (hc : 0 < c) (hε₀ : 0 < ε₀) (hr : 0 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : ℝ, ∃ η > 0, ∀ (K : Type) [Fintype K] (n : ℕ) (A : Set ℂ) (D : ℂ → Matrix (Fin n) (Fin n) ℂ) (w : I → ℂ) (z : ℂ)
      (T p : ℝ) (a : ι → K → ℝ), Fits N c ε₀ r S η A D w z T p → (∀ i, rowCorr a i i = 1) →
      (∀ i j, T/√c*(1-rowCorr a i j) ≤ √(T/√c)/16) →
      |mixedMean N κ F T a (fun q => D (w q))-
        canonicalMixed N (fun q => κ q/√√c) F (fitSize c T) a fun q => recenter c z p (w q)| ≤ ε := by
  classical
  obtain ⟨C, δ, S, C0, d0, main⟩ := mixed_gaussian_close hN hκ hF.1 hF.2 hc hε₀ hr
  have s0 := Real.sqrt_pos.2 hc
  have small := (tendsto_rpow_neg_atTop d0).const_mul C
  rw [mul_zero] at small
  let η := min 1 (ε/(2*(C+1)))
  have η0 : 0 < η := by positivity
  have cη : C*η ≤ ε/2 := by
    refine (mul_le_mul (by linarith : C ≤ C+1) (min_le_right _ _) η0.le (by positivity)).trans_eq ?_
    field_simp
  obtain ⟨L, hL⟩ := eventually_atTop.1 ((small.eventually_le_const (half_pos hε)).and
    ((tendsto_id.atTop_div_const s0).eventually_ge_atTop (max 2 (1/η))))
  refine ⟨max S L, η, η0, fun K _ n A D w z T p a f h1 near => ?_⟩
  obtain ⟨hS, hL'⟩ := max_le_iff.1 f.large
  obtain ⟨u, v⟩ := hL T hL'
  obtain ⟨v2, v⟩ := max_le_iff.1 v
  simp only [id] at v v2
  have fits := size_fits v2
  set x := T/√c
  have x0 : 0 < x := by linarith
  refine (main K K n (fitSize c T) A D w z a a T p η hS f.unit f.radius f.bound η0.le (min_le_left _ _) h1 h1 f.mem f.real
    f.data fits.1 fits.2 near fun i j => ?_).trans (by rw [mul_add]; linarith)
  -- √m - x is of order 1/x
  have g0 : 0 ≤ 1-rowCorr a i j := sub_nonneg.2 (abs_le.1 (rowCorr_abs h1 i j)).2
  have up : √(fitSize c T:ℝ) ≤ x+1/x := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ((Nat.ceil_lt_add_one (sq_nonneg x)).le).trans ?_⟩
    have : (x+1/x)^2 = x^2+2+(1/x)^2 := by field_simp; ring
    rw [this]; nlinarith [sq_nonneg (1/x)]
  have r1 : √x ≤ x := Real.sqrt_le_iff.2 ⟨x0.le, by nlinarith⟩
  have g1 : 1-rowCorr a i j ≤ 1 := by
    have := (near i j).trans (show √x/16 ≤ x*1 by linarith)
    exact le_of_mul_le_mul_left this x0
  have x1 : 1/x ≤ η := (one_div_le x0 η0).2 v
  have lo : x ≤ √(fitSize c T:ℝ) := fits.1
  rw [abs_sub_comm, ← sub_mul, abs_of_nonneg (mul_nonneg (sub_nonneg.2 lo) g0)]
  exact (mul_le_mul (sub_le_iff_le_add'.2 up) g1 g0 (by positivity)).trans (by linarith)

/-! ### Sequences of Ginibre pencils -/

/-- Ginibre pencils of sizes m_n → ∞ at the points W_n → w, with the correlations C_n such that √m_n(1-C_n(t)) → λt. -/
structure Canonical (P : ℕ → CopyFamily N I) (κ : I → ℝ) (w : I → ℂ) (lam : ℝ) : Prop where
  size : Tendsto (fun n => (P n).size) atTop atTop
  points : ∃ W : ℕ → I → ℂ, Tendsto W atTop (𝓝 w) ∧ ∀ᶠ n in atTop, IsGinibre (P n) κ (W n)
  dist : ∀ (t : ℕ → ℝ≥0∞) (s : ℝ≥0∞), s ≠ ⊤ → Tendsto t atTop (𝓝 s) →
    Tendsto (fun n => √((P n).size:ℝ)*(1-(P n).C (t n))) atTop (𝓝 (lam*s.toReal))

/-- The means of the two sequences of families agree at times with a common finite limit. -/
def Similar (P Q : ℕ → CopyFamily N I) : Prop :=
  ∀ (ι : Type) [Fintype ι] (h h' : ℕ → ι → ι → ℝ≥0∞) (τ : ι → ι → ℝ≥0∞), (∀ᶠ n in atTop, SplitTimes (h n)) →
    (∀ᶠ n in atTop, SplitTimes (h' n)) → Tendsto h atTop (𝓝 τ) → Tendsto h' atTop (𝓝 τ) → (∀ i j, τ i j ≠ ⊤) →
    ∀ F : (ι × I → ℝ) → ℝ, ContDiff ℝ ∞ F ∧ HasCompactSupport F →
      Tendsto (fun n => (P n).mean (h n) F-(Q n).mean (h' n) F) atTop (𝓝 0)

lemma Similar.symm {P Q : ℕ → CopyFamily N I} (S : Similar P Q) : Similar Q P := fun ι _ h h' τ H H' t t' f F hF => by
  simpa using (S ι h' h τ H' H t' t f F hF).neg

lemma Similar.trans {P Q R : ℕ → CopyFamily N I} (S : Similar P Q) (S' : Similar Q R) : Similar P R :=
  fun ι _ h h' τ H H' t t' f F hF => by
    simpa using (S ι h h' τ H H' t t' f F hF).add (S' ι h' h' τ H' H' t' t' f F hF)

lemma root_large {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) (x : ℝ) : ∀ᶠ n in atTop, x ≤ √√(m n:ℝ)/8 :=
  ((Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hm))).atTop_div_const
    (by norm_num)).eventually_ge_atTop x

/-- Two points or distances which are close to the same number. -/
lemma close_pair {x y a b : ℝ} (hx : |x-a| < b/2) (hy : |y-a| < b/2) : |x-y| ≤ b := by
  have := abs_sub_le x a y
  rw [abs_sub_comm a y] at this; linarith

omit [Fintype I] in
/-- Convergent times are close in two sequences with the same limits. -/
lemma Canonical.close {P Q : ℕ → CopyFamily N I} {w : I → ℂ} {lam : ℝ} (L : Canonical P κ w lam) (L' : Canonical Q κ w lam)
    {t t' : ℕ → ℝ≥0∞} {s : ℝ≥0∞} (hs : s ≠ ⊤) (ht : Tendsto t atTop (𝓝 s)) (ht' : Tendsto t' atTop (𝓝 s)) {b : ℝ} (b0 : 0 < b) :
    ∀ᶠ n in atTop, Close (P n) (Q n) b (t n) (t' n) := by
  have d := L.dist _ _ hs ht
  have d' := L'.dist _ _ hs ht'
  filter_upwards [Metric.tendsto_nhds.1 d _ (half_pos b0), Metric.tendsto_nhds.1 d' _ (half_pos b0),
    d.eventually_le_const (lt_add_one _), d'.eventually_le_const (lt_add_one _), root_large L.size (lam*s.toReal+1+1),
    root_large L'.size (lam*s.toReal+1+1)] with n a a' u u' g g'
  exact ⟨by linarith, by linarith, close_pair a a'⟩

/-- **Two sequences of Ginibre pencils** with the same limits of the points and distances. -/
theorem canonical_similar (hN : N = complexNoise ∨ N = realNoise) (hκ : ∀ q, 0 < κ q) {P Q : ℕ → CopyFamily N I}
    {w : I → ℂ} {lam : ℝ} (L : Canonical P κ w lam) (L' : Canonical Q κ w lam) : Similar P Q := by
  intro ι _ h h' τ H H' t t' fin F hF
  obtain ⟨W, hW, gP⟩ := L.points
  obtain ⟨W', hW', gQ⟩ := L'.points
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨b, b0, S, S0, main⟩ := ginibre_near hN hκ hF (by positivity : 0 ≤ ‖w‖+1) (half_pos hε)
  have pts {W : ℕ → I → ℂ} (hW : Tendsto W atTop (𝓝 w)) : ∀ᶠ n in atTop, ‖W n-w‖ < b/2 ∧ ‖W n‖ ≤ ‖w‖+1 :=
    ((Metric.tendsto_nhds.1 hW (b/2) (half_pos b0)).mono fun n hn => by rwa [dist_eq_norm] at hn).and
      (hW.norm.eventually_le_const (lt_add_one _))
  have cl : ∀ᶠ n in atTop, ∀ i j, Close (P n) (Q n) b (h n i j) (h' n i j) :=
    eventually_all.2 fun i => eventually_all.2 fun j => L.close L' (fin i j) (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t i) j)
      (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t' i) j) b0
  filter_upwards [H, H', pts hW, pts hW', cl, L.size.eventually_ge_atTop S, L'.size.eventually_ge_atTop S, gP, gQ]
    with n H H' p p' cl s s' gP gQ
  rw [dist_zero_right, Real.norm_eq_abs]
  refine (main _ _ (W n) (W' n) _ _ gP gQ s s' H H' (fun q => (norm_le_pi_norm _ q).trans p.2)
    (fun q => (norm_le_pi_norm _ q).trans p'.2) (fun q => ?_) cl).trans_lt (half_lt_self hε)
  have a := norm_le_pi_norm (W n-W' n) q
  have e := norm_sub_le (W n-w) (W' n-w)
  rw [sub_sub_sub_cancel_right] at e
  exact a.trans (by linarith [p.1, p'.1])

end SparseEdge.Prediction
