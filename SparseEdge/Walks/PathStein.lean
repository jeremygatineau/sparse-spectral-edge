module

public import SparseEdge.Walks.PathAuxiliary
public import SparseEdge.Walks.PathCombinationSite
public import SparseEdge.Rate.Entrance

@[expose] public section


/-! # Mixed Stein identity for the path and walk statistics of the retained graph -/
noncomputable section
open MeasureTheory Filter Finset Real
open scoped NNReal
namespace SparseEdge.MicroLaw.Closing
open Walks.PathPolynomial
open Drift Signed Balance Green Green.Micro Replace.Direction
open Balance.Site.Data (degree_cap)
variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ]


def pathSample (d : ℝ) (T : ℕ → ℝ) (z : Γ → ℕ → ℂ) (n : ℕ) (x : ℝ) (A : Sample n) :
    Pt (Idx Γ) := ((sampleAt d T scale z n A).1, poly d x (tilt d (T n) n) A)


def combinationSample {ι : Type*} [Fintype ι] (d : ℝ) (T : ℕ → ℝ) (z : Γ → ℕ → ℂ)
    (n : ℕ) (t : ι → Term) (a x : ι → ℝ) (A : Sample n) : Pt (Idx Γ) :=
  ((sampleAt d T scale z n A).1, combined d (tilt d (T n) n) n t a x A)

omit [Fintype Γ] [DecidableEq Γ] in
lemma singleton_sample (d : ℝ) (T : ℕ → ℝ) (z : Γ → ℕ → ℂ) (n : ℕ) (t : Term) (x : ℝ) :
    combinationSample d T z n (fun _ : Unit => t) (fun _ => 1) (fun _ => x) =
    fun A => ((sampleAt d T scale z n A).1, t.value d x (tilt d (T n) n) n A) := by
  funext A; simp [combinationSample,combined]

lemma singleton_coefficient (d : ℝ) (t : Term) (x : ℝ) :
    coefficient d (fun _ : Unit => t) (fun _ => 1) (fun _ => x) = t.sigma d x := by
  simp [coefficient]

/-- A single site carries the whole combination through the refined identity. -/
theorem combination_balance_at {ι : Type*} [Fintype ι] (terms : ι → Term) (weights : ι → ℝ)
    {θ ζ : ℝ} (ζ0 : 0 < ζ) (ζθ : 18*ζ ≤ θ) (θ8 : θ ≤ 1/8) {e D : ℕ → ℝ}
    (he : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(65*ζ-θ) ≤ e n) (hD : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(13*ζ) ≤ D n)
    {d : ℝ≥0} (hd : 1 < (d:ℝ)) {z : Γ → ℕ → ℂ} {o : Γ → ℕ → ℝ} {O : ℝ}
    (ho : ∀ r n, |o r n| ≤ O) (rad : ∀ᶠ n : ℕ in atTop, ∀ r, ‖z r n‖^2 = 1+o r n/√n) :
    ∀ᶠ n in atTop, ∀ x : ι → ℝ, (∀ i, |x i| ≤ 1) → ∃ Om,
      Identity (tiltedLaw d (power θ) n) (combinationSample d (power θ) z n terms weights x) wd
        (fun α => o α.1 n) (fun _ => True) (power θ n) (d/(d-1)) (1/(d-1)) (coefficient d terms weights x) (e n) (D n) Om := by
  obtain ⟨k,hk⟩ : ∃ k, ∀ i, (terms i).length ≤ k :=
    ⟨univ.sup (fun i => (terms i).length),fun i => le_sup (f := fun i => (terms i).length) (mem_univ i)⟩
  let q (n : ℕ) := (((k:ℝ)+1)*((steps n:ℝ)^2+(1+d))^(2*k+2))^4
  have hq : Subpower q := ((sp_const _).mul (((sp_steps.pow 2).add (sp_const _)).pow _)).pow 4
  obtain ⟨f, hf, inputs⟩ := Site.eventually_inputs (Γ := Γ) hd
  obtain ⟨K, K1, cert⟩ := meanCertificate (Idx Γ)
  let I : ℝ := Fintype.card (Idx Γ)
  -- one slack for all losses
  have room := ((sp_const (10^6*(d+d/(d-1)+I)+|O|+1+K)).add
    ((((sp_steps.pow 2).add (sp_const (2*d))).pow 2).add (hf.pow 2))).eventually_le
      ζ0
  apply ev_succ
  have sub := tendsto_add_atTop_nat 1
  filter_upwards [inputs, sub.eventually room, sub.eventually (degree_cap d 16), sub.eventually rad,
    sub.eventually (hq.eventually_le ζ0),
    sub.eventually ((sp_const (100*(1+budget d))).eventually_le ζ0),
    sub.eventually ((sp_const (Fintype.card ι:ℝ)).eventually_le ζ0),
    sub.eventually ((sp_const (∑ i, |weights i|)).eventually_le ζ0),
    sub.eventually ((sp_const (∑ i, weights i^2)).eventually_le ζ0),
    sub.eventually (radial_near ho rad), sub.eventually he, sub.eventually hD]
    with n inputs room tail rad hc budget' count' weight' square' near he hD x hx
  let H (N : ℕ) {m : ℕ} (b : Sample m) := combined d (tilt d (power θ N) N) N terms weights x b
  have N1 : 1 ≤ size n := by unfold size; push_cast; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have np := size_pos n
  have time : power θ (n+1) = size n^θ := power_eq (by linarith) n.succ_pos
  have up {a b : ℝ} (h : a ≤ b) : size n^a ≤ size n^b := rpow_le_rpow_of_exponent_le N1 h
  change _+(_+f (n+1)^2) ≤ size n^ζ at room
  have G0 : 0 ≤ 10^6*((d:ℝ)+d/(d-1)+I) := by
    have : 0 ≤ (d:ℝ)/(d-1) := div_nonneg d.2 (by linarith)
    positivity
  have G1 : 1 ≤ 10^6*((d:ℝ)+d/(d-1)+I) := by
    have : 0 ≤ (d:ℝ)/(d-1) := div_nonneg d.2 (by linarith)
    have : (0:ℝ) ≤ I := Nat.cast_nonneg _
    linarith
  have l0 := sq_nonneg ((steps (n+1):ℝ)^2+2*d)
  have f0 := sq_nonneg (f (n+1))
  have O0 := abs_nonneg O
  let S : Site Γ n :=
    { d := d
      T := power θ (n+1)
      ν := size n^(-(1/4):ℝ)
      M := size n^ζ
      l := (steps (n+1):ℝ)^2
      z := fun r => z r (n+1)
      o := fun r => o r (n+1)
      stat := H (n+1)
      symm := combined_relabel d (tilt d (power θ (n+1)) (n+1)) (n+1) terms weights x
      deg := hd
      νp := by positivity
      size_eq := by scale
      room := by
        rw [time, ← rpow_mul_natCast np.le]; exact up (by push_cast; linarith)
      small := by
        rw [time, ← rpow_mul_natCast np.le, ← rpow_add np]
        exact (up (by push_cast; linarith)).trans_eq (rpow_zero _)
      slack := by linarith
      off := fun r => by linarith [ho r (n+1), le_abs_self O]
      shift := fun r => by rw [rad, offset_scale]; rfl
      tail := tail }
  let Q := ((k:ℝ)+1)*S.deg1^(2*k+2)
  have wp : Q^4 ≤ S.M := by
    change q (n+1) ≤ size n^ζ at hc
    have e : (steps (n+1):ℝ)^2+(1+d) = S.deg1 := by
      change _ = (steps (n+1):ℝ)^2+1+d
      ring
    unfold q at hc
    rw [e] at hc
    exact hc
  have D' : S.Combination k Q terms weights x :=
    { walk := ⟨le_mul_of_one_le_right (by positivity) (one_le_pow₀ S.deg1_one), le_rfl, wp⟩
      lengths := hk
      args := fun i => ⟨hx i,budget'⟩
      count := count'
      weight := weight'
      square := square'
      stat := fun _ => rfl }
  have i := inputs S.bare rfl rfl near (by change _ ≤ size n^ζ; linarith only [room,G1,O0,K1,l0,sq_nonneg (f (n+1)-1),f0])
    (fun _ _ => by change |(0:ℝ)-0| ≤ S.M^4*S.ν^2; rw [sub_self,abs_zero]; positivity)
  have m := S.M_large.1
  have b : S.Ready := Site.mean_bounds_gated i D'.step
  change 10^6 ≤ size n^ζ at m
  have vertex : S.vertex.x = fun A => ((sampleAt d (power θ) scale z (n+1) A).1, H (n+1) A) :=
    funext fun w => Prod.ext (funext fun α => by
      change matrixTest (S.Q α w) (S.ν^3) S.T (wd α) = matrixTest (tiltedQ d S.T (S.z α.1) w) (scale (n+1)) S.T (wd α)
      rw [S.Q_eq, show scale (n+1) = S.ν^3 from ite_eq_right n.succ_ne_zero]) rfl
  refine ⟨_, vertex ▸ cert (Site.all_bounds b) D'.sigma (D'.paired i b) ?_ ?_⟩
  · change size n^(65*ζ-θ) ≤ e (n+1) at he
    refine le_trans ?_ he
    change K*((size n^ζ)^4)^16/power θ (n+1) ≤ _
    have k : K ≤ size n^ζ := by linarith
    rw [time, rpow_sub np, show 65*ζ = ζ*(65:ℕ) by push_cast; ring, rpow_mul_natCast np.le]
    gcongr
    calc _ = K*(size n^ζ)^64 := by ring
      _ ≤ size n^ζ*(size n^ζ)^64 := by gcongr
      _ = _ := by ring
  · change size n^(13*ζ) ≤ D (n+1) at hD
    refine le_trans ?_ hD
    change 8*((size n^ζ)^4)^3 ≤ _
    rw [show 13*ζ = ζ*(13:ℕ) by push_cast; ring, rpow_mul_natCast np.le]
    calc _ = 8*(size n^ζ)^12 := by ring
      _ ≤ size n^ζ*(size n^ζ)^12 := by gcongr; linarith
      _ = _ := by ring

/-- The finite refined identity, with one error for all polynomial arguments. -/
theorem polynomial_balance_at {θ ζ : ℝ} (ζ0 : 0 < ζ) (ζθ : 18*ζ ≤ θ) (θ8 : θ ≤ 1/8) {e D : ℕ → ℝ}
    (he : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(65*ζ-θ) ≤ e n) (hD : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(13*ζ) ≤ D n)
    {d : ℝ≥0} (hd : 1 < (d:ℝ)) {z : Γ → ℕ → ℂ} {o : Γ → ℕ → ℝ} {O : ℝ}
    (ho : ∀ r n, |o r n| ≤ O) (rad : ∀ᶠ n : ℕ in atTop, ∀ r, ‖z r n‖^2 = 1+o r n/√n) :
    ∀ᶠ n in atTop, ∀ x : ℝ, |x| ≤ 1 → ∃ Om,
      Identity (tiltedLaw d (power θ) n) (pathSample d (power θ) z n x) wd
        (fun α => o α.1 n) prim (power θ n) (d/(d-1)) (1/(d-1)) (x/(d-x)) (e n) (D n) Om := by
  filter_upwards [combination_balance_at (fun _ : Unit => Term.polynomial) (fun _ => 1) ζ0 ζθ θ8 he hD hd ho rad]
    with n h x hx
  have r := h (fun _ => x) (fun _ => hx)
  rw [singleton_sample,singleton_coefficient] at r
  obtain ⟨Om,q⟩ := r
  exact ⟨Om,q.add,q.ten,q.crude,fun α β g M _ _ => q.cov α β g M trivial trivial⟩

end SparseEdge.MicroLaw.Closing

namespace SparseEdge.MicroLaw.Rate
open Drift Closing Walks.PathPolynomial

variable {Γ : Type} [Fintype Γ] [DecidableEq Γ]
  {d : ℝ≥0} {z : Γ → ℕ → ℂ} {o : Γ → ℕ → ℝ} {O θ ε : ℝ}
  (hd : 1 < (d:ℝ)) (ho : ∀ i n, |o i n| ≤ O)
  (rad : ∀ᶠ n : ℕ in atTop, ∀ i, ‖z i n‖^2 = 1+o i n/√n)
  (θ8 : θ ≤ 1/8) (e0 : 0 < ε) (eθ : ε ≤ θ)
include hd ho rad θ8 e0 eθ

/-- All fixed finite linear combinations. Polynomial arguments vary
independently and the error bound is uniform over the whole cube.
The test may depend on the auxiliary coordinates as well. -/
theorem combination_stein_all {ι : Type*} [Fintype ι] (terms : ι → Term) (weights : ι → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ x : ι → ℝ, (∀ i, |x i| ≤ 1) →
    Tested (tiltedLaw d (power θ) n) (combinationSample d (power θ) z n terms weights x)
      (fun α => o α.1 n+d/(d-1)*wd α) (fun _ => True) (power θ n) (1/(d-1)) (coefficient d terms weights x)
      (C*((n:ℝ)^ε/power θ n)) := by
  have t0 := e0.trans_le eθ
  have c0 : 0 < (d:ℝ)/(d-1) := div_pos (by linarith) (by linarith)
  have v0 : 0 ≤ (∑ i, |weights i|)*((d:ℝ)/(d-1)) :=
    mul_nonneg (by positivity) (div_nonneg d.2 (by linarith))
  obtain ⟨C,C0,h⟩ := identity_tests (Idx Γ) O ((d:ℝ)/(d-1)*3) _ v0
  refine ⟨2*C+1, by positivity, ?_⟩
  have he : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(65*(ε/65)-θ) ≤ (n:ℝ)^ε/power θ n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [power_eq t0.le hn, ← Real.rpow_sub (by positivity), show 65*(ε/65) = ε by ring]
  have hD : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(13*(ε/65)) ≤ (n:ℝ)^ε := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
  filter_upwards [combination_balance_at terms weights (ζ := ε/65) (by positivity) (by linarith) θ8 he hD hd ho rad,
    eventually_gt_atTop 0] with n i hn x hx
  obtain ⟨Om,q⟩ := i x hx
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have big := Real.one_le_rpow n1 e0.le
  have t := power_pos θ n
  have a : 0 ≤ (n:ℝ)^ε/power θ n := by positivity
  have a1 : (n:ℝ)^ε/power θ n ≤ 1 := by
    rw [power_eq t0.le hn, ← Real.rpow_sub (by positivity)]
    exact Real.rpow_le_one_of_one_le_of_nonpos n1 (by linarith)
  have b := coefficient_le hd terms weights hx
  have key := h q (power_one _ _) a a1 big (fun α => ho α.1 n) (fun α => by
    rw [abs_of_pos (mul_pos c0 (wd_bound α).1)]; exact mul_le_mul_of_nonneg_left (wd_bound α).2 c0.le) b
  exact fun φ M tf free α ha => (key φ M tf free α ha).trans (mul_le_mul_of_nonneg_left (by linarith) tf.nonneg)

/-- The primary-coordinate version, with the same bound. -/
theorem combination_stein {ι : Type*} [Fintype ι] (terms : ι → Term) (weights : ι → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ x : ι → ℝ, (∀ i, |x i| ≤ 1) →
    Tested (tiltedLaw d (power θ) n) (combinationSample d (power θ) z n terms weights x)
      (fun α => o α.1 n+d/(d-1)*wd α) prim (power θ n) (1/(d-1)) (coefficient d terms weights x)
      (C*((n:ℝ)^ε/power θ n)) := by
  obtain ⟨C,c,r⟩ := combination_stein_all hd ho rad θ8 e0 eθ terms weights
  refine ⟨C,c,?_⟩
  filter_upwards [r] with n h x hx φ M tφ _ α _
  exact h x hx φ M tφ (fun _ h => (h trivial).elim) α trivial

/-- All primary labels and all tame tests, uniformly on the closed unit interval. -/
theorem polynomial_stein : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, |x| ≤ 1 →
    Tested (tiltedLaw d (power θ) n) (pathSample d (power θ) z n x)
      (fun α => o α.1 n+d/(d-1)*wd α) prim (power θ n) (1/(d-1)) (x/(d-x))
      (C*((n:ℝ)^ε/power θ n)) := by
  obtain ⟨C,c,r⟩ := combination_stein hd ho rad θ8 e0 eθ (fun _ : Unit => Term.polynomial) (fun _ => 1)
  refine ⟨C,c,?_⟩
  filter_upwards [r] with n h x hx
  have s := h (fun _ => x) (fun _ => hx)
  rw [singleton_sample,singleton_coefficient] at s
  exact s

end SparseEdge.MicroLaw.Rate
