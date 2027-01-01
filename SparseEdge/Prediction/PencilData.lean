module

public import SparseEdge.Prediction.Interface
public import SparseEdge.Limit.Data

@[expose] public section


/-! # Families with the data of a Ginibre pencil

The matrices D(w) have the data of a Ginibre pencil with the parameters (c, z, T, p), up to the error η, if for
J_w = D(w)⁻¹

    T² Tr J_w J_{w'}* = T + p - z̄w - z w̄' + O(η),   T⁴ Tr J J* J J* = c + O(η),   (T‖J_w‖)² ≤ T^(-ε)

(`PencilData`). `Fits` adds bounds of the parameters and the compatibility with conjugation for real noise. The Ginibre
pencils of size m, |m - T²/c| ≤ 1, have these data with an error of order 1/T (`model_points`). After division by c^(1/4)
the point w becomes the point (z̄w - p/2)/√c of the canonical pencil (`recenter`), for which c = z = 1 and p = 0. The
canonical pencils also satisfy the assumptions of `Pencil.Admissible` with some room (`slope_room`). -/
open MeasureTheory Filter Topology Matrix
open scoped ContDiff ComplexConjugate
noncomputable section
namespace SparseEdge.Prediction
open Pencil Ginibre Resolvent
open MicroLaw (Noise complexNoise realNoise)
open MicroLaw.Closing (symmetry)

/-- The point of the canonical pencil for the point w of a pencil with the parameters (c, z, p). -/
def recenter (c : ℝ) (z : ℂ) (p : ℝ) (w : ℂ) : ℂ := (conj z*w-(p/2 : ℝ))/(√c : ℝ)

lemma recenter_conj {z : ℂ} (hz : conj z = z) (c p : ℝ) (w : ℂ) :
    recenter c z p (conj w) = conj (recenter c z p w) := by
  simp only [recenter, map_div₀, map_sub, map_mul, hz, Complex.conj_ofReal]

/-- Two points which come from two values of p. -/
lemma recenter_sub {c : ℝ} (hc : 0 < c) (z : ℂ) (p p' : ℝ) (w : ℂ) :
    ‖recenter c z p w-recenter c z p' w‖ = |p-p'|/(2*√c) := by
  have : recenter c z p w-recenter c z p' w = ((-((p-p')/(2*√c)) : ℝ) : ℂ) := by
    rw [recenter, recenter, ← sub_div]; push_cast; field_simp; ring
  rw [this, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_div, abs_of_pos (by positivity : 0 < 2*√c)]

lemma recenter_norm {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : ‖z‖ = 1) {p M : ℝ} (hp : |p| ≤ M) {w : ℂ} (hw : ‖w‖ ≤ M) :
    ‖recenter c z p w‖ ≤ 2*M/√c := by
  rw [recenter, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  gcongr
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, RCLike.norm_conj, hz, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two]
  linarith [abs_nonneg p]

/-- The matrices D(w), w ∈ A, have the data of a Ginibre pencil with the parameters (c, z, T, p), up to the error η. -/
structure PencilData {n : Type} [Fintype n] [DecidableEq n] (A : Set ℂ) (T ε c p η : ℝ) (z : ℂ) (D : ℂ → Matrix n n ℂ) :
    Prop where
  unit : ∀ w ∈ A, IsUnit (D w).det
  small : ∀ w ∈ A, (T*opNorm (D w)⁻¹)^2 ≤ T^(-ε)
  gram : ∀ w ∈ A, ∀ w' ∈ A, ‖gramT T D w w'-(T+p-conj z*w-z*conj w')‖ ≤ η
  quart : ∀ w₁ ∈ A, ∀ w₂ ∈ A, ∀ w₃ ∈ A, ∀ w₄ ∈ A, ‖quartT T D w₁ w₂ w₃ w₄-c‖ ≤ η

/-- The assumptions on a family D at the points w: it has the data of a Ginibre pencil at a time T ≥ K up to the error η,
the parameters are bounded by r, and for real noise it is compatible with conjugation. -/
structure Fits {I : Type} (N : Noise) (c ε₀ r K η : ℝ) {n : ℕ} (A : Set ℂ) (D : ℂ → Matrix (Fin n) (Fin n) ℂ) (w : I → ℂ)
    (z : ℂ) (T p : ℝ) : Prop where
  large : K ≤ T
  unit : ‖z‖ = 1
  radius : |p| ≤ r
  bound : ∀ q, ‖w q‖ ≤ r
  mem : ∀ q, w q ∈ A
  real : N = realNoise → conj z = z ∧ ∀ q, conj (w q) ∈ A ∧ D (conj (w q)) = (D (w q)).map conj
  data : PencilData A T ε₀ c p η z D

lemma symmetry_real {v : ℂ} (h : symmetry v = realNoise) : v.im = 0 := by
  by_contra e
  rw [symmetry, ite_eq_right e] at h
  exact absurd (congrArg Noise.c h) (by decide)

/-- The size of the canonical pencil for a family at the time T. -/
def fitSize (c T : ℝ) : ℕ := ⌈(T/√c)^2⌉₊

/-- The size ⌈x²⌉ has a root between x and x². -/
lemma size_fits {x : ℝ} (hx : 2 ≤ x) : x ≤ √(⌈x^2⌉₊:ℝ) ∧ √(⌈x^2⌉₊:ℝ) ≤ x^2 := by
  refine ⟨Real.le_sqrt_of_sq_le (Nat.le_ceil _), Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩⟩
  have := Nat.ceil_lt_add_one (sq_nonneg x)
  nlinarith [mul_self_nonneg (x^2-2), mul_le_mul hx hx (by norm_num) (by linarith)]

/-! ### Ginibre pencils -/

/-- **The Ginibre pencils satisfy the assumption** with an error C/T. -/
theorem model_points {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r) : ∃ C K : ℝ, 1 ≤ C ∧ 1 ≤ K ∧ ∀ (m : ℕ) (T p : ℝ) (z : ℂ),
    K ≤ T → |(m:ℝ)-T^2/c| ≤ 1 → ‖z‖ = 1 → |p| ≤ r →
      PencilData (Metric.closedBall 0 r) T (1/2) c p (C/T) z (slopeLevels z T p m fun w => w) := by
  obtain ⟨C, T₀, C1, T1, data⟩ := slope_data (ι := Fin 4) hc hr
  obtain ⟨T₁, -, adm⟩ := slope_admissible (ι := Unit) hc hr (show (1/2:ℝ) < 1 by norm_num)
  refine ⟨C*(1+r), max (max T₀ T₁) ((2*r)^2), by nlinarith, T1.trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun m T p z hT size hz hp => ?_⟩
  simp only [max_le_iff] at hT
  obtain ⟨⟨t0, t1⟩, t2⟩ := hT
  have T1 : 1 ≤ T := T1.trans t0
  have root : 2*r ≤ √T := Real.le_sqrt_of_sq_le t2
  have rT : √T ≤ T := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have param : Param c T p m z := ⟨size, by linarith, hz⟩
  have grow : C*(1+|p|)/T ≤ C*(1+r)/T := by gcongr
  have A (w : ℂ) (hw : w ∈ Metric.closedBall (0:ℂ) r) := adm m T p z (fun _ => w) t1 param (by linarith) fun _ =>
    mem_closedBall_zero_iff.1 hw
  have D (w : Fin 4 → ℂ) (hw : ∀ i, w i ∈ Metric.closedBall (0:ℂ) r) := data m T p z w t0 param fun i =>
    mem_closedBall_zero_iff.1 (hw i)
  refine ⟨fun w hw => (A w hw).unit (), fun w hw => (A w hw).small (), fun w hw w' hw' => ?_,
    fun w₁ h₁ w₂ h₂ w₃ h₃ w₄ h₄ => ?_⟩
  · exact ((D ![w, w', w, w] (by intro i; fin_cases i <;> assumption)).1 0 1).trans grow
  · exact ((D ![w₁, w₂, w₃, w₄] (by intro i; fin_cases i <;> assumption)).2 0 1 2 3).trans grow

/-- The assumptions of `Pencil.Admissible` with some room. -/
structure Room {I n : Type} [Fintype n] [DecidableEq n] (T ε : ℝ) (Δ : I → Matrix n n ℂ) : Prop where
  unit : ∀ q, IsUnit (Δ q).det
  small : ∀ q, (T*opNorm (Δ q)⁻¹)^2 ≤ T^(-ε)/4
  gram : ∀ q q', ‖gramT T Δ q q'-T‖ ≤ √T/4

/-- The data of the Ginibre pencils at a large time T for the sizes near T². -/
theorem slope_room {I : Type} [Fintype I] [DecidableEq I] {r : ℝ} (hr : 0 ≤ r) : ∃ D K : ℝ, 1 ≤ D ∧ 1 ≤ K ∧ ∀ (m : ℕ) (T : ℝ)
    (w : I → ℂ), K ≤ T → |(m:ℝ)-T^2| ≤ 1 → (∀ q, ‖w q‖ ≤ r) →
      (∀ q q', ‖gramT T (slopeLevels 1 T 0 m w) q q'-(T-w q-conj (w q'))‖ ≤ D/T) ∧
      (∀ q₁ q₂ q₃ q₄, ‖quartT T (slopeLevels 1 T 0 m w) q₁ q₂ q₃ q₄-1‖ ≤ D/T) ∧
      (∀ q q', ‖gramT T (slopeLevels 1 T 0 m w) q q'-T‖ ≤ D+2*r) ∧
      ∀ ε, ε ≤ 3/4 → Room T ε (slopeLevels 1 T 0 m w) := by
  obtain ⟨D, T₀, D1, -, data⟩ := slope_data (ι := I) one_pos hr
  obtain ⟨T₁, -, adm⟩ := slope_admissible (ι := I) one_pos hr (show (7/8:ℝ) < 1 by norm_num)
  refine ⟨D, max (max T₀ T₁) (max (4^8) ((4*(D+2*r))^2)), D1,
    le_trans (by norm_num) ((le_max_left ((4:ℝ)^8) _).trans (le_max_right _ _)), fun m T w big size hw => ?_⟩
  simp only [max_le_iff] at big
  obtain ⟨⟨t0, t1⟩, t2, t3⟩ := big
  have T1 : 1 ≤ T := le_trans (by norm_num) t2
  have T0 : 0 < T := by linarith
  have param : Param 1 T 0 m 1 := ⟨by simpa using size, by simp; positivity, norm_one⟩
  obtain ⟨g, u⟩ := data m _ 0 1 w t0 param hw
  have A := adm m _ 0 1 w t1 param (by simp; positivity) hw
  simp only [abs_zero, add_zero, mul_one, map_one, one_mul, Complex.ofReal_zero, Complex.ofReal_one] at g u
  have near (q q') : ‖gramT T (slopeLevels 1 T 0 m w) q q'-T‖ ≤ D+2*r := by
    rw [show gramT T (slopeLevels 1 T 0 m w) q q'-T = (gramT T (slopeLevels 1 T 0 m w) q q'-(T-w q-conj (w q')))
      -w q-conj (w q') by ring]
    have := norm_sub_le_of_le (norm_sub_le_of_le ((g q q').trans (div_le_self (by linarith) T1)) (hw q))
      ((RCLike.norm_conj (w q')).trans_le (hw q'))
    linarith
  refine ⟨g, u, near, fun ε hε => ?_⟩
  have four : 4 ≤ T^(1/8:ℝ) := by
    have e : ((4:ℝ)^8)^(1/8:ℝ) = 4 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    exact e.symm.le.trans (Real.rpow_le_rpow (by norm_num) t2 (by norm_num))
  refine ⟨A.unit, fun q => (A.small q).trans ?_, fun q q' => (near q q').trans ?_⟩
  · have : T^(1/8:ℝ)*T^(-(7/8):ℝ) ≤ T^(-ε) := by
      rw [← Real.rpow_add T0]; exact Real.rpow_le_rpow_of_exponent_le T1 (by linarith)
    have := mul_le_mul_of_nonneg_right four (show 0 ≤ T^(-(7/8):ℝ) by positivity)
    linarith
  · have := Real.le_sqrt_of_sq_le t3
    linarith

end SparseEdge.Prediction
