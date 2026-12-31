module

public import SparseEdge.Limit.Weighted
public import SparseEdge.Own.Near
public import SparseEdge.Perron.Own
public import SparseEdge.Eigen.Sample

@[expose] public section


/-! # Deterministic shifts with both the Perron fluctuation and the edge score

The same bounded function of the score is retained in both walk exchanges. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ComplexConjugate
noncomputable section
namespace SparseEdge.Limit
open Walks MicroLaw MicroLaw.Drift MicroLaw.Process MicroLaw.Replace MicroLaw.Closing
open Assembly Eigen Own Perron Resolvent
open SingularValues hiding scale test

private lemma exchange {P : ∀ n, Measure (Sample n)} [∀ n, IsProbabilityMeasure (P n)]
    {X W : ∀ n, Sample n → ℝ} {Y : ℕ → ∀ n, Sample n → ℝ} {B : ℝ}
    (bound : ∀ n A, |W n A| ≤ B)
    (near : ∀ {a η : ℝ}, 0 < a → 0 < η → ∃ k₀, ∀ k ≥ k₀, ∀ᶠ n in atTop,
      (P n).real {A | a < |X n A-Y k n A|} ≤ η)
    {g : ℝ → ℝ} (hg : Flat g) {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀, ∀ k ≥ k₀, ∀ᶠ n in atTop,
      |(∫ A, g (X n A)*W n A ∂P n) - ∫ A, g (Y k n A)*W n A ∂P n| ≤ ε := by
  obtain ⟨G,G0,bg⟩ := flat_bound hg
  obtain ⟨L,L0,lip⟩ := flat_lipschitz hg
  have B0 := (abs_nonneg _).trans (bound 0 default)
  let a := ε/(2*(L*B+1))
  let η := ε/(2*(2*(G*B)+1))
  obtain ⟨k₀, hk⟩ := near (a := a) (η := η) (by positivity) (by positivity)
  refine ⟨k₀, fun k h => (hk k h).mono fun n hn => ?_⟩
  have bd (A : Sample n) (x) : |g x*W n A| ≤ G*B := by
    rw [abs_mul]; exact mul_le_mul (bg _) (bound _ _) (abs_nonneg _) G0
  refine (mean_close (P := P n) .of_discrete .of_discrete (δ := ε/2) (by positivity) (fun A => bd A (X n A))
    (fun A => bd A (Y k n A)) (s := {A | a < |X n A-Y k n A|}) ?_).trans ?_
  · intro A hA
    have ha : |X n A-Y k n A| ≤ a := not_lt.1 hA
    rw [← sub_mul, abs_mul]
    refine (mul_le_mul ((lip _ _).trans (mul_le_mul_of_nonneg_left ha L0))
      (bound n A) (abs_nonneg _) (by positivity)).trans ?_
    have : 2*(L*B+1)*a = ε := by unfold a; field_simp
    linarith [show 0 < a by positivity]
  · have : 2*(2*(G*B)+1)*η = ε := by unfold η; field_simp
    linarith [mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 2*(G*B)), show 0 < η by positivity]

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] [Nonempty Γ] {d : ℝ≥0} {v : Γ → ℂ}
  {J : Type} [Fintype J] [DecidableEq J] {η : J → ℝ} {F : Γ → (J → ℝ) → ℝ} {g h : ℝ → ℝ}

theorem fixed_pair (hd : 1 < (d:ℝ)) (hv : ∀ r, ‖v r‖ = 1)
    (distinct : ∀ r l, r ≠ l → v r ≠ v l ∧ v r ≠ conj (v l))
    (z : Γ → ℕ → ℂ) (converges : ∀ r, Tendsto (z r) atTop (𝓝 (v r)))
    (real : ∀ r, (v r).im = 0 → ∀ n, (z r n).im = 0)
    {p : ℝ} (lim : ∀ r, Tendsto (offset z r) atTop (𝓝 p)) (good : Good η F h) (hg : Flat g) :
    Tendsto (fun n => ∫ A, g (perron d A)*test η F h (sparseState d scale z n A) ∂graphLaw d n)
      atTop (𝓝 (∫ x, g x.1*h x.2*edgeMean d v η F (x.1-p) ∂pairLaw d)) := by
  let i := Classical.arbitrary Γ
  have inp := fun k => walk_inputs hd z hv converges distinct (p := fun _ => p) lim k
  obtain ⟨O, ho⟩ := Closing.offset_bound (p := fun _ => p) lim
  have t := weighted_limit hd i z real lim good hg
  obtain ⟨φ, eq⟩ := good.exists_eq
  have b (n) (A : Sample n) : |test η F h (sparseState d scale z n A)| ≤ ‖φ‖ := by
    rw [← eq]; exact φ.norm_coe_le_norm _
  obtain ⟨B, bB⟩ := smooth_bound good.smooth good.supp
  obtain ⟨H,H0,bH⟩ := flat_bound good.flat
  have b' (n) (A : Sample n) : |noiseTest d v z η F h n A| ≤ H*B := by
    rw [noiseTest, abs_mul]
    exact mul_le_mul (bH _) (bB _ _ _ _ _ _) (abs_nonneg _) H0
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have e : 0 < ε/5 := by positivity
  obtain ⟨k₁,h₁⟩ := exchange (P := graphLaw d) (X := fun _ => perron d)
    (Y := fun k n => walkStat d (d/n) k) b (fun a q => by
      simpa only [Real.toNNReal_coe] using perron_near_walks hd a q) hg e
  obtain ⟨k₂,h₂⟩ := exchange b' (primary_near_walks hd z i ho inp) hg e
  let k := max k₁ k₂
  have rep := (inp k).replacement J η F g ⟨good.pos, good.smooth, good.supp, hg⟩ h good.flat
  simp only [Real.toNNReal_coe] at rep
  filter_upwards [h₁ k (le_max_left _ _), h₂ k (le_max_right _ _), Metric.tendsto_nhds.1 rep _ e,
    Metric.tendsto_nhds.1 t _ e] with n a b c f
  simp only [Real.dist_eq, sub_zero, sparseState, test, cloud_trace _ (good.pos _), scaled,
    noiseTest, thinStat, graphLaw] at a b c f ⊢
  rw [abs_lt]
  constructor <;> linarith [(abs_le.1 a).1, (abs_le.1 a).2, (abs_le.1 b).1, (abs_le.1 b).2,
    (abs_lt.1 c).1, (abs_lt.1 c).2, (abs_lt.1 f).1, (abs_lt.1 f).2]

end SparseEdge.Limit
