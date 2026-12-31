module

public import SparseEdge.Eigen.Lines
public import SparseEdge.Limit.Main
public import SparseEdge.Limit.WindowTransfer

@[expose] public section


/-! # Comparison of marked windows jointly with both graph statistics

First change only the scalar statistic, leaving all the count coordinates
untouched. The Cramér–Wold argument then supplies the vector comparison
needed for reconstruction on the same sample.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Limit
open Eigen Assembly MicroLaw MicroLaw.Drift MicroLaw.Closing Nearby Walks Perron Own

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {d : ℝ≥0} {v : Γ → ℂ} {m : ℕ → ℕ}

def scores (d : ℝ) (n : ℕ) (A : Sample n) := ![perron d A, graphScore d n A]

def modelScores (d : ℝ) (v : Γ → ℂ) (m : ℕ → ℕ) (n : ℕ) (ω : Sample n × Noises v (m n)) :=
  ![common d 1 n ω.1, S d time n ω.1]

omit [DecidableEq Γ] [Fintype Γ] in
lemma modelScores_measurable (d : ℝ) (v : Γ → ℂ) (m : ℕ → ℕ) (n : ℕ) :
    Measurable (modelScores d v m n) :=
  (Measurable.of_discrete (f := fun A => ![common d 1 n A, S d time n A])).comp measurable_fst

variable (hd : 1 < (d:ℝ)) (hv : ∀ r, ‖v r‖ = 1)
  (distinct : ∀ r s, r ≠ s → v r ≠ v s ∧ v r ≠ conj (v s))
  (z : ℕ → Γ → ℂ) (hz : ∀ n r, ‖z n r‖ = 1)
  (lim : ∀ r, Tendsto (fun n => z n r) atTop (𝓝 (v r))) (real : ∀ r, (v r).im = 0 → ∀ n, (z n r).im = 0)
  (size : Sized d m)

include hd hv distinct hz lim real size

lemma graph_inputs (K : ℕ) (s t : ℝ) :
    ∃ W, SplitInput (graphLaw d) (fun n => graphPencil d (z n) n) graphSlope (graphStat d K s t)
      W v (fun n => ((√n : ℝ):ℂ)⁻¹) z := by
  have ref := model_input hd hv distinct size (norm_one (α := ℂ)) K s t
  have same := same_counts K s t hd hv (norm_one (α := ℂ)) distinct z hz lim real (ginibre_levels hd hv size)
  obtain ⟨W,h,_⟩ := graph_rate hd hv z hz lim real ref (graph_stat K s t (by linarith)) same fun r ρ hρ => by
    obtain ⟨A,A1,h⟩ := (ginibre_model hd hv size 1).third r hρ
    exact ⟨A,by linarith,h⟩
  exact ⟨W,h⟩

theorem score_line (s t : ℝ) {I : Type} [Fintype I] (w : I → ℂ) (κ : I → ℝ) (hκ : ∀ i, 0 < κ i)
    (F : ℝ × (Γ × I → ℝ) →ᵇ ℝ) {L : ℝ≥0} (hF : LipschitzWith L F) :
    Tendsto (fun n =>
      ∫ A, F (s*perron d A+t*graphScore d n A, counts w κ (fun n => graphPencil d (z n) n) graphSlope n A)
        ∂graphLaw d n-
      ∫ ω, F (s*common d 1 n ω.1+t*S d time n ω.1,
        counts w κ (modelPencil d 1 v (level m)) (levelSlope v m) n ω) ∂modelLaw d v m n) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have L0 := L.2
  let a := ε/(10*(L+1)*(|s|+1))
  have a0 : 0 < a := by unfold a; positivity
  let η := ε/(20*(‖F‖+1))
  have η0 : 0 < η := by unfold η; positivity
  have Fη : 2*‖F‖*η ≤ ε/10 := by
    have : 2*(‖F‖+1)*η = ε/10 := by unfold η; field_simp; norm_num
    linarith
  have exchange {x y : ℝ} (u : ℝ) (b : Γ × I → ℝ) (h : |x-y| ≤ a) :
      |F (s*x+u,b)-F (s*y+u,b)| ≤ ε/10 := by
    have t := hF.dist_le_mul (s*x+u,b) (s*y+u,b)
    rw [Real.dist_eq,Prod.dist_eq,dist_self,max_eq_left dist_nonneg,Real.dist_eq,
      add_sub_add_right_eq_sub, ← mul_sub, abs_mul] at t
    calc _ ≤ L*(|s| * |x-y|) := t
      _ ≤ (L+1)*((|s|+1)*a) := by gcongr <;> linarith
      _ = ε/10 := by unfold a; field_simp
  obtain ⟨k₁,h₁⟩ := perron_near_walks hd a0 η0
  obtain ⟨k₂,h₂⟩ := common_near_walks hd a0 η0
  let K := max k₁ k₂
  obtain ⟨W,h⟩ := graph_inputs hd hv distinct z hz lim real size K s t
  have h' := model_input hd hv distinct size (norm_one (α := ℂ)) K s t
  have same := same_counts K s t hd hv (norm_one (α := ℂ)) distinct z hz lim real (ginibre_levels hd hv size)
  have merge := same.merge h h' w κ hκ F
  filter_upwards [h₁ K (le_max_left _ _), h₂ K (le_max_right _ _),
    Metric.tendsto_nhds.1 merge (ε/4) (by positivity)] with n n1 n2 n3
  rw [Real.toNNReal_coe] at n1
  let Y := counts w κ (fun n => graphPencil d (z n) n) graphSlope n
  let Y' := counts w κ (modelPencil d 1 v (level m)) (levelSlope v m) n
  have x := mean_close (P := graphLaw d n)
    (X := fun A => F (s*perron d A+t*graphScore d n A,Y A))
    (Y := fun A => F (graphStat d K s t n A,Y A)) .of_discrete .of_discrete (B := ‖F‖)
    (δ := ε/10) (by positivity) (fun _ => F.norm_coe_le_norm _) (fun _ => F.norm_coe_le_norm _)
    (s := {A | a < |perron d A-walkStat d (d/n) K A|}) fun A hA => exchange _ _ (not_lt.mp hA)
  have y := mean_close (P := modelLaw d v m n)
    (X := fun ω => F (s*common d 1 n ω.1+t*S d time n ω.1,Y' ω))
    (Y := fun ω => F (thinnedStat d K s t n ω.1,Y' ω))
    (F.continuous.measurable.comp (((Measurable.of_discrete
      (f := fun A => s*common d 1 n A+t*S d time n A)).comp measurable_fst).prodMk (h'.measurable_counts w κ n)))
    (F.continuous.measurable.comp ((h'.measurable_score n).prodMk (h'.measurable_counts w κ n)))
    (B := ‖F‖) (δ := ε/10) (by positivity) (fun _ => F.norm_coe_le_norm _) (fun _ => F.norm_coe_le_norm _)
    (s := {ω | a < |common d 1 n ω.1-thinStat d time K n ω.1|}) fun ω hω => exchange _ _ (not_lt.mp hω)
  have cost := ((measurePreserving_fst (μ := tiltedLaw d time n) (ν := Measure.pi fun r =>
    std (Fin (m n) × Fin (m n) × Fin (symmetry (v r)).c))).measureReal_preimage
    (s := {A | a < |common d 1 n A-thinStat d time K n A|}) (Set.toFinite _).measurableSet.nullMeasurableSet).trans_le n2
  have a1 := x.trans (add_le_add_right ((mul_le_mul_of_nonneg_left n1 (by positivity)).trans Fη) _)
  have a2 := y.trans (add_le_add_right ((mul_le_mul_of_nonneg_left cost (by positivity)).trans Fη) _)
  rw [Real.dist_eq,sub_zero,abs_lt] at n3 ⊢
  rw [abs_le] at a1 a2
  have chain {A B C D : ℝ} (x : -(ε/10+ε/10) ≤ A-B ∧ A-B ≤ ε/10+ε/10)
      (y : -(ε/10+ε/10) ≤ C-D ∧ C-D ≤ ε/10+ε/10)
      (z : -(ε/4) < B-D ∧ B-D < ε/4) : -ε < A-C ∧ A-C < ε := by
    constructor <;> linarith [x.1,x.2,y.1,y.2,z.1,z.2]
  exact chain a1 a2 n3


omit hz lim real size in
theorem graph_scores_tight (j : Fin 2) : BoundedInLaw (graphLaw d) (fun n A => scores d n A j) := by
  have t := (joint_points_limit hd hv distinct (k := 0) Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i)).continuous_comp
    continuous_fst
  intro ε he
  obtain ⟨K,hK,b⟩ := tight_of_law t he
  obtain ⟨C,hC⟩ := hK.isBounded.exists_norm_le
  refine ⟨C, .of_forall fun n => (measureReal_mono ?_).trans (b n)⟩
  intro A ha h
  have y := hC _ h
  fin_cases j
  · exact (not_lt_of_ge ((norm_fst_le _).trans y)) (by assumption)
  · exact (not_lt_of_ge ((norm_snd_le _).trans y)) (by assumption)

omit [DecidableEq Γ] hv distinct hz lim real size in
theorem model_scores_tight (v : Γ → ℂ) (m : ℕ → ℕ) (j : Fin 2) :
    BoundedInLaw (modelLaw d v m) (fun n ω => modelScores d v m n ω j) := by
  intro ε he
  obtain ⟨K,hK,b⟩ := tight_of_law (trace_law hd (norm_one (α := ℂ))) he
  obtain ⟨C,hC⟩ := hK.isBounded.exists_norm_le
  refine ⟨C, .of_forall fun n => ?_⟩
  have p := ((measurePreserving_fst (μ := tiltedLaw d time n) (ν := Measure.pi fun r =>
    std (Fin (m n) × Fin (m n) × Fin (symmetry (v r)).c))).measureReal_preimage
    (s := {A | (common d 1 n A,S d time n A) ∉ K}) (Set.toFinite _).measurableSet.nullMeasurableSet).trans_le (b n)
  refine (measureReal_mono ?_).trans p
  intro ω hω h
  have y := hC _ h
  fin_cases j
  · exact (not_lt_of_ge ((norm_fst_le _).trans y)) (by assumption)
  · exact (not_lt_of_ge ((norm_snd_le _).trans y)) (by assumption)

/-- All finite count lists can be compared with the Perron and edge scores together. -/
theorem graph_compare_counts :
    CompareCounts (graphLaw d) (modelLaw d v m) (fun n => graphPencil d (z n) n)
      (modelPencil d 1 v (level m)) graphSlope (levelSlope v m) (scores d) (modelScores d v m) := by
  obtain ⟨_,h⟩ := graph_inputs hd hv distinct z hz lim real size 0 0 0
  have h' := model_input hd hv distinct size (norm_one (α := ℂ)) 0 0 0
  intro I _ w κ hκ G
  exact compare_lines (X := scores d) (Y := modelScores d v m) (fun _ => .of_discrete)
    (modelScores_measurable d v m) (h.measurable_counts w κ) (h'.measurable_counts w κ)
    (graph_scores_tight hd hv distinct) (model_scores_tight hd v m)
    (fun q => h.tight_count q.1 (w q.2) (hκ q.2)) (fun q => h'.tight_count q.1 (w q.2) (hκ q.2))
    (fun s t F _ hF => score_line hd hv distinct z hz lim real size s t w κ hκ F hF) G

end SparseEdge.Limit
