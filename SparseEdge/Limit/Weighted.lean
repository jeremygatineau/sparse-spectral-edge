module

public import SparseEdge.Walks.Main

@[expose] public section


/-! # The thinned matrix with both auxiliary coordinates

Retain a weight of the first entrance trace as well as the edge score
through the comparison with a Gaussian list. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ComplexConjugate
noncomputable section
namespace SparseEdge.Limit
open Walks MicroLaw MicroLaw.Drift MicroLaw.Process MicroLaw.Replace MicroLaw.Closing
open SingularValues hiding scale test

abbrev pairLaw (d : ℝ) := gaussPair (1/(d-1)) (1/√d)

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {d : ℝ≥0} {v : Γ → ℂ}
  {J : Type} [Fintype J] [DecidableEq J] {η : J → ℝ} {F : Γ → (J → ℝ) → ℝ} {g h : ℝ → ℝ}

lemma flat_bound {f : ℝ → ℝ} (hf : Flat f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C := by
  obtain ⟨C, b⟩ := hf.2 0
  have t (x) : |f x| ≤ C := by simpa using b x
  exact ⟨C, (abs_nonneg _).trans (t 0), t⟩

def noiseTest (d : ℝ) (v : Γ → ℂ) (z : Γ → ℕ → ℂ) (η : J → ℝ)
    (F : Γ → (J → ℝ) → ℝ) (h : ℝ → ℝ) (n : ℕ) (A : Sample n) :=
  h (S d time n A)*∏ r, smoothMean (symmetry (v r)) η (F r)
    (tiltedQ d (time n) (z r n) A) (scale n) (time n)

def edgeMean (d : ℝ) (v : Γ → ℂ) (η : J → ℝ) (F : Γ → (J → ℝ) → ℝ) (x : ℝ) :=
  ∏ r, limitA (symmetry (v r)) η (F r) x (d/(d-1))

lemma weighted_limit (hd : 1 < (d:ℝ)) (i : Γ) (z : Γ → ℕ → ℂ)
    (real : ∀ r, (v r).im = 0 → ∀ n, (z r n).im = 0)
    {p : ℝ} (lim : ∀ r, Tendsto (offset z r) atTop (𝓝 p)) (good : Good η F h) (hg : Flat g) :
    Tendsto (fun n => ∫ A, g ((primary d time scale z (offset z) n A).1 (i,0))*noiseTest d v z η F h n A
      ∂tiltedLaw d time n) atTop (𝓝 (∫ x, g x.1*h x.2*edgeMean d v η F (x.1-p) ∂pairLaw d)) := by
  let : Nonempty Γ := ⟨i⟩
  obtain ⟨O, ho⟩ := MicroLaw.Closing.offset_bound (p := fun _ => p) lim
  have sp := sparse_balance hd ho (radial_eq z) (TraceLaw.entrance hd ho (radial_eq z))
  have law := entrance_law hd time_large ho sp time_pos time_slow
    (small_of_rate time_pos time_large sp (by norm_num) rate)
  have kind (r) : symmetry (v r) = complexNoise ∨ symmetry (v r) = realNoise ∧ ∀ n, (z r n).im = 0 := by
    unfold symmetry
    split_ifs with e
    · exact .inr ⟨rfl, real r e⟩
    · exact .inl rfl
  obtain ⟨G,G0,bg⟩ := flat_bound hg
  obtain ⟨H,H0,bh⟩ := flat_bound good.flat
  have bd (x y) : |g x*h y| ≤ G*H := by
    rw [abs_mul]; exact mul_le_mul (bg _) (bh _) (abs_nonneg _) G0
  let w := fun y : (Γ × Fin 3 → ℝ) × ℝ => g (y.1 (i,0))*h y.2
  have cg := hg.1.continuous
  have ch := good.flat.1.continuous
  have cw : Continuous w := by unfold w; fun_prop
  have a := weighted_sub_list (J := fun _ : Γ => J) (η := fun _ => η)
    (g := fun n A => w (primary d time scale z (offset z) n A)) hd Closing.scale_pos time_pos time_large z
    (offset z) ho fine crude sp (by norm_num : (0:ℝ) < 1/8) rate (fun _ => good.pos) good.smooth good.supp
    (fun r => symmetry (v r)) kind (fun _ _ => bd _ _)
  have b := mixture_of_vector (J := fun _ : Γ => J) (η := fun _ => η)
    (Q := fun r n => tiltedQ d (time n) (z r n)) Closing.scale_pos time_pos time_large (ratio_pos hd).le
    (by norm_num : (0:ℝ) < 1/8) ho law (bend_rate hd time_large ho sp Closing.scale_pos time_pos rate)
    (fun _ => good.pos) good.smooth good.supp (fun r => symmetry (v r)) cw (fun _ => bd _ _)
  have c := ((weighted_offsets (J := fun _ : Γ => J) (η := fun _ => η) (μ := pairLaw d)
    (g := fun x => g x.1*h x.2) (ratio_pos hd).le (fun _ => good.pos) good.smooth good.supp
    (fun r => symmetry (v r)) (by fun_prop) (fun _ => bd _ _)).tendsto (fun _ => p)).comp
    (tendsto_pi_nhds.2 lim)
  have total := (a.add b).add c
  simp only [zero_add] at total
  refine total.congr fun n => ?_
  simp only [Function.comp_apply, w, primary, traceVector, noiseTest, pairLaw, mul_assoc]
  ring

end SparseEdge.Limit
