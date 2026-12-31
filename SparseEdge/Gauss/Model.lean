module

public import SparseEdge.Gauss.Weight

@[expose] public section


/-! # The Gaussian model

`mean N η F b u` is the expectation of F(reg η_1 Q, …, reg η_q Q) for Q = diag(u/√b_j) + √u G, where G has
independent entries with the law `N`. `model_split` and `parts_preserving` separate the noise of some of the
indices, which gives the matrix `grown` of `Gauss/Weight`. `mean_equiv` says that the order of the weights
does not matter. -/
open MeasureTheory ProbabilityTheory Matrix Finset
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.MicroLaw
open Resolvent

section split
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

/-- Splitting the coordinates of a standard Gaussian vector. -/
lemma std_split (σ : A ⊕ B ≃ C) :
    MeasurePreserving (fun g : C → ℝ => (fun a => g (σ (.inl a)), fun b => g (σ (.inr b))))
      (std C) ((std A).prod (std B)) := by
  have h1 := (measurePreserving_piCongrLeft (fun _ : C => gaussianReal 0 1) σ).symm
  have h2 := measurePreserving_sumPiEquivProdPi (fun _ : A ⊕ B => gaussianReal 0 1)
  exact h2.comp h1

end split

universe u₁
variable {n : Type u₁} {m J : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype J]

/-- Q = diag(u/√b_j) + √u G. -/
def model (N : Noise) (b : n → ℝ) (u : ℝ) (g : n × n × Fin N.c → ℝ) : Matrix n n ℂ :=
  diagonal (fun i => ((u/√(b i) : ℝ) : ℂ)) + (√u:ℂ) • N.mat g

/-- The expectation ⟨f⟩_{b,u} of f = F(R(η_1),…,R(η_q)). -/
def mean (N : Noise) (η : J → ℝ) (F : (J → ℝ) → ℝ) (b : n → ℝ) (u : ℝ) : ℝ :=
  ∫ g, F (fun j => reg (η j) (model N b u g)) ∂(std (n × n × Fin N.c))

/-- The noise of the minor and the fresh noise. -/
def parts (N : Noise) (g : (m ⊕ n) × (m ⊕ n) × Fin N.c → ℝ) :
    (n × n × Fin N.c → ℝ) × Fresh n m N :=
  (fun p => g (.inr p.1, .inr p.2.1, p.2.2), fun p => g (.inl p.1, .inl p.2.1, p.2.2),
    fun p => g (.inl p.1, .inr p.2.1, p.2.2), fun p => g (.inr p.1, .inl p.2.1, p.2.2))

/-- The index equivalence behind `parts`. -/
def blocks (c : Type*) (n m : Type*) :
    (n × n × c) ⊕ ((m × m × c) ⊕ ((m × n × c) ⊕ (n × m × c))) ≃ (m ⊕ n) × (m ⊕ n) × c where
  toFun := Sum.elim (fun p => (.inr p.1, .inr p.2.1, p.2.2)) (Sum.elim
    (fun p => (.inl p.1, .inl p.2.1, p.2.2)) (Sum.elim (fun p => (.inl p.1, .inr p.2.1, p.2.2))
      (fun p => (.inr p.1, .inl p.2.1, p.2.2))))
  invFun := fun
    | (.inr i, .inr j, a) => .inl (i, j, a)
    | (.inl i, .inl j, a) => .inr (.inl (i, j, a))
    | (.inl i, .inr j, a) => .inr (.inr (.inl (i, j, a)))
    | (.inr i, .inl j, a) => .inr (.inr (.inr (i, j, a)))
  left_inv := by rintro (⟨i, j, a⟩ | ⟨i, j, a⟩ | ⟨i, j, a⟩ | ⟨i, j, a⟩) <;> rfl
  right_inv := by rintro ⟨i | i, j | j, a⟩ <;> rfl

/-- The parts of the noise are independent standard vectors. -/
lemma parts_preserving (N : Noise) : MeasurePreserving (parts (n := n) (m := m) N) (std _)
    ((std (n × n × Fin N.c)).prod (fresh n m N)) := by
  have h1 := std_split (blocks (Fin N.c) n m)
  have h2 := std_split (Equiv.refl ((m × m × Fin N.c) ⊕ ((m × n × Fin N.c) ⊕ (n × m × Fin N.c))))
  have h3 := std_split (Equiv.refl ((m × n × Fin N.c) ⊕ (n × m × Fin N.c)))
  have h4 := ((MeasurePreserving.id (std (m × m × Fin N.c))).prod h3).comp h2
  exact ((MeasurePreserving.id (std (n × n × Fin N.c))).prod h4).comp h1

/-- The joined list: weights (β sᵢ)² for the new indices i. -/
def joinList (β : ℝ) (s : m → ℝ) (b₀ : n → ℝ) : m ⊕ n → ℝ := Sum.elim (fun i => (β*s i)^2) b₀

/-- The model for a joined list is the matrix `grown` from the model of the old list. -/
lemma model_split (N : Noise) {β : ℝ} (hβ : 0 < β) {s : m → ℝ} (hs : ∀ i, 0 < s i) (b₀ : n → ℝ) (u : ℝ)
    (g : (m ⊕ n) × (m ⊕ n) × Fin N.c → ℝ) :
    model N (joinList β s b₀) u g = grown N u β s (model N b₀ u (parts N g).1) (parts N g).2 := by
  have r i : √((β*s i)^2) = β*s i := Real.sqrt_sq (mul_pos hβ (hs i)).le
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [model, grown, joinList, parts, Noise.mat, Matrix.add_apply, diagonal_apply, r]

/-- The model is a measurable function of the noise. -/
lemma measurable_model (N : Noise) (b : n → ℝ) (u : ℝ) : Measurable (model N b u) :=
  .of_eval_matrix _ fun i j => measurable_const.add ((measurable_noise N measurable_id i j).const_mul _)

section order
variable {N : Noise} {η : J → ℝ} {F : (J → ℝ) → ℝ}

/-- The expectation does not depend on the order of the weights. -/
lemma mean_equiv (e : m ≃ n) (b : n → ℝ) (u : ℝ) (hF : Continuous F) :
    mean N η F (b ∘ e) u = mean N η F b u := by
  let d := Equiv.prodCongr e (Equiv.prodCongr e (Equiv.refl (Fin N.c)))
  have hp := (measurePreserving_piCongrLeft (fun _ : n × n × Fin N.c => gaussianReal 0 1) d).symm
  have hm : Measurable fun g => F fun j => reg (η j) (model N (b ∘ e) u g) :=
    hF.measurable.comp (measurable_regs (measurable_model N _ _))
  unfold mean std
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with g
  have eq : model N (b ∘ e) u (fun i => g (d i)) = (model N b u g).submatrix e e := by
    ext i j
    simp [model, diagonal_apply, Noise.mat, d]
  change F (fun j => reg (η j) (model N (b ∘ e) u (fun i => g (d i)))) = _
  simp_rw [eq, reg_submatrix]

end order

end SparseEdge.MicroLaw
