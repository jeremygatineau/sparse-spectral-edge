module

public import SparseEdge.Gauss.Quadratic
public import SparseEdge.Gauss.TestTaylor

@[expose] public section


/-! # The coefficient of one added weight

The coefficient of β² in the expansion in one added weight is computed for the actual forms of the added row x, column y
and corner z. It is a quadratic form in yx plus terms of order 1/u and 1/u², plus a part which is odd in z
(`quad_forms`). By `rank_quad` its expectation is `flow₀ - flow₁/u + flow₂/u²` (`coef_mean`), where `flow₀` is
the sum of second derivatives of the test in the matrix entries and `flow₁` the derivative in the direction Q. The same
two terms appear in the derivative of the expectation in u, see `Gauss/Flow`. -/
open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
open scoped Matrix.Norms.Frobenius ContDiff
noncomputable section
set_option linter.unusedSectionVars false
namespace SparseEdge.MicroLaw
open Resolvent

universe u₁
variable {n : Type u₁} {J : Type*} [Fintype n] [DecidableEq n]
  [Fintype J] [DecidableEq J] {N : Noise} {η : J → ℝ} {F : (J → ℝ) → ℝ}

/-! ### Traces -/

section algebra
variable {m : Type*} [Fintype m] [DecidableEq m]

lemma rows_swap (x : Matrix m n ℂ) (y : Matrix n m ℂ) : (rows x y)ᴴ*swap m*rows x y = herm (y*x) := by
  simp [rows, herm, fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_mul]

/-- The linear functional in the trace correction. -/
def corr (e : ℝ) (Q : Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ →ₗ[ℝ] ℝ where
  toFun A := e/2*(((res e Q*A).trace).im+e*((res e Q*res e Q*A).trace).re)
  map_add' A B := by simp [Matrix.mul_add]; ring
  map_smul' t A := by simp [Matrix.trace_smul]; ring

lemma corr_apply (e : ℝ) (Q : Matrix n n ℂ) (A : Matrix (n ⊕ n) (n ⊕ n) ℂ) :
    corr e Q A = e/2*(((res e Q*A).trace).im+e*((res e Q*res e Q*A).trace).re) := rfl

lemma corr_one {e : ℝ} (he : 0 < e) (Q : Matrix n n ℂ) : corr e Q 1 = -d₁ e Q Q := by
  have h : res e Q*herm Q = 1+(e*Complex.I) • res e Q := by
    have := res_left he Q
    rw [shift, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one] at this
    exact sub_eq_iff_eq_add.1 this
  rw [corr_apply, d₁, h, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, trace_add, trace_smul,
    Matrix.mul_one, Matrix.mul_one]
  simp

lemma lin_forms (e u : ℝ) (x : Matrix m n ℂ) (y : Matrix n m ℂ) (Q : Matrix n n ℂ) :
    lin e (form₂ e u x y Q) = -d₁ e Q (y*x) := by
  have t : (swap m).trace = 0 := by simp [herm, Matrix.trace]
  have c : (swap m*(rows x y*(res e Q*res e Q)*(rows x y)ᴴ)).trace = (res e Q*herm (y*x)*res e Q).trace := by
    rw [← rows_swap, show swap m*(rows x y*(res e Q*res e Q)*(rows x y)ᴴ)
      = (swap m*rows x y*res e Q)*(res e Q*(rows x y)ᴴ) by simp only [Matrix.mul_assoc], trace_mul_comm]
    simp only [Matrix.mul_assoc]
  unfold lin form₂ d₁
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, trace_add, trace_smul, t, c]
  simp

/-- The quadratic term is an explicit form in x and y, up to a part which is odd in z. -/
lemma quad_forms (e u : ℝ) (z : Matrix Unit Unit ℂ) (x : Matrix Unit n ℂ) (y : Matrix n Unit ℂ) (Q : Matrix n n ℂ) :
    quadInc e (form₁ e u z x y Q) (form₂ e u x y Q)+quadInc e (form₁ e u (-z) x y Q) (form₂ e u x y Q)
      = 2*(d₂ e Q (y*x) (y*x)+1/u*corr e Q ((rows x y)ᴴ*rows x y)+(1/u)^2*e^2) := by
  set R := res e Q
  set V := rows x y
  set S := swap Unit
  have SS : S*S = 1 := swap_mul
  have t1 : ∀ A : Matrix (n ⊕ n) (n ⊕ n) ℂ, (V*A*Vᴴ).trace = (A*(Vᴴ*V)).trace := fun A => by
    rw [trace_mul_comm, ← Matrix.mul_assoc, trace_mul_comm]
  have t2 : (S*(V*R*Vᴴ)*S*(V*(R*R)*Vᴴ)).trace = (R*herm (y*x)*R*herm (y*x)*R).trace := by
    rw [← rows_swap, show S*(V*R*Vᴴ)*S*(V*(R*R)*Vᴴ) = (S*V*R*Vᴴ*S*V*R)*(R*Vᴴ) by simp only [Matrix.mul_assoc],
      trace_mul_comm]
    simp only [Matrix.mul_assoc]; rfl
  have t3 : (S*(V*R*Vᴴ)*S).trace = (R*(Vᴴ*V)).trace := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, SS, Matrix.one_mul, t1]
  have hz : herm (-z) = -herm z := by ext (i | i) (j | j) <;> simp [herm]
  have k : S*form₁ e u z x y Q*S*form₂ e u x y Q+S*form₁ e u (-z) x y Q*S*form₂ e u x y Q
      = -(2:ℂ) • ((e*Complex.I/u*u⁻¹ : ℂ) • (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ)
        +(e*Complex.I/u : ℂ) • (V*(R*R)*Vᴴ)+(u⁻¹ : ℂ) • (S*(V*R*Vᴴ)*S)+S*(V*R*Vᴴ)*S*(V*(R*R)*Vᴴ)) := by
    have a : S*form₁ e u z x y Q*S+S*form₁ e u (-z) x y Q*S
        = -(2:ℂ) • ((e*Complex.I/u : ℂ) • (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ)+S*(V*R*Vᴴ)*S) := by
      simp only [form₁, hz, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, SS,
        Matrix.mul_neg, Matrix.neg_mul]
      module
    rw [← Matrix.add_mul, a, form₂]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one]
    module
  have tr := congrArg (fun A => (Matrix.trace A).im) k
  simp only [trace_add, trace_smul, trace_one, t1, t2, t3, Complex.add_im] at tr
  have q : quadInc e (form₁ e u z x y Q) (form₂ e u x y Q)+quadInc e (form₁ e u (-z) x y Q) (form₂ e u x y Q)
      = -(e/2)*((S*form₁ e u z x y Q*S*form₂ e u x y Q).trace.im
        +(S*form₁ e u (-z) x y Q*S*form₂ e u x y Q).trace.im) := by
    unfold quadInc; ring
  rw [q, tr, corr_apply, d₂, show (u⁻¹:ℂ) = ((u⁻¹:ℝ):ℂ) by push_cast; rfl,
    show (e*Complex.I/u:ℂ) = ((e*u⁻¹:ℝ):ℂ)*Complex.I by push_cast; ring]
  simp
  ring

end algebra

/-! ### The expectation -/

/-- The sum of the second derivatives of the test in the entries of the matrix. -/
def flow₀ (N : Noise) (η : J → ℝ) (F : (J → ℝ) → ℝ) (Q : Matrix n n ℂ) : ℝ := diagSum N (quadForm η F Q)
/-- The derivative of the test in the direction Q. -/
def flow₁ (η : J → ℝ) (F : (J → ℝ) → ℝ) (Q : Matrix n n ℂ) : ℝ := fderiv ℝ F (regs η Q) (slope η Q Q)
/-- The term of order u⁻². -/
def flow₂ (η : J → ℝ) (F : (J → ℝ) → ℝ) (Q : Matrix n n ℂ) : ℝ := fderiv ℝ F (regs η Q) (fun j => η j^2)

/-- The functional of V*V in the coefficient. -/
def gramT (η : J → ℝ) (F : (J → ℝ) → ℝ) (Q : Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ →ₗ[ℝ] ℝ :=
  (fderiv ℝ F (regs η Q)).toLinearMap ∘ₗ LinearMap.pi fun j => corr (η j) Q

lemma gramT_one (he : ∀ j, 0 < η j) (Q : Matrix n n ℂ) : gramT η F Q 1 = -flow₁ η F Q := by
  have : (fun j => corr (η j) Q 1) = -slope η Q Q := by ext j; exact corr_one (he j) Q
  change fderiv ℝ F (regs η Q) (fun j => corr (η j) Q 1) = _
  rw [this, map_neg]; rfl

/-- The coefficient without its odd part in z. -/
def evenC (η : J → ℝ) (F : (J → ℝ) → ℝ) (u : ℝ) (Q : Matrix n n ℂ) (w : Fresh n Unit N) : ℝ :=
  quadForm η F Q (rankOne N w.2) (rankOne N w.2)
    +1/u*gramT η F Q ((rows (N.mat w.2.1) (N.mat w.2.2))ᴴ*rows (N.mat w.2.1) (N.mat w.2.2))
    +(1/u)^2*flow₂ η F Q

variable {Φ : (J → ℝ) × Forms Unit J → ℝ}

lemma coef_even (hF : ContDiff ℝ ∞ F) (hΦ : ContDiff ℝ ∞ Φ) {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ r v, ‖v‖ ≤ ρ → Φ (r, v) = F (r+incs η v)-F r) (u : ℝ) (Q : Matrix n n ℂ) (w : Fresh n Unit N) :
    formCoef Φ 2 (regs η Q) (forms N η u Q w)+formCoef Φ 2 (regs η Q) (forms N η u Q (-w.1, w.2)) = 2*evenC η F u Q w := by
  have l : ∀ z, (fun j => lin (η j) (forms N η u Q (z, w.2) j).2) = -slope η Q (rankOne N w.2) := fun z => by
    ext j; exact lin_forms _ _ _ _ _
  have q : (fun j => quadInc (η j) (forms N η u Q w j).1 (forms N η u Q w j).2)
      +(fun j => quadInc (η j) (forms N η u Q (-w.1, w.2) j).1 (forms N η u Q (-w.1, w.2) j).2)
      = (2:ℝ) • ((fun j => d₂ (η j) Q (rankOne N w.2) (rankOne N w.2))
        +(1/u) • (fun j => corr (η j) Q ((rows (N.mat w.2.1) (N.mat w.2.2))ᴴ*rows (N.mat w.2.1) (N.mat w.2.2)))
        +((1/u)^2) • (fun j => η j^2)) := by
    ext j; simpa [forms, mat_neg, rankOne] using quad_forms (η j) u (N.mat w.1) (N.mat w.2.1) (N.mat w.2.2) Q
  have k := congrArg (fderiv ℝ F (regs η Q)) q
  simp only [map_add, map_smul, smul_eq_mul] at k
  rw [coef_two hF hΦ hρ h, coef_two hF hΦ hρ h, l, show forms N η u Q w = forms N η u Q (w.1, w.2) from rfl, l,
    evenC, quadForm_apply, flow₂]
  change _ = 2*(_+1/u*fderiv ℝ F (regs η Q) (fun j => corr (η j) Q _)+_)
  simp only [map_neg, LinearMap.neg_apply, neg_neg]
  linear_combination k

lemma coef_measurable (hΦ : ContDiff ℝ ∞ Φ) (i : ℕ) (u : ℝ) (Q : Matrix n n ℂ) :
    Measurable fun w : Fresh n Unit N => formCoef Φ i (regs η Q) (forms N η u Q w) := by
  have mf : Measurable fun w : Fresh n Unit N => forms N η u Q w :=
    measurable_forms (Q := fun _ => Q) measurable_const measurable_id u
  have c : Continuous fun v : Forms Unit J => formCoef Φ i (regs η Q) v :=
    (coef_continuous hΦ i).comp (continuous_const.prodMk continuous_id)
  exact c.measurable.comp mf

lemma coef_integrable (he : ∀ j, 0 < η j) (hΦ : ContDiff ℝ ∞ Φ) (cΦ : HasCompactSupport Φ)
    {u : ℝ} (hu : 1 ≤ u) (Q : Matrix n n ℂ) :
    Integrable (fun w => formCoef Φ 2 (regs η Q) (forms N η u Q w)) (fresh n Unit N) := by
  obtain ⟨C, C0, hC⟩ := iter_bound hΦ cΦ 2
  obtain ⟨B, B0, hB⟩ := bd_forms_fixed.{u₁} (m := Unit) (N := N) he 0 ‖regs η Q‖
  have b := (hB n u Q hu le_rfl).integrable.const_mul C
  exact b.mono' (coef_measurable hΦ 2 u Q).aestronglyMeasurable (Eventually.of_forall fun w => coef_le hC _ _)

/-- **The expectation of the coefficient over the added row and column.** -/
theorem coef_mean (he : ∀ j, 0 < η j) (hF : ContDiff ℝ ∞ F) (hΦ : ContDiff ℝ ∞ Φ) (cΦ : HasCompactSupport Φ)
    {ρ : ℝ} (hρ : 0 < ρ) (h : ∀ r v, ‖v‖ ≤ ρ → Φ (r, v) = F (r+incs η v)-F r) {u : ℝ} (hu : 1 ≤ u)
    (Q : Matrix n n ℂ) : ∫ w, formCoef Φ 2 (regs η Q) (forms N η u Q w) ∂(fresh n Unit N)
      = flow₀ N η F Q-1/u*flow₁ η F Q+(1/u)^2*flow₂ η F Q := by
  have i := coef_integrable (N := N) he hΦ cΦ hu Q
  have mp : MeasurePreserving (fun w : Fresh n Unit N => (-w.1, w.2)) (fresh n Unit N) (fresh n Unit N) :=
    (std_neg _).prod (MeasurePreserving.id _)
  have i' := (mp.integrable_comp i.aestronglyMeasurable).2 i
  have e := integral_map mp.measurable.aemeasurable (by rw [mp.map_eq]; exact i.aestronglyMeasurable)
  rw [mp.map_eq] at e
  have s := integral_add i i'
  simp only [Function.comp_def, coef_even hF hΦ hρ h] at s
  rw [← e, integral_const_mul] at s
  have i1 := rank_quad N (quadForm η F Q)
  have i2 := gram_rows N (gramT η F Q)
  have j1 := i1.1.comp_snd (std (Unit × Unit × Fin N.c))
  have j2 := (i2.1.comp_snd (std (Unit × Unit × Fin N.c))).const_mul (1/u)
  have a := integral_add (j1.add j2) (integrable_const (μ := fresh n Unit N) ((1/u)^2*flow₂ η F Q))
  rw [integral_add' j1 j2, integral_const_mul,
    integral_fun_snd (fun g => quadForm η F Q (rankOne N g) (rankOne N g)),
    integral_fun_snd (fun g : (Unit × n × Fin N.c → ℝ) × (n × Unit × Fin N.c → ℝ) =>
      gramT η F Q ((rows (N.mat g.1) (N.mat g.2))ᴴ*rows (N.mat g.1) (N.mat g.2))), i1.2, i2.2, gramT_one he] at a
  simp only [probReal_univ, one_smul, integral_const] at a
  change ∫ w, evenC (N := N) η F u Q w ∂(fresh n Unit N) = _ at a
  rw [a] at s
  rw [flow₀]; linarith

end SparseEdge.MicroLaw
