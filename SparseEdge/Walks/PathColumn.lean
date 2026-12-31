module

public import SparseEdge.Walks.PathBridge

@[expose] public section


/-! # The last edge of a simple path paired with the column form

The mixed third moment gives the diagonal term. Cauchy–Schwarz and
the constant-direction bound control the remaining linear term in
terms of the root mean square of the endpoint vector. -/
noncomputable section
open MeasureTheory Matrix Finset Real
open scoped NNReal
namespace SparseEdge.MicroLaw.Balance.Site
open Drift Signed Signed.NoisyClose SingularValues Green Green.Micro Resolvent Walks Walks.PathPolynomial
variable {Γ : Type*} [Fintype Γ] {n : ℕ} {S : Site Γ n} {x : ℝ} {b : Sample n}

def lastEdge (S : Site Γ n) (x : ℝ) (ℓ : ℕ) (b : Sample n) (y : Fin n → Bool) :=
  ∑ l, S.J x ℓ b l*S.list y l

lemma lastEdge_mean (S : Site Γ n) (x : ℝ) (ℓ : ℕ) (b : Sample n) :
    ∫ y, S.lastEdge x ℓ b y ∂bitLaw (Fin n) S.p = 0 := Walk.list_mean _

/-- **The conditional mean of C with the arriving paths.** -/
theorem column_mean (h : S.Good b) (α : Idx Γ) (x : ℝ) (ℓ : ℕ) :
    |(∫ y, S.c α b y*S.lastEdge x ℓ b y ∂bitLaw (Fin n) S.p)-S.pathAvg α x ℓ b/S.d| ≤ S.mag x ℓ b*(S.M*(S.ν/S.T)) := by
  obtain ⟨p, m, d1, dm, r, s⟩ := S.facts
  have t := S.Tp; have dp := S.dp; have dM := S.M_large.2.1
  have rd : 1 ≤ √S.d := one_le_sqrt.2 d1
  have r0 : 0 < √S.d := by linarith
  have r2 : √S.d*√S.d = S.d := mul_self_sqrt dp.le
  obtain ⟨S0, S1⟩ := S.line_le α b Sum.inl_injective
  obtain ⟨a0, a1, -⟩ := S.α_err
  obtain ⟨M0, M1⟩ := S.μ_le
  let E := S.J x ℓ b
  have D : 0 ≤ S.mag x ℓ b := by unfold mag; positivity
  let f (l : Fin n) := ∑ j, (S.K α b Sum.inl l j+S.K α b Sum.inl j l)
  have e : ∫ y, S.c α b y*S.lastEdge x ℓ b y ∂bitLaw (Fin n) S.p =
      bitVar S.d S.p*∑ l, E l/√S.d*slopes S.d S.p S.μ (S.K α b Sum.inl) l := by
    refine (congrArg (integral _) (funext fun y => ?_)).trans
      (shiftForm_lin S.d S.p S.μ (S.η α) (S.K α b Sum.inl) fun l => E l/√S.d)
    rw [mul_comm]; congr 1
    exact S.list_lin y E
  have q : (∫ y, S.c α b y*S.lastEdge x ℓ b y ∂bitLaw (Fin n) S.p)-S.pathAvg α x ℓ b/S.d =
      (S.α*bitSlope S.d S.p-1/√S.d)/√S.d*S.pathAvg α x ℓ b+S.α*S.ν^4*(S.μ*((∑ l, E l*f l)/√S.d)) := by
    have a : ∑ l, E l/√S.d*slopes S.d S.p S.μ (S.K α b Sum.inl) l =
        bitSlope S.d S.p/√S.d*(S.pathAvg α x ℓ b/S.ν^4)+S.μ*((∑ l, E l*f l)/√S.d) := by
      have : S.pathAvg α x ℓ b/S.ν^4 = ∑ l, E l*S.K α b Sum.inl l l := by
        rw [pathAvg, mul_div_cancel_left₀ _ (by positivity)]; rfl
      rw [this, sum_div, mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun l _ => by simp only [slopes, f]; ring
    rw [e, a, S.var, sub_div, div_div, r2]
    field_simp; ring
  -- the term with the mean of the bits
  have R : |∑ l, E l*f l| ≤ S.mag x ℓ b*(4/(S.T*S.ν^7)) := by
    have A : ∑ l, E l^2 ≤ (S.mag x ℓ b)^2/S.ν^4 := by
      rw [mag_sq]; exact le_of_eq (by unfold E; field_simp)
    have B : ∑ l, f l^2 ≤ 16/(S.T^2*S.ν^10) := by
      have c : S.η α*(∑ l, f l^2) ≤ 4*S.line α b Sum.inl :=
        imagBlock_constant (herm_isHermitian (S.Q α b)) (S.ηp α) Sum.inl_injective
      have l := (S.η_bounds α).2.1
      have : S.T*S.ν^3/2*∑ l, f l^2 ≤ 4*(2/(S.T*S.ν^7)) :=
        (mul_le_mul_of_nonneg_right l (by positivity)).trans (c.trans (by gcongr))
      rw [← le_div_iff₀' (by positivity)] at this
      exact this.trans_eq (by field_simp; norm_num)
    refine (abs_sum_mul A B).trans_eq ?_
    rw [show (S.mag x ℓ b)^2/S.ν^4*(16/(S.T^2*S.ν^10)) = (S.mag x ℓ b*(4/(S.T*S.ν^7)))^2 by field_simp; norm_num]
    exact sqrt_sq (by positivity)
  rw [q]
  size [S.slope.2.1, S.pathAvg_le n.le_succ α x ℓ b (fun i => h.2.1 α (.inl i)), (abs_of_nonneg a0).trans_le a1, (abs_of_nonneg M0).trans_le M1, R]
  have w₁ : 8*(S.T*S.ν^2)*(S.M*S.ν) ≤ S.M*(S.ν/S.T)/2 := by scale
  have w₂ : 1*S.ν^4*(S.d*S.ν^4*(4/(S.T*S.ν^7))) ≤ S.M*(S.ν/S.T)/2 := by scale
  calc _ ≤ 8*(S.T*S.ν^2)*(S.M*S.ν*S.mag x ℓ b)+1*S.ν^4*(S.d*S.ν^4*(S.mag x ℓ b*(4/(S.T*S.ν^7)))) := by
        gcongr
        · exact div_le_self (by positivity) rd
        · exact S.pathAvg_le n.le_succ α x ℓ b (fun i => h.2.1 α (.inl i))
        · exact div_le_self (by positivity) rd
    _ = S.mag x ℓ b*(8*(S.T*S.ν^2)*(S.M*S.ν)+1*S.ν^4*(S.d*S.ν^4*(4/(S.T*S.ν^7)))) := by ring
    _ ≤ _ := by gcongr; linarith

open Classical in
def active (S : Site Γ n) (b : Sample n) : ℝ := if S.Good b then 1 else 0

def raw (S : Site Γ n) (F : Pt (Idx Γ) → ℂ) (f : Sample (n+1) → ℝ) :=
  ∫ w, F (S.vertex.y w)*((S.active (cutBits 0 w)*f w : ℝ) : ℂ) ∂S.law

lemma gate_loss (S : Site Γ n) :
    ∫ w, S.active (cutBits 0 w)-S.vertex.g w ∂S.law ≤ S.ν^64 := by
  have pt (w : Sample (n+1)) :
      S.active (cutBits 0 w)-S.vertex.g w ≤ S.tooLong (low 0 w)+S.tooLong (out 0 w).2 := by
    by_cases h : S.Good (cutBits 0 w)
    · rw [active, ite_eq_left h]
      exact (S.gate_le _ _ _).2.2 h
    · simp only [active, vertex, gate, h, false_and, ite_false, sub_self]
      unfold tooLong; split_ifs <;> norm_num
  refine (FiniteMean.mono pt).trans ?_
  rw [S.split (fun _ y x => S.tooLong y+S.tooLong x.2)]
  mean_simp
  linarith [S.tooLong_mean.1, S.tooLong_mean.2]

lemma ungate {F : Pt (Idx Γ) → ℂ} {L : ℝ} (hF : Test S.T F L) {f W : Sample (n+1) → ℝ}
    (w2 : ∫ w, W w^2 ∂S.law ≤ S.M^2)
    (size : ∀ w, S.Good (cutBits 0 w) → |f w| ≤ 4*(SparseEdge.size n)^3 * |W w|) :
    ‖ex S.law S.vertex F f-S.raw F f‖ ≤ L*(S.ν/S.T) := by
  classical
  obtain ⟨p,m,d1,dm,r,s⟩ := S.facts
  have t := S.Tp; have l := hF.nonneg
  let D (w : Sample (n+1)) := S.active (cutBits 0 w)-S.vertex.g w
  have pt (w) : ‖F (S.vertex.y w)*((S.vertex.g w*f w : ℝ) : ℂ) -
      F (S.vertex.y w)*((S.active (cutBits 0 w)*f w : ℝ) : ℂ)‖ ≤
      L*(4*(SparseEdge.size n)^3)*(S.ν^32*W w^2+(1/S.ν^32)*D w) := by
    rw [← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases h : S.Good (cutBits 0 w)
    · have a : S.active (cutBits 0 w) = 1 := ite_eq_left h
      have v : S.vertex.g w = 0 ∨ S.vertex.g w = 1 := (ite_eq_or_eq _ _ _).symm
      rcases v with g|g
      · rw [a,g,zero_mul,one_mul,zero_sub,abs_neg,show D w = 1 by simp [D,a,g]]
        have b : |W w| ≤ S.ν^32*W w^2+1/S.ν^32 := by
          rw [abs_le]
          constructor <;> field_simp <;> nlinarith [sq_nonneg (S.ν^32*W w-1), sq_nonneg (S.ν^32*W w+1)]
        rw [mul_one,mul_assoc]
        have := size_pos n
        exact mul_le_mul (hF.val _) ((size w h).trans (by gcongr)) (abs_nonneg _) l
      · rw [a,g,sub_self,abs_zero,mul_zero,show D w = 0 by simp [D,a,g]]
        have := size_pos n; positivity
    · have a : S.active (cutBits 0 w) = 0 := ite_eq_right h
      have g : S.vertex.g w = 0 := ite_eq_right (fun k => h k.1)
      rw [a,g,sub_self,abs_zero,mul_zero,show D w = 0 by simp [D,a,g]]
      have := size_pos n; positivity
  change ‖(∫ _, _ ∂S.law)-∫ _, _ ∂S.law‖ ≤ _
  rw [← FiniteMean.sub]
  refine (FiniteMean.norm_le pt).trans ?_
  rw [integral_const_mul, FiniteMean.add, integral_const_mul, integral_const_mul]
  have h : (∫ w, D w ∂S.law) ≤ S.ν^64 := S.gate_loss
  have := size_pos n
  grw [w2,h]
  rw [mul_assoc, S.size_inv]
  refine mul_le_mul_of_nonneg_left ?_ l
  rw [mul_add]
  have a : 4*(1/S.ν^4)^3*(S.ν^32*S.M^2) ≤ S.ν/S.T/2 := by scale
  have b : 4*(1/S.ν^4)^3*(1/S.ν^32*S.ν^64) ≤ S.ν/S.T/2 := by scale
  linarith

end SparseEdge.MicroLaw.Balance.Site
