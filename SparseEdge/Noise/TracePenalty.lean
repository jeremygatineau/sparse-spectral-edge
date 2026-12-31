module

public import SparseEdge.Noise.TraceLists

@[expose] public section


/-! # A single penalty for large Gaussian forms and large degrees

The mark of a list is its squared Gaussian image divided by the width and a trace
scale. Its hundredth moment is small even before excluding any exceptional lists.
Using these moments themselves as the penalty avoids conditioning on a truncation. -/
noncomputable section
open MeasureTheory Matrix Finset Real
open scoped NNReal ComplexConjugate
namespace SparseEdge.TraceLaw.Noisy.Trial
open MicroLaw MicroLaw.Drift MicroLaw.Signed MicroLaw.Signed.NoisyClose Green Green.Micro Resolvent SingularValues
open MicroLaw.Balance.Site.Data (listDeg listDeg_tail listDeg_nonneg)
variable {n : ℕ} {d : ℝ≥0} {L : ℝ} (S : Trial d n L)

def mark (N : Noise) (t w H : ℝ) (Q : Matrix (Fin n) (Fin n) ℂ) (g : RowG n N) :=
  ‖image w Q (rowDraw N t g)‖^2 / (w*H)

lemma mark_pos (N : Noise) (t : ℝ) {w H : ℝ} (hw : 0 < w) (hH : 0 < H)
    (Q : Matrix (Fin n) (Fin n) ℂ) (g : RowG n N) : 0 ≤ mark N t w H Q g := by
  unfold mark; positivity

lemma mark_le (N : Noise) (t : ℝ) {w H : ℝ} (hw : 0 < w) (hH : 0 < H)
    (Q : Matrix (Fin n) (Fin n) ℂ) (g : RowG n N) (x : Fin n → ℂ) :
    input w Q (x+rowDraw N t g) ≤ 2*input w Q x+2*(mark N t w H Q g*H) := by
  refine (input_add _ hw _ _).trans_eq ?_
  unfold mark; field_simp

lemma mark_moment (hmom : momC 2 + momC 100 ≤ L) (N : Noise) {w H : ℝ} (hw : 0 < w)
    (hH : 0 < H) (Q : Matrix (Fin n) (Fin n) ℂ) (hQ : normTrace (size n) w Q ≤ H) :
    Integrable (fun g => mark N S.t w H Q g ^ 100) (std _) ∧
    ∫ g, mark N S.t w H Q g ^ 100 ∂std _ ≤ 1/(size n)^20 := by
  have np := size_pos n
  have hn := one_le_size n
  have m := Drift.row_moment N S.t Q hw 99
  have i := m.integrable
  have b := (integral_mono i i.abs fun _ => le_abs_self _).trans m.le
  have hm : momC 100 ≤ L := by linarith [momC_nonneg 2]
  have := momC_nonneg 100
  have L1 := S.L1
  have nL := S.size_le
  have v : S.t^2*reg w Q/(w*H) ≤ size n^(-(3/8):ℝ) := by
    have u := (div_le_iff₀ (mul_pos np hw)).mp hQ
    rw [t,mul_pow,Real.sq_sqrt S.admissible.1]
    calc _ ≤ (size n^(-(3/4):ℝ))^2*size n^(1/8:ℝ)*(H*(size n*w))/(w*H) := by
          have := reg_nonneg hw Q; have := S.admissible.1; have := S.admissible.2
          gcongr
      _ = _ := by scale []
  simp only [mark,div_pow]
  refine ⟨i.div_const _,?_⟩
  rw [integral_div]
  refine (div_le_div_of_nonneg_right b (by positivity)).trans ?_
  change momC 100*(S.t^2*reg w Q)^100/(w*H)^100 ≤ _
  rw [mul_div_assoc, ← div_pow]
  have := reg_nonneg hw Q
  calc _ ≤ L*(size n^(-(3/8):ℝ))^100 := by gcongr
    _ ≤ _ := by scale [nL, L1, hn]

def flag (l : ℝ) (Y : Fin n → Bool) : ℝ := if l < listDeg Y then 1 else 0

lemma degree_mean : ∫ Y, flag S.l Y ∂bitLaw (Fin n) S.p ≤ 1/(size n)^20 := by
  have hp : (n:ℝ)*S.p.val ≤ d :=
    (mul_le_mul_of_nonneg_right (by unfold size; push_cast; linarith) S.p.2.1).trans S.edges
  have np := size_pos n
  rw [le_div_iff₀' (by positivity)]
  have b : ∫ Y, flag S.l Y ∂bitLaw (Fin n) S.p ≤ exp (2*d-S.l) := listDeg_tail hp S.l
  exact (mul_le_mul_of_nonneg_left (b.trans (by linarith [exp_pos (2*d-S.l)])) (by positivity)).trans S.tail

end SparseEdge.TraceLaw.Noisy.Trial
