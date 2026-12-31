module

public import SparseEdge.Noise.TraceLinear

@[expose] public section


/-! # Conditional moments of the incoming and outgoing quadratic forms -/
noncomputable section
open MeasureTheory Matrix Finset Real
open scoped NNReal ComplexConjugate
namespace SparseEdge.TraceLaw.Noisy.Trial
open MicroLaw MicroLaw.Drift MicroLaw.Signed MicroLaw.Signed.NoisyClose Green Green.Micro Resolvent SingularValues
variable {n : ℕ} {d : ℝ≥0} {L : ℝ} (S : Trial d n L)

abbrev lawIn := listLaw n S.F S.p
abbrev rowInput (M : Draw n S.F) (x : S.Fresh) := input S.η (S.mat M) (S.row x.2)
abbrev colInput (M : Draw n S.F) (y : ListDraw n S.F) := input S.η (S.mat M)ᴴ (S.col y)
abbrev colWide (M : Draw n S.F) (y : ListDraw n S.F) := input S.u (S.mat M)ᴴ (S.col y)

lemma scale_var : S.t^2*size n = S.intensity/√(size n) := by
  have p := size_pos n
  unfold t
  rw [mul_pow,sq_sqrt S.admissible.1,mul_right_comm,div_eq_mul_one_div S.intensity,mul_comm _ S.intensity]
  congr 1
  scale []

lemma variance_eq : bitVar d S.p+S.t^2 = S.varianceSum/size n := by
  have p := size_pos n
  rw [varianceSum,← scale_var,alpha]
  field_simp

lemma gain (M : Draw n S.F) {w : ℝ} (hw : 0 < w) :
    S.t^2*reg w (S.mat M)/w = S.intensity/√(size n)*normTrace (size n) w (S.mat M) := by
  rw [reg_normTrace hw _ (size_pos n),← S.scale_var]
  field_simp

private lemma measurable_input (Q : Matrix (Fin n) (Fin n) ℂ) (F : Noise) (w : ℝ) :
    Measurable fun y : ListDraw n F => input w Q (S.bits y.1+rowDraw F S.t y.2) := by
  have m (j : Fin n) : Measurable fun y : ListDraw n F => S.bits y.1 j :=
    (measurable_of_finite fun y => S.bits y j).comp measurable_fst
  unfold input image rowDraw
  simp only [Pi.add_apply]
  fun_prop

set_option maxHeartbeats 1100000

lemma row_mean (M : Draw n S.F) :
    Integrable (S.rowInput M) S.ν ∧ ∫ x, S.rowInput M x ∂S.ν = S.mean M := by
  have he := S.ηp
  have np := size_pos n
  have i : Integrable (fun y => input S.η (S.mat M) (S.row y)) S.lawIn :=
    discrete_first (S.measurable_input _ _ _) fun x => (input_mean S.F S.t (S.mat M) he (S.bits x)).1
  refine ⟨i.comp_snd _,?_⟩
  unfold rowInput ν freshLaw
  rw [integral_fun_snd (fun y => input S.η (S.mat M) (S.row y)),probReal_univ,one_smul,integral_prod _ i]
  simp only [row, (input_mean S.F S.t (S.mat M) he _).2, (S.bit_inputs M _ he).1, FiniteMean.add, FiniteMean.const,
    outForm,quadratic_mean,quadMean,Stage.right_trace _ he, gain S M he]
  unfold mean varianceSum alpha B
  ring

lemma col_mean (M : Draw n S.F) {w : ℝ} (hw : 0 < w) :
    Integrable (fun y => input w (S.mat M)ᴴ (S.col y)) S.lawIn ∧
    ∫ y, input w (S.mat M)ᴴ (S.col y) ∂S.lawIn =
      w+S.varianceSum*normTrace (size n) w (S.mat M) := by
  have i : Integrable (fun y => input w (S.mat M)ᴴ (S.col y)) S.lawIn :=
    discrete_first (S.measurable_input _ (conjugated S.F) _) fun x => (input_mean (conjugated S.F) S.t (S.mat M)ᴴ hw (S.bits x)).1
  refine ⟨i,?_⟩
  rw [integral_prod _ i]
  have eq (x : Fin n → Bool) :
      ∫ g : RowG n S.F, input w (S.mat M)ᴴ (S.col (x,g)) ∂std _ =
        inForm d S.p (herm (S.mat M)) w x + S.t^2*reg w (S.mat M)ᴴ/w := by
    rw [← (S.bit_inputs M x hw).2]
    exact (input_mean (conjugated S.F) S.t (S.mat M)ᴴ hw (S.bits x)).2
  simp only [eq,FiniteMean.add,
    FiniteMean.const,reg_star hw,gain S M hw,in_mean d S.p hw]
  unfold varianceSum
  ring

lemma col_second (M : Draw n S.F) :
    let e := S.intensity/√(size n)*S.B M
    Integrable (fun y => S.colInput M y^2) S.lawIn ∧
    ((∫ y, S.colInput M y^2 ∂S.lawIn) - S.sq M) ∈ Set.Icc 0 (6*S.bitMean M*e+momC 2*e^2) := by
  intro e
  have he := S.ηp
  have i : Integrable (fun y => S.colInput M y^2) S.lawIn :=
    discrete_first ((S.measurable_input _ (conjugated S.F) _).pow_const 2)
      fun x => (input_moment (conjugated S.F) S.t (S.mat M)ᴴ he (S.bits x)).1
  refine ⟨i,?_⟩
  rw [integral_prod _ i,sq,← FiniteMean.sub]
  have one (x : Fin n → Bool) :
      (∫ g, S.colInput M (x,g)^2 ∂std _)-S.inc M x^2 ∈ Set.Icc 0 (6*S.inc M x*e+momC 2*e^2) := by
    have h := (input_moment (conjugated S.F) S.t (S.mat M)ᴴ he (S.bits x)).2
    rw [(S.bit_inputs M x he).2,reg_star he,S.gain M he] at h
    exact h
  refine ⟨integral_nonneg fun x => (one x).1,(FiniteMean.mono fun x => (one x).2).trans_eq ?_⟩
  simp only [FiniteMean.add,integral_mul_const,integral_const_mul,FiniteMean.const,inc,in_mean d S.p he]

end SparseEdge.TraceLaw.Noisy.Trial
