module

public import SparseEdge.Balance.Mixed

@[expose] public section


/-! # From the conditional means to the moments of the balance

`Inputs` are the estimates which come from outside. Two depend on the law of the whole matrix: a matrix in the
trace box has small diagonals up to a probability Mν⁴, and the mean of the charge over the good minors is at
most Mν³/T. The third is the bound for the increment of the statistic. Given these, `Inputs.moments` proves all
fields of `Balance.Moments` with the constant M⁴.

Almost all fields say that the conditional mean of a statistic φ(b,y,x) is small on the good minors. `small_of`
proves them in one way. The cutoff on the lists is removed first (`gate_mean`): a long list has a probability below
every power of the size, and φ is at most a power of the size (`crude`). The bound A+B·charge of the conditional mean
comes from `Balance/Means` and `Balance/Mixed`. -/
noncomputable section
open MeasureTheory Matrix Finset Real
open scoped NNReal ComplexConjugate
namespace SparseEdge.MicroLaw.Balance.Site
open Drift Signed Signed.NoisyClose SingularValues Green Green.Micro Resolvent
open Balance.Site.Data (listDeg listDeg_nonneg listDeg_tail)
variable {Γ : Type*} [Fintype Γ] {n : ℕ} (S : Site Γ n)

/-- The estimates which depend on the law of the matrix, and the increment of the statistic. -/
structure Inputs (S : Site Γ n) : Prop where
  typical : S.minorLaw.real {b | Big S.T (S.pt b) ∧ ¬S.Cap b} ≤ S.M*S.ν^4
  full : S.law.real {w | Big S.T (S.pt w) ∧ ¬S.Cap w} ≤ S.M*S.ν^4
  direction : ∀ α, ∫ b, {b | S.Good b}.indicator (S.charge α) b ∂S.minorLaw ≤ S.M*(S.ν^3/S.T)
  step : ∀ w, S.vertex.g w = 1 → |S.stat w-S.stat (cutBits 0 w)| ≤ S.M^4*S.ν^2

/-- The minor and the two lists of the vertex are independent. -/
lemma split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] (φ : Sample n → (Fin n → Bool) → Bool × (Fin n → Bool) → E) :
    ∫ w, φ (cutBits 0 w) (low 0 w) (out 0 w) ∂S.law =
      ∫ b, ∫ y, ∫ x, φ b y x ∂Green.Micro.fresh n S.p ∂bitLaw (Fin n) S.p ∂S.minorLaw := vertex_split S.d S.T 0 φ

/-! ### Crude bounds, and the removal of the cutoff -/

include S in
/-- The size is large. -/
lemma size_large : 10^6 ≤ size n := by
  obtain ⟨_, _, _, _, _, _⟩ := S.facts; rw [S.size_inv]; scale

/-- The centered sum of a list, and the value of a bit. -/
lemma total_le (y : Fin n → Bool) : |S.total y| ≤ size n ∧ ∀ b, |S.val b| ≤ 2 := by
  have b1 (b) := (bit_le (p := S.p) S.deg b).2
  refine ⟨((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => b1 (y j))).trans (by simpa using le_size n),
    fun b => ?_⟩
  obtain ⟨_, _, _, _, _, _⟩ := S.facts
  obtain ⟨m0, m⟩ := S.μ_le
  exact (Size.add (b1 b) ((abs_of_nonneg m0).trans_le (m.trans (by scale : _ ≤ (1:ℝ))))).trans (by norm_num)

/-- On a good minor all statistics are at most a power of the size, for all lists. -/
lemma crude {b : Sample n} (h : S.Good b) (α : Idx Γ) (y : Fin n → Bool) (x : Bool × (Fin n → Bool)) :
    |S.a α b y| ≤ size n^3 ∧ |S.c α b y| ≤ size n^3 ∧ |S.tr α b| ≤ 1 ∧ ∀ i, ‖S.mix i α b y x‖ ≤ size n^5 := by
  obtain ⟨p, m, d1, dm, r, s⟩ := S.facts
  have t := S.Tp
  have N := S.size_large
  have ns := le_size n
  have form (α) (y : Fin n → Bool) : S.η α+(listDeg y+2*S.d)^2*(S.M*S.ν) ≤ size n^3 := by
    have deg : listDeg y ≤ size n := by
      refine (sum_le_sum (g := fun _ => (1:ℝ)) fun _ _ => by split <;> norm_num).trans (by simpa)
    have := listDeg_nonneg y
    have w1 : S.η α ≤ 1 := (S.η_bounds α).2.2.trans (by scale)
    have w2 : S.M*S.ν ≤ 1 := by scale
    calc _ ≤ 1+(size n+2*size n)^2*1 := by gcongr; exact S.d_le_size
      _ ≤ _ := by nlinarith [sq_nonneg (size n)]
  have C := (S.form_le h.2.1 α y).2.trans (form α y)
  have C0 : 0 ≤ S.c α b y := S.form_nonneg y
  obtain ⟨B0, B1⟩ := S.big_tr h.1 α
  refine ⟨(abs_of_nonneg (S.form_nonneg y)).trans_le ((S.form_le h.2.1 α y).1.trans (form α y)),
    (abs_of_nonneg C0).trans_le C, (abs_of_nonneg B0).trans_le (B1.trans (by scale)), fun i => ?_⟩
  have w := (kernel_ward (herm_isHermitian (S.Q α b)) (S.ηp α) i (Deletion.column S.val y)).1
  rw [Deletion.column_input] at w
  simp only [← coef_kernel] at w
  have w : 1+∑ j, ‖Deletion.coef S.val (herm (S.Q α b)) (S.η α) y i j‖^2 ≤ size n^4 := by
    have := (le_div_iff₀' (S.ηp α)).2 (w.trans C)
    refine this.trans ?_
    rw [div_le_iff₀ (S.ηp α)]
    have : 1/size n ≤ S.η α := le_trans (by rw [S.size_inv]; scale) (S.η_bounds α).2.1
    calc size n^3 = size n^4*(1/size n) := by field_simp
      _ ≤ _ := by gcongr
  have c1 : ‖(![1, 0] : Fin 2 → ℂ) i‖ ≤ 1 := by fin_cases i <;> simp
  have v (b) : ‖(S.val b:ℂ)‖ ≤ 2 := (Complex.norm_real _).trans_le ((S.total_le y).2 b)
  calc _ ≤ 2*1+∑ j, 2*(1+‖Deletion.coef S.val (herm (S.Q α b)) (S.η α) y i j‖^2) := by
        refine norm_add_le_of_le (Size.norm_mul (v _) c1) (norm_sum_le_of_le _ fun j _ => Size.norm_mul (v _) ?_)
        nlinarith [sq_nonneg (‖Deletion.coef S.val (herm (S.Q α b)) (S.η α) y i j‖-1)]
    _ ≤ 2+2*(size n+size n^4) := by
        rw [← mul_sum, sum_add_distrib]; simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        linarith
    _ ≤ _ := by nlinarith [pow_pos (size_pos n) 4, pow_le_pow_right₀ (by linarith : 1 ≤ size n) (show 1 ≤ 4 by decide)]

/-- The indicator of a long list. -/
def tooLong (y : Fin n → Bool) : ℝ := if S.l < listDeg y then 1 else 0

/-- Long lists have a probability below every power of the size which is used here. -/
lemma tooLong_mean : ∫ y, S.tooLong y ∂bitLaw (Fin n) S.p ≤ S.ν^64/2 ∧
    ∫ x : Bool × (Fin n → Bool), S.tooLong x.2 ∂Green.Micro.fresh n S.p ≤ S.ν^64/2 := by
  have one : ∫ y, S.tooLong y ∂bitLaw (Fin n) S.p ≤ S.ν^64/2 := by
    refine (listDeg_tail S.mean_le.2 S.l).trans ?_
    have := S.tail
    have p := S.νp
    rw [S.size_inv, one_div, inv_pow, inv_mul_le_iff₀ (by positivity)] at this
    linarith [show (S.ν^4)^16 = S.ν^64 by ring]
  refine ⟨one, ?_⟩
  rw [Green.Micro.fresh, integral_prod _ Integrable.of_finite]
  simpa using one

/-- A minor with a high degree is as unlikely. -/
lemma thick_mean : ∃ f : Sample n → ℝ, (∀ b, 0 ≤ f b ∧ (¬Thin b S.l → 1 ≤ f b)) ∧ ∫ b, f b ∂S.minorLaw ≤ S.ν^60 := by
  have t0 (y : Fin n → Bool) : 0 ≤ S.tooLong y := by unfold tooLong; split <;> norm_num
  have t1 (y : Fin n → Bool) (h : ¬listDeg y ≤ S.l) : 1 ≤ S.tooLong y := by
    rw [tooLong, ite_eq_left (not_le.1 h)]
  refine ⟨fun b => ∑ i, (S.tooLong (b i)+S.tooLong fun j => b j i), fun b => ⟨sum_nonneg fun i _ =>
    add_nonneg (t0 _) (t0 _), fun h => ?_⟩, ?_⟩
  · obtain ⟨i, hi⟩ := not_forall.1 h
    refine le_trans ?_ (single_le_sum (fun i _ => add_nonneg (t0 (b i)) (t0 fun j => b j i)) (mem_univ i))
    rcases not_and_or.1 hi with q|q
    · linarith [t1 _ q, t0 fun j => b j i]
    · linarith [t1 _ q, t0 (b i)]
  have row (i : Fin n) : ∫ b, S.tooLong (b i) ∂S.minorLaw = ∫ y, S.tooLong y ∂bitLaw (Fin n) S.p :=
    integral_comp_eval (μ := fun _ : Fin n => bitLaw (Fin n) S.p) (measurable_of_finite S.tooLong).aestronglyMeasurable
  have col (i : Fin n) : ∫ b, S.tooLong (fun j => b j i) ∂S.minorLaw = ∫ y, S.tooLong y ∂bitLaw (Fin n) S.p := by
    let τ (b : Sample n) : Sample n := fun i j => b j i
    have e : S.minorLaw.map τ = S.minorLaw :=
      entries_exchange (n := n) (ProbabilityTheory.bernoulliMeasure true false S.p) (Equiv.prodComm _ _)
    have r := integral_map (μ := S.minorLaw) (φ := τ) (f := fun b => S.tooLong (b i))
      (measurable_of_finite _).aemeasurable (measurable_of_finite _).aestronglyMeasurable
    rw [e, row] at r
    exact r.symm
  mean_simp [row, col]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc _ ≤ size n*(S.ν^64/2+S.ν^64/2) := by
        gcongr
        exacts [add_nonneg (integral_nonneg t0) (integral_nonneg t0), (size_pos n).le, le_size n,
          S.tooLong_mean.1, S.tooLong_mean.1]
    _ = S.ν^60 := by linear_combination S.ν^60*S.size_eq

/-- The cutoff is one unless the minor is bad or a list is long. -/
lemma gate_le (b : Sample n) (y : Fin n → Bool) (x : Bool × (Fin n → Bool)) : 0 ≤ S.gate b y x ∧ S.gate b y x ≤ 1 ∧
    (S.Good b → 1-S.gate b y x ≤ S.tooLong y+S.tooLong x.2) := by
  classical
  unfold gate tooLong Short
  refine ⟨by split <;> norm_num, by split <;> norm_num, fun h => ?_⟩
  by_cases a : listDeg y ≤ S.l <;> by_cases c : listDeg x.2 ≤ S.l <;> simp [h, a, c, not_lt.2, not_le.1]

/-- **Removal of the cutoff.** -/
lemma gate_mean {b : Sample n} (h : S.Good b) {φ : (Fin n → Bool) → Bool × (Fin n → Bool) → ℝ}
    (hφ : ∀ y x, |φ y x| ≤ 8*size n^9) :
    |(∫ y, ∫ x, S.gate b y x*φ y x ∂Green.Micro.fresh n S.p ∂bitLaw (Fin n) S.p)-
      ∫ y, ∫ x, φ y x ∂Green.Micro.fresh n S.p ∂bitLaw (Fin n) S.p| ≤ S.ν^16 := by
  obtain ⟨p, _, _, _, _, _⟩ := S.facts
  have w : 8*size n^9*S.ν^64 ≤ S.ν^16 := by rw [S.size_inv]; scale
  have R0 : 0 ≤ 8*size n^9 := by have := size_pos n; positivity
  generalize 8*size n^9 = R at *
  simp only [← FiniteMean.sub]
  refine (FiniteMean.abs_le (g := fun y => R*(S.tooLong y+S.ν^64/2)) fun y =>
    (FiniteMean.abs_le (g := fun x => R*(S.tooLong y+S.tooLong x.2)) fun x => ?_).trans ?_).trans ?_
  · obtain ⟨-, g1, g2⟩ := S.gate_le b y x
    rw [show S.gate b y x*φ y x-φ y x = -((1-S.gate b y x)*φ y x) by ring, abs_neg, mul_comm R]
    exact Size.mul ((abs_of_nonneg (by linarith)).trans_le (g2 h)) (hφ y x)
  · mean_simp
    gcongr
    exact S.tooLong_mean.2
  · mean_simp
    linarith [mul_le_mul_of_nonneg_left S.tooLong_mean.1 R0]

/-- **One field.** -/
lemma small_of (H : S.Inputs) {φ : Sample n → (Fin n → Bool) → Bool × (Fin n → Bool) → ℝ}
    (hφ : ∀ b, S.Good b → ∀ y x, |φ b y x| ≤ 8*size n^9) (α : Idx Γ) {A B ε : ℝ} (A0 : 0 ≤ A) (B0 : 0 ≤ B)
    (est : ∀ b, S.Good b → |∫ y, ∫ x, φ b y x ∂Green.Micro.fresh n S.p ∂bitLaw (Fin n) S.p| ≤ A+B*S.charge α b)
    (room : A+B*(S.M*(S.ν^3/S.T))+S.ν^16 ≤ ε) :
    Small S.law S.vertex S.T (fun w => φ (cutBits 0 w) (low 0 w) (out 0 w)) ε := by
  classical
  intro F L hF
  have p := S.νp
  have L0 := hF.nonneg
  let I (b : Sample n) := ∫ y, ∫ x, S.gate b y x*φ b y x ∂Green.Micro.fresh n S.p ∂bitLaw (Fin n) S.p
  have e : ex S.law S.vertex F (fun w => φ (cutBits 0 w) (low 0 w) (out 0 w)) =
      ∫ b, F (S.pt b)*(I b:ℂ) ∂S.minorLaw := by
    refine (S.split fun b y x => F (S.pt b)*((S.gate b y x*φ b y x : ℝ) : ℂ)).trans ?_
    simp only [integral_const_mul, integral_complex_ofReal, I]
  rw [e]
  have pt (b : Sample n) : ‖F (S.pt b)*(I b:ℂ)‖ ≤ L*(A+S.ν^16+B*{b | S.Good b}.indicator (S.charge α) b) := by
    refine Size.norm_mul (hF.val _) ((Complex.norm_real _).trans_le ?_)
    by_cases h : S.Good b
    · rw [Set.indicator_of_mem (show b ∈ {b | S.Good b} from h)]
      have a := S.gate_mean h (hφ b h)
      have c := est b h
      rw [Real.norm_eq_abs]
      have := abs_add_le (I b-∫ y, ∫ x, φ b y x ∂Green.Micro.fresh n S.p ∂bitLaw (Fin n) S.p)
        (∫ y, ∫ x, φ b y x ∂Green.Micro.fresh n S.p ∂bitLaw (Fin n) S.p)
      rw [sub_add_cancel] at this
      linarith
    · rw [Set.indicator_of_notMem (show b ∉ {b | S.Good b} from h)]
      have : I b = 0 := by simp [I, gate, h]
      rw [this, norm_zero]; positivity
  integrate pt
  gcongr
  linarith [mul_le_mul_of_nonneg_left (H.direction α) B0]

/-! ### The moments of the balance -/

/-- The outgoing list has the same law as the incoming list. -/
lemma fresh_snd (f : (Fin n → Bool) → ℝ) :
    ∫ x : Bool × (Fin n → Bool), f x.2 ∂Green.Micro.fresh n S.p = ∫ y, f y ∂bitLaw (Fin n) S.p := by
  rw [Green.Micro.fresh, integral_prod _ Integrable.of_finite]; simp

/-- The second moment of e and v at a good minor. -/
lemma mix_second {b : Sample n} (h : S.Good b) (i : Fin 2) (α : Idx Γ) :
    ∫ y, ∫ x, ‖S.mix i α b y x‖^2 ∂Green.Micro.fresh n S.p ∂bitLaw (Fin n) S.p ≤
      45*(S.ν^2/S.T)+32*(S.d*(S.ν/S.T)*S.charge α b) := by
  obtain ⟨p, m, d1, dm, r, s⟩ := S.facts
  have t := S.Tp
  obtain ⟨-, -, -, e⟩ := S.mix_moments i α b
  have C := (S.mean_near h α).2.2.2.2.2
  have w : 4*(S.d*S.ν^8) ≤ S.ν^2/S.T := by scale
  have := mul_le_mul_of_nonneg_left C (by positivity : 0 ≤ 4*(S.ν/S.T))
  unfold meanSq at e
  linarith [show 4*(S.ν/S.T)*(11*S.ν) = 44*(S.ν^2/S.T) by ring]

variable {S}

/-- The exceptional events. -/
lemma Inputs.lost (H : S.Inputs) : S.law.real {w | Big S.T (S.vertex.y w) ∧ S.vertex.g w = 0} ≤ S.M^4*S.ν^4 ∧
    S.law.real {w | Box S.T (S.vertex.x w) ∧ S.vertex.s w = 0} ≤ S.M^4*S.ν^4 := by
  classical
  obtain ⟨p, m, d1, dm, r, s⟩ := S.facts
  have w1 : S.M*S.ν^4 ≤ S.M^4*S.ν^4/2 := by scale
  have w2 : S.ν^64 ≤ S.M^4*S.ν^4/4 := by scale
  have w3 : S.ν^60 ≤ S.M^4*S.ν^4/4 := by scale
  constructor
  · obtain ⟨f, f0, f1⟩ := S.thick_mean
    let E := {b : Sample n | Big S.T (S.pt b) ∧ ¬S.Cap b}
    have pt (w : Sample (n+1)) : {w | Big S.T (S.vertex.y w) ∧ S.vertex.g w = 0}.indicator (1 : Sample (n+1) → ℝ) w ≤
        E.indicator 1 (cutBits 0 w)+f (cutBits 0 w)+S.tooLong (low 0 w)+S.tooLong (out 0 w).2 := by
      have l (y : Fin n → Bool) : 0 ≤ S.tooLong y := by unfold tooLong; split <;> norm_num
      have e0 : 0 ≤ E.indicator (1 : Sample n → ℝ) (cutBits 0 w) := Set.indicator_nonneg (fun _ _ => zero_le_one) _
      by_cases hw : Big S.T (S.vertex.y w) ∧ S.vertex.g w = 0
      swap
      · rw [Set.indicator_of_notMem (by exact hw)]; linarith [l (low 0 w), l (out 0 w).2, (f0 (cutBits 0 w)).1]
      rw [Set.indicator_of_mem (by exact hw), Pi.one_apply]
      by_cases c : S.Cap (cutBits 0 w)
      · by_cases q : Thin (cutBits 0 w) S.l
        · have := (S.gate_le _ (low 0 w) (out 0 w)).2.2 ⟨hw.1, c, q⟩
          have g : S.gate (cutBits 0 w) (low 0 w) (out 0 w) = 0 := hw.2
          linarith [(f0 (cutBits 0 w)).1]
        · linarith [(f0 (cutBits 0 w)).2 q, l (low 0 w), l (out 0 w).2]
      · rw [Set.indicator_of_mem (show cutBits 0 w ∈ E from ⟨hw.1, c⟩), Pi.one_apply]
        linarith [l (low 0 w), l (out 0 w).2, (f0 (cutBits 0 w)).1]
    rw [← integral_indicator_one (Set.toFinite _).measurableSet]
    refine (FiniteMean.mono pt).trans ?_
    rw [S.split fun b y x => E.indicator 1 b+f b+S.tooLong y+S.tooLong x.2]
    mean_simp
    rw [integral_indicator_one (Set.toFinite _).measurableSet]
    linarith [H.typical, S.tooLong_mean.1, S.tooLong_mean.2]
  · refine (measureReal_mono fun w hw => ?_).trans (H.full.trans (w1.trans (half_le_self (by positivity))))
    refine ⟨fun α => ⟨le_trans (by norm_num) (hw.1 α).1, (hw.1 α).2.trans (by norm_num)⟩, fun c => ?_⟩
    have : S.vertex.s w = 1 := ite_eq_left fun α k => c α (.inl k)
    rw [hw.2] at this; norm_num at this

/-- The mean of the squared bilinear forms. -/
lemma Inputs.ward (H : S.Inputs) : ∫ w, S.vertex.g w*S.vertex.Z w ∂S.law ≤ S.M^4*(S.ν^2/S.T) := by
  classical
  obtain ⟨p, m, d1, dm, r, s⟩ := S.facts
  have t := S.Tp
  have one (i : Fin 2) (α : Idx Γ) : ∫ w, S.vertex.g w*‖S.mix i α (cutBits 0 w) (low 0 w) (out 0 w)‖^2 ∂S.law ≤
      46*(S.ν^2/S.T) := by
    refine (S.split fun b y x => S.gate b y x*‖S.mix i α b y x‖^2).trans_le ?_
    have pt (b) : ∫ y, ∫ x, S.gate b y x*‖S.mix i α b y x‖^2 ∂Green.Micro.fresh n S.p ∂bitLaw (Fin n) S.p ≤
        45*(S.ν^2/S.T)+32*(S.d*(S.ν/S.T))*{b | S.Good b}.indicator (S.charge α) b := by
      by_cases h : S.Good b
      · rw [Set.indicator_of_mem (show b ∈ {b | S.Good b} from h)]
        refine (FiniteMean.mono fun y => FiniteMean.mono fun x =>
          mul_le_of_le_one_left (sq_nonneg _) (S.gate_le b y x).2.1).trans ((S.mix_second h i α).trans_eq (by ring))
      · rw [Set.indicator_of_notMem (show b ∉ {b | S.Good b} from h)]
        have := S.dp
        simp only [gate, h, false_and, ite_false, zero_mul, integral_zero]; positivity
    integrate pt
    have w : 32*(S.d*(S.ν/S.T))*(S.M*(S.ν^3/S.T)) ≤ S.ν^2/S.T := by scale
    linarith [mul_le_mul_of_nonneg_left (H.direction α) (by positivity : 0 ≤ 32*(S.d*(S.ν/S.T)))]
  have e (w) : S.vertex.g w*S.vertex.Z w = ∑ α, (S.vertex.g w*‖S.mix 0 α (cutBits 0 w) (low 0 w) (out 0 w)‖^2+
      S.vertex.g w*‖S.mix 1 α (cutBits 0 w) (low 0 w) (out 0 w)‖^2) := by
    simp only [Vertex.Z, mul_sum, mul_add]; rfl
  simp only [e]
  mean_simp
  refine (sum_le_sum fun α _ => add_le_add (one 0 α) (one 1 α)).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  have c := S.M_large.2.2.2.1
  have w : S.M*(S.ν^2/S.T) ≤ S.M^4*(S.ν^2/S.T) := by scale
  have : 0 < S.ν^2/S.T := by positivity
  nlinarith [mul_le_mul_of_nonneg_right c this.le]

/-- The defect of Θ at the half width. -/
lemma half (W : Pt (Idx Γ) → ℝ) (hW : ∀ p, 0 ≤ W p) (α : Idx Γ) (hα : prim α) :
    ∫ w, W (S.vertex.y w)*(S.vertex.g w*|S.vertex.A α w*S.vertex.C α w-S.vertex.Θ α w|) ∂S.law ≤
      S.M^4*(S.ν^2/S.T)*∫ w, W (S.vertex.y w)*
        (S.vertex.g w*(|(S.vertex.y w).1 (aux α)|+|(S.vertex.y w).1 α|)) ∂S.law := by
  classical
  obtain ⟨p, m, d1, dm, r, s⟩ := S.facts
  have t := S.Tp; have dp := S.dp
  let E (b : Sample n) (y : Fin n → Bool) (x : Bool × (Fin n → Bool)) :=
    2*((√2*S.a (aux α) b x.2-S.a α b x.2)*S.c α b y+(√2*S.c (aux α) b y-S.c α b y)*S.a α b x.2)
  let one (b : Sample n) : ℝ := if S.Good b then 1 else 0
  let V (b : Sample n) := |(S.pt b).1 (aux α)|+|(S.pt b).1 α|
  have pt (w : Sample (n+1)) : W (S.vertex.y w)*(S.vertex.g w*|S.vertex.A α w*S.vertex.C α w-S.vertex.Θ α w|) ≤
      W (S.pt (cutBits 0 w))*one (cutBits 0 w)*E (cutBits 0 w) (low 0 w) (out 0 w) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ (S.defect w α hα) (abs_nonneg _) ?_) (hW _)
    · change S.gate _ _ _ ≤ _
      simp only [one]
      split
      · exact (S.gate_le _ _ _).2.1
      · simp [gate, *]
    · simp only [one]; split <;> norm_num
  refine (FiniteMean.mono pt).trans ?_
  rw [S.split fun b y x => W (S.pt b)*one b*E b y x]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (S.split fun b y x => W (S.pt b)*(S.gate b y x*V b)).ge (by positivity))
  rw [← integral_const_mul]
  refine FiniteMean.mono fun b => ?_
  simp only [integral_const_mul, integral_mul_const]
  by_cases h : S.Good b
  swap
  · simp [one, h, gate]
  -- the mean of the defect, and the mass of the cutoff
  have G : 1/2 ≤ ∫ y, ∫ x, S.gate b y x ∂Green.Micro.fresh n S.p ∂bitLaw (Fin n) S.p := by
    have a := S.gate_mean h (φ := fun _ _ => 1) fun _ _ => by
      rw [abs_one]; nlinarith [one_le_pow₀ (n := 9) (by linarith [S.size_large] : 1 ≤ size n)]
    simp only [mul_one, FiniteMean.const] at a
    have : S.ν^16 ≤ 1/2 := by scale
    linarith [(abs_le.1 a).1]
  have mE : ∫ y, ∫ x, E b y x ∂Green.Micro.fresh n S.p ∂bitLaw (Fin n) S.p ≤ 200*(S.d*(S.ν^2/S.T))*V b := by
    obtain ⟨⟨-, -, -, a0, a1⟩, ⟨-, -, -, c0, c1⟩⟩ := S.mean_near h α
    obtain ⟨ha, hc⟩ := S.mean_half hα b
    have e : ∫ y, ∫ x, E b y x ∂Green.Micro.fresh n S.p ∂bitLaw (Fin n) S.p =
        2*((√2*(∫ y, S.a (aux α) b y ∂bitLaw (Fin n) S.p)-∫ y, S.a α b y ∂bitLaw (Fin n) S.p)*
            (∫ y, S.c α b y ∂bitLaw (Fin n) S.p)+
          (√2*(∫ y, S.c (aux α) b y ∂bitLaw (Fin n) S.p)-∫ y, S.c α b y ∂bitLaw (Fin n) S.p)*
            (∫ y, S.a α b y ∂bitLaw (Fin n) S.p)) := by
      simp only [E]
      mean_simp [S.fresh_snd]
    have tr : √2*S.tr (aux α) b-S.tr α b ≤ 2*(S.ν/S.T)*V b := by
      have k : √2*√(wd (aux α)) = √(wd α) := by
        rw [← sqrt_mul zero_le_two]; congr 1; simp [wd, aux, show α.2.2 = false from hα]; ring
      have k2 := (width α).2.2
      have e : √2*S.tr (aux α) b-S.tr α b = √(wd α)*(S.ν/S.T)*((S.pt b).1 (aux α)-(S.pt b).1 α) := by
        rw [S.tr_eq, S.tr_eq, ← k]; unfold rt ratio; field_simp; ring
      have v : (S.pt b).1 (aux α)-(S.pt b).1 α ≤ V b := (le_abs_self _).trans (abs_sub _ _)
      rw [e]
      calc _ ≤ √(wd α)*(S.ν/S.T)*V b := by gcongr
        _ ≤ _ := by gcongr
    have two {u v : ℝ} (hu : u ≤ 2*S.d*(√2*S.tr (aux α) b-S.tr α b)) (v0 : 0 ≤ v) (hv : v ≤ 11*S.ν) :
        u*v ≤ 44*(S.d*(S.ν^2/S.T))*V b := by
      calc u*v ≤ 2*S.d*(2*(S.ν/S.T)*V b)*(11*S.ν) := by
            refine mul_le_mul (hu.trans (by gcongr)) hv v0 (by positivity)
        _ = _ := by ring
    rw [e]
    linarith [two ha c0 c1, two hc a0 a1, show 0 ≤ S.d*(S.ν^2/S.T)*V b by positivity]
  have w : 400*(S.d*(S.ν^2/S.T)) ≤ S.M^4*(S.ν^2/S.T) := by scale
  have V0 : 0 ≤ V b := by positivity
  simp only [one, h, ite_true, mul_one]
  calc _ ≤ W (S.pt b)*(200*(S.d*(S.ν^2/S.T))*V b) := mul_le_mul_of_nonneg_left mE (hW _)
    _ ≤ W (S.pt b)*(S.M^4*(S.ν^2/S.T)*V b*(1/2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (hW _); linarith [mul_le_mul_of_nonneg_right w V0]
    _ ≤ W (S.pt b)*(S.M^4*(S.ν^2/S.T)*V b*∫ y, ∫ x, S.gate b y x ∂Green.Micro.fresh n S.p ∂bitLaw (Fin n) S.p) := by
        have := hW (S.pt b); gcongr
    _ = _ := by ring

/-- **The moments of the balance.** -/
theorem Inputs.moments (H : S.Inputs) :
    Moments S.law S.vertex (fun α => S.z α.1) wd aux prim S.T S.ν (S.M^4) S.d := by
  obtain ⟨p, m, d1, dm, r, s⟩ := S.facts
  have t := S.Tp; have dp := S.dp; have M0 : 0 < S.M := by linarith
  have N := S.size_large
  have n0 : 0 ≤ size n := by linarith
  have near {b} (h : S.Good b) (α) := (S.mean_near h α).2
  have nearA {b} (h : S.Good b) (α) := (S.mean_near h α).1
  -- the crude bounds
  have cc {b} (h : S.Good b) (α) (y) : |S.c α b y| ≤ size n^3 := (S.crude h α y (false, y)).2.1
  have ca {b} (h : S.Good b) (α) (y) : |S.a α b y| ≤ size n^3 := (S.crude h α y (false, y)).1
  have ct {b} (h : S.Good b) (α) : |S.tr α b| ≤ 1 := (S.crude h α (fun _ => false) (false, fun _ => false)).2.2.1
  have cm {b} (h : S.Good b) (i α y x) : |(conj (S.z α.1)*S.mix i α b y x).re| ≤ 2*size n^5 :=
    (re_conj_le _ _).trans (mul_le_mul (S.shift_le _) ((S.crude h α y x).2.2.2 i) (norm_nonneg _) two_pos.le)
  -- the last error in `small_of`
  have rest : S.ν^16 ≤ S.M^4*(S.ν^4/S.T)/4 := by scale
  have up : S.ν^4/S.T ≤ S.ν^3/S.T ∧ S.ν^3/S.T ≤ S.ν^2/S.T := by constructor <;> scale
  have M4 : 0 < S.M^4 := by positivity
  have rest3 : S.ν^16 ≤ S.M^4*(S.ν^3/S.T)/4 := rest.trans (by linarith [mul_le_mul_of_nonneg_left up.1 M4.le])
  have rest2 : S.ν^16 ≤ S.M^4*(S.ν^2/S.T)/4 := rest3.trans (by linarith [mul_le_mul_of_nonneg_left up.2 M4.le])
  have P4 : 0 ≤ S.M^4*(S.ν^4/S.T) := by positivity
  have P2 : 0 ≤ S.M^4*(S.ν^2/S.T) := by positivity
  have P3 : 0 ≤ S.M^4*(S.ν^3/S.T) := by positivity
  have linear (i : Fin 2) (α β : Idx Γ) : Small S.law S.vertex S.T (fun w => S.vertex.C α w*
      (conj (S.z β.1)*S.mix i β (cutBits 0 w) (low 0 w) (out 0 w)).re) (S.M^4*(S.ν^3/S.T)) := by
    refine S.small_of H (φ := fun b y x => S.c α b y*(conj (S.z β.1)*S.mix i β b y x).re) (fun b h y x => ?_) β
      (A := S.ν/S.T*(S.M^2*S.ν^2)+2*(S.d*S.ν^8)/(S.ν/S.T)) (B := 16*S.d) (by positivity) (by positivity)
      (fun b h => ?_) ?_
    · size [cc h α y, cm h i β y x]; ladder N
    · refine (S.mix_linear i β b (S.c α b) (l := S.ν/S.T) (by positivity)).trans ?_
      have := (abs_le.1 (S.mean_mul h α α).2).2
      simp only [← sq] at this
      have e : S.meanSq β b/(S.ν/S.T) = 2*(S.d*S.ν^8)/(S.ν/S.T)+16*S.d*S.charge β b := by
        unfold meanSq; field_simp
      rw [e, ← add_assoc]
      gcongr
    · have w₁ : S.ν/S.T*(S.M^2*S.ν^2) ≤ S.M^4*(S.ν^3/S.T)/4 := by scale
      have w₂ : 2*(S.d*S.ν^8)/(S.ν/S.T) ≤ S.M^4*(S.ν^3/S.T)/4 := by scale
      have w₃ : 16*S.d*(S.M*(S.ν^3/S.T)) ≤ S.M^4*(S.ν^3/S.T)/4 := by scale
      linarith
  refine ⟨H.lost.1, H.lost.2, H.ward, fun α β => ?_, fun α => ?_, fun β γ => ?_, fun α β γ => ?_, fun β => ?_,
    fun α β => linear 1 α β, fun α β => linear 0 α β, fun W hW α hα => S.half W hW α hα⟩
  · -- the product of two forms
    refine S.small_of H (φ := fun b y _ => S.c α b y*S.c β b y-S.tr α b*S.tr β b-S.overlap α β b/S.d)
      (fun b h y x => ?_) α (A := S.M^2*(S.ν^2/S.T)) (B := 0) (by positivity) le_rfl (fun b h => ?_) ?_
    · obtain ⟨o0, o1⟩ := S.overlap_le (Nat.le_succ n) (fun α k => h.2.1 α (.inl k)) α β
      have o : |S.overlap α β b/S.d| ≤ 1 := by
        rw [abs_of_nonneg (by positivity), div_le_one dp]
        exact o1.trans (le_trans (by scale) d1)
      size [cc h α y, cc h β y, ct h α, ct h β, o]; ladder N
    · mean_simp
      linarith [(S.mean_mul h α β).1]
    · have w : S.M^2*(S.ν^2/S.T) ≤ S.M^4*(S.ν^2/S.T)/2 := by scale
      linarith
  · -- the mean of a form
    have r0 : 0 < √(wd α) := sqrt_pos.2 (wd_bound α).1
    have η1 : √(wd α)*S.T*S.ν^3 ≤ 1 := (S.η_bounds α).2.2.trans (by scale)
    refine S.small_of H (φ := fun b y _ => S.c α b y-S.tr α b-S.ν^3*√(wd α)*S.T+S.T*S.ν^2*S.tr α b)
      (fun b h y x => ?_) α (A := S.ν^3/S.T) (B := 1) (by positivity) zero_le_one (fun b h => ?_) ?_
    · have w : S.T*S.ν^2 ≤ 1 := by scale
      have w' : |S.ν^3*√(wd α)*S.T| ≤ 1 := by rw [abs_of_pos (by positivity)]; linarith
      size [cc h α y, ct h α, w', (abs_of_pos (by positivity : 0 < S.T*S.ν^2)).trans_le w]; ladder N
    · mean_simp
      rw [one_mul]
      refine le_trans (le_of_eq (congrArg _ ?_)) (near h α).1
      rw [η]; ring
    · have w : S.M*(S.ν^3/S.T) ≤ S.M^4*(S.ν^3/S.T)/4 := by scale
      have w' : S.ν^3/S.T ≤ S.M^4*(S.ν^3/S.T)/4 := by scale
      linarith
  · -- a centered form of the outgoing list and a form of the incoming list
    refine S.small_of H (φ := fun b y x => (S.a β b x.2-S.tr β b)*S.c γ b y) (fun b h y x => ?_) β
      (A := 42*(S.T*S.ν^3)*(11*S.ν)) (B := 11*S.ν) (by positivity) (by positivity) (fun b h => ?_) ?_
    · size [ca h β x.2, ct h β, cc h γ y]; ladder N
    · mean_simp [S.fresh_snd]
      obtain ⟨-, -, -, c0, c1⟩ := near h γ
      exact (Size.mul (nearA h β).2.1 ((abs_of_nonneg c0).trans_le c1)).trans_eq (by ring)
    · have w : 42*(S.T*S.ν^3)*(11*S.ν) ≤ S.M^4*(S.ν^3/S.T)/4 := by scale
      have w' : 11*S.ν*(S.M*(S.ν^3/S.T)) ≤ S.M^4*(S.ν^3/S.T)/4 := by scale
      linarith
  · refine S.small_of H (φ := fun b y x => (S.a β b x.2-S.tr β b)*(S.c α b y*S.c γ b y)) (fun b h y x => ?_) β
      (A := 42*(S.T*S.ν^3)*(S.M^2*S.ν^2)) (B := S.M^2*S.ν^2) (by positivity) (by positivity) (fun b h => ?_) ?_
    · size [ca h β x.2, ct h β, cc h γ y, cc h α y]; ladder N
    · mean_simp [S.fresh_snd]
      exact (Size.mul (nearA h β).2.1 (S.mean_mul h α γ).2).trans_eq (by ring)
    · have w : 42*(S.T*S.ν^3)*(S.M^2*S.ν^2) ≤ S.M^4*(S.ν^4/S.T)/4 := by scale
      have w' : S.M^2*S.ν^2*(S.M*(S.ν^3/S.T)) ≤ S.M^4*(S.ν^4/S.T)/4 := by scale
      linarith
  · -- a linear term without a factor
    refine S.small_of H (φ := fun b y x => (conj (S.z β.1)*S.mix 1 β b y x).re) (fun b h y x => ?_) β
      (A := S.ν^2/S.T+2*(S.d*S.ν^8)/(S.ν^2/S.T)) (B := 16*S.d/S.ν) (by positivity) (by positivity)
      (fun b h => ?_) ?_
    · refine (cm h 1 β y x).trans ?_; ladder N
    · have := S.mix_linear 1 β b (fun _ => 1) (l := S.ν^2/S.T) (by positivity)
      simp only [one_mul, one_pow, FiniteMean.const, mul_one] at this
      refine this.trans (le_of_eq ?_)
      unfold meanSq; field_simp; ring
    · have w₁ : S.ν^2/S.T ≤ S.M^4*(S.ν^2/S.T)/4 := by scale
      have w₂ : 2*(S.d*S.ν^8)/(S.ν^2/S.T) ≤ S.M^4*(S.ν^2/S.T)/4 := by scale
      have w₃ : 16*S.d/S.ν*(S.M*(S.ν^3/S.T)) ≤ S.M^4*(S.ν^2/S.T)/4 := by scale
      linarith

end SparseEdge.MicroLaw.Balance.Site
