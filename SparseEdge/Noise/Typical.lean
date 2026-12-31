module

public import SparseEdge.Noise.Bound
public import SparseEdge.Noise.Diagonal
public import SparseEdge.Noise.Law

@[expose] public section


/-! # The regular event is typical

The comparison of `Noise/Bound` needs small diagonal entries of the resolvents at the widths of the test and
at one larger width, and a bound for the count at the larger width. By `noisy_diagonals` the diagonal is bounded
through the count, for every tilted matrix with independent Gaussian noise. So by `typical_of_trace` only the count
at the larger width remains as a hypothesis. The matrices there are not divided by `a`. The rescaling is
`scale_res`, and `noisy_event` writes the interpolated law as the probability of an event. -/
open MeasureTheory ProbabilityTheory Matrix Finset Function Filter Topology
open scoped Matrix.Norms.Frobenius ContDiff
noncomputable section
namespace SparseEdge.MicroLaw.Replace
open Green SingularValues Resolvent Drift

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {J : Γ → Type*} [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)]
  {η : ∀ r, J r → ℝ} {n : ℕ} {d a s u : ℝ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

/-- The bound for the diagonal of the resolvent at width `u`, if the count is at most `K`. -/
def diagLimit (n : ℕ) (a u c K : ℝ) := c*((1+K)/(n*u)+a^2*u)

/-- The bound on the diagonal after rescaling. -/
lemma scale_diag (Q : Mat) (ha : 0 < a) (hu : 0 < u) {c K : ℝ} (hc : 0 ≤ c)
    (h : ¬HighDiag ((a:ℂ) • Q) (a*u) n c) (hk : reg u Q ≤ K) (i : Fin n ⊕ Fin n) :
    (res u Q i i).im ≤ diagLimit n a u c K := by
  obtain ⟨e, f⟩ := scale_res hu Q ha
  have b := le_of_not_gt fun b => h ⟨i, b⟩
  rw [e, f, Matrix.smul_apply, smul_eq_mul, ← Complex.ofReal_inv, Complex.im_ofReal_mul, inv_mul_le_iff₀ ha] at b
  have np : (0:ℝ) < n := by exact_mod_cast i.elim Fin.pos Fin.pos
  calc _ ≤ c*((1+reg u Q)/(n*u)+a^2*u) := b.trans_eq (by field_simp)
    _ ≤ _ := by unfold diagLimit; gcongr

/-! ### Events under the interpolated law -/

/-- The coins and the Gaussian coordinates of all shifts. -/
abbrev JointSample (Γ : Type*) (Z : Γ → Noise) (n : ℕ) := Sample n × (Coord Γ (Fin n) Z → ℝ)

/-- The joint law of the tilted coins and the Gaussian coordinates. -/
abbrev jointLaw (d s : ℝ) (Z : Γ → Noise) (n : ℕ) : Measure (JointSample Γ Z n) :=
  (bernoulliMatrix n (tilt d s n)).prod (std _)

set_option linter.unusedSectionVars false in
/-- The mean of the indicator of an open set is the probability of an event for the joint law. -/
lemma noisy_event (d a s : ℝ) (z : Γ → ℂ) (Z : Γ → Noise) {S : Set (Space Γ (Fin n))}
    (hS : IsOpen S) :
    noisy d a z Z n s (S.indicator fun _ => 1) =
      (jointLaw d s Z n).real {x | draw d a z Z n s x.1 x.2 ∈ S} := by
  have hm : Measurable fun x : JointSample Γ Z n => draw d a z Z n s x.1 x.2 := by
    refine measurable_from_prod_countable_right fun A => Measurable.prodMk (measurable_pi_iff.2 fun r => ?_)
      (measurable_const (a := score d (tilt d s n) A))
    have proj : Measurable fun g : Coord Γ (Fin n) Z → ℝ => fun k => g ⟨r, k⟩ :=
      measurable_pi_iff.2 fun k => measurable_pi_apply (⟨r, k⟩ : Coord Γ (Fin n) Z)
    exact (((measurable_mat (Z r)).comp proj).const_smul (√s:ℂ)).const_add ((a:ℂ)⁻¹ • tiltedQ d s (z r) A)
  have me : MeasurableSet {x : JointSample Γ Z n | draw d a z Z n s x.1 x.2 ∈ S} := hm hS.measurableSet
  rw [← integral_indicator_one me]
  have one : Integrable (fun _ => (1:ℝ)) ((bernoulliMatrix n (tilt d s n)).prod (std (Coord Γ (Fin n) Z))) :=
    integrable_const _
  exact (integral_prod _ (one.indicator me)).symm

/-- The coins and the Gaussian coordinates of one shift. -/
def slotSample (Z : Γ → Noise) (r : Γ) (x : JointSample Γ Z n) : Sample n × Gauss n (Z r) :=
  (x.1,fun k => x.2 ⟨r,k⟩)

/-- The joint law of the coins and the noise at one shift. -/
lemma slot_law (d s : ℝ) (Z : Γ → Noise) (r : Γ) :
    MeasurePreserving (slotSample (n := n) Z r) (jointLaw d s Z n)
      ((bernoulliMatrix n (tilt d s n)).prod (std _)) := by
  have mp : MeasurePreserving (MeasurableEquiv.piCurry fun _ _ => ℝ)
      (std (Coord Γ (Fin n) Z)) (Measure.pi fun r : Γ => std (Fin n × Fin n × Fin (Z r).c)) :=
    ⟨(MeasurableEquiv.piCurry _).measurable,std_curry _ _⟩
  exact (MeasurePreserving.id _).prod ((measurePreserving_eval _ r).comp mp)

omit [Fintype Γ] [DecidableEq Γ] in
/-- One sample, multiplied by `a`, is a tilted matrix with a Gaussian perturbation. -/
lemma draw_scale (ha : 0 < a) (d s : ℝ) (z : Γ → ℂ) (Z : Γ → Noise) (r : Γ) (x : JointSample Γ Z n) :
    (a:ℂ) • (draw d a z Z n s x.1 x.2).1 r =
      tiltedQ d s (z r) x.1 + perturb (Z r) (a*√s) (slotSample Z r x).2 := by
  simp only [draw,smul_add,smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr ha.ne'),perturb,
    slotSample,Complex.ofReal_mul,smul_smul]

/-- The count at the larger width exceeds `R` at some shift. -/
def wideBad (Γ : Type*) (n : ℕ) (u R : ℝ) : Set (Space Γ (Fin n)) :=
  {Q | ∃ r, R < reg u (Q.1 r)}

omit [Fintype Γ] [DecidableEq Γ] in
lemma wide_open (hu : 0 < u) (R : ℝ) : IsOpen (wideBad Γ n u R) := by
  simp only [wideBad,Set.ofPred_exists]
  exact isOpen_iUnion fun r => isOpen_lt continuous_const
    ((reg_smooth hu).continuous.comp ((continuous_apply r).comp continuous_fst))

/-- The probability of a large diagonal entry, with the moment `k` of the Gaussian noise. -/
def diagRisk (n : ℕ) (c t : ℝ) (k : ℕ) :=
  2*c/n + 2*(n*(momC (k+1)*(n*t^2)^(k+1)))

/-- **The regular event is typical**, up to the event that the count at the larger width is large. The thresholds
for the two bounds on the diagonal are explicit. The factor `c` serves all widths. -/
theorem typical_uniform (Γ : Type*) [Fintype Γ] [DecidableEq Γ] (J : Γ → Type*) [∀ r, Fintype (J r)]
    [∀ r, DecidableEq (J r)] {α : ℝ} (hd : 1 < d) (hα : 0 < α) :
    ∃ c : ℕ → ℝ, Micro.Subpower c ∧ ∀ᶠ n in atTop, 0 ≤ c n ∧ ∀ (η : ∀ r, J r → ℝ), (∀ r j, 0 < η r j) →
    ∀ (a s : ℝ), 0 < a → 0 ≤ s → ∀ (z v : Γ → ℂ), (∀ r, ‖v r‖ = 1) →
    (∀ r, ‖z r-v r‖ ≤ 1/(n:ℝ)^α) → ∀ (Z : Γ → Noise) (k : ℕ) (u K R ξ ξ' : ℝ), 0 < u →
    (∀ r j, diagLimit n a (η r j) (c n) K ≤ ξ) → diagLimit n a u (c n) R ≤ ξ' →
    noisy d a z Z n s ((Low η K \ Regular η u ξ ξ' R).indicator fun _ => 1) ≤
      noisy d a z Z n s ((wideBad Γ n u R).indicator fun _ => 1) +
        (Fintype.card (Σ r, J r) + (Fintype.card Γ : ℝ))*diagRisk n (c n) (a*√s) k := by
  obtain ⟨c,hc,h⟩ := noisy_diagonals hd hα
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with n hn
  refine ⟨hn.1,?_⟩
  intro η he a s ha hs z v hv hz Z k u K R ξ ξ' hu hξ hξ'
  let P := jointLaw d s Z n
  let Y := fun x : JointSample Γ Z n => draw d a z Z n s x.1 x.2
  let B := fun r w => {x : JointSample Γ Z n | HighDiag ((a:ℂ) • (Y x).1 r) (a*w) n (c n)}
  have one (r : Γ) (w : ℝ) (hw : 0 < w) : P.real (B r w) ≤ diagRisk n (c n) (a*√s) k := by
    have m := diag_meas (Q := fun x : Sample n × Gauss n (Z r) => tiltedQ d s (z r) x.1+perturb (Z r) (a*√s) x.2)
      (fun i j => ((measurable_of_finite fun A : Sample n => tiltedQ d s (z r) A i j).comp measurable_fst).add
        ((perturb_meas _ _ i j).comp measurable_snd)) (a*w) (c n)
    refine le_trans ?_ (hn.2 s hs (z r) (v r) (hv r) (hz r) _ (mul_pos ha hw) (Z r) (a*√s) k)
    rw [← (slot_law (n := n) d s Z r).measureReal_preimage m.nullMeasurableSet]
    refine measureReal_mono fun x hx => ?_
    change HighDiag ((a:ℂ) • (draw d a z Z n s x.1 x.2).1 r) _ _ _ at hx
    rwa [draw_scale ha] at hx
  let U := ⋃ i : (Σ r, J r) ⊕ Γ, B (i.elim Sigma.fst id) (i.elim (fun l => η l.1 l.2) fun _ => u)
  have bound : P.real U ≤ (Fintype.card (Σ r, J r)+(Fintype.card Γ : ℝ))*diagRisk n (c n) (a*√s) k := by
    refine (measureReal_iUnion_fintype_le _).trans ((sum_le_sum fun i _ => one _ _ ?_).trans_eq ?_)
    · rcases i with l | r
      exacts [he _ _, hu]
    · simp
  rw [noisy_event _ _ _ _ _ ((low_open he K).sdiff (regular_closed he hu)), noisy_event _ _ _ _ _ (wide_open hu R)]
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl bound))
  rintro x ⟨low, bad⟩
  by_contra hbad
  have count (r : Γ) : reg u ((Y x).1 r) ≤ R := le_of_not_gt fun a => hbad (Or.inl ⟨r, a⟩)
  have good i : x ∉ B _ _ := fun h => hbad (Or.inr (Set.mem_iUnion.2 ⟨i, h⟩))
  refine bad ⟨fun l p => ?_, fun r p => ?_, count⟩
  · exact (scale_diag _ ha (he _ _) hn.1 (good (.inl l)) (low l).le p).trans (hξ _ _)
  · exact (scale_diag _ ha hu hn.1 (good (.inr r)) (count r) p).trans hξ'

/-- `typical_uniform` at given widths. -/
theorem typical_of_trace {α : ℝ} (hd : 1 < d) (hα : 0 < α) (he : ∀ r j, 0 < η r j) :
    ∃ c : ℕ → ℝ, Micro.Subpower c ∧ ∀ᶠ n in atTop, 0 ≤ c n ∧
    ∀ (a s : ℝ), 0 < a → 0 ≤ s → ∀ (z v : Γ → ℂ), (∀ r, ‖v r‖ = 1) →
    (∀ r, ‖z r-v r‖ ≤ 1/(n:ℝ)^α) → ∀ (Z : Γ → Noise) (k : ℕ) (u K R ξ ξ' : ℝ), 0 < u →
    (∀ r j, diagLimit n a (η r j) (c n) K ≤ ξ) → diagLimit n a u (c n) R ≤ ξ' →
    noisy d a z Z n s ((Low η K \ Regular η u ξ ξ' R).indicator fun _ => 1) ≤
      noisy d a z Z n s ((wideBad Γ n u R).indicator fun _ => 1) +
        (Fintype.card (Σ r, J r) + (Fintype.card Γ : ℝ))*diagRisk n (c n) (a*√s) k :=
  (typical_uniform Γ J hd hα).imp fun _ h => ⟨h.1, h.2.mono fun _ h => ⟨h.1, h.2 η he⟩⟩

end SparseEdge.MicroLaw.Replace
