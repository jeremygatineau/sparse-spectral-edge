module

public import SparseEdge.Eigen.Readout
public import SparseEdge.Eigen.Sample
public import SparseEdge.Process.Firsts
public import SparseEdge.Tools.InProbability

@[expose] public section


/-! # Recover a whole cloud vector without dropping any other observables -/
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped BoundedContinuousFunction
noncomputable section
namespace SparseEdge.Limit.CloudCoordinates
open MicroLaw.Process Eigen

abbrev State (Γ I : Type*) := ((ℝ × ℝ) × (I → ℝ)) × (Γ → Cloud)
abbrev Key (Γ I : Type*) := Bool ⊕ I ⊕ Γ × ℕ

variable {Γ I : Type*} [Fintype Γ] [Fintype I]

def coord (x : State Γ I) : Key Γ I → ℝ
  | .inl true => x.1.1.1
  | .inl false => x.1.1.2
  | .inr (.inl i) => x.1.2 i
  | .inr (.inr (r,k)) => (x.2 r).trace (SingularValues.scale k)

omit [Fintype Γ] [Fintype I] in
lemma cont (j : Key Γ I) : Continuous fun x : State Γ I => coord x j := by
  rcases j with (b|i|⟨r,k⟩)
  · cases b <;> simp only [coord] <;> fun_prop
  · exact (continuous_apply i).comp (continuous_snd.comp continuous_fst)
  exact (Cloud.continuous_trace _).comp ((continuous_apply r).comp continuous_snd)

omit [Fintype Γ] [Fintype I] in
lemma inj {x y : State Γ I} (e : ∀ j, coord x j = coord y j) : x = y :=
  Prod.ext (Prod.ext (Prod.ext (e (.inl true)) (e (.inl false)))
    (funext fun i => e (.inr (.inl i))))
    (funext fun r => Cloud.ext_trace fun k => e (.inr (.inr (r,k))))

lemma reads {K : Set (State Γ I)} (hK : IsCompact K) {a : ℕ → Key Γ I} (ha : Function.Surjective a)
    (F : State Γ I →ᵇ ℝ) : Reads (fun x n => coord x (a n)) F K := by
  intro x y hx hy obs
  refine tendsto_of_subseq_tendsto fun s hs => ?_
  obtain ⟨u,_,t,ht,l⟩ := (hK.prod hK).tendsto_subseq (x := fun n => (x (s n),y (s n)))
    fun n => ⟨hx _,hy _⟩
  have p := (continuous_fst.tendsto _).comp l
  have q := (continuous_snd.tendsto _).comp l
  have e : u.1 = u.2 := by
    apply inj
    intro j
    obtain ⟨m,rfl⟩ := ha j
    exact sub_eq_zero.mp (tendsto_nhds_unique
      (((cont _).continuousAt.tendsto.comp p).sub ((cont _).continuousAt.tendsto.comp q))
      ((obs m).comp (hs.comp ht.tendsto_atTop)))
  have v := ((F.continuous.tendsto _).comp p).sub ((F.continuous.tendsto _).comp q)
  rw [e,sub_self] at v
  exact ⟨t,v⟩

def size (x : State Γ I) := (x.1,fun r => (x.2 r).mass)

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {X : ∀ n, Ω n → State Γ I} {Y : Ω' → State Γ I}

lemma compact (l : TendstoInDistribution (fun n => size ∘ X n) atTop (size ∘ Y) P Q)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : Set (State Γ I), IsCompact K ∧ (∀ n, (P n).real {x | X n x ∉ K} ≤ δ) ∧
      Q.real {x | Y x ∉ K} ≤ δ := by
  obtain ⟨B,hB,b⟩ := tight_of_law l hδ
  obtain ⟨C,c⟩ := hB.isBounded.exists_norm_le
  have e : Q.real {x | (size ∘ Y) x ∉ B} ≤ δ := by
    have t := ProbabilityMeasure.le_liminf_measure_open_of_tendsto l.tendsto hB.isClosed.isOpen_compl
    simp only [ProbabilityMeasure.coe_mk] at t
    rw [Measure.map_apply_of_aemeasurable l.aemeasurable_limit hB.isClosed.measurableSet.compl] at t
    refine ENNReal.toReal_le_of_le_ofReal hδ.le (t.trans (liminf_le_of_le (by isBoundedDefault) ?_))
    intro d hd
    obtain ⟨n,hn⟩ := hd.exists
    rw [Measure.map_apply_of_aemeasurable (l.forall_aemeasurable n) hB.isClosed.measurableSet.compl] at hn
    exact hn.trans ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hδ.le).mpr (b n))
  let K : Set (State Γ I) := closedBall 0 C ×ˢ univ.pi fun _ => {w : Cloud | w.mass ≤ C}
  have h : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_univ_pi fun _ => Cloud.isCompact_mass _)
  have sub (x : State Γ I) (hx : size x ∈ B) : x ∈ K := by
    have hc := c _ hx
    exact ⟨mem_closedBall_zero_iff.mpr ((norm_fst_le (size x)).trans hc),fun r _ =>
      (le_abs_self _).trans ((norm_le_pi_norm (size x).2 r).trans ((norm_snd_le (size x)).trans hc))⟩
  refine ⟨K,h,fun n => (measureReal_mono ?_).trans (b n),(measureReal_mono ?_).trans e⟩
  · exact fun x hx a => hx (sub _ a)
  exact fun x hx a => hx (sub _ a)

private lemma estimate {S E : Type*} [MeasurableSpace S] [MeasurableSpace E]
    [TopologicalSpace E] [OpensMeasurableSpace E] {R : Measure S} [IsProbabilityMeasure R]
    {Z : S → E} {k : ℕ} {u : E → Fin k → ℝ} {K : Set E} {ε : ℝ} (he : 0 < ε)
    (F : E →ᵇ ℝ) (G : (Fin k → ℝ) →ᵇ ℝ) (bound : ∀ x, |G x| ≤ ‖F‖)
    (m : Measurable u) (close : ∀ x ∈ K, |F x - G (u x)| ≤ ε/8)
    (z : Measurable Z) (h : R.real {x | Z x ∉ K} ≤ ε/(16*(‖F‖+1))) :
    dist (∫ x, F (Z x) ∂R) (∫ x, G (u (Z x)) ∂R) < ε/3 := by
  rw [Real.dist_eq]
  have q := mean_close (P := R) (X := fun x => F (Z x)) (Y := fun x => G (u (Z x)))
    (F.continuous.measurable.comp z) (G.continuous.measurable.comp (m.comp z))
    (δ := ε/8) (B := ‖F‖) (by positivity) (fun _ => F.norm_coe_le_norm _) (fun _ => bound _)
    (s := {x | Z x ∉ K}) fun x hx => close _ (not_not.mp hx)
  have eq : 16*(‖F‖+1)*(ε/(16*(‖F‖+1))) = ε := by field_simp
  exact q.trans_lt (by linarith [mul_le_mul_of_nonneg_left h (norm_nonneg F),
    show 0 < ε/(16*(‖F‖+1)) by positivity])

set_option maxHeartbeats 250000 in
/-- The additional topology is exactly the ordered weighted cloud topology,
including total mass. The other coordinates need no moment bound. -/
theorem lift (mx : ∀ n, Measurable (X n)) (my : Measurable Y)
    (l : TendstoInDistribution (fun n => size ∘ X n) atTop (size ∘ Y) P Q)
    (finite : ∀ (k : ℕ) (a : Fin k → Key Γ I),
      TendstoInDistribution (fun n x j => coord (X n x) (a j)) atTop
        (fun x j => coord (Y x) (a j)) P Q) :
    TendstoInDistribution X atTop Y P Q := by
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n => (mx n).aemeasurable) my.aemeasurable).mpr fun F => Metric.tendsto_nhds.mpr fun ε he => ?_
  let δ := ε/(16*(‖F‖+1))
  have p : 0 < δ := by unfold δ; positivity
  obtain ⟨K,c,b,e⟩ := compact l p
  obtain ⟨a,ha⟩ := exists_surjective_nat (Key Γ I)
  obtain ⟨k,G,_,bound,close⟩ := (reads c ha F).approx (norm_nonneg F)
    (fun _ => F.norm_coe_le_norm _) (show 0 < ε/8 by positivity)
  let u := firstData (fun x : State Γ I => fun j => coord x (a j)) k
  have m : Measurable u := Measurable.of_eval fun j => (cont (a j)).measurable
  have t := finite k (fun j => a j)
  have w := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ t.forall_aemeasurable
    t.aemeasurable_limit).mp t G
  filter_upwards [Metric.tendsto_nhds.mp w (ε/3) (by positivity)] with n hn
  have u₁ := estimate he F G bound m close (mx n) (b n)
  have u₂ := estimate he F G bound m close my e
  rw [dist_comm] at u₂
  exact (dist_triangle4 _ _ _ _).trans_lt ((add_lt_add (add_lt_add u₁ hn) u₂).trans_eq (by ring))

def readings (x : State Γ I) (k : ℕ) (width : Option (Fin k) → ℝ) :
    (ℝ × ℝ) × (I ⊕ Γ × Option (Fin k) → ℝ) :=
  (x.1.1,Sum.elim x.1.2 (fun j => (x.2 j.1).trace (width j.2)))

theorem of_traces (mx : ∀ n, Measurable (X n)) (my : Measurable Y)
    (h : ∀ (k : ℕ) (width : Option (Fin k) → ℝ), (∀ i, 0 < width i) →
      TendstoInDistribution (fun n x => readings (X n x) k width) atTop
        (fun x => readings (Y x) k width) P Q) :
    TendstoInDistribution X atTop Y P Q := by
  refine lift mx my ?_ ?_
  · let f (x : (ℝ × ℝ) × (I ⊕ Γ × Option (Fin 0) → ℝ)) :=
      ((x.1,fun i => x.2 (.inl i)),fun r => x.2 (.inr (r,none)))
    have t := (h 0 (fun _ => 1) (fun _ => one_pos)).continuous_comp
      (show Continuous f by unfold f; fun_prop)
    simpa only [Function.comp_def,size,f,readings,Sum.elim_inl,Sum.elim_inr,Cloud.trace_one] using! t
  intro k u
  let b : Key Γ I → ℕ := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) Prod.snd)
  let w (j : Option (Fin k)) := SingularValues.scale (j.elim 0 fun l => b (u l))
  let f (x : (ℝ × ℝ) × (I ⊕ Γ × Option (Fin k) → ℝ)) (j : Fin k) := match u j with
    | .inl true => x.1.1
    | .inl false => x.1.2
    | .inr (.inl i) => x.2 (.inl i)
    | .inr (.inr (r,_)) => x.2 (.inr (r,some j))
  have c : Continuous f := by
    refine continuous_pi fun j => ?_
    unfold f
    rcases u j with (t|i|⟨r,m⟩)
    · cases t <;> simp only <;> fun_prop
    · exact (continuous_apply _).comp continuous_snd
    exact (continuous_apply _).comp continuous_snd
  have e (x : State Γ I) (j : Fin k) : f (readings x k w) j = coord x (u j) := by
    rcases l : u j with (t|i|⟨r,m⟩)
    · cases t <;> simp only [f,l,coord] <;> rfl
    · simp only [f,l,coord]; rfl
    simp [f,l,coord,readings,w,b]
  exact ((h k w (fun _ => scale_pos _)).continuous_comp c).congr
    (fun _ => .of_forall fun _ => funext (e _)) (.of_forall fun _ => funext (e _))

theorem with_firsts (mx : ∀ n, Measurable (X n)) (my : Measurable Y)
    (h : TendstoInDistribution X atTop Y P Q)
    (full : ∀ᵐ x ∂Q, ∀ r, 0 < ((Y x).2 r).pt 0) :
    TendstoInDistribution (fun n x => (X n x,fun r => ((X n x).2 r).first)) atTop
      (fun x => (Y x,fun r => ((Y x).2 r).first)) P Q := by
  have c : Continuous (fun x : State Γ I => x.2) := continuous_snd
  have m := measurable_with_firsts c
  let μ : ProbabilityMeasure (State Γ I) :=
    ⟨Q.map Y,(Measure.isProbabilityMeasure_map_iff my.aemeasurable).mpr inferInstance⟩
  have positive : ∀ᵐ x ∂(μ : Measure (State Γ I)), ∀ r, 0 < (x.2 r).pt 0 :=
    (ae_map_iff my.aemeasurable (open_nonempty_clouds c).measurableSet).mpr full
  have t := (continuousAt_with_firsts c positive).tendsto.comp h.tendsto
  refine ⟨fun n => (m.comp (mx n)).aemeasurable,(m.comp my).aemeasurable,?_⟩
  have e : μ.map (fun x => (x,fun r => (x.2 r).first)) =
      ⟨Q.map (fun x => (Y x,fun r => ((Y x).2 r).first)),
        (Measure.isProbabilityMeasure_map_iff (m.comp my).aemeasurable).mpr inferInstance⟩ :=
    Subtype.ext (Measure.map_map m my)
  rw [e] at t
  exact t.congr fun n => Subtype.ext (Measure.map_map m (mx n))

end SparseEdge.Limit.CloudCoordinates
