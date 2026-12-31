module

public import Mathlib.MeasureTheory.Function.Floor
public import SparseEdge.Process.Mixture
public import Mathlib.MeasureTheory.Measure.DiracProba
public import SparseEdge.Walks.RecenteringCuts
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

@[expose] public section


/-! # Rounded random shifts with the score retained

On each open rounding cell use the joint law at its deterministic midpoint.
Fatou's lemma sums the open-set lower bounds without a uniform tail estimate.
Only the limiting law needs to give the cell boundaries zero mass.
-/

open MeasureTheory Filter Topology ProbabilityTheory
noncomputable section
namespace SparseEdge.Limit.PathRound
open Walks
variable {X Y : Type*} [MeasurableSpace X] [TopologicalSpace X] [PolishSpace X]
  [BorelSpace X] [MeasurableSpace Y] [TopologicalSpace Y] [PolishSpace Y] [BorelSpace Y]
open MicroLaw.Process
set_option linter.unusedSectionVars false

def mix (μ : ProbabilityMeasure X) (f : X → ProbabilityMeasure Y)
    (hf : Measurable fun x => (f x : Measure Y)) : ProbabilityMeasure Y :=
  ⟨(μ : Measure X).bind (fun x => (f x : Measure Y)),
    isProbabilityMeasure_bind hf.aemeasurable (.of_forall fun _ => inferInstance)⟩

variable {P S : X → ℝ} {K : ℝ → ProbabilityMeasure Y}

def fixed (μ : ProbabilityMeasure X) (hP : Continuous P) (hK : Continuous K) (p : ℝ) :
    ProbabilityMeasure (X × Y) :=
  mix μ (fun x => (diracProba x).prod (K (P x - p)))
    (measurable_of_weak (ProbabilityMeasure.continuous_prod.comp
      (continuous_diracProba.prodMk (hK.comp (hP.sub continuous_const)))))

def piece (K : ℝ → ProbabilityMeasure Y) (z : X × ℝ × ℝ) :=
  (diracProba z.1).prod ((diracProba z.2.1).prod (K z.2.2))

lemma piece_cont (hK : Continuous K) : Continuous (piece (X := X) K) :=
  ProbabilityMeasure.continuous_prod.comp ((continuous_diracProba.comp continuous_fst).prodMk
    (ProbabilityMeasure.continuous_prod.comp
      ((continuous_diracProba.comp continuous_snd.fst).prodMk (hK.comp continuous_snd.snd))))

def target (μ : ProbabilityMeasure X) (hP : Continuous P) (hK : Continuous K) :
    ProbabilityMeasure (X × ℝ × Y) :=
  mix μ (fun x => piece K (x,P x,0))
    (measurable_of_weak ((piece_cont hK).comp (continuous_id.prodMk (hP.prodMk continuous_const))))

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSingletonClass (Ω n)]
  [∀ n, Countable (Ω n)] (ν : ∀ n, ProbabilityMeasure (Ω n)) (A : ∀ n, Ω n → X)
  (B : ∀ n, ℝ → Ω n → Y)

def law (S : X → ℝ) (δ : ℝ) (n : ℕ) : ProbabilityMeasure (X × ℝ × Y) :=
  (ν n).map fun w => (A n w, S (A n w), B n (rounded δ (S (A n w))) w)


variable {μ : ProbabilityMeasure X} {δ : ℝ}

def middle (μ : ProbabilityMeasure X) (hP : Continuous P) (hK : Continuous K)
    (hS : Continuous S) (δ : ℝ) : ProbabilityMeasure (X × ℝ × Y) :=
  mix μ (fun x => piece K (x,S x,P x - rounded δ (S x))) (by
    refine (measurable_of_weak (piece_cont (X := X) hK)).comp
      (measurable_id.prodMk (hS.measurable.prodMk (hP.measurable.sub ?_)))
    simp only [rounded, round_eq]
    fun_prop)

def cell (δ : ℝ) (m : ℤ) := {t : ℝ | |t / δ - m| < 1/2}

lemma cell_open (δ : ℝ) (m : ℤ) : IsOpen (cell δ m) :=
  isOpen_lt (by fun_prop) continuous_const

lemma cell_round {m : ℤ} {t : ℝ} (h : t ∈ cell δ m) : round (t/δ) = m := by
  obtain ⟨a,b⟩ := abs_lt.mp (show |t / δ - m| < 1/2 from h)
  rw [round_eq, Int.floor_eq_iff]
  constructor <;> linarith

lemma cell_ae (hδ : 0 < δ) (hS : Continuous S)
    (ha : NullSingletonClass ((μ : Measure X).map S)) :
    ∀ᵐ x ∂(μ : Measure X), S x ∈ cell δ (round (S x / δ)) := by
  apply ae_of_ae_map hS.measurable.aemeasurable (p := fun t => t ∈ cell δ (round (t/δ)))
  have c : (Set.range (fun m : ℤ => δ*(m+1/2)) ∪ Set.range fun m : ℤ => δ*(m-1/2)).Countable :=
    (Set.countable_range _).union (Set.countable_range _)
  filter_upwards [c.ae_notMem ((μ : Measure X).map S)] with x hx
  refine lt_of_le_of_ne (abs_sub_round (x/δ)) fun h => hx ?_
  rcases (abs_eq (by norm_num)).1 h with h | h
  · exact .inl ⟨round (x/δ), (congrArg (δ*·) (show (round (x/δ):ℝ)+1/2 = x/δ by linarith)).trans
      (mul_div_cancel₀ x hδ.ne')⟩
  · exact .inr ⟨round (x/δ), (congrArg (δ*·) (show (round (x/δ):ℝ)-1/2 = x/δ by linarith)).trans
      (mul_div_cancel₀ x hδ.ne')⟩

lemma mix_apply {f : X → ProbabilityMeasure Y} {hf : Measurable fun x => (f x : Measure Y)}
    {G : Set Y} (hG : MeasurableSet G) :
    (mix μ f hf : Measure Y) G = ∫⁻ x, (f x : Measure Y) G ∂(μ : Measure X) :=
  Measure.bind_apply hG hf.aemeasurable

/-- The last coordinate is independent of the full observation and its score. -/
theorem target_eq (μ : ProbabilityMeasure X) (hP : Continuous P) (hK : Continuous K) :
    target μ hP hK = (μ.prod (K 0)).map (fun z => (z.1,P z.1,z.2)) := by
  refine Subtype.ext (Measure.ext fun G hG => ?_)
  have hm : Measurable (fun z : X × Y => (z.1,P z.1,z.2)) :=
    measurable_fst.prodMk ((hP.measurable.comp measurable_fst).prodMk measurable_snd)
  change (target μ hP hK : Measure (X × ℝ × Y)) G = ((μ.prod (K 0)).map (fun z => (z.1,P z.1,z.2)) : Measure (X × ℝ × Y)) G
  unfold target
  rw [mix_apply hG, ProbabilityMeasure.map_apply' _ hm.aemeasurable hG]
  change _ = ((μ : Measure X).prod (K 0 : Measure Y)) _
  rw [Measure.prod_apply (hm hG)]
  apply lintegral_congr
  intro x
  change ((Measure.dirac x).prod ((Measure.dirac (P x)).prod (K 0 : Measure Y))) G = _
  rw [Measure.dirac_prod, Measure.map_apply measurable_prodMk_left hG,
    Measure.dirac_prod]
  exact Measure.map_apply measurable_prodMk_left (measurable_prodMk_left hG)

lemma mix_limit {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {f : ι → X → ProbabilityMeasure Y} {g : X → ProbabilityMeasure Y}
    {hf : ∀ i, Measurable fun x => (f i x : Measure Y)}
    {hg : Measurable fun x => (g x : Measure Y)}
    (h : ∀ᵐ x ∂(μ : Measure X), Tendsto (fun i => f i x) l (𝓝 (g x))) :
    Tendsto (fun i => mix μ (f i) (hf i)) l (𝓝 (mix μ g hg)) := by
  refine tendsto_of_forall_isOpen_le_liminf' fun G hG => ?_
  simp only [mix_apply hG.measurableSet]
  exact (lintegral_mono_ae (h.mono fun x hx =>
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto hx hG)).trans
      (lintegral_liminf_le (fun i => (Measure.measurable_coe hG.measurableSet).comp (hf i)))

lemma mesh_limit (μ : ProbabilityMeasure X) (hP : Continuous P) (hK : Continuous K) :
    Tendsto (middle μ hP hK hP) (𝓝[>] 0) (𝓝 (target μ hP hK)) := by
  unfold middle target
  refine mix_limit (.of_forall fun x => (piece_cont hK).continuousAt.tendsto.comp
    (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds ?_)))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht : Tendsto (fun d : ℝ => d / 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)) (a := 0))).div_const 2
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact rounded_close hδ (P x)

lemma score_limit (hP : Continuous P) (hK : Continuous K) (hδ : 0 < δ)
    (ha : NullSingletonClass ((μ : Measure X).map P)) {s : ℕ → X → ℝ}
    (hs : ∀ k, Continuous (s k)) (hc : TendstoInMeasure (μ : Measure X) s atTop P) :
    Tendsto (fun k => middle μ hP hK (hs k) δ) atTop (𝓝 (middle μ hP hK hP δ)) := by
  refine tendsto_of_subseq_tendsto fun ns hn => ?_
  obtain ⟨ms, -, hm⟩ := (hc.comp hn).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  unfold middle
  refine mix_limit ?_
  filter_upwards [hm, cell_ae hδ hP ha] with x hx he
  refine (piece_cont hK).continuousAt.tendsto.comp
    (tendsto_const_nhds.prodMk_nhds (hx.prodMk_nhds ?_))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hx.eventually ((cell_open _ _).mem_nhds he)] with i hi
  have e := cell_round hi
  simp only [Function.comp_apply] at e ⊢
  simp only [rounded, e]

def cut (S : X → ℝ) (δ : ℝ) (G : Set (X × ℝ × Y)) (m : ℤ) : Set (X × Y) :=
  {z | S z.1 ∈ cell δ m ∧ (z.1,S z.1,z.2) ∈ G}

lemma cut_open (hS : Continuous S) {G : Set (X × ℝ × Y)} (hG : IsOpen G) (m : ℤ) :
    IsOpen (cut S δ G m) :=
  ((cell_open δ m).preimage (hS.comp continuous_fst)).inter
    (hG.preimage (continuous_fst.prodMk ((hS.comp continuous_fst).prodMk continuous_snd)))

lemma split_limit (hP : Continuous P) (hK : Continuous K) (hS : Continuous S)
    (ha : NullSingletonClass ((μ : Measure X).map S)) (hδ : 0 < δ)
    {G : Set (X × ℝ × Y)} (hG : IsOpen G) :
    (middle μ hP hK hS δ : Measure (X × ℝ × Y)) G =
      ∑' m : ℤ, (fixed μ hP hK (δ*m) : Measure (X × Y)) (cut S δ G m) := by
  unfold middle fixed
  simp only [mix_apply hG.measurableSet, mix_apply (cut_open hS hG _).measurableSet]
  rw [← lintegral_tsum (f := fun (m : ℤ) x => ((diracProba x).prod (K (P x - δ*m)) : Measure (X × Y)) (cut S δ G m))
    (fun m => ((Measure.measurable_coe (cut_open (δ := δ) hS hG m).measurableSet).comp
    (measurable_of_weak (ProbabilityMeasure.continuous_prod.comp
      (continuous_diracProba.prodMk (hK.comp (hP.sub (continuous_const (y := δ*m)))))))).aemeasurable)]
  apply lintegral_congr_ae
  filter_upwards [cell_ae hδ hS ha] with x hx
  rw [tsum_eq_single (round (S x/δ))]
  · change ((Measure.dirac x).prod ((Measure.dirac (S x)).prod
      (K (P x - rounded δ (S x)) : Measure Y))) G =
      ((Measure.dirac x).prod (K (P x - δ * round (S x/δ)) : Measure Y)) _
    rw [Measure.dirac_prod, Measure.map_apply measurable_prodMk_left hG.measurableSet,
      Measure.dirac_prod, Measure.map_apply measurable_prodMk_left (measurable_prodMk_left hG.measurableSet),
      Measure.dirac_prod, Measure.map_apply measurable_prodMk_left (cut_open hS hG _).measurableSet]
    unfold rounded
    congr 1
    ext y
    simp [cut, hx]
  · intro m hm
    change ((Measure.dirac x).prod (K (P x - δ*m) : Measure Y)) _ = 0
    rw [Measure.dirac_prod, Measure.map_apply measurable_prodMk_left (cut_open hS hG _).measurableSet]
    have hn : S x ∉ cell δ m := fun h => hm (cell_round h).symm
    simp [cut, Set.preimage, hn]

lemma split_sample (hS : Continuous S) (δ : ℝ) (n : ℕ)
    {G : Set (X × ℝ × Y)} (hG : IsOpen G) :
    (∑' m : ℤ, ((ν n).map (fun w => (A n w,B n (δ*m) w)) : Measure (X × Y)) (cut S δ G m)) ≤
      (law ν A B S δ n : Measure (X × ℝ × Y)) G := by
  let D (m : ℤ) := (fun w => (A n w,B n (δ*m) w)) ⁻¹' cut S δ G m
  have hd : Pairwise (Function.onFun Disjoint D) := by
    intro i j hij
    exact Set.disjoint_left.2 fun w hi hj =>
      hij ((cell_round (t := S (A n w)) (δ := δ) hi.1).symm.trans (cell_round hj.1))
  unfold law
  simp only [ProbabilityMeasure.map_apply' _ (measurable_of_countable _).aemeasurable
    (cut_open hS hG _).measurableSet, ProbabilityMeasure.map_apply' _ (measurable_of_countable _).aemeasurable hG.measurableSet]
  rw [← measure_iUnion hd (fun i => (Set.to_countable _).measurableSet)]
  apply measure_mono
  intro w hw
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hw
  simp only [Set.mem_preimage, rounded, cell_round (δ := δ) (t := S (A n w)) (m := m) hm.1]
  exact hm.2

theorem fixed_limit (hP : Continuous P) (hK : Continuous K)
    (joint : ∀ p, Tendsto (fun n => (ν n).map fun w => (A n w,B n p w)) atTop
      (𝓝 (fixed μ hP hK p))) (hS : Continuous S)
    (ha : NullSingletonClass ((μ : Measure X).map S)) (hδ : 0 < δ) :
    Tendsto (law ν A B S δ) atTop (𝓝 (middle μ hP hK hS δ)) := by
  refine tendsto_of_forall_isOpen_le_liminf' fun G hG => ?_
  rw [split_limit hP hK hS ha hδ hG, ← lintegral_count]
  refine le_trans ?_ (liminf_le_liminf (.of_forall fun n => split_sample ν A B hS δ n hG))
  simp_rw [← lintegral_count]
  exact (lintegral_mono fun (m : ℤ) => ProbabilityMeasure.le_liminf_measure_open_of_tendsto
    (joint (δ*m)) (cut_open (δ := δ) hS hG m)).trans
      (lintegral_liminf_le (fun _ => (measurable_of_countable _)))

lemma iterate {E I J : Type*} [TopologicalSpace E] {l : Filter I} {r : Filter J}
    {f : I × J → E} {g : I → E} {a : E} (hg : Tendsto g l (𝓝 a))
    (hf : ∀ᶠ i in l, Tendsto (fun j => f (i,j)) r (𝓝 (g i))) :
    Tendsto f (l.curry r) (𝓝 a) := by
  intro U hU
  obtain ⟨V, hV, ho, ha⟩ := mem_nhds_iff.mp hU
  refine mem_curry_iff.mpr ?_
  filter_upwards [hf, hg.eventually (ho.mem_nhds ha)] with i hi h
  exact hi.eventually (mem_of_superset (ho.mem_nhds h) hV)

theorem exact_iterated (hP : Continuous P) (hK : Continuous K)
    (joint : ∀ p, Tendsto (fun n => (ν n).map fun w => (A n w,B n p w)) atTop
      (𝓝 (fixed μ hP hK p))) (ha : NullSingletonClass ((μ : Measure X).map P)) :
    Tendsto (fun t : ℝ × ℕ => law ν A B P t.1 t.2)
      ((𝓝[>] 0).curry atTop) (𝓝 (target μ hP hK)) := by
  refine iterate (mesh_limit μ hP hK) ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact fixed_limit ν A B hP hK joint hP ha hδ

theorem finite_iterated (hP : Continuous P) (hK : Continuous K)
    (joint : ∀ p, Tendsto (fun n => (ν n).map fun w => (A n w,B n p w)) atTop
      (𝓝 (fixed μ hP hK p))) (ha : NullSingletonClass ((μ : Measure X).map P))
    {s : ℕ → X → ℝ} (hs : ∀ k, Continuous (s k))
    (hat : ∀ k, 1 ≤ k → NullSingletonClass ((μ : Measure X).map (s k)))
    (hc : TendstoInMeasure (μ : Measure X) s atTop P) :
    Tendsto (fun t : ℝ × ℕ × ℕ => law ν A B (s t.2.1) t.1 t.2.2)
      ((𝓝[>] 0).curry (atTop.curry atTop)) (𝓝 (target μ hP hK)) := by
  refine iterate (mesh_limit μ hP hK) ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  refine iterate (score_limit hP hK hδ ha hs hc) ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact fixed_limit ν A B hP hK joint (hs k) (hat k hk) hδ

/-- A deterministic block schedule for a three-stage weak limit. -/
theorem finite_diagonal {E : Type*} [TopologicalSpace E] [FirstCountableTopology E] {X : ℝ × ℕ × ℕ → E} {a : E}
    (h : Tendsto X ((𝓝[>] (0:ℝ)).curry (atTop.curry atTop)) (𝓝 a)) :
    ∃ (δ : ℕ → ℝ) (κ : ℕ → ℕ), (∀ n, 0 < δ n) ∧ Antitone δ ∧ Tendsto δ atTop (𝓝 0) ∧ Tendsto κ atTop atTop ∧
      Tendsto (fun n => X (δ n, κ n, n)) atTop (𝓝 a) := by
  obtain ⟨U, hU⟩ := (𝓝 a).exists_antitone_basis
  obtain ⟨u, hu, pos, lim⟩ := exists_seq_strictAnti_tendsto_nhdsWithin (0 : ℝ)
  have pick (j : ℕ) : ∃ M : ℕ, ∀ i ≥ M, ∀ᶠ k in atTop, ∀ᶠ n in atTop, X (u i,k,n) ∈ U j := by
    have e : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ k in atTop, ∀ᶠ n in atTop, X (δ, k, n) ∈ U j := h (hU.1.mem_of_mem trivial)
    exact eventually_atTop.mp (lim.eventually e)
  choose M hM using pick
  let r (j : ℕ) := max j ((Finset.range (j+1)).sup M)
  have mr : Monotone r := fun i j hij => max_le_max hij
    (Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hij)))
  have tr : Tendsto r atTop atTop := tendsto_atTop_mono (fun j => le_max_left j _) tendsto_id
  have stage (j : ℕ) : ∃ κ N : ℕ, j ≤ κ ∧ ∀ n ≥ N, X (u (r j),κ,n) ∈ U j := by
    have hj : M j ≤ r j := le_trans (Finset.le_sup (f := M) (Finset.mem_range.mpr (Nat.lt_succ_self j)))
      (le_max_right _ _)
    obtain ⟨k,hk,hj'⟩ := ((hM j _ hj).and (eventually_ge_atTop j)).exists
    obtain ⟨N,hN⟩ := eventually_atTop.mp hk
    exact ⟨k,N,hj',hN⟩
  choose κ N hκ hN using stage
  let q (n : ℕ) := Nat.findGreatest (fun j => N j ≤ n) n
  have large (J n : ℕ) (hn : max J (N J) ≤ n) : J ≤ q n ∧ N (q n) ≤ n :=
    ⟨Nat.le_findGreatest ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn),
      Nat.findGreatest_spec (P := fun j => N j ≤ n) ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn)⟩
  have hq : Tendsto q atTop atTop := tendsto_atTop.2 fun J =>
    (eventually_ge_atTop (max J (N J))).mono fun n hn => (large J n hn).1
  have mq : Monotone q := fun _ _ h => Nat.findGreatest_mono (fun _ e => le_trans e h) h
  refine ⟨fun n => u (r (q n)), fun n => κ (q n), fun _ => pos _, fun _ _ h => hu.antitone (mr (mq h)),
    (lim.mono_right nhdsWithin_le_nhds).comp (tr.comp hq), tendsto_atTop_mono (fun n => hκ _) hq, ?_⟩
  · refine hU.1.tendsto_right_iff.2 fun J _ => ?_
    filter_upwards [eventually_ge_atTop (max J (N J))] with n hn
    exact hU.2 (large J n hn).1 (hN _ n (large J n hn).2)


theorem exact_diagonal {E : Type*} [TopologicalSpace E] [FirstCountableTopology E]
    {F : ℝ × ℕ → E} {a : E} (h : Tendsto F ((𝓝[>] (0:ℝ)).curry atTop) (𝓝 a)) :
    ∃ δ : ℕ → ℝ, (∀ n, 0 < δ n) ∧ Antitone δ ∧ Tendsto δ atTop (𝓝 0) ∧
      Tendsto (fun n => F (δ n,n)) atTop (𝓝 a) := by
  have h' : Tendsto (fun t : ℝ × ℕ × ℕ => F (t.1,t.2.2))
      ((𝓝[>] 0).curry (atTop.curry atTop)) (𝓝 a) := by
    intro U hU
    have he : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop, F (δ,n) ∈ U := h hU
    exact (show ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ _k : ℕ in atTop, ∀ᶠ n in atTop, F (δ,n) ∈ U from
      he.mono fun _ hd => .of_forall fun _ => hd)
  obtain ⟨δ, _, hp, hm, ht, _, hl⟩ := finite_diagonal h'
  exact ⟨δ,hp,hm,ht,hl⟩

end SparseEdge.Limit.PathRound
