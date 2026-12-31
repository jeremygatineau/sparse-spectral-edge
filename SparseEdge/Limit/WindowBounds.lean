module

public import SparseEdge.Limit.Window
public import SparseEdge.Limit.Separation
public import SparseEdge.Assembly.Tight

@[expose] public section


/-! # High probability windows from separation and the comparison input -/

open MeasureTheory Filter Topology Metric Set Matrix
noncomputable section
namespace SparseEdge.Limit.WindowPencil
open Eigen Assembly

variable {R r M δ : ℝ} {K : ℕ}

lemma good_of_separated {A : WindowPencil} (hl : A.l ≠ 0) (mass : A.potential R ≤ M)
    (card : (A.inside R).card ≤ K) (sep : SeparatedAt R δ A.roots) :
    A ∈ Good R (R-δ) M δ K := by
  classical
  let Z := A.inside R
  let e := (Fintype.equivFin Z).symm
  let u (i) : ℂ := (e i).1
  have eq : Z = Finset.univ.val.map u := by
    unfold u
    rw [show (fun i => (e i).1) = (fun x : Z => x.1) ∘ e from rfl, ← Multiset.map_map,
      Multiset.map_univ_val_equiv, Multiset.map_univ_coe]
  have mem (i) : u i ∈ A.roots ∧ ‖u i‖ ≤ R :=
    Multiset.mem_filter.mp (show u i ∈ Z from by rw [eq]; exact Multiset.mem_map.mpr ⟨i,by simp,rfl⟩)
  refine ⟨hl,mass,_,(Multiset.card_coe Z).trans_le card,u,eq,fun i => ?_,fun i j ne => ?_⟩
  · have h := sep.2 _ (mem i).1
    rw [abs_of_nonpos (sub_nonpos.mpr (mem i).2)] at h
    linarith
  · refine sep.1 _ (mem j).1 (mem j).2 _ ?_
    have le : Z ≤ A.roots := Multiset.filter_le _ _
    refine Multiset.mem_of_le (Multiset.erase_le_erase (u j) le) ?_
    rw [eq, ← Multiset.map_erase_of_mem _ _ (by simp : j ∈ Finset.univ.val)]
    exact Multiset.mem_map.mpr ⟨i, Multiset.mem_erase_of_ne ne |>.mpr (by simp),rfl⟩

private lemma log_compare {x b : ℝ} (hx : 0 < x) (hb : 0 < b) (h1 : b ≤ 1) :
    b^2 * Real.log (1+1/x) ≤ Real.log (1+b^2/x) := by
  have u : 0 < 1+1/x := by positivity
  have v : 0 < 1+b^2/x := by positivity
  have l := Real.log_le_sub_one_of_pos (div_pos u v)
  rw [Real.log_div u.ne' v.ne'] at l
  have h := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos v) (show 0 ≤ 1-b^2 by nlinarith)
  have e : b^2*((1+1/x)/(1+b^2/x)-1) = (1-b^2)*(1-(1+b^2/x)⁻¹) := by field_simp; ring
  linarith [mul_le_mul_of_nonneg_left l (sq_nonneg b)]

lemma potential_le (A : WindowPencil) (hl : A.l ≠ 0) {b : ℝ} (hb : 0 < b) (h1 : b ≤ 1) :
    b^2*A.potential R ≤ ∫ x in closedBall 0 R, pencilPot b A.Q A.l x := by
  unfold potential
  rw [← integral_const_mul]
  refine integral_mono (((girko_pencil one_pos hl A.Q).integrableOn R).const_mul _)
    ((girko_pencil hb hl A.Q).integrableOn R) fun x => ?_
  by_cases h : (pencil A.Q A.l x).det = 0
  · simp [pencilPot,h]
  rw [pencilPot_eq _ h, pencilPot_eq _ h, regLog, regLog, one_pow, ← mul_div_assoc, Finset.mul_sum]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
    log_compare (eigen_pos_of_det h i) hb h1) (by norm_num)

def Probable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (X : ∀ n, Ω n → WindowPencil) (R : ℝ) :=
  ∀ ε > 0, ∃ r M δ K, 0 < r ∧ r < R ∧ 0 < δ ∧ ∀ᶠ n in atTop,
    (P n).real {ω | X n ω ∉ Good R r M δ K} ≤ ε

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {Γ : Type*} {d : ℕ → ℕ}
  {Q : ∀ n, Γ → Ω n → Matrix (Fin (d n)) (Fin (d n)) ℂ} {l : ℕ → Γ → ℂ}
  {H : ∀ n, Ω n → ℝ} {W : ∀ n, Γ → Ω n → ℝ} {v : Γ → ℂ} {t : ℕ → ℂ} {a : ℕ → Γ → ℂ}

def sample (Q : ∀ n, Γ → Ω n → Matrix (Fin (d n)) (Fin (d n)) ℂ) (l : ℕ → Γ → ℂ)
    (i : Γ) (n : ℕ) (ω : Ω n) : WindowPencil := ⟨d n,Q n i ω,l n i⟩

theorem probable (h : SplitInput P Q l H W v t a) (i : Γ) (hR : 0 < R)
    (sep : ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop,
      (P n).real {ω | ¬ SeparatedAt R δ (pencilZeros (Q n i ω) (l n i))} ≤ ε) :
    Probable P (sample Q l i) R := by
  intro ε he
  obtain ⟨δ,d0,hs⟩ := sep (ε/3) (by positivity)
  obtain ⟨χ,tχ,pχ,one⟩ := exists_plateau R
  obtain ⟨C,hC⟩ := zeros_tight h i tχ (ε/3) (by positivity)
  obtain ⟨b,cost,b0,b1⟩ := ((h.soft i R 1 one_pos (ε/3) (by positivity)).and
    ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ))).and (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1))))).exists
  have b0 : 0 < b := b0
  have b1 : b < 1 := b1
  let p := min δ (R/2)
  have p0 : 0 < p := by unfold p; positivity
  refine ⟨R-p, 1/b^2, p, ⌈C⌉₊, by linarith [show p ≤ R/2 from min_le_right _ _], by linarith, p0, ?_⟩
  filter_upwards [hs,hC,cost,h.slope] with n sn cn bn ln
  refine (measureReal_mono fun ω hω => ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add sn ((measureReal_union_le _ _).trans (add_le_add cn bn))).trans (by linarith)))
  by_contra bad
  simp only [mem_union,mem_ofPred_eq,not_or,not_not,not_lt] at bad
  apply hω
  have s : SeparatedAt R p (sample Q l i n ω).roots :=
    ⟨fun z hz b w hw => (min_le_left _ _).trans (bad.1.1 z hz b w hw),
      fun z hz => (min_le_left _ _).trans (bad.1.2 z hz)⟩
  refine good_of_separated (ln i) ((le_div_iff₀' (by positivity : 0 < b^2)).mpr
    ((potential_le _ (ln i) b0 b1.le).trans bad.2.2)) ?_ s
  have bound (Z : Multiset ℂ) : ((Z.filter (fun z => ‖z‖ ≤ R)).card : ℝ) ≤ statistic χ Z := by
    induction Z using Multiset.induction_on with
    | empty => simp [statistic]
    | @cons z Z ih =>
      by_cases hz : ‖z‖ ≤ R
      · simp [statistic, hz, one z hz] at ih ⊢
        linarith
      · simp [statistic, hz] at ih ⊢
        linarith [pχ z]
  exact Nat.cast_le.mp ((bound _).trans (((le_abs_self _).trans bad.2.1).trans (Nat.le_ceil C)))

end SparseEdge.Limit.WindowPencil
