module

public import SparseEdge.Prediction.PathJointLocal
public import SparseEdge.Prediction.RefreshFixedDegree
public import SparseEdge.Prediction.RefreshLimit

@[expose] public section


/-! # The path sums of a graph and its refresh: finitely many lengths

Let A' be the refresh of A with a fixed retention r in [0,1]. A linear combination of the path sums of A and A' is a sum
over paths of centered functions of the triples (entry of A, mark, new entry), which are independent over the positions.
The path sums of length j + 1 have the covariance r^(j+1) d^(-j-1), since the mean over the refresh multiplies a path by
r^(j+1). So the theorem on sums over paths gives the characteristic function of the limit (`pair_waves`). -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SparseEdge.Prediction
open SingularValues MicroLaw MicroLaw.Drift Assembly LocalPaths
open Walks (simpleTotal centered edges)
open Walks.PathWave (Word E paths combination combination_eq term)

variable {n : ℕ} {d : ℝ≥0} {r : unitInterval}

/-! ### The array of triples -/

/-- The law of an entry, its mark and the new entry. -/
private abbrev tripleLaw (d : ℝ≥0) (r : unitInterval) (n : ℕ) : Measure (Bool × Bool × Bool) :=
  (bernoulliMeasure true false (edgeProb d n)).prod
    ((bernoulliMeasure true false (unitInterval.symm r)).prod (bernoulliMeasure true false (edgeProb d n)))

private lemma triple_array (d : ℝ≥0) (r : unitInterval) (n : ℕ) : MeasurePreserving
    (fun ω : Sample n × Sample n × Sample n => fun i j => (ω.1 i j, ω.2.1 i j, ω.2.2 i j))
    (refreshLaw d r n) (entriesLaw n (tripleLaw d r n)) :=
  (entries_zip _ _).comp ((MeasurePreserving.id _).prod (entries_zip _ _))

/-- The original graph (0) and the refreshed graph (1) as functions of the array. -/
private def triple_layer (b : Bool) (A : Entries n (Bool × Bool × Bool)) : Sample n :=
  fun i j => if b then (if (A i j).2.1 then (A i j).2.2 else (A i j).1) else (A i j).1

private lemma layer_mean (hd : 0 < d) (hn : (d:ℝ) < n) (b : Bool) (f : Sample n → ℝ) :
    ∫ A, f (triple_layer b A) ∂entriesLaw n (tripleLaw d r n) = ∫ A, f A ∂graphLaw d n := by
  rw [← (triple_array d r n).map_eq, integral_map (triple_array d r n).aemeasurable (by fun_prop)]
  cases b
  · have := refresh_pairing (d := d) (r := r) (n := n) f fun _ => 1
    simp only [mul_one, show ∀ A : Sample n, refreshMean d r n (fun _ => 1) A = 1 from fun A => by simp [refreshMean]] at this
    exact this
  · have := refresh_pairing (d := d) (r := r) (n := n) (fun _ => 1) f
    simp only [one_mul] at this
    rw [← refresh_invariant (r := r) hd hn, ← this]; rfl

/-- The size of the larger of the two centered entries. -/
private def size2 (p : ℝ) (a : Bool × Bool × Bool) : ℝ :=
  max |(if a.1 then 1 else 0)-p| |(if (if a.2.1 then a.2.2 else a.1) then 1 else 0)-p|

private lemma first_bit (p : unitInterval) {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    [Finite α] [MeasurableSingletonClass α] (f : Bool × α → ℝ) :
    ∫ x, f x ∂(bernoulliMeasure true false p).prod μ = p*∫ a, f (true, a) ∂μ+(1-p)*∫ a, f (false, a) ∂μ := by
  rw [integral_prod _ .of_finite, integral_bernoulliMeasure]; simp

private lemma two_bits (p r : unitInterval) {φ : Bool → ℝ} (t : φ true = 1-p) (f : φ false = p) :
    ∫ a, φ a.1+φ (if a.2.1 then a.2.2 else a.1) ∂(bernoulliMeasure true false p).prod
      ((bernoulliMeasure true false (unitInterval.symm r)).prod (bernoulliMeasure true false p)) = 4*(p*(1-p)) := by
  simp only [first_bit, integral_bernoulliMeasure, unitInterval.coe_symm_eq, ite_true, ite_false, Bool.false_eq_true,
    smul_eq_mul, t, f]
  ring

private lemma size2_mean (p r : unitInterval) : ∫ a, size2 p a ∂(bernoulliMeasure true false p).prod
    ((bernoulliMeasure true false (unitInterval.symm r)).prod (bernoulliMeasure true false p)) ≤ 4*(p:ℝ) := by
  have h0 := p.2.1
  have e := two_bits p r (φ := fun b => |(if b then 1 else 0)-(p:ℝ)|) (abs_of_nonneg (sub_nonneg.2 p.2.2)) (by simp [h0])
  refine (FiniteMean.mono fun a => max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _)).trans (e.trans_le ?_)
  nlinarith [mul_nonneg h0 h0]

private lemma refresh_term_bound (p : ℝ) (c : ℕ → ℝ) {L : ℕ} {v : Word n} (hv : v ∈ paths n L) (b : Bool)
    (A : Entries n (Bool × Bool × Bool)) : |term p c v (triple_layer b A)| ≤ |c v.1| *bulk (size2 p) (E v) A := by
  rw [Walks.PathWave.term, abs_mul, Walks.weight, abs_prod]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have inj : Function.Injective (Walks.edge v.2) := fun a b e =>
    Fin.castSucc_injective _ ((Walks.PathWave.mem_paths.1 hv).2 (congrArg Prod.fst e))
  rw [bulk, E, edges, prod_image inj.injOn]
  refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
  cases b
  · exact le_max_left _ _
  · exact le_max_right _ _

/-! ### Variance -/

private lemma refresh_path (d : ℝ≥0) (r : unitInterval) (n j : ℕ) (A : Sample n) :
    refreshMean d r n (simpleTotal (edgeProb d n) (j+1)) A = (r:ℝ)^(j+1)*simpleTotal (edgeProb d n) (j+1) A := by
  have e : simpleTotal (n := n) (edgeProb d n) (j+1) = fun A =>
      ∑ v : Fin (j+2) → Fin n with v.Injective, Walks.weight (centered (edgeProb d n) A) v := rfl
  rw [e, refreshMean_sum, mul_sum]
  refine sum_congr rfl fun v hv => ?_
  have inj : Function.Injective (Walks.edge v) := fun a b e =>
    Fin.castSucc_injective _ ((mem_filter.1 hv).2 (congrArg Prod.fst e))
  have w (A : Sample n) : Walks.weight (centered (edgeProb d n) A) v =
      ∏ e ∈ edges v, ((if A e.1 e.2 then 1 else 0)-(edgeProb d n:ℝ)) := by
    rw [edges, prod_image inj.injOn]; rfl
  simp only [w]
  rw [refreshMean_prod d r (φ := fun b => (if b then 1 else 0)-(edgeProb d n:ℝ)) (by simp; ring),
    show #(edges v) = j+1 by rw [edges, card_image_of_injective _ inj, card_univ, Fintype.card_fin]]

private lemma refresh_cross_mean (s t : ℕ → ℝ) (L : ℕ) :
    ∫ ω, combination (edgeProb d n) s L ω.1*combination (edgeProb d n) t L (refresh ω.1 ω.2.1 ω.2.2) ∂refreshLaw d r n =
      ∑ j ∈ range L, s j*(t j*(r:ℝ)^(j+1))/n*(n.descFactorial (j+2)*(edgeProb d n*(1-edgeProb d n))^(j+1)) := by
  rw [refresh_pairing]
  have e (A : Sample n) : refreshMean d r n (combination (edgeProb d n) t L) A =
      ∑ j ∈ range L, t j*(r:ℝ)^(j+1)/√n*simpleTotal (edgeProb d n) (j+1) A := by
    change refreshMean d r n (fun A => ∑ j ∈ range L, t j/√n*simpleTotal (edgeProb d n) (j+1) A) A = _
    rw [refreshMean_sum]
    exact sum_congr rfl fun j _ => by
      rw [refreshMean_mul, show refreshMean d r n (fun A => simpleTotal (edgeProb d n) (j+1) A) A = _ from refresh_path ..]
      ring
  simp only [e, combination, sum_mul_sum, FiniteMean.sum]
  refine sum_congr rfl fun i hi => ?_
  have f (i j : ℕ) (A : Sample n) : s i/√n*simpleTotal (edgeProb d n) (i+1) A*
      (t j*(r:ℝ)^(j+1)/√n*simpleTotal (edgeProb d n) (j+1) A) = s i*(t j*(r:ℝ)^(j+1))/n*
        (simpleTotal (edgeProb d n) (i+1) A*simpleTotal (edgeProb d n) (j+1) A) := by
    rw [mul_mul_mul_comm, div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  simp only [f, integral_const_mul]
  rw [sum_eq_single_of_mem i hi fun j _ hj => by rw [Walks.simple_ne _ hj.symm, mul_zero], Walks.simple_self]

private lemma pair_variance (hd : 0 < d) (r : unitInterval) (s t : ℕ → ℝ) (L : ℕ) :
    Tendsto (fun n => ∫ ω, (combination (edgeProb d n) s L ω.1+
        combination (edgeProb d n) t L (refresh ω.1 ω.2.1 ω.2.2))^2 ∂refreshLaw d r n) atTop
      (𝓝 (∑ j ∈ range L, (s j^2+t j^2+2*(s j*t j*(r:ℝ)^(j+1)))*(d:ℝ)^(j+1))) := by
  have d0 : (0:ℝ) < d := hd
  have deg := Walks.edgeProb_degree d0
  simp only [Real.toNNReal_coe] at deg
  have cross : Tendsto (fun n : ℕ => ∑ j ∈ range L, s j*(t j*(r:ℝ)^(j+1))/n*(n.descFactorial (j+2)*
      ((edgeProb d n:ℝ)*(1-edgeProb d n))^(j+1))) atTop (𝓝 (∑ j ∈ range L, s j*(t j*(r:ℝ)^(j+1))*(d:ℝ)^(j+1))) := by
    refine tendsto_finsetSum _ fun j _ => ?_
    have a := (((deg.mul ((Walks.prob_zero deg).const_sub 1)).pow (j+1)).mul (Walks.descFactorial_limit (j+2))).const_mul
      (s j*(t j*(r:ℝ)^(j+1)))
    rw [sub_zero, mul_one, mul_one] at a
    refine a.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [mul_assoc (n:ℝ), mul_pow]
    field_simp
    ring
  have total := ((Walks.PathWave.variance_limit deg s L).add (Walks.PathWave.variance_limit deg t L)).add
    (cross.const_mul 2)
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib] at total
  refine (total.congr' ?_).trans_eq (congrArg 𝓝 (sum_congr rfl fun j _ => by ring))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (d:ℝ)] with n hn
  have a := refresh_pairing (d := d) (r := r) (n := n) (fun A => combination (edgeProb d n) s L A^2) fun _ => 1
  have b := refresh_pairing (d := d) (r := r) (n := n) (fun _ => 1) fun A => combination (edgeProb d n) t L A^2
  simp only [one_mul, mul_one, refresh_invariant hd hn, show ∀ A : Sample n, refreshMean d r n (fun _ => 1) A = 1 from
    fun A => by simp [refreshMean]] at a b
  rw [← a, ← b, ← refresh_cross_mean, ← FiniteMean.add, ← integral_const_mul, ← FiniteMean.add]
  exact integral_congr_ae (.of_forall fun ω => by ring)

/-! ### The characteristic function -/

private lemma pair_waves_raw (hd : 0 < d) (r : unitInterval) (s t : ℕ → ℝ) (L : ℕ) :
    Tendsto (fun n => ∫ ω, Complex.exp (((combination (edgeProb d n) s L ω.1+
        combination (edgeProb d n) t L (refresh ω.1 ω.2.1 ω.2.2) : ℝ) : ℂ)*Complex.I) ∂refreshLaw d r n) atTop
      (𝓝 (Complex.exp (-(∑ j ∈ range L, (s j^2+t j^2+2*(s j*t j*(r:ℝ)^(j+1)))*(d:ℝ)^(j+1))/2 : ℝ))) := by
  let X (n : ℕ) (v : Word n) (A : Entries n (Bool × Bool × Bool)) : ℝ :=
    term (edgeProb d n) (fun j => s j/√n) v (triple_layer false A)+term (edgeProb d n) (fun j => t j/√n) v (triple_layer true A)
  let R := ∑ j ∈ range L, (|s j|+|t j|)
  have tot (n : ℕ) (A : Entries n (Bool × Bool × Bool)) : Walks.PathWave.total (paths n L) (X n) A =
      combination (edgeProb d n) s L (triple_layer false A)+combination (edgeProb d n) t L (triple_layer true A) := by
    rw [combination_eq, combination_eq]; exact sum_add_distrib
  have pass {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ) (f : Sample n → Sample n → F) :
      ∫ A, f (triple_layer false A) (triple_layer true A) ∂entriesLaw n (tripleLaw d r n) =
        ∫ ω, f ω.1 (refresh ω.1 ω.2.1 ω.2.2) ∂refreshLaw d r n := by
    rw [← (triple_array d r n).map_eq, integral_map (triple_array d r n).aemeasurable
      (StronglyMeasurable.of_discrete).aestronglyMeasurable]; rfl
  have key := path_gaussian (μ := tripleLaw d r) (g := fun n => size2 (edgeProb d n)) (r := R) (C := 4*d+1) (L := L)
    (X := X) (v := ∑ j ∈ range L, (s j^2+t j^2+2*(s j*t j*(r:ℝ)^(j+1)))*(d:ℝ)^(j+1))
    (sum_nonneg fun _ _ => by positivity) (by linarith [d.2]) ?_ ?_
  · refine key.congr fun n => ?_
    simp only [tot]
    exact pass n fun A B => Complex.exp (((combination (edgeProb d n) s L A+combination (edgeProb d n) t L B : ℝ) : ℂ)*
      Complex.I)
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (d:ℝ)] with n hn
    have n0 : (0:ℝ) < n := lt_of_le_of_lt d.2 hn
    have p0 := (edgeProb d n).2.1
    have p1 := (edgeProb d n).2.2
    have bit (b : Bool) : |(if b then 1 else 0)-(edgeProb d n:ℝ)| ≤ 1 := by
      cases b <;> simp [abs_le] <;> constructor <;> linarith
    refine ⟨fun a => (abs_nonneg _).trans (le_max_left _ _), fun a => max_le (bit _) (bit _), ?_, ?_, ?_, ?_⟩
    · refine (size2_mean _ _).trans ?_
      rw [edgeProb_value hn.le, ← mul_div_assoc]
      gcongr; linarith
    · intro v A B e
      have (b : Bool) : ∀ a ∈ E v, triple_layer b A a.1 a.2 = triple_layer b B a.1 a.2 := fun a ha => by
        simp only [triple_layer, e a ha]
      exact congrArg₂ (· + ·) (Walks.PathWave.term_reads _ v _ _ (this false)) (Walks.PathWave.term_reads _ v _ _ (this true))
    · intro v hv
      rw [FiniteMean.add, layer_mean hd hn, layer_mean hd hn, Walks.PathWave.term_zero _ hv, Walks.PathWave.term_zero _ hv,
        add_zero]
    · intro v hv A
      refine (abs_add_le _ _).trans ((add_le_add (refresh_term_bound _ _ hv _ A) (refresh_term_bound _ _ hv _ A)).trans ?_)
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun _ _ => (abs_nonneg _).trans (le_max_left _ _))
      rw [abs_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), ← add_div]
      exact div_le_div_of_nonneg_right (single_le_sum (f := fun j => |s j|+|t j|) (fun _ _ => by positivity)
        (mem_range.2 (Walks.PathWave.mem_paths.1 hv).1)) (Real.sqrt_nonneg _)
  · refine (pair_variance hd r s t L).congr fun n => ?_
    simp only [tot]
    exact (pass n fun A B => (combination (edgeProb d n) s L A+combination (edgeProb d n) t L B)^2).symm

/-- **The characteristic function of the path sums of a graph and its refresh** for finitely many lengths. -/
theorem pair_waves (hd : 0 < d) (r : unitInterval) (a b : ℕ → ℝ) (L : ℕ) :
    Tendsto (fun n => ∫ ω, Complex.exp (((∑ j ∈ range L, (a j*pathCoord d n ω.1 j+
        b j*pathCoord d n (refresh ω.1 ω.2.1 ω.2.2) j) : ℝ) : ℂ)*Complex.I) ∂refreshLaw d r n) atTop
      (𝓝 (Complex.exp (-(∑ j ∈ range L, (a j^2+b j^2+2*(a j*b j*(r:ℝ)^(j+1)))*((d:ℝ)⁻¹)^(j+1))/2 : ℝ))) := by
  have d0 : (0:ℝ) < d := hd
  have key := pair_waves_raw hd r (fun j => a j/(d:ℝ)^(j+1)) (fun j => b j/(d:ℝ)^(j+1)) L
  have v (j : ℕ) : ((a j/(d:ℝ)^(j+1))^2+(b j/(d:ℝ)^(j+1))^2+2*(a j/(d:ℝ)^(j+1)*(b j/(d:ℝ)^(j+1))*(r:ℝ)^(j+1)))*(d:ℝ)^(j+1) =
      (a j^2+b j^2+2*(a j*b j*(r:ℝ)^(j+1)))*((d:ℝ)⁻¹)^(j+1) := by
    rw [inv_pow]; field_simp
  simp only [v] at key
  refine key.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have c (x : ℕ → ℝ) (A : Sample n) : combination (edgeProb d n) (fun j => x j/(d:ℝ)^(j+1)) L A =
      ∑ j ∈ range L, x j*pathCoord d n A j := by
    refine sum_congr rfl fun j _ => ?_
    rw [pathCoord, Walks.PathCoupling.coeff, Walks.PathCoupling.scale, ← mul_assoc]
    congr 1
    field_simp
    rw [Real.sq_sqrt n0.le]
  simp only [c, sum_add_distrib]

end SparseEdge.Prediction
