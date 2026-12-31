module

public import SparseEdge.Walks.PathCoupling
public import SparseEdge.Walks.PathCouplUniform

@[expose] public section


/-! # Mixed moments of paths on two nested graphs -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
noncomputable section
namespace SparseEdge.Walks.PathCoupling
open SingularValues
variable {n j : ℕ} {p q : unitInterval} {d : ℝ}

private def cross (p q : unitInterval) (i j : ℕ) := ∫ u, x p u ^ i * x q u ^ j

private lemma mixed (p q : unitInterval) {i : ℕ} (v : Fin (i+1) → Fin n) (w : Fin (j+1) → Fin n) :
    ∫ A, weight (centered p A.1) v * weight (centered q A.2) w ∂joint n p q =
      ∏ e, cross p q (uses v e) (uses w e) := by
  rw [joint, integral_map ((graph_meas p).prodMk (graph_meas q)).aemeasurable
    (measurable_of_finite _).aestronglyMeasurable]
  simp only [weight_eq, ← prod_mul_distrib, Fintype.prod_prod_type]
  let f := fun a b u => x p u ^ uses v (a,b) * x q u ^ uses w (a,b)
  change ∫ U : Uniforms n, ∏ a, ∏ b, f a b (U a b) ∂Measure.pi
    (fun _ => Measure.pi fun _ => volume) = _
  rw [integral_fintype_prod_eq_prod (fun a (u : Fin n → unitInterval) => ∏ b, f a b (u b))]
  exact prod_congr rfl fun a _ => integral_fintype_prod_eq_prod (f a)

private lemma diagonal (h : q ≤ p) {v : Fin (j+1) → Fin n} (hv : v.Injective) :
    ∫ A, weight (centered p A.1) v * weight (centered q A.2) v ∂joint n p q =
      ((q:ℝ)*(1-p))^j := by
  have c : #(edges v) = j := by
    rw [edges, card_image_of_injective, card_univ, Fintype.card_fin]
    exact fun a b h => Fin.castSucc_injective _ (hv (congrArg Prod.fst h))
  rw [mixed, ← prod_subset (subset_univ (edges v))]
  · refine (prod_congr rfl fun e he => ?_).trans (by rw [prod_const, c])
    have := uses_le_one hv e
    have : uses v e ≠ 0 := fun h => uses_eq_zero.1 h he
    rw [show uses v e = 1 by omega]
    simpa [cross] using bit_cross p q h
  · intro e _ he
    simp [uses_eq_zero.2 he, cross]

private lemma off (p q : unitInterval) {i : ℕ} {v : Fin (i+1) → Fin n} {w : Fin (j+1) → Fin n} (hi : 0 < i) (hj : 0 < j)
    (hv : v.Injective) (hw : w.Injective) (hne : ¬∃ e : i = j, v = w ∘ Fin.cast (by rw [e])) :
    ∫ A, weight (centered p A.1) v * weight (centered q A.2) w ∂joint n p q = 0 := by
  rw [mixed, prod_eq_zero_iff]
  by_contra! c
  have s : edges v = edges w := by
    ext e
    have ce := c e (mem_univ e)
    have a := uses_le_one hv e
    have b := uses_le_one hw e
    rw [← not_iff_not, ← uses_eq_zero, ← uses_eq_zero]
    constructor
    · intro h
      by_contra ne
      exact ce (by simp [cross, h, show uses w e = 1 by omega, bit_mean])
    · intro h
      by_contra ne
      exact ce (by simp [cross, h, show uses v e = 1 by omega, bit_mean])
  obtain ⟨a, _⟩ := follow hi hv hw s i (by omega)
  obtain ⟨b, _⟩ := follow hj hw hv s.symm j (by omega)
  obtain rfl : i = j := by omega
  exact hne ⟨rfl, funext fun t => (follow hi hv hw s t t.2).2⟩

lemma simple_cross_ne (p q : unitInterval) {i j : ℕ} (h : i ≠ j) :
    ∫ A, simpleTotal p (i+1) A.1 * simpleTotal q (j+1) A.2 ∂joint n p q = 0 := by
  simp only [simpleTotal, sum_mul_sum]
  mean_simp
  exact sum_eq_zero fun v hv => sum_eq_zero fun w hw => off p q i.succ_pos j.succ_pos
    (mem_filter.1 hv).2 (mem_filter.1 hw).2 fun ⟨_, _⟩ => by omega

lemma simple_cross (h : q ≤ p) (j : ℕ) :
    ∫ A, simpleTotal p (j+1) A.1 * simpleTotal q (j+1) A.2 ∂joint n p q =
      n.descFactorial (j+2)*((q:ℝ)*(1-p))^(j+1) := by
  have c : #{v : Fin (j+1+1) → Fin n | v.Injective} = n.descFactorial (j+2) := by
    rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _),
      Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  simp only [simpleTotal, sum_mul_sum]
  mean_simp
  rw [← c, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun v hv => ?_
  rw [sum_eq_single_of_mem v hv fun w hw ne => off p q j.succ_pos j.succ_pos (mem_filter.1 hv).2
    (mem_filter.1 hw).2 fun ⟨_, e⟩ => ne e.symm]
  exact diagonal h (mem_filter.1 hv).2

private lemma limit_term (hd : 0 < d) {p q : ℕ → unitInterval}
    (hp : Tendsto (fun n : ℕ => (n:ℝ)*p n) atTop (𝓝 d))
    (hq : Tendsto (fun n : ℕ => (n:ℝ)*q n) atTop (𝓝 d)) (j : ℕ) :
    Tendsto (fun n : ℕ => scale d n j ^ 2 *
      (n.descFactorial (j+2)*((q n:ℝ)*(1-p n))^(j+1))) atTop (𝓝 ((1/d)^(j+1))) := by
  have a := (((hq.mul ((prob_zero hp).const_sub 1)).pow (j+1)).mul (descFactorial_limit (j+2))).const_mul
    (1/(d^(j+1))^2)
  rw [show 1/(d^(j+1))^2*((d*(1-0))^(j+1)*1) = (1/d)^(j+1) by
    simp only [div_pow, one_pow, sub_zero, mul_one]; field_simp] at a
  refine a.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [scale, div_pow, Real.sq_sqrt (by positivity), mul_assoc (n:ℝ), mul_pow]
  field_simp
  ring

lemma coeff_limit (hd : 0 < d) {p q : ℕ → unitInterval}
    (hp : Tendsto (fun n : ℕ => (n:ℝ)*p n) atTop (𝓝 d))
    (hq : Tendsto (fun n : ℕ => (n:ℝ)*q n) atTop (𝓝 d))
    (h : ∀ᶠ n in atTop, q n ≤ p n) (j : ℕ) :
    Tendsto (fun n => ∫ A, (coeff d (p n) j A.1 - coeff d (q n) j A.2)^2 ∂joint n (p n) (q n))
      atTop (𝓝 0) := by
  have a := ((limit_term hd hp hp j).sub ((limit_term hd hp hq j).const_mul 2)).add (limit_term hd hq hq j)
  rw [show (1/d)^(j+1)-2*(1/d)^(j+1)+(1/d)^(j+1) = 0 by ring] at a
  refine a.congr' ?_
  filter_upwards [h] with n hn
  have fst := integral_map (μ := joint n (p n) (q n)) measurable_fst.aemeasurable
    (f := fun A => simpleTotal (p n) (j+1) A * simpleTotal (p n) (j+1) A)
    (measurable_of_finite _).aestronglyMeasurable
  have snd := integral_map (μ := joint n (p n) (q n)) measurable_snd.aemeasurable
    (f := fun A => simpleTotal (q n) (j+1) A * simpleTotal (q n) (j+1) A)
    (measurable_of_finite _).aestronglyMeasurable
  rw [fst_map, simple_self] at fst
  rw [snd_map, simple_self] at snd
  simp only [coeff, ← mul_sub, mul_pow, sub_sq, sq (simpleTotal _ _ _), mul_assoc (2:ℝ)]
  mean_simp
  rw [← fst, ← snd, simple_cross hn]
  simp only [mul_pow]
  ring

end SparseEdge.Walks.PathCoupling
