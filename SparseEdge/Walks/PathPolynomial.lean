module

public import SparseEdge.Walks.PathCoupling
public import SparseEdge.Walks.BalanceMean

@[expose] public section


/-! # The finite simple-path polynomial

A mark selects a subset of simple paths at every length. Orthogonality
counts the selected paths exactly, also for marks that depend on the
endpoint or on a deleted vertex. All normalizations use the original size.
-/
open MeasureTheory Finset
noncomputable section
namespace SparseEdge.Walks.PathPolynomial
open SingularValues MicroLaw.Drift

variable {n j k : ℕ} {d x : ℝ}

abbrev Mark (n : ℕ) := (j : ℕ) → (Fin (j+2) → Fin n) → Prop

open Classical in
def paths (f : Mark n) (j : ℕ) : Finset (Fin (j+2) → Fin n) :=
  {v : Fin (j+2) → Fin n | v.Injective ∧ f j v}

@[simp] lemma mem_paths {f : Mark n} {v : Fin (j+2) → Fin n} :
    v ∈ paths f j ↔ v.Injective ∧ f j v := by simp [paths]

def allPaths : Mark n := fun _ _ => True
def ends (a : Fin n) : Mark n := fun j v => v (Fin.last (j+1)) = a
def hits (a : Fin n) : Mark n := fun _ v => a ∈ vertices v

def series (p r : ℝ) (k : ℕ) (f : Mark n) (A : Sample n) :=
  ∑ j ∈ range k, r^(j+1) * ∑ v ∈ paths f j, weight (centered p A) v

def poly (d x : ℝ) (p : unitInterval) (A : Sample n) :=
  (√n / (n:ℝ)) * series p (x/d) n allPaths A

def endpoint (p r : ℝ) (k : ℕ) (A : Sample n) (a : Fin n) :=
  1 + series p r k (ends a) A

lemma poly_coeff (d x : ℝ) (p : unitInterval) (A : Sample n) :
    poly d x p A = ∑ j ∈ range n, x^(j+1) * PathCoupling.coeff d p j A := by
  simp only [poly, series, paths, allPaths, and_true, PathCoupling.coeff,
    PathCoupling.scale, simpleTotal, mul_sum, div_pow]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

@[simp] theorem poly_one (d : ℝ) (p : unitInterval) (A : Sample n) :
    poly d 1 p A = PathCoupling.Z d p A := by
  simp [poly_coeff, PathCoupling.Z, PathCoupling.partialSum]

theorem series_second (p : unitInterval) (r : ℝ) (k : ℕ) (f : Mark n) :
    ∫ A, (series p r k f A)^2 ∂bernoulliMatrix n p =
      ∑ j ∈ range k, (r^2*(p*(1-p)))^(j+1) * #(paths f j) := by
  have e (i j : ℕ) (a b : ℝ) : r^(i+1)*a*(r^(j+1)*b) = r^(i+1)*r^(j+1)*(a*b) :=
    mul_mul_mul_comm _ _ _ _
  simp only [series, sq (∑ _ ∈ range k, _), sum_mul_sum, e]
  mean_simp
  refine sum_congr rfl fun i hi => ?_
  rw [sum_eq_single_of_mem i hi]
  · have diag (v) (hv : v ∈ paths f i) :
        (∑ w ∈ paths f i, ∫ A, weight (centered p A) v * weight (centered p A) w ∂bernoulliMatrix n p) =
          ((p:ℝ)*(1-p))^(i+1) := by
      rw [sum_eq_single_of_mem v hv, mean_weight_self p (mem_paths.mp hv).1]
      exact fun w hw h => mean_weight_ne p i.succ_pos i.succ_pos (mem_paths.mp hv).1
        (mem_paths.mp hw).1 fun ⟨_, e⟩ => h e.symm
    rw [sum_congr rfl diag, sum_const, nsmul_eq_mul, mul_pow (r^2), ← pow_mul, mul_comm 2, pow_mul]
    ring
  · intro j hj h
    rw [sum_eq_zero, mul_zero]
    exact fun v hv => sum_eq_zero fun w hw => mean_weight_ne p i.succ_pos j.succ_pos
      (mem_paths.mp hv).1 (mem_paths.mp hw).1 fun ⟨e, _⟩ => h (by omega)

private lemma same_count (a b : Fin n) (j : ℕ) :
    #(paths (hits a) j) = #(paths (hits b) j) := by
  let σ := Equiv.swap a b
  have h (v : Fin (j+2) → Fin n) : σ ∘ v ∈ paths (hits b) j ↔ v ∈ paths (hits a) j := by
    simp only [mem_paths, hits, vertices, mem_image, Function.comp_apply, σ,
      Equiv.swap_apply_eq_iff, Equiv.swap_apply_right, Equiv.comp_injective]
  exact card_bij' (fun v _ => σ ∘ v) (fun v _ => σ ∘ v) (fun v hv => (h v).2 hv)
    (fun v hv => (h _).1 (by simpa [Function.comp_def, σ] using hv))
    (fun v _ => by ext; simp [σ]) (fun v _ => by ext; simp [σ])

lemma hit_count (a : Fin n) (j : ℕ) :
    #(paths (hits a) j) ≤ (j+2)*n^(j+1) := by
  classical
  have h (b : Fin n) : paths (hits b) j = (paths allPaths j).filter (fun v => b ∈ vertices v) := by
    ext; simp [hits, allPaths]
  have hn : 0 < n := Nat.zero_lt_of_lt a.isLt
  apply le_of_mul_le_mul_left _ hn
  calc
    _ = ∑ b : Fin n, #(paths (hits b) j) := by simp_rw [same_count _ a]; simp
    _ = ∑ v ∈ paths (allPaths (n := n)) j, #(vertices v) := by
      simp_rw [h, card_filter]
      rw [sum_comm]
      simp
    _ ≤ ∑ _v ∈ paths (allPaths (n := n)) j, (j+2) := sum_le_sum fun v _ => by
      simpa [vertices] using (card_image_le (s := univ) (f := v))
    _ ≤ n^(j+2)*(j+2) := by
      rw [sum_const, smul_eq_mul]
      gcongr
      simpa using (card_le_univ (paths (allPaths (n := n)) j))
    _ = _ := by ring

/-- A uniform constant for the rooted second moments. -/
def budget (d : ℝ) := ∑' j : ℕ, (1/d)^(j+1)*((j:ℝ)+2)

private lemma summable_budget (hd : 1 < d) :
    Summable (fun j : ℕ => (1/d)^(j+1)*((j:ℝ)+2)) := by
  have d0 : 0 < d := by linarith
  have r : ‖1/d‖ < 1 := by rw [Real.norm_of_nonneg (by positivity)]; exact (div_lt_one d0).2 hd
  have a := summable_pow_mul_geometric_of_norm_lt_one 1 r
  have b := summable_geometric_of_norm_lt_one r
  refine ((a.add (b.mul_left 2)).mul_left (1/d)).congr fun j => ?_
  simp only [pow_one]; ring

theorem rooted_second (hd : 1 < d) {p : unitInterval} (hp : (p:ℝ) ≤ d/n) (hx : |x| ≤ 1)
    (k : ℕ) (a : Fin n) (f : Mark n) (hf : ∀ j v, f j v → hits a j v) :
    ∫ A, (series p (x/d) k f A)^2 ∂bernoulliMatrix n p ≤ budget d := by
  have d0 : 0 < d := by linarith
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt a.isLt
  have b : (x/d)^2*(p*(1-p)) ≤ (1/d)/n := by
    have h : (p:ℝ)*(1-p) ≤ d/n := (mul_le_of_le_one_right p.2.1 (by linarith [p.2.1])).trans hp
    have h' : 0 ≤ 1-(p:ℝ) := by linarith [p.2.2]
    have x1 := sq_le_sq.mpr (show |x| ≤ |(1:ℝ)| by simpa)
    rw [div_pow]
    exact (mul_le_mul (div_le_div_of_nonneg_right x1 (sq_nonneg _)) h
      (mul_nonneg p.2.1 h') (by positivity)).trans_eq (by field_simp)
  rw [series_second]
  refine le_trans ?_ ((summable_budget hd).sum_le_tsum (range k) fun j _ => by positivity)
  refine sum_le_sum fun j _ => ?_
  have h : paths f j ⊆ paths (hits a) j := by
    intro v hv
    exact mem_paths.mpr ⟨(mem_paths.mp hv).1, hf _ _ (mem_paths.mp hv).2⟩
  have p0 := p.2.1
  have p1 : 0 ≤ 1-(p:ℝ) := by linarith [p.2.2]
  calc
    _ ≤ (1/d/n)^(j+1) * (((j:ℝ)+2)*n^(j+1)) := by
      gcongr
      exact_mod_cast (card_le_card h).trans (hit_count a j)
    _ = _ := by rw [div_pow]; field_simp

theorem endpoint_second (hd : 1 < d) {p : unitInterval} (hp : (p:ℝ) ≤ d/n) (hx : |x| ≤ 1)
    (k : ℕ) (a : Fin n) :
    ∫ A, (endpoint p (x/d) k A a - 1)^2 ∂bernoulliMatrix n p ≤ budget d := by
  simp only [endpoint, add_sub_cancel_left]
  exact rooted_second hd hp hx k a (ends a) fun _ v h => h ▸ mem_vertices v _

end SparseEdge.Walks.PathPolynomial
