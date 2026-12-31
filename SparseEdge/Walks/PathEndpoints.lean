module

public import SparseEdge.Walks.PathArrival
public import SparseEdge.Walks.PathTransfer

@[expose] public section


/-! # Endpoint averages on the Bernoulli site -/
noncomputable section
open MeasureTheory Finset Real
open scoped NNReal
namespace SparseEdge.Walks.PathPolynomial
open SingularValues

variable {m : ℕ}

lemma relabel_series (p r : ℝ) (k : ℕ) (σ : Equiv.Perm (Fin m)) (b : Sample m) (f g : Mark m)
    (h : ∀ j v, f j v ↔ g j (σ ∘ v)) :
    series p r k f (relabel σ b) = series p r k g b := by
  refine sum_congr rfl fun j _ => congrArg (r^(j+1) * ·) ?_
  refine sum_bij (fun v _ => σ ∘ v) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro v hv
    exact mem_paths.mpr ⟨σ.injective.comp (mem_paths.mp hv).1, (h _ _).1 (mem_paths.mp hv).2⟩
  · intro v _ w _ he
    exact funext fun i => σ.injective (congrFun he i)
  · intro v hv
    have e : σ ∘ (σ.symm ∘ v) = v := by ext; simp
    exact ⟨_, mem_paths.mpr ⟨σ.symm.injective.comp (mem_paths.mp hv).1,
      (h _ _).2 (by rw [e]; exact (mem_paths.mp hv).2)⟩, e⟩

lemma stat_symm (d x : ℝ) (p : unitInterval) (N : ℕ) (σ : Equiv.Perm (Fin m)) (b : Sample m) :
    stat d x p N (relabel σ b) = stat d x p N b :=
  congrArg ((√N / (N:ℝ)) * ·) (relabel_series p (x/d) N σ b allPaths allPaths (fun _ _ => Iff.rfl))

lemma endpoint_symm (p r : ℝ) (k : ℕ) (σ : Equiv.Perm (Fin m)) (b : Sample m) (a : Fin m) :
    endpoint p r k (relabel σ b) a = endpoint p r k b (σ a) :=
  congrArg (1 + ·) (relabel_series _ _ _ _ _ _ _ (fun _ _ => σ.injective.eq_iff.symm))

end SparseEdge.Walks.PathPolynomial

namespace SparseEdge.MicroLaw.Balance.Site
open SingularValues Drift Signed Signed.NoisyClose Green Green.Micro Resolvent Walks Walks.PathPolynomial
variable {Γ : Type*} [Fintype Γ] {n m : ℕ} (S : Site Γ n)

def J (x : ℝ) (ℓ : ℕ) (b : Sample m) := endpoint S.p (x/S.d) ℓ b
def mag (x : ℝ) (ℓ : ℕ) (b : Sample m) := S.ν^2*√(∑ i, S.J x ℓ b i ^ 2)
def pathAvg (α : Idx Γ) (x : ℝ) (ℓ : ℕ) (b : Sample m) := S.ν^4*∑ i, S.J x ℓ b i*S.diag α b i

structure PathArg (x : ℝ) : Prop where
  unit : |x| ≤ 1
  budget : 100*(1+PathPolynomial.budget S.d) ≤ S.M

variable {S} {x : ℝ}

lemma path_budget (h : S.PathArg x) : budget S.d ≤ S.M/100 := by linarith [h.budget]

lemma site_prob (S : Site Γ n) (hm : m ≤ n+1) (k : 0 < m) : S.p.val ≤ S.d/m := by
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) S.p.2.1).trans S.mean_le.1

lemma J_second (h : S.PathArg x) (ℓ : ℕ) (hm : m ≤ n+1) (i : Fin m) :
    (∫ b, S.J x ℓ b i^2 ∂bernoulliMatrix m S.p) ≤ S.M/10 := by
  have hh := endpoint_second S.deg (S.site_prob hm (Fin.pos i)) h.unit ℓ i
  have pt (b : Sample m) : S.J x ℓ b i^2 ≤ 2*(S.J x ℓ b i-1)^2+2 := by nlinarith [sq_nonneg (S.J x ℓ b i-2)]
  integrate pt
  unfold J; linarith [h.budget, S.M_large.1]

lemma mag_sq (S : Site Γ n) (x : ℝ) (ℓ : ℕ) (b : Sample m) :
    S.mag x ℓ b^2 = S.ν^4*∑ i, S.J x ℓ b i^2 := by
  rw [mag, mul_pow, sq_sqrt (by positivity)]; ring

lemma mag_second (h : S.PathArg x) (ℓ : ℕ) (hm : m ≤ n+1) :
    ∫ b, S.mag x ℓ b^2 ∂bernoulliMatrix m S.p ≤ S.M/10 := by
  simp only [mag_sq, integral_const_mul, FiniteMean.sum]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => J_second h ℓ hm i) (by positivity : 0 ≤ S.ν^4)).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have u : (m:ℝ) ≤ size n := Nat.cast_le.mpr hm
  have := S.M_large.1
  have p := S.νp
  calc _ ≤ S.ν^4*(size n*(S.M/10)) := by gcongr
    _ = _ := by rw [← mul_assoc, mul_comm _ (size n), S.size_eq, one_mul]

lemma pathAvg_le (S : Site Γ n) (hm : m ≤ n+1) (α : Idx Γ) (x : ℝ) (ℓ : ℕ) (b : Sample m)
    (cap : ∀ i, S.diag α b i ≤ S.M*S.ν) :
    |S.pathAvg α x ℓ b| ≤ S.M*S.ν*S.mag x ℓ b := by
  have p := S.νp
  have := S.M_large.1
  have q : (∑ i, S.diag α b i^2) ≤ (S.M*S.ν/S.ν^2)^2 := by
    calc _ ≤ ∑ _i : Fin m, (S.M*S.ν)^2 := sum_le_sum fun i _ =>
            pow_le_pow_left₀ (S.diag_nonneg α b (.inl i)) (cap i) _
      _ = m*(S.M*S.ν)^2 := by simp
      _ ≤ size n * (S.M*S.ν)^2 := by gcongr; exact Nat.cast_le.mpr hm
      _ = _ := by rw [S.size_inv]; field_simp
  rw [pathAvg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ S.ν^4)]
  refine (mul_le_mul_of_nonneg_left (abs_sum_mul le_rfl q) (by positivity : 0 ≤ S.ν^4)).trans_eq ?_
  rw [sqrt_mul (by positivity), sqrt_sq (by positivity), mag]; field_simp

lemma J_recursion (S : Site Γ n) (x : ℝ) (ℓ : ℕ) (w : Sample (n+1)) :
    S.J x (ℓ+1) w 0 - 1 = x * ∑ i, S.J x ℓ (cutBits 0 w) i * S.list (low 0 w) i := by
  rw [J, recursion]
  change x/S.d * ∑ i, S.J x ℓ (cutBits 0 w) i * centered S.p w ((0 : Fin (n+1)).succAbove i) 0 = _
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have t : centered S.p w ((0 : Fin (n+1)).succAbove i) 0 = S.d * S.list (low 0 w) i := by
    unfold list centerBit
    rw [div_div, mul_self_sqrt S.dp.le, mul_div_cancel₀ _ S.dp.ne']
    rfl
  rw [t]; field_simp [S.dp.ne']

/-- Full exchange has only the invariant diagonal cutoff. -/
lemma path_exchange (S : Site Γ n) (α : Idx Γ) (x : ℝ) (ℓ : ℕ) (F : Pt (Idx Γ) → ℝ) :
    ∫ w, F (S.vertex.x w)*S.vertex.s w*
      (S.J x ℓ w 0*S.vertex.X α w-S.pathAvg α x ℓ w) ∂S.law = 0 := by
  let f (w : Sample (n+1)) (i) := F (S.vertex.x w)*S.vertex.s w*(S.J x ℓ w i*S.diag α w i)
  have v i : ∫ w, f w i ∂S.law = ∫ w, f w 0 ∂S.law :=
    tilted_vertex S.d (fun _ => S.T) f (fun σ w i => by
      simp only [f, J, S.test_relabel, S.diag_relabel, endpoint_symm]) i 0
  have e (w) : F (S.vertex.x w)*S.vertex.s w*(S.J x ℓ w 0*S.vertex.X α w-S.pathAvg α x ℓ w) =
      f w 0-S.ν^4*∑ i, f w i := by
    simp only [f, pathAvg, ← mul_sum]
    change _ = _*(_*S.vertex.X α w)-_
    ring
  simp only [e]
  mean_simp
  rw [sum_congr rfl fun i _ => v i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    show ((n+1 : ℕ) : ℝ) = size n from rfl, ← mul_assoc, mul_comm _ (size n), S.size_eq, one_mul, sub_self]

end SparseEdge.MicroLaw.Balance.Site
