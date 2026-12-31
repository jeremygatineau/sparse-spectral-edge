module

public import SparseEdge.Bulk.EdgeSpatial
public import SparseEdge.Bulk.EdgeVelocity
public import SparseEdge.Eigen.VelocityBlocks
public import SparseEdge.Eigen.VelocityMix
public import SparseEdge.Bulk.Roots

@[expose] public section


/-! # Linear observations of the velocities on a random continuity disk -/
open Matrix MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped NNReal ComplexConjugate MatrixOrder
noncomputable section
namespace SparseEdge.Bulk.EdgeSpeed
open Eigen Assembly Limit Limit.WindowPencil MicroLaw MicroLaw.Closing EdgeCompare
  EdgeIndependent EdgeMarks EdgeMixed Eigen.Velocity
open scoped EdgePositive

variable {Γ I J : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype I] [DecidableEq I]
  [Fintype J] {d : ℝ≥0} {n : ℕ}

abbrev Codes (I J : Type*) := J ⊕ I × I × Bool

def product (u v : ℂ → ℂ) (b : Bool) (x : PairParam) :=
  let z := u x.1 * conj (v x.2.1) * x.2.2
  if b then z.re else z.im

def aug (f : J → TestFn) (u : I → ℂ → ℂ) : Codes I J → TestFn :=
  Sum.elim f (fun p => product (u p.1) (u p.2.1) p.2.2)

def atWindow (j : J → Γ) (r : I → Γ) : Codes I J → Γ :=
  Sum.elim j (fun p => r p.1)

def extendBy {α : Type*} (I : Type*) (a : J → α) (b : α) : Codes I J → α :=
  Sum.elim a (fun _ => b)

def decode (r : I → Γ) (x : Codes I J → ℝ) : Matrix I I ℂ :=
  of fun i j => if r i = r j then
    ⟨x (.inr (i,j,true)),x (.inr (i,j,false))⟩ else 0

omit [Fintype Γ] [Fintype I] [Fintype J] [DecidableEq I] in
lemma decode_eq {K : Γ → Type*} [∀ a, Fintype (K a)] (r : I → Γ)
    (u : I → ℂ → ℂ) (p : ∀ a, K a → ℂ) (G : ∀ a, Matrix (K a) (K a) ℂ)
    (x : Codes I J → ℝ)
    (h : ∀ i j b, x (.inr (i,j,b)) =
      ∑ a, ∑ c, product (u i) (u j) b (p (r i) a,p (r i) c,G (r i) a c)) :
    decode r x = blockCov r (fun i k => u i (p (r i) k)) G := by
  have e (a b : Γ) (v w : ℂ → ℂ) :
      (if a = b then
        (⟨∑ l, ∑ k, product v w true (p a l,p a k,G a l k),
          ∑ l, ∑ k, product v w false (p a l,p a k,G a l k)⟩ : ℂ) else 0) =
      if h : a = b then ∑ l, ∑ k, v (p a l)*conj (w (p b k))*G a l (h.symm ▸ k) else 0 := by
    by_cases t : a = b
    · subst b; simp only [↓reduceIte,↓reduceDIte]
      apply Complex.ext <;> simp [product,Complex.re_sum,Complex.im_sum]
    simp [t]
  ext i j : 1
  simp only [decode,of_apply,h,blockCov]
  exact e _ _ _ _

abbrev Label (n : ℕ) := Fin (Fintype.card (Fin n))
abbrev White (Γ : Type*) (n : ℕ) := (Σ _ : Γ, Fin n × Fin n) × Bool

def W (g : White Γ n → ℝ) (a : Γ) : Matrix (Fin n) (Fin n) ℂ :=
  noise fun j => g (⟨a,j.1⟩,j.2)

/-- Integrate the velocity at each occurrence against its spatial weight.
All observations at a given direction use exactly the same matrix W. -/
def graph (d : ℝ≥0) (z : ℕ → Γ → ℂ) (r : I → Γ) (u : I → ℂ → ℂ) (own : Bool)
    (n : ℕ) (A : Sample n) (g : White Γ n → ℝ) (i : I) :=
  ∑ k, let x := rootArray (normalized d A) k
       u i (position d (z n (r i)) own A x) *
         (velocity (normalized d A) (W g (r i)) x / (√(√((d:ℝ)/(d-1)*n)):ℂ))

omit [DecidableEq Γ] [DecidableEq I] in
lemma graph_meas (d : ℝ≥0) (z : ℕ → Γ → ℂ) (r : I → Γ) (u : I → ℂ → ℂ) (own : Bool)
    (n : ℕ) : Measurable (Function.uncurry (graph d z r u own n)) := by
  apply measurable_from_prod_countable_right
  intro A
  apply Continuous.measurable
  unfold Function.uncurry graph
  simp only [velocity,W,Velocity.noise,Matrix.trace,diag_apply,Matrix.mul_apply,of_apply]
  fun_prop

set_option maxHeartbeats 600000 in
omit [Fintype J] in
theorem graph_law (hd : 1 < (d:ℝ)) (z : ℕ → Γ → ℂ) (hz : ∀ n i, ‖z n i‖ = 1)
    (j : J → Γ) (f : J → TestFn) (b : J → Bool) (r : I → Γ) (u : I → ℂ → ℂ) (own : Bool)
    (hn : 0 < n) (A : Sample n) :
    (std _).map (graph d z r u own n A) = (std _).map (Velocity.sample (decode r
      (graphValues d z (atWindow j r) (aug f u) (extendBy I b own) n A))) := by
  let x := rootArray (normalized d A)
  let t := (d:ℝ)/(d-1)*n
  let s := (√(√t):ℂ)⁻¹
  let B := rows (normalized d A) x s
  let p (a : Γ) k := position d (z n a) own A (x k)
  let T (i : I) k := u i (p (r i) k)
  have h : graph d z r u own n A = blockDraw (K := fun _ => Label n)
      (J := fun _ => Fin n × Fin n) r T (fun _ => B) := by
    funext g i
    simp only [blockDraw,B,draw_velocity,s,inv_mul_eq_div]
    rfl
  rw [h,block_law]
  have e : B * Bᴴ = of (fun l k => entry d A (x l) (x k)) := by
    rw [show B = rows (normalized d A) x s from rfl,rows_gram]
    have ss : s * conj s = (√t:ℂ)⁻¹ := by
      unfold s
      rw [map_inv₀,Complex.conj_ofReal,← mul_inv,← Complex.ofReal_mul,
        Real.mul_self_sqrt (Real.sqrt_nonneg _)]
    simp only [ss,inv_mul_eq_div,entry,t]
  rw [e]
  apply congrArg (fun G : Matrix I I ℂ => (std _).map (Velocity.sample G))
  symm
  apply decode_eq (K := fun _ => Label n) r u p (fun _ => of (fun l k => entry d A (x l) (x k)))
  intro i l c
  rw [graph_values hd z hz _ _ _ hn]
  simp only [← rootArray_map,statistic,Multiset.map_map,of_apply]
  rfl

end SparseEdge.Bulk.EdgeSpeed
