module

public import SparseEdge.Assembly.Ginibre

@[expose] public section


/-! # The points of the graph and of the Ginibre matrices

Let c = d/(d-1). The points of the graph at the direction v are √(n/c) v̄ (λ_j - v), where λ_j are the eigenvalues of
B = A/√d (`graphPoints`). The points of a standard Gaussian matrix G of size m at the edge point 1 are √m (λ_j(G/√m) - 1)
(`ginibrePoints`). Eigenvalues are counted with multiplicity, as roots of the characteristic polynomial. We write

    f(X) = Σ_{x ∈ X} f(x)                                                                                 (`statistic`).

The zeros w of the pencil of the graph give the points v̄w/√c of the graph (`graph_points`). For the model with noise -G
they give the points θx + a(p) of the Ginibre matrix, with θ = T/√(cm) → 1 and a(p) = p/(2√c) + O(p²/T) (`model_points`,
`dilation_near`, `drift_near`). -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology Metric
open scoped NNReal ComplexConjugate
noncomputable section
namespace SparseEdge.Assembly
open MicroLaw MicroLaw.Closing Eigen
open SingularValues hiding scale

/-! ### Definitions -/

/-- The eigenvalues of a matrix, with multiplicity. -/
def eigenvalues {N : Type*} [Fintype N] [DecidableEq N] (M : Matrix N N ℂ) : Multiset ℂ := M.charpoly.roots

/-- The sum of f over the points of X. -/
def statistic (f : ℂ → ℝ) (X : Multiset ℂ) : ℝ := (X.map f).sum

/-- The normalized adjacency matrix B = A/√d. -/
def normalized (d : ℝ) {n : ℕ} (A : Sample n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => (((if A i j then 1 else 0 : ℝ)/√d : ℝ) : ℂ)

/-- **The points of the graph at the direction v**: √(n/c) v̄ (λ_j - v), c = d/(d-1). -/
def graphPoints (d : ℝ) (v : ℂ) {n : ℕ} (A : Sample n) : Multiset ℂ :=
  (eigenvalues (normalized d A)).map fun x => (√(n/(d/(d-1))) : ℝ)*conj v*(x-v)

/-- **The points of a standard Gaussian matrix at the edge**: √m (λ_j - 1) for the eigenvalues λ_j of G/√m. -/
def ginibrePoints (N : Noise) {m : ℕ} (g : Fin m × Fin m × Fin N.c → ℝ) : Multiset ℂ :=
  (eigenvalues ((((√m)⁻¹ : ℝ) : ℂ) • N.mat g)).map fun x => (√m : ℝ)*(x-1)

/-- The size of the Ginibre matrices: the even integer nearest to n^(1/8)/c, c = d/(d-1). -/
def evenSize (d : ℝ) (n : ℕ) : ℕ := 2*⌊(n:ℝ)^(1/8:ℝ)/(d/(d-1))/2+1/2⌋₊

/-! ### Affine maps -/

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- The eigenvalues of aM + b. -/
lemma eigenvalues_affine {a : ℂ} (ha : a ≠ 0) (b : ℂ) (M : Matrix N N ℂ) :
    eigenvalues (a • M+b • 1) = (eigenvalues M).map fun x => a*x+b := by
  have p : (a • M+b • 1).charpoly = 
      (((eigenvalues M).map fun x => a*x+b).map fun y => Polynomial.X-Polynomial.C y).prod := by
    refine Polynomial.funext fun x => ?_
    have e : Matrix.scalar N x-(a • M+b • 1) = a • (Matrix.scalar N ((x-b)/a)-M) := by
      ext i j
      by_cases h : i = j <;> simp [h, mul_sub]
      field_simp; ring
    have split := IsAlgClosed.splits M.charpoly
    have card : Fintype.card N = (eigenvalues M).card := by
      rw [eigenvalues, ← split.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim]
    have f := split.eq_prod_roots_of_monic (Matrix.charpoly_monic M)
    have scale (X : Multiset ℂ) : a^X.card*(X.map fun y => (x-b)/a-y).prod = (X.map fun y => x-(a*y+b)).prod := by
      induction X using Multiset.induction with
      | empty => simp
      | cons y X h =>
        rw [Multiset.card_cons, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, ← h]
        field_simp; ring
    rw [Matrix.eval_charpoly, e, Matrix.det_smul, ← Matrix.eval_charpoly, f, card, Polynomial.eval_multiset_prod,
      Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.map_map, Multiset.map_map]
    simpa [Function.comp_def, eigenvalues] using scale (eigenvalues M)
  rw [eigenvalues, p, Polynomial.roots_multiset_prod_X_sub_C]

/-- A statistic of the image points. -/
lemma statistic_map (f : ℂ → ℝ) (h : ℂ → ℂ) (X : Multiset ℂ) : statistic f (X.map h) = statistic (fun x => f (h x)) X := by
  rw [statistic, Multiset.map_map]; rfl

/-! ### The graph -/

/-- Rotate a moving window by the limiting direction u. -/
def orientedPoints (d : ℝ) (u v : ℂ) {n : ℕ} (A : Sample n) : Multiset ℂ :=
  (eigenvalues (normalized d A)).map fun x => (√(n/(d/(d-1))) : ℝ)*conj u*(x-v)

/-- **The zeros of the pencil of the graph** are √n (λ_j - v). -/
lemma oriented_points {Γ : Type*} {d : ℝ} (hd : 1 < d) (v u : Γ → ℂ) {n : ℕ} (hn : 0 < n) (r : Γ) (A : Sample n) (f : ℂ → ℝ) :
    statistic f (orientedPoints d (u r) (v r) A) =
      ((pencilZeros (graphPencil d v n r A) (graphSlope n r)).map fun w => f (conj (u r)*w/(√(d/(d-1)) : ℝ))).sum := by
  have s : (√n:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast hn : (0:ℝ) < n)).ne'
  have a : (scale n:ℂ) ≠ 0 := by exact_mod_cast (scale_pos n).ne'
  have e : (graphSlope n r)⁻¹ • graphPencil d v n r A = (√n:ℂ) • normalized d A+(-(√n*v r)) • 1 := by
    have : (graphSlope n r)⁻¹*(scale n:ℂ)⁻¹ = √n := by simp only [graphSlope, Nearby.slopeOf]; field_simp
    rw [graphPencil, smul_smul, this]
    ext i j
    by_cases h : i = j <;> simp [shifted, normalized, h]; ring
  have c0 : 0 < d/(d-1) := div_pos (by linarith) (by linarith)
  have c1 : ((√(d/(d-1)) : ℝ):ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 c0).ne'
  change _ = statistic _ (eigenvalues _)
  rw [e, eigenvalues_affine s, statistic_map, orientedPoints, statistic_map]
  congr 1
  funext x
  rw [Real.sqrt_div (Nat.cast_nonneg n)]
  congr 1
  push_cast
  field_simp
  ring

/-- **The zeros of the pencil of the graph** are √n (λ_j - v). -/
lemma graph_points {Γ : Type*} {d : ℝ} (hd : 1 < d) (v : Γ → ℂ) {n : ℕ} (hn : 0 < n) (r : Γ) (A : Sample n) (f : ℂ → ℝ) :
    statistic f (graphPoints d (v r) A) =
      ((pencilZeros (graphPencil d v n r A) (graphSlope n r)).map fun w => f (conj (v r)*w/(√(d/(d-1)) : ℝ))).sum :=
  oriented_points hd v v hn r A f

/-! ### The model -/

/-- The dilation θ = T/√(cm). -/
def dilation (T c : ℝ) (m : ℕ) : ℝ := T/(√c*√m)

/-- The translation a(p) = T/√c (1 - √(T/(T+p))). -/
def drift (T c p : ℝ) : ℝ := T/√c*(1-√(T/(T+p)))

/-- θ is close to one. -/
lemma dilation_near {T c : ℝ} {m : ℕ} (hT : 0 < T) (hc : 0 < c) (hm : 0 < m) (h : |(m:ℝ)-T^2/c| ≤ 1) :
    |dilation T c m-1| ≤ 1/m := by
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  have t0 : 0 ≤ dilation T c m := by unfold dilation; positivity
  have sq : dilation T c m^2 = T^2/c/m := by
    rw [dilation, div_pow, mul_pow, Real.sq_sqrt hc.le, Real.sq_sqrt m0.le]; field_simp
  have e : |dilation T c m^2-1| ≤ (1/m : ℝ) := by
    rw [sq, div_sub_one m0.ne', abs_div, abs_of_pos m0, abs_sub_comm]; gcongr
  refine le_trans ?_ e
  rw [show dilation T c m^2-1 = (dilation T c m-1)*(dilation T c m+1) by ring, abs_mul]
  exact le_mul_of_one_le_right (abs_nonneg _) (by rw [abs_of_nonneg (by linarith)]; linarith)

/-- a(p) is close to p/(2√c). -/
lemma drift_near {T c p : ℝ} (hT : 0 < T) (hp : |p| ≤ T/2) : |drift T c p-p/(2*√c)| ≤ 2*p^2/T/√c := by
  have a := (abs_le.1 hp).1
  have s : 0 < T+p := by linarith
  set y := √(T/(T+p))
  have y0 : 0 < y := Real.sqrt_pos.2 (by positivity)
  have ys : y^2*(T+p) = T := by rw [Real.sq_sqrt (by positivity)]; field_simp
  have y2 : y^2 ≤ 2 := by nlinarith
  have e1 : T*(1-y)*(1+y) = p*y^2 := by linear_combination -ys
  have b1 : |T*(1-y)| ≤ 2*|p| := by
    have : |T*(1-y)| * (1+y) = |p| * y^2 := by
      rw [← abs_of_pos (by linarith : 0 < 1+y), ← abs_mul, e1, abs_mul, abs_of_nonneg (sq_nonneg y)]
    nlinarith [abs_nonneg (T*(1-y)), abs_nonneg p]
  have e2 : (T*(1-y)-p/2)*(2*(1+y)*T) = -(p*(2*y+1)*(T*(1-y))) := by linear_combination 2*T*e1
  have b2 : |T*(1-y)-p/2| ≤ 2*p^2/T := by
    rw [le_div_iff₀ hT]
    have : |T*(1-y)-p/2| * (2*(1+y)*T) = |p| * (2*y+1)*|T*(1-y)| := by
      rw [← abs_of_pos (by positivity : 0 < 2*(1+y)*T), ← abs_mul, e2, abs_neg, abs_mul, abs_mul,
        abs_of_pos (by linarith : 0 < 2*y+1)]
    have k : |p| * (2*y+1)*|T*(1-y)| ≤ (2*(1+y))*(2*p^2) := by
      rw [← sq_abs p]
      calc _ ≤ |p| * (2*y+1)*(2*|p|) := by gcongr
        _ ≤ _ := by nlinarith [sq_nonneg |p|]
    have : (2*(1+y))*(|T*(1-y)-p/2| * T) ≤ (2*(1+y))*(2*p^2) := by linarith
    exact le_of_mul_le_mul_left this (by linarith)
  have e3 : drift T c p-p/(2*√c) = (T*(1-y)-p/2)/√c := by rw [drift]; ring
  rw [e3, abs_div, abs_of_nonneg (Real.sqrt_nonneg c)]
  gcongr

/-- **The zeros of the model** in terms of the Ginibre matrix -G. -/
lemma model_points {T c p : ℝ} (hT : 0 < T) (hc : 0 < c) (hp : 0 < T+p) {m : ℕ} (hm : 0 < m) {z : ℂ} (hz : ‖z‖ = 1)
    (N : Noise) (g : Fin m × Fin m × Fin N.c → ℝ) (f : ℂ → ℝ) :
    ((pencilZeros ((Ginibre.scalar T p m : ℂ) • 1+√T • N.mat g) (Ginibre.slope z T m)).map
      fun w => f (conj z*w/(√c : ℝ))).sum =
        statistic (fun x => f (dilation T c m*x+drift T c p)) (ginibrePoints N (-g)) := by
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  set l := Ginibre.slope z T m
  have z0 : conj z ≠ 0 := (map_ne_zero _).2 (norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero))
  have sT := Real.sqrt_pos.2 hT
  have sm := Real.sqrt_pos.2 m0
  have sc := Real.sqrt_pos.2 hc
  have el : l = -(conj z*(√m/√T : ℝ)) := by
    simp only [l, Ginibre.slope, Ginibre.rate, Ginibre.scalar, add_zero, Real.sqrt_div m0.le]
    rw [mul_div_cancel_left₀ _ hT.ne']
  have l0 : l ≠ 0 := by
    rw [el]; exact neg_ne_zero.2 (mul_ne_zero z0 (by exact_mod_cast (div_pos sm sT).ne'))
  have neg : N.mat g = (-(√m : ℝ) : ℂ) • ((((√m)⁻¹ : ℝ) : ℂ) • N.mat (-g)) := by
    rw [smul_smul]
    have : (-(√m : ℝ) : ℂ)*(((√m)⁻¹ : ℝ) : ℂ) = -1 := by
      rw [neg_mul, ← Complex.ofReal_mul, mul_inv_cancel₀ sm.ne', Complex.ofReal_one]
    rw [this]
    ext i j
    simp [Noise.mat]
  have e : l⁻¹ • ((Ginibre.scalar T p m : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)+√T • N.mat g) =
      (-(l⁻¹*√T*√m)) • ((((√m)⁻¹ : ℝ) : ℂ) • N.mat (-g))+(l⁻¹*Ginibre.scalar T p m) • 1 := by
    conv_lhs => rw [neg]
    rw [smul_add, smul_smul, ← Complex.coe_smul, smul_smul, smul_smul, add_comm]
    congr 2
    ring
  have a0 : -(l⁻¹*√T*√m) ≠ 0 := neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (inv_ne_zero l0)
    (by exact_mod_cast sT.ne')) (by exact_mod_cast sm.ne'))
  change statistic _ (eigenvalues _) = _
  rw [e, eigenvalues_affine a0, statistic_map, ginibrePoints, statistic_map]
  congr 1
  funext x
  congr 1
  have h1 : conj z*l⁻¹ = -(√T/√m : ℝ) := by
    rw [el, inv_neg, mul_inv, mul_neg, ← mul_assoc, mul_inv_cancel₀ z0, one_mul, ← Complex.ofReal_inv, inv_div]
  have h2 : √T/√m*Ginibre.scalar T p m = T*√(T/(T+p)) := by
    rw [Ginibre.scalar, Real.sqrt_div m0.le, Real.sqrt_div hT.le]; field_simp
  have h3 : √T/√m*√T*√m = T := by
    have := Real.mul_self_sqrt hT.le
    field_simp; nlinarith
  have q : conj z*(-(l⁻¹*√T*√m)*x+l⁻¹*Ginibre.scalar T p m) =
      ((√T/√m*√T*√m : ℝ):ℂ)*x-((√T/√m*Ginibre.scalar T p m : ℝ):ℂ) := by
    push_cast at h1 ⊢; linear_combination (-(√T*√m : ℂ)*x+Ginibre.scalar T p m)*h1
  rw [q, h2, h3, dilation, drift]
  have c1 : ((√c : ℝ):ℂ) ≠ 0 := by exact_mod_cast sc.ne'
  have c2 : ((√m : ℝ):ℂ) ≠ 0 := by exact_mod_cast sm.ne'
  push_cast
  field_simp
  ring

/-! ### The size -/

variable {d : ℝ}

/-- The size of the Ginibre matrices is within distance one of T²/c. -/
lemma even_sized (hd : 1 < d) : Sized d (evenSize d) := fun n => by
  have c0 : 0 < d/(d-1) := div_pos (by linarith) (by linarith)
  have c1 : 1 ≤ d/(d-1) := (one_le_div (by linarith)).2 (by linarith)
  have near (x : ℝ) (x0 : 0 ≤ x) : |((2*⌊x/2+1/2⌋₊ : ℕ):ℝ)-x| ≤ 1 := by
    have a := Nat.floor_le (show 0 ≤ x/2+1/2 by linarith)
    have b := Nat.lt_floor_add_one (x/2+1/2)
    push_cast; rw [abs_le]; constructor <;> linarith
  rcases n.eq_zero_or_pos with rfl | hn
  · have t : time 0 = 1 := by norm_num [time]
    have e : evenSize d 0 = 0 := by norm_num [evenSize]
    rw [t, e, Nat.cast_zero, zero_sub, abs_neg, one_pow, abs_of_pos (by positivity)]
    exact (div_le_one c0).2 c1
  · have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have t : time n^2 = (n:ℝ)^(1/8:ℝ) := by
      rw [time, max_eq_right (Real.one_le_rpow n1 (by norm_num)), ← Real.rpow_mul_natCast (by linarith)]; norm_num
    rw [t]
    exact near _ (by positivity)

/-- The sizes tend to infinity. -/
lemma sized_large {m : ℕ → ℕ} (hd : 1 < d) (size : Sized d m) : Tendsto m atTop atTop := by
  have c0 : 0 < d/(d-1) := div_pos (by linarith) (by linarith)
  have a : Tendsto (fun n => time n^2/(d/(d-1))-1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (((tendsto_pow_atTop two_ne_zero).comp time_large).atTop_div_const c0)
  exact tendsto_natCast_atTop_iff.1 (tendsto_atTop_mono (fun n => by linarith [(abs_le.1 (size n)).1]) a)

end SparseEdge.Assembly
