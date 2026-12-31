module

public import SparseEdge.Entrance.Tests
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section


/-! # Functions with bounded derivatives

`Jet m K s ψ` says that the derivatives of ψ of the orders k ≤ m are at most K sᵏ. The size s is 1/t² for the Gaussian
functionals at the widths tη. The constant K is multiplicative (`Jet.mul`, `Jet.prod`), and s stays the same. -/
open Finset
open scoped ContDiff
noncomputable section
namespace SparseEdge.MicroLaw.Rate
open Drift

/-- The derivatives of the orders k ≤ m are at most K sᵏ. -/
structure Jet (m : ℕ) (K s : ℝ) (ψ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ m ψ
  bound : ∀ k ≤ m, ∀ x, |iteratedDeriv k ψ x| ≤ K*s^k

variable {m : ℕ} {K K' s : ℝ} {φ ψ : ℝ → ℝ}

lemma Jet.val (h : Jet m K s ψ) (x : ℝ) : |ψ x| ≤ K := by simpa using h.bound 0 (Nat.zero_le _) x

lemma Jet.nonneg (h : Jet m K s ψ) : 0 ≤ K := (abs_nonneg _).trans (h.val 0)

lemma Jet.mono (h : Jet m K s ψ) (hs : 0 ≤ s) (l : K ≤ K') : Jet m K' s ψ :=
  ⟨h.smooth, fun k hk x => (h.bound k hk x).trans (by gcongr)⟩

lemma jet_one (m : ℕ) (hs : 0 ≤ s) : Jet m 1 s fun _ => 1 := ⟨contDiff_const, fun k _ x => by
  rw [iteratedDeriv_const]; split_ifs with h
  · simp [h]
  · rw [abs_zero]; positivity⟩

lemma Jet.const_mul (h : Jet m K s ψ) (c : ℝ) : Jet m (|c| * K) s fun x => c*ψ x := ⟨contDiff_const.mul h.smooth,
  fun k hk x => by
    rw [iteratedDeriv_const_mul_field, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.bound k hk x) (abs_nonneg c)⟩

/-- Leibniz' rule. -/
lemma Jet.mul (h : Jet m K s ψ) (g : Jet m K' s φ) (hs : 0 ≤ s) : Jet m (2^m*(K*K')) s fun x => ψ x*φ x := by
  have k0 := h.nonneg
  have k1 := g.nonneg
  refine ⟨h.smooth.mul g.smooth, fun k hk x => ?_⟩
  have key := norm_iteratedFDeriv_mul_le h.smooth g.smooth x (n := k) (by exact_mod_cast hk)
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at key
  refine key.trans ?_
  calc _ ≤ ∑ i ∈ range (k+1), (k.choose i : ℝ)*(K*K'*s^k) := by
        refine sum_le_sum fun i hi => ?_
        have hi := mem_range_succ_iff.1 hi
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ((mul_le_mul (h.bound i (hi.trans hk) x) (g.bound (k-i) (by omega) x)
          (abs_nonneg _) (by positivity)).trans_eq ?_) (by positivity)
        rw [← Nat.add_sub_of_le hi, Nat.add_sub_cancel_left, pow_add]; ring
    _ = 2^k*(K*K'*s^k) := by rw [← sum_mul]; congr 1; exact_mod_cast Nat.sum_range_choose k
    _ ≤ 2^m*(K*K'*s^k) := by gcongr; norm_num
    _ = _ := by ring

/-- Products of functions with the same constant. -/
lemma jet_prod {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℝ} (hs : 0 ≤ s) (h : ∀ i ∈ S, Jet m K s (f i)) :
    Jet m ((2^m*K)^S.card) s fun x => ∏ i ∈ S, f i x := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using jet_one m hs
  | insert i S hi ih =>
    have := (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj)) hs
    simp only [prod_insert hi]
    rw [card_insert_of_notMem hi, pow_succ']
    exact this.mono hs (by rw [mul_assoc])

/-- Fewer derivatives. -/
lemma Jet.of_le {l : ℕ} (h : Jet m K s ψ) (hl : l ≤ m) : Jet l K s ψ :=
  ⟨h.smooth.of_le (by exact_mod_cast hl), fun k hk x => h.bound k (hk.trans hl) x⟩

/-- The derivatives in a shifted and dilated variable. -/
lemma Jet.affine (h : Jet m K 1 ψ) (hs : 0 ≤ s) (o : ℝ) : Jet m K s fun u => ψ (s*(u-o)) := by
  have c : ContDiff ℝ m fun u => ψ (s*u) := h.smooth.comp (contDiff_const.mul contDiff_id)
  refine ⟨c.comp (contDiff_id.sub contDiff_const), fun k hk x => ?_⟩
  rw [iteratedDeriv_comp_sub_const (f := fun u => ψ (s*u)) (s := o),
    iteratedDeriv_comp_const_mul (h.smooth.of_le (by exact_mod_cast hk)), abs_mul, abs_of_nonneg (by positivity), mul_comm]
  have := h.bound k hk (s*(x-o))
  rw [one_pow, mul_one] at this
  gcongr

/-- The derivatives as functions, with a common bound. -/
lemma Jet.deriv (h : Jet m K s ψ) {k : ℕ} (hk : k < m) (x : ℝ) :
    HasDerivAt (iteratedDeriv k ψ) (iteratedDeriv (k+1) ψ x) x := by
  rw [iteratedDeriv_succ]
  exact (h.smooth.differentiable_iteratedDeriv k (by exact_mod_cast hk) x).hasDerivAt

/-- A function with two derivatives is a tame test. -/
lemma Jet.tame (h : Jet 2 K s ψ) (hs : 1 ≤ s) : Tame (fun x => (ψ x : ℂ)) (K*s^2) := by
  have e : (fun x => (ψ x : ℂ)) = Complex.ofRealCLM ∘ ψ := rfl
  refine ⟨Complex.ofRealCLM.contDiff.comp h.smooth, fun k hk x => ?_⟩
  have k0 := h.nonneg
  rw [e, Complex.ofRealCLM.iteratedFDeriv_comp_left h.smooth.contDiffAt (by exact_mod_cast hk)]
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
  have n1 : ‖Complex.ofRealCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
  refine (mul_le_of_le_one_left (norm_nonneg _) n1).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact (h.bound k hk x).trans (by gcongr)

/-- Functions whose derivatives of all orders exist and are bounded. -/
lemma jet_of_chain {f : ℕ → ℝ → ℝ} (d : ∀ k x, HasDerivAt (f k) (f (k+1) x) x) {C : ℕ → ℝ} (hC : ∀ k x, |f k x| ≤ C k)
    (m : ℕ) : Jet m (∑ k ∈ range (m+1), C k) 1 (f 0) := by
  have e k : iteratedDeriv k (f 0) = f k := by
    induction k with
    | zero => simp
    | succ k ih => rw [iteratedDeriv_succ, ih]; exact funext fun x => (d k x).deriv
  refine ⟨contDiff_nat_iff_iteratedDeriv.2 ⟨fun k _ => ?_, fun k _ => ?_⟩, fun k hk x => ?_⟩
  · rw [e]; exact continuous_iff_continuousAt.2 fun x => (d k x).continuousAt
  · rw [e]; exact fun x => (d k x).differentiableAt
  · rw [e, one_pow, mul_one]
    exact (hC k x).trans (single_le_sum (f := C) (fun k _ => (abs_nonneg _).trans (hC k 0))
      (mem_range_succ_iff.2 hk))

end SparseEdge.MicroLaw.Rate
