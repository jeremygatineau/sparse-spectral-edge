module

public import SparseEdge.Perron.Simple
public import SparseEdge.Perron.Tight

@[expose] public section


/-! # The largest eigenvalue is the only outlier

Let d > 1 and ε > 0. With probability tending to one the Perron root is a simple eigenvalue of the adjacency matrix and
no other eigenvalue has modulus at least (1+ε)√d (`perron_simple`). The eigenvalues of modulus at least (1+ε)√d are at
distance O(1/√n) from d in probability (`perron_window`). This is `root_simple` on the graphs that satisfy the bounds of
`Perron/Zeros` on a disk of radius R with √d/(1+ε) < R < √d. -/
open Finset Matrix MeasureTheory Filter Topology
noncomputable section
namespace SparseEdge.Perron
open SingularValues Walks

variable {n : ℕ} {d : ℝ}

/-- The Perron root is an eigenvalue of algebraic multiplicity one, and every eigenvalue of modulus at least (1+ε)√d is
equal to it and at distance at most C/√n from d. -/
structure Outlier (d ε C : ℝ) (A : Sample n) : Prop where
  eigenvalue : (perronRoot A : ℂ) ∈ spectrum ℂ (cx (adjacency A))
  simple : (cx (adjacency A)).charpoly.rootMultiplicity (perronRoot A : ℂ) = 1
  only : ∀ l ∈ spectrum ℂ (cx (adjacency A)), (1+ε)*√d ≤ ‖l‖ → l = perronRoot A
  near : ∀ l ∈ spectrum ℂ (cx (adjacency A)), (1+ε)*√d ≤ ‖l‖ → ‖l-d‖ ≤ C/√n

/-- **One simple eigenvalue outside the disk of radius (1+ε)√d**, up to probability η. -/
theorem perron_outlier (hd : 1 < d) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) : ∃ C, ∀ᶠ n : ℕ in atTop,
    (bernoulliMatrix n (edgeProb d.toNNReal n)).real {A | ¬Outlier d ε C A} ≤ η := by
  have d0 : 0 < d := by linarith
  have sd : 1 < √d := by rw [Real.lt_sqrt zero_le_one]; simpa
  have e1 : √d/(1+ε) < √d := div_lt_self (by linarith) (by linarith)
  obtain ⟨R, R1, Rd⟩ := exists_between (max_lt sd e1)
  obtain ⟨r, r1, rR⟩ := exists_between R1
  have rl := (le_max_left _ _).trans_lt r1
  have r0 : 0 < r := by linarith
  obtain ⟨B, B1, likely⟩ := bounds_likely hd (r0.trans rR) Rd hη
  obtain ⟨K, hK⟩ := exists_order r0 rR B
  obtain ⟨k, hk⟩ := root_simple (K := K) d0 rl rR (by linarith) hK
  have big : d/r ≤ (1+ε)*√d := by
    have := ((le_max_right _ _).trans_lt r1).le
    rw [div_le_iff₀ (by linarith)] at this
    rw [div_le_iff₀ r0]
    calc d = √d*√d := (Real.mul_self_sqrt d0.le).symm
      _ ≤ r*(1+ε)*√d := by gcongr
      _ = _ := by ring
  refine ⟨2*d*(2*Real.exp B*r*B), ?_⟩
  filter_upwards [hk, likely K k] with n h1 h2
  refine (measureReal_mono fun A hA => ?_).trans h2
  refine fun h => hA ?_
  obtain ⟨a, b, c⟩ := h1 A h
  exact ⟨a, b, fun l hl hb => (c l hl (big.trans hb)).1, fun l hl hb => (c l hl (big.trans hb)).2⟩

/-- **The Perron root is the only outlier**: with probability tending to one it is an eigenvalue of algebraic
multiplicity one, and every other eigenvalue has modulus less than (1+ε)√d. -/
theorem perron_simple (hd : 1 < d) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (bernoulliMatrix n (edgeProb d.toNNReal n)).real
      {A | (perronRoot A : ℂ) ∈ spectrum ℂ (cx (adjacency A)) ∧
        (cx (adjacency A)).charpoly.rootMultiplicity (perronRoot A : ℂ) = 1 ∧
        ∀ l ∈ spectrum ℂ (cx (adjacency A)), l ≠ perronRoot A → ‖l‖ < (1+ε)*√d}) atTop (𝓝 1) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => .of_forall fun n => measureReal_le_one.trans_lt ha⟩
  obtain ⟨C, hC⟩ := perron_outlier hd hε (show 0 < (1-a)/2 by linarith)
  filter_upwards [hC] with n hn
  have c := probReal_compl_eq_one_sub (μ := bernoulliMatrix n (edgeProb d.toNNReal n))
    (s := {A : Sample n | ¬Outlier d ε C A}) (Set.toFinite _).measurableSet
  refine lt_of_lt_of_le (by linarith) (c.symm.le.trans (measureReal_mono fun A hA => ?_))
  have h : Outlier d ε C A := not_not.1 hA
  exact ⟨h.eigenvalue, h.simple, fun l hl ne => not_le.1 fun b => ne (h.only l hl b)⟩

/-- **The window of the outlier**: up to probability η, every eigenvalue of modulus at least (1+ε)√d is at distance at most
C/√n from d. -/
theorem perron_window (hd : 1 < d) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) : ∃ C, ∀ᶠ n : ℕ in atTop,
    (bernoulliMatrix n (edgeProb d.toNNReal n)).real
      {A | ∃ l ∈ spectrum ℂ (cx (adjacency A)), (1+ε)*√d ≤ ‖l‖ ∧ C/√n < ‖l-d‖} ≤ η := by
  obtain ⟨C, hC⟩ := perron_outlier hd hε hη
  refine ⟨C, hC.mono fun n hn => (measureReal_mono fun A hA => ?_).trans hn⟩
  refine fun h => ?_
  obtain ⟨l, hl, b, far⟩ := hA
  exact (h.near l hl b).not_gt far

end SparseEdge.Perron
