module

public import SparseEdge.TraceLaw.Chain

@[expose] public section


/-! # The trace law

Let `Q` be the centered matrix `(A - p 11ᵀ)/√d - z` with `n+1` vertices. Here `A` has independent Bernoulli(`p`)
entries and `|z|² = 1 + O(n^(-1/2))`. The tilt `s`, with `0 ≤ s ≤ n^(1/8)`, removes a few edges: the odds of an edge
are multiplied by `exp(-s/√n)`, so `p` is `(d/n)(1 - s/√n)` up to terms of order `(1+s²)/n²` (`Matrix/Tilt`). Let
`X_k` be the diagonal entries of the imaginary part of the resolvent at `iη`, and let `b(η)` be their mean. Then
`n η b(η) = ∑ⱼ η²/(sⱼ²+η²)` is a smooth count of the singular values `sⱼ` below `η`. Let `c = d/(d-1)`, let `α/n` be
the variance of an entry of `Q`, and let `r` be the positive root of `η = ω r + c r³` with the drift `ω = 1 - α/|z|²`.
The law (`trace_law`) says

  `P(|b(η)/r - 1| > ε) ≤ C/(n η r) + n^(-3/4)`   for `n^(-3/4) ≤ η ≤ n^(-1/24)` and `ω ≥ -η^(2/3)`.

So the count is close to its prediction `n η r` as soon as this prediction is large.

**One deleted vertex** (`Vertex`). Delete the vertex `k`. The minor has the trace `B`. Its resolvent and the two
lists of the vertex give the incoming form `C`, the outgoing form `A` and the mixed form `e`, and

  `X_k = C/(|z-e|² + A C)`,   `b - B = O((A C + |v|)/(n η))` with `v = η ∂_η e`.

Given the minor, `A` and `C` are independent with mean `μ = η + αB`. The mixed forms are centered, and by the Ward
identity their squares have mean at most `2C/(nη)` (`Lists`). So `X_k` is `C/|z|² - A C²/|z|⁴` up to centered and
small terms, with mean `μ/|z|² - μ 𝖰/|z|⁴`, where `𝖰` is the mean of `C²`.

**Exchange** (`Exchange`). Let `D` be the mean of the `X_k²`. The sums over `k` of `f(b) (X_k-b)` and of
`ψ(b) (D-X_k²)` are zero for all functions `f` and `ψ`. The labels are exchangeable, so the expansion at one vertex
gives `E f(B) (μ/|z|² - B - μ 𝖰/|z|⁴) + E ψ(B) (D-𝖰) = O(1/(n η r))`. No logarithm is lost, because only the mean of
the quadratic errors enters. The expansion fails if `e` is not small. Such a vertex is recognized at a larger width
`u`, where the resolvent is smoother and the event has a probability smaller by a power of `n`.

**The cubic** (`Balance`). The Ward identity gives `𝖰 = B² + D/d`. So `D` disappears, and for `ψ(t) = t f(t)/(d-1)`
the unknown `𝖰` cancels as well. What remains is `E f(B) N(B) ≈ 0` for the cubic `N(t) = η - ω t - c t³` with the
root `r`.

**One step** (`Step`). Choose `f` with the sign of `N` and equal to zero near `r` (`Test`). Then `E f(B) N(B) ≈ 0`
says that `B` is rarely away from `r`, as long as the trace at the larger width `u` has its natural size `u^(1/3)`.
All losses of the proof are collected in one slack, which is smaller than any power of `n` (`Window`, `Stage`).

**The chain** (`Start`, `Chain`). The step allows `u = η^(4/5)`. Thirteen steps lead from `n^(-1/24)` to
`n^(-3/4)`. Above `n^(-1/24)` the coarse cubic equation and a variance bound over the rows give the upper bound. The
costs of the steps add up to `C/(n η r)`, since the root increases with the width.

`TraceLaw/Count` has the consequence for the number of edges, `Process/Traces` those for the singular values. -/
noncomputable section
open MeasureTheory Filter
open scoped NNReal
namespace SparseEdge.TraceLaw
open MicroLaw.Signed

/-- **The trace law.** In the critical window let `r` be the positive root of `c r³ + ω r = η`, with `c = d/(d-1)` and
the drift `ω ≥ -η^(2/3)`. For `n^(-3/4) ≤ η ≤ n^(-1/24)` the trace per vertex of the centered matrix at the width `η`
is between `(1-ε) r` and `(1+ε) r`, up to the probability `C/(n η r) + n^(-3/4)`. -/
theorem trace_law {d : ℝ≥0} (hd : 1 < (d:ℝ)) (O : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ s z, Window n O s z →
      ∀ η ∈ Set.Icc (size n^(-(3/4):ℝ)) (size n^(-(1/24):ℝ)), ∀ r, -η^(2/3:ℝ) ≤ drift n d s z →
        Root d η (drift n d s z) r →
          (fullLaw n d s).real {A | ε < |trace d s z η A/r-1|} ≤ C/(size n*η*r)+size n^(-(3/4):ℝ) := by
  -- after `k` steps the upper bound holds down to the width `n^(-x)` with `x = (5/4)^k/24`
  have all (k : ℕ) : 1/24 ≤ (5/4:ℝ)^k*(1/24) ∧ Upper d O ((5/4)^k*(1/24)) := by
    induction k with
    | zero => simpa using coarse_start hd O
    | succ k ih => rw [pow_succ',mul_assoc]; exact ⟨by linarith [ih.1],ih.2.next hd ih.1⟩
  obtain ⟨C,C0,law⟩ := law_of_upper hd (all 12).2 hε
  refine ⟨C,C0,law.mono fun n law s z W η hη => law s z W η (le_trans ?_ hη.1) hη.1 hη.2⟩
  exact Real.rpow_le_rpow_of_exponent_le (one_le_size n) (by norm_num)

end SparseEdge.TraceLaw
