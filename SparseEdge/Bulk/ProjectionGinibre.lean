module

public import SparseEdge.Bulk.ProjectionMarginal
public import SparseEdge.Bulk.Monomial
public import SparseEdge.Bulk.Fredholm

@[expose] public section


/-! # Finite Ginibre marginals with respect to product area -/

noncomputable section
open MeasureTheory
namespace SparseEdge.Bulk

theorem truncKernel_projection (m : ℕ) : IsProjectionKernel (truncKernel m) m :=
  ⟨integrable_truncKernel_diag m, integral_truncKernel_diag m,
    integrable_truncKernel_mul m, integral_truncKernel_mul m⟩

/-- Integrating out any initial block leaves the ordered correlation
of the fixed points times the factorial of the discarded block size. -/
theorem truncCorr_marginal {n k m : ℕ} (hn : n + k = m) (z : Fin k → ℂ) :
    Integrable (fun y : Fin n → ℂ => corr (truncKernel m) (Fin.append y z)) ∧
    (∫ y : Fin n → ℂ, corr (truncKernel m) (Fin.append y z)) =
      (n.factorial : ℝ) * corr (truncKernel m) z :=
  (truncKernel_projection m).marginal (continuous_corr (continuous_truncKernel m))
    (fun z => (truncCorr_bounds m z).1) hn z

theorem truncCorr_mass (m : ℕ) :
    Integrable (fun y : Fin m → ℂ => corr (truncKernel m) y) ∧
    (∫ y : Fin m → ℂ, corr (truncKernel m) y) = (m.factorial : ℝ) :=
  (truncKernel_projection m).mass (continuous_corr (continuous_truncKernel m))
    (fun z => (truncCorr_bounds m z).1)

theorem truncCorr_normalized (m : ℕ) :
    (∫ y : Fin m → ℂ, corr (truncKernel m) y / m.factorial) = 1 := by
  rw [integral_div, (truncCorr_mass m).2, div_self (by positivity)]

end SparseEdge.Bulk
