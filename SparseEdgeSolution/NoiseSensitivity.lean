module

public import SparseEdgeSolution.NoiseSensitivity.Example
public import SparseEdgeSolution.NoiseSensitivity.Degrees
public import SparseEdgeSolution.NoiseSensitivity.Fraction
public import SparseEdgeSolution.NoiseSensitivity.SingularValuesLimit

/-!
# Proof of the statements in `SparseEdgeChallenge.NoiseSensitivity`

The library `SparseEdge` proves the limit theorems for its own space of configurations. The files in
`SparseEdgeSolution/NoiseSensitivity` carry them over to the windows of the statement file.

* `Definitions`: the definitions of the statement file.
* `Vague`, `Points`, `Views`: windows are determined by countably many integrals, and these integrals are
  observations of the library. The windows of a graph are the image of its observations.
* `Laws`, `Structure`: `critical_law_exists`, `critical_law_proper`.
* `Times`, `Limits`, `Completions`: `completion_limit`, `completion_limit_effective`, `redraw_limit`.
* `Tests`, `ConditionalMeans`: `conditional_mean_lost`, `conditional_mean_critical`.
* `Stable`, `Correlated`: `edge_stable`, `edge_correlated`.
* `Fraction`: `fixed_fraction`.
* `Degrees`: `degree_law`, `conditional_mean_law`.
* `Example`: `exists_covariance_pos`.
* `Counts`, `SingularValuesLimit`: `singular_values_limit`.
-/
