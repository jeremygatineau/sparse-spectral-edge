# The spectral edge of sparse random digraphs

Full edge universality of the small singular values fails for directed Erdős–Rényi graphs of fixed mean degree d. At a point z of the unit circle, the small singular values of A/√d − z have order n^(−3/4) and, once rescaled, converge to those of a Ginibre matrix at a randomly shifted point. The shift depends on the graph through its Perron eigenvalue λ. It is proportional to P, the Gaussian limit of √n(λ/d − 1).

Consequently, their edge universality still holds, but on the effective edge of the graph, the circle of radius √(λ/d) ≈ 1 + P/(2√n). There the limit is the unshifted Ginibre law.

This repository contains the Lean 4 proofs. The [note](note/singular-values.pdf) states the results in ordinary notation and outlines the argument.

## The result

A is the adjacency matrix of a random directed graph on n vertices, where each of the n² possible edges, loops included, is present independently with probability d/n. The mean degree d > 1 stays fixed as n → ∞. The eigenvalues of A/√d then fill the unit disk, apart from one near √d. That one comes from the Perron eigenvalue λ ≈ d of A, the factor by which the number of walks grows with each step.

**The shift is the same all around the circle.** P is one number per graph, with variance 1/(d−1), and it appears in the limit at every z. The edge of a given graph is therefore displaced by the same amount in all directions. Given P, the limits at different points are independent, as long as no two of the points are equal or complex conjugate. The Ginibre matrix is real at z = ±1 and complex elsewhere.

**The limit is not a Ginibre law.** It is a mixture of shifted Ginibre laws, and no constant rescaling turns it into a single one, real or complex, with any fixed shift. For large degree it is close to the unshifted Ginibre law: in Ginibre units the shift is √(1−1/d) · P, of variance 1/d.

**The shift comes from walks of every length.** P is a sum of independent Gaussian variables of variances d⁻¹, d⁻², …, and the numbers of walks with 1, 2, …, k steps determine the first k of them. The number of edges alone gives only the first one, a fraction (d−1)/d of the variance.

**At the effective radius the shift is zero.** At the points √(λ/d) z the limits are unshifted Ginibre laws, independent of P. The displacement of the edge is therefore given by the Perron eigenvalue, although this eigenvalue lies outside the disk.

All limits are joint at finitely many points z. The limit with the random shift also covers points at distance of order n^(−1/2) from the unit circle, where the shift changes by an explicit amount.

## What to read

| File | Content |
|---|---|
| [SparseEdgeChallenge/SingularValues.lean](SparseEdgeChallenge/SingularValues.lean) | **The statements.** About 235 lines, with every definition spelled out. It imports only Mathlib |
| [note/singular-values.pdf](note/singular-values.pdf) | The same statements in ordinary notation, earlier work, outline of the proof |
| [SparseEdgeSolution/SingularValues.lean](SparseEdgeSolution/SingularValues.lean) | The proofs of these statements from the library |
| [SparseEdge](SparseEdge.lean) | The library |

| Statement | Lean name, in `SparseEdge.SingularValueLimits` |
|---|---|
| Existence, uniqueness and properties of the Ginibre edge laws, real and complex | `edge_law_exists`, `edge_law_proper` |
| Limit at fixed points, jointly with the Perron eigenvalue and the number of edges | `singular_values_deterministic_shift` |
| The limit is not a Ginibre edge law, at any scale and with any fixed shift | `edge_universality_fails` |
| Limit at fixed points, jointly with the numbers of walks of all lengths | `singular_values_walk_counts` |
| Limit at the effective radius | `singular_values_perron_radius` |

The only assumptions are d > 1 and the conditions on the points z. No theorem from the literature is assumed. For 1 ≤ n < d the edge probability d/n is replaced by one.

**Not covered.** There is no rate of convergence and no explicit formula for the limit laws in these statements. Two points that are equal or complex conjugate in the limit are excluded, and points that tend to 1 or −1 have to be real. The joint limits are for finitely many points z.

The library also contains proofs about the eigenvalues at the edge and the overlaps of their eigenvectors. They are not part of the statements above.

## Earlier work

Coste and Zhu ([arXiv:2609.18369](https://arxiv.org/abs/2609.18369), [PALOMAR-2026-12-18-000135](https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000135)) proved that the support of the limiting eigenvalue law of A/√d has outer radius one, and that every eigenvalue of fixed rank other than the first has modulus tending to one. Their Lean proof also shows that the support is the whole unit disk. These results locate the edge. The present ones describe the fluctuations around it, with an independent proof.

- *Perron eigenvalue.* Silverstein (1994) proved the Gaussian fluctuation for a fixed entry law with positive mean, where the sum of the entries determines it to leading order. Hazra and Passuello ([2607.08696](https://arxiv.org/abs/2607.08696)) treated growing mean degree. Coste and Stephan ([2102.03188](https://arxiv.org/abs/2102.03188)) conjectured Gaussian fluctuations for sparse directed networks.
- *Edge of the spectrum.* He ([2304.04723](https://arxiv.org/abs/2304.04723)) proved Ginibre statistics of the eigenvalues for mean degrees that grow at least like a small power of n.
- *Gaussian matrices.* For complex Ginibre matrices the limit law at a fixed parameter was known, in terms of the hard edge Pearcey process (Kuijlaars, Martínez-Finkelshtein and Wielonsky, [1011.1278](https://arxiv.org/abs/1011.1278); Forrester and Liu, [1503.07955](https://arxiv.org/abs/1503.07955); Delvaux and Vető, [1412.0831](https://arxiv.org/abs/1412.0831)). Cipolloni, Erdős and Schröder computed the limiting density of the small singular values, also for real matrices ([1908.01653](https://arxiv.org/abs/1908.01653), [2105.13720](https://arxiv.org/abs/2105.13720)).

A literature search on 30 December 2026 found no earlier limit law for these singular values at fixed mean degree, and none for a directed graph in which the edge is measured from the Perron eigenvalue. The [note](note/singular-values.pdf) has more references.

## Checking the proofs

The toolchain is Lean 4.36.0 with Mathlib 4.36.0.

```sh
lake exe cache get
lake build
make comparator
```

The last command runs `lake comparator`, which needs `bubblewrap`. It checks that the proved statements are those of the statement file, that they use only the axioms `propext`, `Classical.choice` and `Quot.sound`, and that two independent kernels accept the proofs. `make audit` checks the axioms of every theorem of the library. `make lean-replay` replays the library in several independent kernels.

Labels such as `C09` in the names of the library are the project's own numbers for its results.

## How this was made

The mathematics, the Lean proofs and the documentation were produced by AI systems, mainly Claude Opus 5.6 and GPT-6.3 Astra, under the author's direction. The author checked the statements. No human expert has refereed the work. [formalization.yaml](palomar/singular-values/formalization.yaml) has the details.

## License

[Apache 2.0](LICENSE).
