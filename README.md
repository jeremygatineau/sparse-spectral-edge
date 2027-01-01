# The spectral edge of sparse random digraphs

Lean 4 proofs about directed Erdős–Rényi graphs of fixed mean degree, at the edge of their spectrum. There are two groups of results, each with a statement file and a short note that states the results and outlines the proof:

- [small singular values and the Perron eigenvalue](#small-singular-values) ([note](note/singular-values.pdf)),
- [eigenvalues, overlaps of eigenvectors and the giant component](#eigenvalues-and-overlaps) ([note](note/eigenvalues.pdf)).

A is the adjacency matrix of a random directed graph on n vertices, where each of the n² possible edges, loops included, is present independently with probability d/n. The mean degree d > 1 stays fixed as n → ∞.

## Small singular values

Full edge universality of the small singular values fails for directed Erdős–Rényi graphs of fixed mean degree d. At a point z of the unit circle, the small singular values of A/√d − z have order n^(−3/4) and, once rescaled, converge to those of a Ginibre matrix at a randomly shifted point. The shift depends on the graph through its Perron eigenvalue λ. It is proportional to P, the Gaussian limit of √n(λ/d − 1).

Consequently, their edge universality still holds, but on the effective edge of the graph, the circle of radius √(λ/d) ≈ 1 + P/(2√n). There the limit is the unshifted Ginibre law.

The eigenvalues of A/√d fill the unit disk, apart from one near √d. That one comes from the Perron eigenvalue λ ≈ d of A, the factor by which the number of walks grows with each step.

**The shift is the same all around the circle.** P is one number per graph, with variance 1/(d−1), and it appears in the limit at every z. The edge of a given graph is therefore displaced by the same amount in all directions. Given P, the limits at different points are independent, as long as no two of the points are equal or complex conjugate. The Ginibre matrix is real at z = ±1 and complex elsewhere.

**The limit is not a Ginibre law.** It is a mixture of shifted Ginibre laws, and no constant rescaling turns it into a single one, real or complex, with any fixed shift. For large degree it is close to the unshifted Ginibre law: in Ginibre units the shift is √(1−1/d) · P, of variance 1/d.

**The shift comes from walks of every length.** P is a sum of independent Gaussian variables of variances d⁻¹, d⁻², …, and the numbers of walks with 1, 2, …, k steps determine the first k of them. The number of edges alone gives only the first one, a fraction (d−1)/d of the variance.

**At the effective radius the shift is zero.** At the points √(λ/d) z the limits are unshifted Ginibre laws, independent of P. The displacement of the edge is therefore given by the Perron eigenvalue, although this eigenvalue lies outside the disk.

All limits are joint at finitely many points z. The limit with the random shift also covers points at distance of order n^(−1/2) from the unit circle, where the shift changes by an explicit amount.

### What to read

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

### Earlier work

Coste and Zhu ([arXiv:2609.18369](https://arxiv.org/abs/2609.18369), [PALOMAR-2026-12-18-000135](https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000135)) proved that the support of the limiting eigenvalue law of A/√d has outer radius one, and that every eigenvalue of fixed rank other than the first has modulus tending to one. Their Lean proof also shows that the support is the whole unit disk. These results locate the edge. The present ones describe the fluctuations around it, with an independent proof.

- *Perron eigenvalue.* Silverstein (1994) proved the Gaussian fluctuation for a fixed entry law with positive mean, where the sum of the entries determines it to leading order. Hazra and Passuello ([2607.08696](https://arxiv.org/abs/2607.08696)) treated growing mean degree. Coste and Stephan ([2102.03188](https://arxiv.org/abs/2102.03188)) conjectured Gaussian fluctuations for sparse directed networks.
- *Edge of the spectrum.* He ([2304.04723](https://arxiv.org/abs/2304.04723)) proved Ginibre statistics of the eigenvalues for mean degrees that grow at least like a small power of n.
- *Gaussian matrices.* For complex Ginibre matrices the limit law at a fixed parameter was known, in terms of the hard edge Pearcey process (Kuijlaars, Martínez-Finkelshtein and Wielonsky, [1011.1278](https://arxiv.org/abs/1011.1278); Forrester and Liu, [1503.07955](https://arxiv.org/abs/1503.07955); Delvaux and Vető, [1412.0831](https://arxiv.org/abs/1412.0831)). Cipolloni, Erdős and Schröder computed the limiting density of the small singular values, also for real matrices ([1908.01653](https://arxiv.org/abs/1908.01653), [2105.13720](https://arxiv.org/abs/2105.13720)).

A literature search on 30 December 2026 found no earlier limit law for these singular values at fixed mean degree, and none for a directed graph in which the edge is measured from the Perron eigenvalue. The [note](note/singular-values.pdf) has more references.

## Eigenvalues and overlaps

Full edge universality of the eigenvalues fails for directed Erdős–Rényi graphs with n vertices and fixed mean degree d>1. This extends our [earlier result](#small-singular-values) on the small singular values of the shifted adjacency matrix to the eigenvalues and the overlaps of their eigenvectors. For mean degrees that grow at least like a small power of n, prior work proved edge universality. At fixed mean degree, the edge of the spectrum has a random displacement of the order of the eigenvalue spacing. It comes from the fluctuation of the Perron eigenvalue λ of the adjacency matrix A, and it is the same at all points of the unit circle, the edge of the spectrum of A/√d. At a fixed nonreal point of the circle, the mean density of the limit, in units of the eigenvalue spacing, is the Ginibre profile widened by the factor √(1+1/d). On the effective edge, the circle of radius √(λ/d), edge universality holds up to a constant factor in the scale: apart from this factor, the displacement is the only part of the limit that is not universal. This includes the overlaps of the eigenvectors away from the real axis. Their joint limit appears to be new even for Ginibre matrices.

**At a fixed nonreal point of the unit circle the limit is not an edge law of complex Ginibre matrices, at any scale and with any fixed shift.** It is a mixture of Ginibre limits with different shifts, and its mean density has a wider profile. Let x be the signed distance from the circle, positive outside, in units of n^(−1/2) for complex Ginibre matrices of size n and of √(c/n) for the graph, where c = d/(d−1). The mean densities of the limits are (1/2π) erfc(√2 x) for the Ginibre matrices and (1/2π) erfc(√2 x/√(1+1/d)) for the graph.

**On the effective edge the limits are the unshifted Ginibre limits**, in units of √(c/n) instead of n^(−1/2). The overlaps are divided by √(cn) instead of √n. At a nonreal point the limit includes the overlaps of all pairs of eigenvalues near this point. The overlap of an eigenvalue with itself is the square of its condition number. In the directions ±1 the limit is that of real Ginibre matrices, for the eigenvalues alone.

**The giant strong component has the same eigenvalues at the edge as the whole graph**, with high probability. The small singular values of A/√d − z, for z close to the unit circle, are larger for the giant component, by the factor 1/(1−ρ) to leading order. Here ρ is the extinction probability of the Poisson(d) branching process.

### What to read

| File | Content |
|---|---|
| [SparseEdgeChallenge/Eigenvalues.lean](SparseEdgeChallenge/Eigenvalues.lean) | **The statements.** 300 lines, with every definition spelled out. It imports only Mathlib |
| [note/eigenvalues.pdf](note/eigenvalues.pdf) | The same statements in ordinary notation, earlier work, outline of the proof |
| [SparseEdgeSolution/Eigenvalues.lean](SparseEdgeSolution/Eigenvalues.lean) | The proofs of these statements from the library |

| Statement | Lean name, in `SparseEdge.EigenvalueLimits` |
|---|---|
| Existence, uniqueness and properties of the edge laws of complex Ginibre matrices with overlaps. Known for the eigenvalues alone: Byun and Forrester, [2211.16223](https://arxiv.org/abs/2211.16223), Proposition 2.4, with Soshnikov, [math/0002099](https://arxiv.org/abs/math/0002099), Theorems 4 and 5 | `edge_law_exists`, `edge_law_proper` |
| Limit at fixed points, jointly with the Perron eigenvalue and the number of edges | `eigenvalues_deterministic_shift` |
| The limit at a fixed nonreal point is not a Ginibre edge law, at any scale and with any fixed shift | `edge_universality_fails` |
| Mean density of the limit at a fixed nonreal point, and of the Ginibre edge laws. Known for the Ginibre laws: Byun and Forrester, [2211.16223](https://arxiv.org/abs/2211.16223), Remark 2.5, (2.28) | `edge_mean_density` |
| Limit at the effective radius | `eigenvalues_perron_radius` |
| Existence of the edge processes of real and complex Ginibre matrices. Known: the limits of the correlation functions, Borodin and Sinclair, [0805.2986](https://arxiv.org/abs/0805.2986), Theorem C.1(2) (complex) and Theorem 12 (real, even size) | `edge_process_exists` |
| Eigenvalues near all points of the circle, for the graph and the giant component | `eigenvalues_all_directions` |
| The giant component: spectrum, uniqueness, linear size. Uniqueness and size are known in a stronger form: Bloznelis, Götze and Jaworski, [0911.3013](https://arxiv.org/abs/0911.3013), Theorem 1, and Łuczak (1990), Theorem 1, quoted in Han, [2412.01086](https://arxiv.org/abs/2412.01086), Theorem 2.3(2) | `giant_component` |
| Small singular values of the graph and of the giant component | `giant_singular_values` |

The only assumptions are d > 1 and the conditions on the points z. No theorem from the literature is assumed. For 1 ≤ n < d the edge probability d/n is replaced by one.

**Not covered.** There is no formula for the joint limit law of the overlaps and no rate of convergence. There is no statement about overlaps at z = ±1, and the failure of edge universality is proved at nonreal points only. The mean density is that of the limit, and the convergence of the mean densities of the graph is not proved. The comparison of the singular values of the graph and of its giant component is for one sequence of points z at a time, with no rate for the factor 1+o(1). At z = ±1, and for the giant component, the limits are stated with smooth test functions and not with ordered lists. For the size of the giant component only a linear lower bound is proved. Its size (1−ρ)²n to leading order is a theorem of Karp ([1990](https://doi.org/10.1002/rsa.3240010106)), and Theorem 1 of Bloznelis, Götze and Jaworski ([0911.3013](https://arxiv.org/abs/0911.3013)). The joint limits are for finitely many points z. Two points that are equal or complex conjugate in the limit are excluded, and points that tend to 1 or −1 have to be real.

### Earlier work

- *Ginibre matrices at the edge.* The limits of the correlation functions of the eigenvalues are known, for complex matrices from Byun and Forrester ([2211.16223](https://arxiv.org/abs/2211.16223), Proposition 2.4) and Borodin and Sinclair ([0805.2986](https://arxiv.org/abs/0805.2986), Theorem C.1(2)), and for real matrices of even size from Borodin and Sinclair (Theorem 12 at ±1, Theorem 13 at nonreal points). In the complex case convergence in law follows by Soshnikov ([math/0002099](https://arxiv.org/abs/math/0002099), Theorem 5). These sources do not contain the joint limit with the overlaps, nor convergence in law for real matrices.
- *Eigenvalues at the edge.* For dense matrices with independent entries the Ginibre limit was proved by Cipolloni, Erdős and Schröder ([1908.00969](https://arxiv.org/abs/1908.00969), Theorem 1), and for directed graphs whose mean degree grows at least like a small power of n by He ([2304.04723](https://arxiv.org/abs/2304.04723), Theorem 1.1). At fixed mean degree the limit at a nonreal point of the unit circle is a different one. The displacement, in the scale of the limit, has the variance 1/(4d), which tends to zero for large d, and the constant c in the scale tends to one.
- *Overlaps.* Chalker and Mehlig ([cond-mat/9809090](https://arxiv.org/abs/cond-mat/9809090)) introduced them. Bourgade and Dubach ([1801.01219](https://arxiv.org/abs/1801.01219), Theorem 2.2) found the law of a diagonal overlap given the eigenvalues. This theorem is used for the positivity of the diagonal overlaps in the limit, and the library contains a proof that follows theirs. At the edge, the joint law of one eigenvalue and its diagonal overlap was found by Fyodorov ([1710.04699](https://arxiv.org/abs/1710.04699), Theorem 2.3 and (2.25)) and extended to dense matrices with independent entries by Osman ([2409.16144](https://arxiv.org/abs/2409.16144), Theorem 1.1). The conditional means of diagonal and off-diagonal overlaps at the edge were found by Akemann, Tribe, Tsareas and Zaboronski ([1903.09016](https://arxiv.org/abs/1903.09016), Corollary 2), the mean diagonal overlap before them by Walters and Starr ([1409.4494](https://arxiv.org/abs/1409.4494), Corollary 4.3).
- *Giant component.* Its structure is due to Karp ([1990](https://doi.org/10.1002/rsa.3240010106)) and Łuczak ([1990](https://doi.org/10.1002/jgt.3190140210), Theorem 1, quoted in [2412.01086](https://arxiv.org/abs/2412.01086), Theorem 2.3). The law of large numbers for its size is Theorem 1 of Bloznelis, Götze and Jaworski ([0911.3013](https://arxiv.org/abs/0911.3013)), and a central limit theorem is Theorem 1.1 of Pittel and Poole ([1405.4022](https://arxiv.org/abs/1405.4022)).
- *Formal proofs.* The eigenvalue density of complex Ginibre matrices and the change of variables to the Schur form had been proved in Lean before, in [ginibre-correlation-identities-lean](https://github.com/hanyi162013-Yihan/ginibre-correlation-identities-lean), in [PALOMAR-2026-10-09-000001](https://palomar-registry.org/entry?id=PALOMAR-2026-10-09-000001) and in [TauCeti](https://github.com/TauCetiProject/TauCeti). The library proves them again. They are not new here.

A literature search on 30 December 2026 found no earlier limit law for the eigenvalues of a directed graph of fixed mean degree at this scale, no earlier proof that edge universality fails for them, no earlier statement of the joint limit of all overlaps in a window at the edge, even for complex Ginibre matrices, and no earlier comparison of the small singular values of a sparse directed graph with those of its giant component. The [note](note/eigenvalues.pdf) has more references.

## Checking the proofs

The toolchain is Lean 4.36.0 with Mathlib 4.36.0.

```sh
lake exe cache get
lake build
make comparator
```

The last command runs `lake comparator` for both statement files. It needs `bubblewrap`. It checks that the proved statements are those of the statement file, that they use only the axioms `propext`, `Classical.choice` and `Quot.sound`, and that two independent kernels accept the proofs. `make audit` checks the axioms of every theorem of the library. `make lean-replay` replays the library in several independent kernels.

## How this was made

The mathematics, the Lean proofs and the documentation were produced by AI systems, mainly Claude Opus 5.6 and GPT-6.3 Astra, under the author's direction. The author checked the statements. No human expert has refereed the work. The files `formalization.yaml` for the [singular values](palomar/singular-values/formalization.yaml) and the [eigenvalues](palomar/eigenvalues/formalization.yaml) have the details.

## License

[Apache 2.0](LICENSE).
