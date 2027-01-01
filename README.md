# The spectral edge of sparse random digraphs

Lean 4 proofs about directed Erdős–Rényi graphs of fixed mean degree, at the edge of their spectrum. There are three groups of results, each with a statement file and a short note that states the results and outlines the proof:

- [small singular values and the Perron eigenvalue](#small-singular-values) ([note](note/singular-values.pdf)),
- [eigenvalues, overlaps of eigenvectors and the giant component](#eigenvalues-and-overlaps) ([note](note/eigenvalues.pdf)),
- [noise sensitivity of the eigenvalues](#noise-sensitivity-of-the-eigenvalues) ([note](note/noise-sensitivity.pdf)).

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

## Noise sensitivity of the eigenvalues

We prove a noise sensitivity threshold of order √n replaced edges, out of approximately dn, for the eigenvalues at the spectral edge of directed Erdős–Rényi graphs with n vertices and fixed mean degree d>1. This extends our [earlier result](#eigenvalues-and-overlaps) (the entry `eigenvalues` in the same repository) on the edge eigenvalues of a single graph to the joint law of two graphs that differ by the replaced edges. Prior work located a noise sensitivity threshold for the top eigenvector of a Wigner matrix, at a fraction n^(−1/3+o(1)) of the entries. If the number of replaced edges is asymptotic to a constant multiple of √n, the eigenvalues before and after, near fixed points of the effective edge, converge jointly, up to a constant factor in the scale, to the edge eigenvalues of two correlated Ginibre matrices. Far below the threshold they are equal in the limit, and far above it they are independent. The effective edge is the circle of radius √(λ/d), where λ is the Perron eigenvalue. Its random displacement from the unit circle, which breaks edge universality at fixed mean degree, is by contrast stable: it does not change at the scale of the eigenvalue spacing if a vanishing fraction of the edges is replaced, and it remains correlated with the original one if a fixed fraction less than one is. So if many more than √n edges are unknown, but only a vanishing fraction, the known edges determine the position of the edge at this scale, but nothing about the eigenvalues there.

The threshold for Wigner matrices is due to Bordenave, Lugosi and Zhivotovskiy ([arXiv:1903.04869v2](https://arxiv.org/abs/1903.04869v2), Theorems 1 and 2). It is at n^(5/3+o(1)) of the about n² entries. That the displacement breaks edge universality is not among the results of this part. It is proved for nonreal points in the entry `eigenvalues` (`SparseEdge.EigenvalueLimits.edge_universality_fails`).

A function of many independent variables is noise sensitive if its values before and after a small random change of the variables are asymptotically uncorrelated (Benjamini, Kalai and Schramm, [arXiv:math/9811157v2](https://arxiv.org/abs/math/9811157v2), Remark 1.1). Usually a fixed fraction of the variables is changed, which can be arbitrarily small. Here a vanishing fraction is enough.

The known graph consists of the edges that are known, without a mark that shows where edges are missing. An example of a local statistic is the indicator that a disk around a nonreal point of the edge contains an eigenvalue. In general it is a bounded function of the eigenvalues in the windows below that is almost surely continuous in the limit. The part of it that the known edges determine is its conditional mean, given these edges.

| Replaced or unknown edges | Eigenvalues before and after | Local statistic given the known edges | Effective edge before and after |
|---|---|---|---|
| many fewer than √n | equal | determined | unchanged |
| of order √n | those of correlated Ginibre matrices | partly determined | unchanged |
| many more than √n, but a vanishing fraction | independent | not determined at all | unchanged |
| a fixed fraction, less than one | independent | not determined at all | correlated |

The table describes the limit n → ∞ at the effective edge, at the scale n^(−1/2). Its third column is for local statistics that are not constant in the limit.

**The threshold is of order √n.** The eigenvalues are compared in windows of width n^(−1/2) at finitely many points of the edge. If the number of replaced edges is asymptotic to a constant multiple of √n, their joint limit exists. The limit laws of the correlated Ginibre matrices exist and are unique. All limits include the overlaps of the spectral projectors at nonreal points. This is a threshold for one kind of noise, the random replacement of edges.

**The effective edge is stable.** Near the unit circle all eigenvalues have a common displacement, which comes from the fluctuation of the Perron eigenvalue. Up to a small error it is a sum over paths of bounded length, and such a sum changes little if a vanishing fraction of the edges is replaced. The same sum over the paths of the known graph gives the position of the effective edge of the whole graph.

**A fixed fraction leaves a correlation.** If each entry is drawn again with a fixed probability 0 < ε < 1, the fluctuations of the Perron eigenvalue before and after converge to a Gaussian pair with the correlation (1−ε)(d−1)/(d−1+ε). The eigenvalues measured from the effective edge are independent in the limit. On the unit circle the correlation of the displacement remains. The mean of a local statistic of the new graph, given the original one, is there asymptotically a function of one number, a sum over the paths of the original graph in which each step has the additional weight 1−ε.

**The known edges determine all, a part or nothing of a local statistic.** A completion of the known graph adds a random sample of the missing edges, according to their conditional law. Two independent completions are related in the same way as a graph and its copy with replaced edges, so the joint limit gives the variance of the conditional mean. At the effective edge the conditional mean converges to a constant if many more than √n edges are unknown. If their number is asymptotic to a constant multiple of √n, the conditional mean has a limit law, given by its moments. Its variance is then a proper part of that of the statistic, unless the statistic is constant in the limit.

**The origin of √n.** Any function of the graph is a linear combination of products of distinct centered entries of A. Missing edges reduce the contribution of a product exponentially in the number of its factors. For a local statistic at the effective edge, the products that carry the variance have a number of factors of order √n.

**The small singular values have the same threshold.** At a point z of the edge the small singular values of A/√d − z are of order n^(−3/4). Their smoothed numbers below given widths converge jointly for several completions of one known graph, to those of correlated Ginibre matrices with the same critical parameter. So at the effective edge they are equal in the limit if many fewer than √n edges are unknown, and independent if many more are. The point is measured from the effective edge, or from the unit circle, where a common random shift appears in the limit.

### What to read

| File | Content |
|---|---|
| [SparseEdgeChallenge/NoiseSensitivity.lean](SparseEdgeChallenge/NoiseSensitivity.lean) | **The statements.** About 405 lines, with every definition spelled out. It imports only Mathlib |
| [note/noise-sensitivity.pdf](note/noise-sensitivity.pdf) | The same statements in ordinary notation, earlier work, outline of the proof |
| [SparseEdgeSolution/NoiseSensitivity.lean](SparseEdgeSolution/NoiseSensitivity.lean) | The proofs of these statements from the library |

| Statement | Lean name, in `SparseEdge.NoiseSensitivity` |
|---|---|
| Existence, uniqueness and structure of the limit laws of correlated Ginibre matrices. **Known for one matrix, limit of the correlation functions of the eigenvalues, for real matrices of even size only:** Borodin and Sinclair, [arXiv:0805.2986v1](https://arxiv.org/abs/0805.2986v1), Theorems 12 and C.1(2) | `critical_law_exists`, `critical_law_proper` |
| The threshold: a graph and its copy with replaced edges, several completions | `redraw_limit`, `completion_limit_effective` |
| Stability of the effective edge | `edge_stable` |
| Correlation of the effective edges for a fixed fraction of replaced edges | `edge_correlated` |
| Local statistics after a fixed fraction of the edges is replaced | `fixed_fraction` |
| Local statistics given the known edges: many unknown edges | `conditional_mean_lost` |
| Local statistics given the known edges: critical number | `conditional_mean_critical`, `exists_covariance_pos`, `conditional_mean_law` |
| Degrees of order √n | `degree_law` |
| Completions on the unit circle, jointly with the Perron eigenvalues | `completion_limit` |
| Small singular values for several completions. **Known for one Gaussian matrix, limit of the kernel or density:** Forrester and Liu, [arXiv:1503.07955v2](https://arxiv.org/abs/1503.07955v2), Theorem 1.2; Cipolloni, Erdős and Schröder, [arXiv:2105.13720v2](https://arxiv.org/abs/2105.13720v2), Theorem 2.1 | `singular_values_limit` |

The only assumptions are d > 1 and the stated conditions on the points and on the fraction of missing edges. No theorem from the literature is assumed. For 1 ≤ n < d the edge probability d/n is replaced by one. The library also contains results on completions that separate at several times. They are not part of these statements.

**Not covered.** There is no rate of convergence and no explicit formula for the limit laws of the eigenvalues and singular values. Numbers of eigenvalues are not bounded and are not local statistics in this sense. Changes of the matrix other than the random replacement of edges are not treated. The points lie on the circle, at finitely many places, and only the singular values on the unit circle are also treated at distances of order n^(−1/2) from it. Two points that are equal or complex conjugate in the limit are excluded, and points that tend to 1 or −1 have to be real. The joint limit of completions with the Perron eigenvalues, and the limits of completions on the unit circle, for the eigenvalues and for the singular values, suppose that the fraction of missing edges is at most n^(θ − 1/2) for some θ < 1/16. This holds if their number is of order √n. For a fixed fraction the joint limit of the Perron eigenvalues is proved for a graph and its copy with replaced edges.

### Earlier work

- *Known parts of the theorems.* They concern a single Gaussian matrix. For a single graph, and for the other limits of a single matrix, the sources are two entries of this repository, `singular-values` (Lean names in `SparseEdge.SingularValueLimits`) and `eigenvalues` (`SparseEdge.EigenvalueLimits`).
  - `critical_law_exists`, `critical_law_proper`: for one Gaussian matrix the correlation functions of the eigenvalues at the edge converge by Borodin and Sinclair ([arXiv:0805.2986v1](https://arxiv.org/abs/0805.2986v1)), Theorem C.1(2) for complex matrices and Theorem 12 for real matrices of even size. In the complex case convergence in law and distinct points follow by Soshnikov ([arXiv:math/0002099v4](https://arxiv.org/abs/math/0002099v4)), Theorems 5 and 4(d). The limit for real and complex matrices of every size, and for a complex matrix jointly with the overlaps, is in the entry `eigenvalues` (`edge_process_exists`, `edge_law_exists`).
  - `redraw_limit`, `completion_limit_effective`, `completion_limit`: the limit for one graph is in the entry `eigenvalues` (`eigenvalues_perron_radius` and `eigenvalues_deterministic_shift` for nonreal points, with the overlaps; `eigenvalues_all_directions` for all points, without them). The joint limit with overlaps for real and nonreal points together is not contained there.
  - `edge_correlated`: the limit law of the Perron eigenvalue of one graph is part of `singular_values_deterministic_shift` in the entry `singular-values`.
  - `singular_values_limit`: for one complex Gaussian matrix the limit of the correlation kernel is Theorem 1.2 of Forrester and Liu ([arXiv:1503.07955v2](https://arxiv.org/abs/1503.07955v2)) with r = 0 and ν₀ = 0. For one real Gaussian matrix the limit of the density is Theorem 2.1 of Cipolloni, Erdős and Schröder ([arXiv:2105.13720v2](https://arxiv.org/abs/2105.13720v2)). The limits in law, for one Gaussian matrix and for one graph, are in the entry `singular-values` for one point near each direction (`edge_law_exists`, `singular_values_deterministic_shift`, `singular_values_perron_radius`).
- *Replaced entries.* For symmetric matrices the critical number of replaced entries is known for the top eigenvector (Bordenave, Lugosi and Zhivotovskiy, [arXiv:1903.04869v2](https://arxiv.org/abs/1903.04869v2), Theorems 1 and 2), and Sodin found a joint edge limit ([arXiv:1312.1007v4](https://arxiv.org/abs/1312.1007v4), Theorem 1). Bao, Cipolloni, Erdős, Henheik and Kolupaiev treated the top eigenvalues of a Wigner matrix and its minors ([arXiv:2503.06549v4](https://arxiv.org/abs/2503.06549v4), Theorems 2.2–2.4). For complex Ginibre matrices Ma and Meng found the transition for the largest modulus ([arXiv:2612.21398v1](https://arxiv.org/abs/2612.21398v1), Theorem 2). Tribe and Zaboronski computed a two-time correlation of spin variables attached to the real eigenvalues in the bulk ([arXiv:1212.6949v2](https://arxiv.org/abs/1212.6949v2), Theorem 2). For undirected graphs with a fixed edge probability, Hazra, Kriukov and Mandjes proved that the fluctuations of the largest eigenvalue converge to a Gaussian process if the edges appear and disappear in time ([arXiv:2407.02686v1](https://arxiv.org/abs/2407.02686v1), Theorem 3.1). Its correlation is that of a single edge.

Literature searches on 30 and 31 December 2026 found no earlier joint limit law for the eigenvalues of two correlated non-Hermitian matrices in a window at a fixed point of the edge, none for their small singular values, none for the Perron eigenvalue of a directed random graph before and after the replacement of edges, and no earlier result on the noise sensitivity of the eigenvalues of a directed random graph. The [note](note/noise-sensitivity.pdf) has more references.

## Checking the proofs

The toolchain is Lean 4.36.0 with Mathlib 4.36.0.

```sh
lake exe cache get
lake build
make comparator
```

The last command runs `lake comparator` for the three statement files. It needs `bubblewrap`. It checks that the proved statements are those of the statement file, that they use only the axioms `propext`, `Classical.choice` and `Quot.sound`, and that two independent kernels accept the proofs. `make audit` checks the axioms of every theorem of the library. `make lean-replay` replays the library in several independent kernels.

## How this was made

The mathematics, the Lean proofs and the documentation were produced by AI systems, mainly Claude Opus 5.6 and GPT-6.3 Astra, under the author's direction. The author checked the statements. No human expert has refereed the work. The files `formalization.yaml` for the [singular values](palomar/singular-values/formalization.yaml), the [eigenvalues](palomar/eigenvalues/formalization.yaml) and the [noise sensitivity](palomar/noise-sensitivity/formalization.yaml) have the details.

## License

[Apache 2.0](LICENSE).
