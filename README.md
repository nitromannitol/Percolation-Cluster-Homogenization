# Elliptic regularity and quantitative homogenization on percolation clusters

[![CI](https://github.com/nitromannitol/Percolation-Cluster-Homogenization/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Percolation-Cluster-Homogenization/actions/workflows/build.yml)
[![Comparator audit](https://github.com/nitromannitol/Percolation-Cluster-Homogenization/actions/workflows/comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Percolation-Cluster-Homogenization/actions/workflows/comparator.yml)

A Lean 4 formalization of results of the paper

> Scott Armstrong and Paul Dario,
> [*Elliptic regularity and quantitative homogenization on percolation clusters*](https://arxiv.org/abs/1609.09431),
> Communications on Pure and Applied Mathematics 71(9) (2018), 1717–1849,
> [doi:10.1002/cpa.21726](https://doi.org/10.1002/cpa.21726).

On large scales, harmonic functions on the infinite percolation cluster are close to solutions of a constant-coefficient equation, with an algebraic rate.
Lean proves the Dirichlet comparison in Theorem 1 with the continuum homogenized solution of the paper, and also a discrete version with the homogenized problem posed on the lattice.
It proves all three parts of Theorem 2, with a single random scale that works in every degree.
Both theorems are proved for unit-conductance Bernoulli percolation and for the paper's conductances in `{0} ∪ [λ, 1]`.
The numbering is that of arXiv v2.

## The paper

Open each edge of the lattice `ℤᵈ`, `d ≥ 2`, independently with probability `p`. Above the critical
value `𝔭_c(d)` there is exactly one infinite cluster `𝒞_∞` of open edges. A function on the cluster
is *harmonic* if its value at each vertex is the average of its values at the neighbours joined to it
by open edges. The paper allows general conductances in `{0} ∪ [λ, 1]`; this formalization proves
its main theorems for conductances `0` and `1`, simple random walk on the cluster, and Theorems 1
and 2 also for conductances in `{0} ∪ [λ, 1]` (see Scope).

On large scales the cluster behaves like `ℝᵈ`. The paper makes this quantitative:

- **Theorem 1 (quantitative homogenization).** Above a random scale `𝒳` with a stretched exponential
  moment, a harmonic function on the cluster of a cube of side `3ᵐ` is within `C 3^{−αm}` (relative to
  its gradient) of a harmonic function on the cube with the same boundary values.
- **Theorem 2 (regularity theory).** Let `𝒜_k` be the harmonic functions on `𝒞_∞` that grow more
  slowly than `|x|^{k+1}`. They behave like the harmonic polynomials of degree at most `k`, and every
  harmonic function on a large ball of the cluster is close to an element of `𝒜_k` on smaller balls,
  like a Taylor expansion.

Precisely, write `X ≤ O_s(θ)` if `E[exp((X/θ)ˢ)] ≤ 2`, and `‖·‖_{L̲²(𝒞_∞ ∩ B_r)}` for the averaged `L²`
norm over the cluster points of the ball `B_r` centred at the origin.

**Theorem 1.** Fix `p' > 2`. There are `s, α, C > 0`, a matrix `ā` with `C⁻¹ I ≤ ā ≤ C I`, and
`𝒳 ≤ O_s(C)` with the following property. Let `□_m` be the triadic cube of side `3ᵐ ≥ 𝒳` centred at
the origin, `C_*(□_m)` its crossing cluster (roughly, the largest cluster of `𝒞_∞ ∩ □_m`), and `u`
harmonic on `C_*(□_m)` away from the boundary of the cube. Then some `ā`-harmonic
function `u_hom` on the cube equals `u` on the cluster points of its boundary, its gradient is
bounded by that of `u` (1.14), and
`3^{−m} ‖u − u_hom‖_{L̲²(C_*(□_m))} ≤ C 3^{−mα} ‖∇u‖_{L̲^{p'}(C_*(□_m))}` (1.15).

**Theorem 2.** There are `s, δ > 0` and `𝒳 ≤ O_s(C)` such that, for each `k`:
(i) every `u ∈ 𝒜_k` is close to a harmonic polynomial `P` of degree at most `k`, with
`‖u − P‖_{L̲²(𝒞_∞ ∩ B_r)} ≤ C r^{−δ} ‖P‖_{L̲²(B_r)}` for `r ≥ 𝒳` (1.17); (ii) every such `P` has such a `u`;
(iii) for `R ≥ 2𝒳` and `u` harmonic in `𝒞_∞ ∩ B_R`, some `φ ∈ 𝒜_k` has
`‖u − φ‖_{L̲²(𝒞_∞ ∩ B_r)} ≤ C (r/R)^{k+1} ‖u‖_{L̲²(𝒞_∞ ∩ B_R)}` for `r ∈ [𝒳, R/2]`.

For `k = 1`, (i) and (ii) say that `𝒜₁` consists of the *corrected planes* `c + q·x + χ_q(x)`, whose
correctors satisfy `‖χ_q‖_{L̲²(𝒞_∞ ∩ B_r)} ≤ C |q| r^{1−δ}` (1.18), and in the uniform norm (1.22).

## The main theorems in Lean

| Paper | Lean declaration |
| --- | --- |
| Theorem 1, every `d ≥ 2`, every `p' > 2`, with the continuum homogenized solution | `Rigidity.Dirichlet.cubeContinuumHomogenizationError_holds` |
| Theorem 1, every `d ≥ 2`, every `p' > 2`, with the lattice homogenized solution | `Rigidity.Dirichlet.cubeHomogenizationError_holds` |
| Theorem 2 (i), (ii), and (iii), every degree for a fixed law with `𝔭_c(d) < p ≤ 1` | `Rigidity.Proofs.Regularity.higherOrderRegularity_unitBond_holds` |
| Theorem 1 with conductances in `{0} ∪ [λ, 1]`, every `d ≥ 2`, `0 < λ ≤ 1`, `𝔭_c(d) < 𝔭 ≤ 1`, `p' > 2`, with the continuum homogenized solution | `Rigidity.Conductance.envCubeContinuumHomogenizationError_holds` |
| Theorem 1 with conductances in `{0} ∪ [λ, 1]`, every `d ≥ 2`, `0 < λ ≤ 1`, `𝔭_c(d) < 𝔭 ≤ 1`, `p' > 2`, with the lattice homogenized solution | `Rigidity.Conductance.envCubeHomogenizationError_holds` |
| Theorem 2 (i), (ii), and (iii) with conductances in `{0} ∪ [λ, 1]`, every degree, every `d ≥ 2`, `0 < λ ≤ 1`, `𝔭_c(d) < 𝔭 ≤ 1` | `Rigidity.Conductance.envHigherOrderRegularity_holds` |
| Theorem 2 (iii), `k = 0`, and `dim 𝒜₀ = 1` | `Rigidity.Proofs.Regularity.armstrongDarioOrderZero_holds` |
| Theorem 2 (iii), `k = 1` | `Rigidity.Proofs.Regularity.armstrongDarioOrderOneOrigin_holds` |
| Theorem 2 (ii), `k = 1`, in the form (1.18) | `Rigidity.Proofs.Regularity.correctorSublinearL2At_holds` |
| Theorem 2 (i), `k = 1`: (1.17) for a fixed law with `𝔭_c(d) < p < 1` | `Rigidity.Proofs.Regularity.orderOneGlobalApproximation_holds` |
| Theorem 2 (i), `k = 1`: `dim 𝒜₁ ≤ d + 1` | `Rigidity.Proofs.Regularity.GeneralDim.orderOneDimension_le` |
| Theorem 2 (i), `k = 1`: each element of `𝒜₁` is a corrected plane with one slope | `Rigidity.Proofs.Regularity.GeneralDim.supercriticalBondCorrectorInput_holds` |
| (1.22): the correctors oscillate on `𝒞_∞ ∩ B_R` by at most `\|q\|₁ O_s(C R^{1−δ})` | `Rigidity.Proofs.Regularity.GeneralDim.correctorOscSublinear_holds` |

The main declarations for Theorems 1 and 2 assume `2 ≤ d` and `𝔭_c(d) < p ≤ 1`.
The separate degree-specific declarations for Theorem 2 can require `p < 1`.
Theorem 1 is in [`Proofs/Dirichlet/ContinuumTheoremOne.lean`](PercolationClusterHomogenization/Proofs/Dirichlet/ContinuumTheoremOne.lean)
and, with the lattice homogenized solution, in [`Proofs/Dirichlet/GeneralScaleForms.lean`](PercolationClusterHomogenization/Proofs/Dirichlet/GeneralScaleForms.lean),
and the parts of Theorem 2 are in [`Proofs/Regularity/`](PercolationClusterHomogenization/Proofs/Regularity/).

How to read the statements: the law of the edges is `LatticeProb.Percolation.latticeBondLaw d p`,
with `p : unitInterval`, and `𝔭_c(d)` is `LatticeProb.Percolation.criticalProbability d`. `𝒜_k` is
`harmonicGrowthSpace _ k`, the norm `L̲²(𝒞_∞ ∩ B_r)` is `componentBallL2`, and `X ≤ O_s(θ)` is
`IsOsBond d p X s θ`. The declarations keep the namespaces `Rigidity.*` under which
Percolation-Rigidity uses them. Some results of the planar case `d = 2` are also proved separately,
under names containing `planar` or `Two`.

## Other numbered results

Each row names one declaration that proves the result in every dimension; several hold for one
configuration, on the event that the partition into good cubes behaves well (see [Scope](#scope)).
The real-cube results are listed in [Continuum estimates](#continuum-estimates).
[`CORRESPONDENCE.md`](CORRESPONDENCE.md) maps numbered results of the paper to the available
declarations, including planar forms and departures from the paper.

| Paper | Lean declaration | Content |
| --- | --- | --- |
| Proposition 2.1 | `Rigidity.Percolation.partition_estimates` | Almost surely `ℤᵈ` is partitioned into the repository’s good triadic cubes, and the size of the cube of each point has an exponential moment. |
| Proposition 2.4 | `Rigidity.Percolation.exists_minimalScale` | Above a minimal scale with a stretched exponential moment, the partition cubes in `□_m` are small and their moments are bounded. |
| Lemma 2.7 | `Rigidity.Percolation.exists_measure_not_mem_goodCubes_le` | A triadic cube of side `3ⁿ` is not good with probability at most `C exp(−c 3ⁿ)`. |
| Lemma 2.8 | `Rigidity.Percolation.TriadicCube.reachable_of_mem_goodCubes` | For the repository good-cube family, the crossing clusters of two neighbouring good cubes of comparable sizes are joined inside their union. |
| Corollary 2.10 | `Rigidity.Percolation.reachable_partitionAnchor_of_walk` | Along a lattice path, the anchors of the partition cubes are joined by an open path through those cubes. |
| Lemma 3.2 | `Rigidity.Percolation.partition_sum_abs_sub_coarseAnchor_rpow_le` | `w − [w]_𝒫` is bounded in `Lˢ` by the gradient of `w`, weighted by the local scale of the partition. |
| Lemma 3.3 | `Rigidity.Percolation.partition_sum_gradNormIn_coarseAnchor_rpow_le` | The gradient of the coarsening `[w]_𝒫` is bounded in `Lˢ` by the weighted gradient of `w`. |
| Proposition 3.4 | `Rigidity.Percolation.exists_partition_sum_rpow_le_of_eq_zero_on_open_boundary_cell_size`, `Rigidity.Percolation.exists_partition_sum_rpow_le_of_sum_eq_zero` | The zero open-boundary case has the paper’s cell-size weight. The mean-zero and other trace forms use reach weights on resolved cubes. |
| Lemma 3.5 | `Rigidity.Proofs.Cluster.caccioppoli_cluster` | The Caccioppoli inequality on a cluster, with the constant `8d`. |
| Lemma 3.6 | `Rigidity.Proofs.Cluster.reverse_holder_partition_cube` | The reverse Hölder inequality for the gradient of a harmonic function, for one configuration. |
| Proposition 3.8 | `Rigidity.Proofs.Cluster.meyers_cluster` | The Meyers estimate, for one configuration. |
| Definition 3.9 | `Rigidity.Proofs.Cluster.GeneralDim.meyersPartition_holds` | The repository’s `meyersGood` family gives a stopping partition and stretched-exponential scale tails. Identification with the paper’s family remains open. |
| Lemma 4.2 | `Rigidity.Percolation.exists_cubeMu_minimizer` | The subadditive quantity `μ(U, q)` is attained at a solution of its first variation equation. |
| Corollary 4.6 | `Rigidity.Percolation.sum_mul_le_neg_cubeMu_add_cubeNu` | `q · ξ ≤ −μ(U, q) + ν(U, ξ)`, up to boundary errors. |
| Lemma 4.7 | `Rigidity.Percolation.exists_cubeMu_le_neg_sum_sq` | The upper bound (4.30) of `μ(U, q)` by `−c\|q\|²` plus boundary errors. |
| Lemma 4.8 | `Rigidity.Percolation.sum_cubeMu_subcubes_le` | Subadditivity of `μ` over subcubes, up to the exceptional edges. |
| Proposition 4.9 | `Rigidity.Percolation.exists_measure_cubeCappedDiscrepancy_le` | The partition and the partition capped at the scale of a cube differ there with probability at most `C exp(−c 3ⁿ)`. |
| Proposition 4.10 | `Rigidity.Percolation.exists_cubeMuLoc_localization` | A local version of `μ` has the same expectation up to `C \|q\|₁² exp(−c 3ⁿ)`. |
| (4.44) | `Rigidity.Percolation.exists_osBound_translatedCubeMuEnergyDiscrepancy` | The optimizer energy discrepancy has the source rates and tail exponent on all `3ⁿℤᵈ` translates, with the corrected local harmonic space. |
| Lemma 4.11 | `Rigidity.Percolation.exists_osBound_translatedCubeMuGradientDiscrepancy` | The coarsened-gradient discrepancy has the source rates and a dimension-only tail exponent on the same translated cubes. |
| (5.1) | `Rigidity.Percolation.exists_cubeMuLimit_two_sided` | The limit of `E[−μ(□_m, q)]` lies between `c\|q\|²` and `C\|q\|₁²`. |
| Proposition 5.2 | `Rigidity.Percolation.exists_cubeSubaddErr_isOsBond` | On a cube of side `3ⁿ`, `μ` and `ν` are within `O_s(C 3^{−nα})` of their limits, with `s = 1/(2d − 1)`. |
| Lemma 5.4 | `Rigidity.Percolation.exists_lintegral_cubeMuDefect_le` | The energy defect of the minimizers of `μ` over subcubes, in expectation. |
| Lemma 5.5 | `Rigidity.Percolation.exists_lintegral_cubeMuRestrictError_le` | The restriction error of `μ` for `2d ≤ n < m ≤ 2n`, in expectation. |
| Lemma 5.7 | `Rigidity.Percolation.exists_lintegral_cubeMuGradAvg_sub_le` | The average gradient of the minimizer of `μ` is close to `ā_{□_n}⁻¹ q`, in expectation. |
| Lemma 5.8 | `Rigidity.Percolation.exists_lintegral_cubeMuFlatness_le` | The flatness of the coarsened minimizer of `μ`, in expectation. |
| Lemma 5.9 | `Rigidity.Percolation.exists_cubeOmegaD_le_decay` | `D_n ≤ C 3^{−n/4} + C Σ_{l ≤ n} 3^{l−n} τ_l` for large `n`. |
| Lemma 5.10 | `Rigidity.Percolation.exists_abs_cubeAhomInvLimit_sub_le_pow` | `ā_{□_n}⁻¹` converges to `ā⁻¹` at a geometric rate. |
| Lemma 5.11 | `Rigidity.Percolation.exists_cubeOmega_isOsBond` | The stochastic bound `O_s(C 3^{−nα})` of the error `ω_n`, with `s = 1/(2d − 1)`. |
| Proposition 5.13 | `Rigidity.Percolation.exists_cubeBoundN` | Above a scale `𝒩 ≤ O_s(C)`, `μ` and `ν` are close to their limits on every subcube of `□_m` of scale `⌈m/4⌉`. |
| Proposition 6.1 | `Rigidity.Dirichlet.cube_sum_sq_sub_uhom_le` | The `L²` error between `u` and `u_hom`, for one configuration, from the energy comparisons. |
| Lemma 6.2 | `Rigidity.Dirichlet.cube_lemmaSixTwo` | The homogenized energy of `u_hom` is at most the energy of `u` plus errors, for one configuration. |
| Lemma 6.3 | `Rigidity.Dirichlet.cube_lemmaSixThree` | The energy of the patched maximizers of `ν` is at most the homogenized energy plus errors, for one configuration. |
| Lemma 6.4 (iii) | `Rigidity.Dirichlet.cube_sum_abs_grad_boundaryInterpolation_rpow_div_le` | The `Lˢ` bound of the gradient of the boundary interpolation. |
| Lemma 7.1 | `Rigidity.Proofs.Regularity.cubeHarmonicApproximation_holds` | The coarsening `[u]_𝒫` is close to a lattice harmonic function on balls above a minimal scale. |
| Lemma 7.2 | `Rigidity.Proofs.Regularity.armstrongDario_lemma_7_2_latticeNewtonHarmonic` | Excess decay on lattice balls in every polynomial degree, under the harmonic-approximation hypothesis. |
| Lemma 7.3 | `Rigidity.Proofs.Regularity.mesoscopicContinuumPolynomialDecay_unitBond_with_dimension_exponent` | (7.18) in every degree on origin balls above one scale for `𝔭_c(d) < p ≤ 1`. The stretched-exponential exponent depends only on `d`. The scale at `p = 1` is deterministic. |
| Proposition A.2 | `Rigidity.Proofs.Multiscale.multiscalePoincare_holds` | The multiscale Poincaré inequality on triadic cubes. |

The percolation results that the proofs use are proved as well:

| Result | Lean declaration |
| --- | --- |
| Concentration of the density of `𝒞_∞` in cubes (Dario and Gu, Proposition A.1) | `Rigidity.Proofs.S2.cluster_density_concentration` |
| Slab connectivity above `𝔭_c(d)`, `d ≥ 3` (Grimmett and Marstrand) | `Rigidity.Percolation.uniformCubeSlabConnectivity_of_criticalProbability_lt` |
| Well-connected cubes, `d ≥ 3` | `Rigidity.Percolation.wellConnected_of_three_le` |
| Crossings of long rectangles, `d = 2` (Kesten, Theorem 11.1) | `Rigidity.Percolation.kesten_rectangle_crossing` |

## Continuum estimates

The mollified boundary datum is defined on the real cube. Lemma 6.4 (i) and (ii)
give its pointwise value and gradient bounds on a cube resolved by the good-cube
partition. Above a random partition scale, Lemma 6.4 (iii) gives a normalized
$L^{p'}$ bound for the gradient of the mollification. Lemma 6.4 (iv) bounds the
normalized $L^{p'}$ norm of the value when the coarsened lattice datum has mean
zero. [Continuum scope and scale comparison](CORRESPONDENCE.md#continuum-lemma-64)
The proofs are in
[the continuum modules](PercolationClusterHomogenization/Proofs/Continuum/).

The corrected Proposition 6.5 gives higher integrability and a local Hessian
estimate for the homogenized Dirichlet equation in dimensions at least two.
Both estimates are controlled by the norm of the datum gradient.
[Homogenized Dirichlet regularity](PercolationClusterHomogenization/Proofs/Continuum/HomogenizedDirichletRegularity.lean)

For the mollified boundary datum, (6.21) and (6.22) hold above the common
geometric–Meyers scale. Each estimate uses the Lebesgue volume of its own cube.
For $m \geq 8$, the Hessian estimate uses the paper’s inner scale
$l=\lceil 7m/8\rceil$.
[Gradient and Hessian estimates](PercolationClusterHomogenization/Proofs/Continuum/MollifiedDirichletBoundaryScale.lean)

The zero-trace cube Meyers estimate with divergence-form forcing follows from
interior and boundary ball estimates and the global Gehring theorem.
[Cube Meyers estimate](PercolationClusterHomogenization/Proofs/Continuum/CubeDivergenceMeyers.lean)

The continuum multiscale Poincaré inequality in Proposition A.1 holds on
physical triadic cubes for weak Sobolev functions.
[Continuum multiscale Poincaré](PercolationClusterHomogenization/Proofs/Continuum/AppendixAWeakPoincare.lean)

The weak Dirichlet solution of the homogenized equation on a triadic open cube with a smooth datum is
smooth and harmonic in the cube (Weyl's lemma) and extends continuously to the closed cube by the
datum (the weak comparison principle against quadratic barriers). Its samples at the lattice points
are compared with the lattice Dirichlet solution with the same boundary values through the mean value
property, a thin-layer Poincaré inequality and the higher integrability of the gradients; this gives
Theorem 1 with the continuum homogenized solution.
[Theorem 1 with the continuum solution](CORRESPONDENCE.md#theorem-1-of-armstrong-and-dario-with-the-continuum-homogenized-solution)

## Corrections

The Lean statements follow arXiv v2 of the paper. [`ERRATA.md`](ERRATA.md) records the places where
the printed text cannot be formalized as printed and the corrected reading that is proved: the energy
bound (1.14) of Theorem 1, whose right side is `C M²`; the inner product of vector fields, which
carries the factor `1/2`; the crossing cluster of a good cube, which need not be unique for the
smallest cubes, and the cluster `C_*(U)` of a closure, which need not be one cluster, so that the
statements using them as one cluster are claimed only where they are one component; the rounding of
the three-quarter cube; and, in the characterization of `A_*(U)`, a missing boundary symbol in the
test functions and the index of the pairing, which is `C_*(U)` and not `U`. The paper's partition,
with good cubes from side 3, is defined as printed with the readings of the crossing cluster and the
three-quarter cube. On the partition event of the partition used in the proofs, the paper's cells
refine its cells; the library proves that almost surely, on every cube `□_m` above a random scale,
the two partitions give the same closure, crossing cluster and `ν`, and that they give the same
limits of the means of `ν` and the same homogenized matrix.
[`CORRESPONDENCE.md`](CORRESPONDENCE.md) records every place where the Lean
proofs depart from the paper. Among these are a few misprints whose meaning is clear, and one
inequality in Step 3 of the proof of Lemma 5.5 that is false as written; the Lean proof repairs that
step with Hölder's inequality inside each cell.

In (4.44) and Lemma 4.11 the local optimizer tests harmonicity at cluster vertices in the
lattice interior of the original box. This makes the test set depend on the bonds inside
the box, as required by the locality argument. The coarsened-gradient mean uses a
nonempty trim, so the statement assumes `n < m`.

## Scope

- **Conductances.** The main theorems for the unit case are proved for bond percolation, with
  conductances `0` and `1`. Theorem 1 is also proved with conductances in `{0} ∪ [λ, 1]`, for every
  `d ≥ 2`, `0 < λ ≤ 1`, `𝔭_c(d) < 𝔭 ≤ 1` and `p' > 2`, with the continuum homogenized solution and
  constants that do not depend on the law of the conductances
  (`Rigidity.Conductance.envCubeContinuumHomogenizationError_holds`). The setting (the environments
  and their law, the weighted Dirichlet form and operator, the quantities `μ`, `ν` of Definition 4.1
  with their measurability, integrability and means, the weighted cube formulas of Section 4, the
  homogenized matrix `ā = σ I` of Definition 5.1 and the limits of the means of `ν` and `μ`, the
  Caccioppoli, reverse Hölder and Meyers inequalities on clusters, Lemmas 5.5 and 5.7 to 5.11,
  Propositions 5.2 and 5.13, and Section 6) is in
  [`Proofs/Conductance/`](PercolationClusterHomogenization/Proofs/Conductance/), with bridges to the
  unit case. The lattice form of Theorem 1 is also proved with conductances
  (`Rigidity.Conductance.envCubeHomogenizationError_holds`). Theorem 2 is also proved with
  conductances in `{0} ∪ [λ, 1]`, for every `d ≥ 2`, `0 < λ ≤ 1` and `𝔭_c(d) < 𝔭 ≤ 1`, in every
  degree, with `s, δ, θ` and `K k` that do not depend on the law of the conductances
  (`Rigidity.Conductance.envHigherOrderRegularity_holds`), through Lemmas 7.1 and 7.3 with
  conductances. The planar forms of Theorem 1 are not proved with conductances.
- **The homogenized problem.** The homogenized matrix is proved to be `σ I` with `σ > 0`. In
  `cubeContinuumHomogenizationError_holds`, `u_hom` is, as in the paper, continuous on the closed cube
  `[−(3ᵐ−1)/2, (3ᵐ−1)/2]ᵈ` and a weak solution of the homogenized equation in its interior, with the
  lattice boundary datum mollified by a cell kernel of radius `1/8`; the energy (1.14) is normalized by
  `3^{dm}`, which differs from the mean over the cube by at most `(3/2)ᵈ`. The proof compares it with the
  lattice form `cubeHomogenizationError_holds`, in which `u_hom` solves the Dirichlet problem for the
  lattice Laplacian on the cube.
- **Lemma 7.1** is proved in the form that the proof of Lemma 7.3 uses, on balls of `ℤᵈ`, with the
  lattice harmonic functions.
- **Lemma 7.2.** The abstract iteration assumes excess decay for the approximating harmonic functions.
  The lattice estimates supply this hypothesis in every degree, using centered Newton polynomials.
  The planar continuum estimates supply it through order two.
- **Forms of the intermediate results.** Several results of Sections 3 to 6 are proved for one
  configuration, with their probabilistic inputs as hypotheses, and several of Sections 4 and 5 in
  expectation. [`CORRESPONDENCE.md`](CORRESPONDENCE.md) records each form and each departure.

## Checking the proofs

- **No `sorry`, no `axiom`, no `native_decide`.** The library is compiled with `warningAsError`.
- **Standard axioms only.** [`Audit/Axioms.lean`](Audit/Axioms.lean) prints the axioms of the
  audited declarations, and [`scripts/check_axioms.py`](scripts/check_axioms.py) fails on any axiom other
  than `propext`, `Classical.choice` and `Quot.sound`.
- **Independent check of a statement.** Theorem 2 (iii) at `k = 0` has a comparator pair in
  [`HomogenizationAudit/OrderZero/`](HomogenizationAudit/OrderZero/). `Challenge.lean` restates it
  and every definition it uses with mathlib alone, and `Solution.lean` proves the restatement from
  `Rigidity.Proofs.Regularity.armstrongDarioOrderZero_holds`.
  [leanprover/comparator](https://github.com/leanprover/comparator) checks that the two statements
  agree, that only the standard axioms are used, and replays the proof through the Lean kernel and
  the independent kernel nanoda. The other results have no comparator pair.
- **Continuous integration.** The **CI** workflow builds the library and checks the axiom reports.
  The **Comparator audit** workflow runs the comparator after each successful CI run on `main`, on
  the commit that CI built, and on manual dispatch.

`PercolationClusterHomogenization/` contains 1754 Lean files with 319,862 lines.

## Building

Install [elan](https://github.com/leanprover/elan); the toolchain is pinned in
[`lean-toolchain`](lean-toolchain) (Lean `v4.32.0`), mathlib at `81a5d257c8` and Lattice-Probability
at `7512f4fb`.

```bash
lake exe cache get        # mathlib oleans
lake build                # the library, with zero warnings
lake env lean Audit/Axioms.lean 2>&1 | tee axioms-audit.log
python3 scripts/check_axioms.py axioms-audit.log
```

To use the library from another Lake project:

```lean
require «percolation-cluster-homogenization» from git
  "https://github.com/nitromannitol/Percolation-Cluster-Homogenization.git" @ "<commit>"
```

## Running the comparator

The pair has a configuration [`HomogenizationAudit/OrderZero/comparator.json`](HomogenizationAudit/OrderZero/comparator.json),
which permits exactly `propext`, `Classical.choice` and `Quot.sound` and enables nanoda. Build
`leanprover/comparator`, `lean4export`, `landrun` and `nanoda` at the revisions listed in
[`.github/workflows/comparator.yml`](.github/workflows/comparator.yml), then run from the repository
root

```bash
COMPARATOR_BIN=<comparator> COMPARATOR_LANDRUN=<landrun> \
COMPARATOR_LEAN4EXPORT=<lean4export> COMPARATOR_NANODA=<nanoda_bin> \
  ./scripts/run_comparators.sh
```

The script builds the library and, in a fresh copy of the source tree, the audit modules. It runs
the comparator on every pair under `HomogenizationAudit/` and fails if a pair is missing or
rejected; its logs are kept under `.lake/comparator-logs/`.

## Repository layout

| Path | Content |
| --- | --- |
| `PercolationClusterHomogenization/Proofs/Partition/` | Section 2: good cubes, the partition, minimal scales |
| `PercolationClusterHomogenization/Proofs/Cluster/` | Sections 3 to 5: functional inequalities on the cluster and the subadditive quantities |
| `PercolationClusterHomogenization/Proofs/Percolation/` | Sections 4 and 5 for `d = 2` and in every dimension (`GeneralDim/`); planar percolation geometry |
| `PercolationClusterHomogenization/Proofs/Dirichlet/` | The discrete Dirichlet comparison, Theorem 1, and the comparison of the lattice and the continuum Dirichlet solutions |
| `PercolationClusterHomogenization/Proofs/Continuum/` | Continuum estimates for the mollified datum and the scalar Dirichlet problem |
| `PercolationClusterHomogenization/Proofs/Regularity/` | Section 7 and Theorem 2 |
| `PercolationClusterHomogenization/Proofs/Multiscale/` | Appendix A, Proposition A.2 |
| `PercolationClusterHomogenization/Proofs/Density/` | the concentration of the density of the infinite cluster |
| `PercolationClusterHomogenization/Proofs/Lattice/`, `Proofs/Planar/` | symmetries and cubes of the lattice, planar crossings and winding numbers |
| `PercolationClusterHomogenization/Percolation/` | well-connected cubes, slab connectivity and triadic localization |
| `PercolationClusterHomogenization/External/` | statements of results of other works, as Lean propositions, in the forms that Percolation-Rigidity quotes |
| `PercolationClusterHomogenization/Vendor/` | copied modules (below) |
| `Audit/Axioms.lean`, `scripts/` | the axiom report and its check, and the comparator runner |
| `HomogenizationAudit/` | the mathlib-only comparator pair of Theorem 2 (iii) at `k = 0` |
| `CORRESPONDENCE.md` | every numbered result of the paper, its Lean declarations and the departures |
| `ERRATA.md` | the corrections to the printed text of the paper that the Lean statements prove |

## How this was built

The Lean code was written with AI assistance, using models from Anthropic (Claude) and OpenAI
(GPT), under the direction of Ahmed Bou-Rabee. Every proof is checked by the Lean kernel.

## Copied code

Some modules are copied from other repositories, with attribution, and not through a Lake
dependency. Each copied file starts with a header naming its source repository, file and commit.

| Source | Commit | Files in this repository |
| --- | --- | --- |
| [anthropics/formal-math](https://github.com/anthropics/formal-math/tree/795efb86f191735c5481675763537cfb4ff37e55/percolation), the `percolation/` project (Apache License 2.0; its `LICENSE` and `NOTICE` are kept verbatim in [`PercolationClusterHomogenization/Vendor/FormalMathPercolation/`](PercolationClusterHomogenization/Vendor/FormalMathPercolation/)) | `795efb86f191735c5481675763537cfb4ff37e55` | the 53 modules under `PercolationClusterHomogenization/Vendor/FormalMathPercolation/`, from the files of the same paths under `percolation/Percolation/` |
| [openai/math](https://github.com/openai/math/tree/4eaee87548250b2682affda7d05d947c05554bae) (Apache License 2.0; text in [`PercolationClusterHomogenization/Vendor/CriticalPercolation/LICENSE`](PercolationClusterHomogenization/Vendor/CriticalPercolation/LICENSE)) | `4eaee87548250b2682affda7d05d947c05554bae` | the 44 modules under `PercolationClusterHomogenization/Vendor/CriticalPercolation/`, from `lean/OAI/Probability/CriticalPercolation/` |
| Leonardo Bonanno, [lean-formalizations](https://github.com/leobon12/lean-formalizations/tree/31e748330ee154d5f41537c4b01f71b8a5510c2d) (no licence stated upstream) | `31e748330ee154d5f41537c4b01f71b8a5510c2d` | `PercolationClusterHomogenization/Vendor/BonannoPerc/`: `Basic`, `Duality`, `DualityMain`, `Exclusive`, `ExclusiveMain`, `Paths`, `Peierls`, `StepSum`, from the files of the same names in `LQGMetric/Perc/` |
| [Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability/tree/a6fae9f9df6a47c15e338b928807feb20d9da4b0) (Apache License 2.0) | `a6fae9f9df6a47c15e338b928807feb20d9da4b0` | `PercolationClusterHomogenization/Proofs/Percolation/Kesten/`: `EdgeCrossing`, `DualDecayRectangle`, `RigidityCrossingAdapter` |
| Lattice-High-Contrast-Homogenization (Apache License 2.0, text in [`PercolationClusterHomogenization/Vendor/LHCH/LICENSE`](PercolationClusterHomogenization/Vendor/LHCH/LICENSE)) | `f47a932a9f7a07e1692bfe4aae564d02e8ca0944` | the 48 modules under `PercolationClusterHomogenization/Vendor/LHCH/`, from the files of the same paths under `LatticeHC/`; [`PercolationClusterHomogenization/Proofs/Cluster/SobolevCubePoincare.lean`](PercolationClusterHomogenization/Proofs/Cluster/SobolevCubePoincare.lean), adapted from `LatticeHC/Support/Analysis/CubePoincare.lean` (squares replaced by `p`-th powers) |
| [EllipticRegularityLean](https://github.com/scottnarmstrong/EllipticRegularityLean/tree/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002) (Apache License 2.0) | `1e29da02bcc6e3c2359a5b8e0559e76d02ec4002` | 38 modules under [`PercolationClusterHomogenization/Proofs/Continuum/Gehring/`](PercolationClusterHomogenization/Proofs/Continuum/Gehring/) |

The repository of Leonardo Bonanno does not state a licence, and none is claimed here for the
modules copied from it.

## Authors and citation

The paper is by **Scott Armstrong** and **Paul Dario**. The Lean development is by **Ahmed
Bou-Rabee**. It is built on [Lean 4](https://lean-lang.org),
[Mathlib](https://github.com/leanprover-community/mathlib4) and the library
[Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability).

## License

The Lean development is licensed under the Apache License 2.0; see [`LICENSE`](LICENSE). The
copied modules listed in [Copied code](#copied-code) keep the terms of their sources.
