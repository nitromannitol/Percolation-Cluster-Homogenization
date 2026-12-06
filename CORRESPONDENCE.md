# Correspondence with Armstrong and Dario

This file maps the numbered results of

> Scott Armstrong and Paul Dario, *Elliptic regularity and quantitative homogenization on percolation
> clusters*, Communications on Pure and Applied Mathematics 71(9) (2018), 1717–1849;
> [arXiv:1609.09431](https://arxiv.org/abs/1609.09431)

to the declarations of this library, and records where the Lean proofs depart from the paper. The
numbering is that of the arXiv v2 source. "AD" below is this paper. Proposition 2.3, Proposition 2.6,
Theorem 1.3, Theorem 2.4, Theorem 2.5 and Theorem 6.5, when not attributed to AD, are those of
Bou-Rabee, Cooperman and Dario, *Rigidity of harmonic functions on the supercritical percolation
cluster* (Trans. Amer. Math. Soc. 378 (2025); arXiv:2303.04736), whose formalization
[Percolation-Rigidity](https://github.com/nitromannitol/Percolation-Rigidity) uses this library;
Proposition 2.3 there is the statement that cubes are well-connected with stretched exponential
probability, and Theorems 2.4 and 2.5 quote Theorem 2 of AD. "Dario and Gu" is *Quantitative
homogenization of the parabolic and elliptic Green's functions on percolation clusters* (Ann.
Probab. 49 (2021); arXiv:1909.10439v4), and "Dario" is *Optimal corrector estimates on percolation
clusters* (Ann. Appl. Probab. 31 (2021), 377–431; arXiv:1805.00902). Their results other than the
concentration of the density of the infinite cluster (Dario and Gu, Proposition A.1) are formalized
in Percolation-Rigidity, and Theorem 2 (iii) at `k = 1` in dimension two from Theorem 1 of Dario
(`armstrongDarioOrderOneOriginTwo_of_dario`) is proved there.

In dimension `d ≥ 2`, each edge of `ℤᵈ` is open independently with probability `p` under
`LatticeProb.Percolation.latticeBondLaw d p`. The range of the bond parameter is specified by
each Lean declaration. The literature inputs enter as
explicit hypotheses (see [`PercolationClusterHomogenization/External/`](PercolationClusterHomogenization/External/)).

Where the printed text of AD cannot be formalized as printed, the library proves the corrected reading recorded in
[ERRATA.md](ERRATA.md): E1, the right side of the energy bound (1.14) of Theorem 1 is `C M²`; E2, the inner product
`⟨F, G⟩_U` of vector fields carries the factor `1/2` (each edge counted once); E3, `C_*(□)` is the union of the crossing
clusters of `□`, unique on every well-connected cube of side at least 9, and `C_*(U)` is the union of the components of
`cl_𝒫(U)` meeting the crossing clusters of the cells of `U`, one cluster only where this union is one component, and the
statements of AD that use `C_*(□)` or `C_*(U)` as one cluster are claimed only where it is one component, with the
child-to-parent inclusion in (2.18) for `n ≥ 1`; E4, `3/4 □` is the rounded cube `threeQuarterCube`; E5, the test
functions of `A_*(U)` vanish on `C_*(U) ∩ ∂cl_𝒫(U)`, and the pairing in its characterization is indexed by `C_*(U)`.

The axiom report for the main results and their ingredients is [`Audit/Axioms.lean`](Audit/Axioms.lean).

## Numbered results

| AD | Lean declaration | Form |
| --- | --- | --- |
| Theorem 1 | `Rigidity.Dirichlet.cubeContinuumHomogenizationError_holds`; `Rigidity.Dirichlet.planarHomogenizationError_holds`; `Rigidity.Dirichlet.cubeHomogenizationError_holds`; `Rigidity.Conductance.envCubeContinuumHomogenizationError_holds`; `Rigidity.Conductance.envCubeHomogenizationError_holds` | The energy bound (1.14) is proved in the corrected form `C M²` of [erratum E1](ERRATA.md#e1-the-energy-bound-114-of-theorem-1). Every `d ≥ 2` with the continuum homogenized solution of the paper (see [Theorem 1 of Armstrong and Dario with the continuum homogenized solution](#theorem-1-of-armstrong-and-dario-with-the-continuum-homogenized-solution)); `d = 2` for the planar partition and every `d ≥ 2` for the partition into good cubes with the lattice Dirichlet solution as the homogenized solution. The three unit statements cover `𝔭_c(d) < p ≤ 1` and every exponent `p' > 2`. The homogenized matrix is `σ I`. With conductances in `{0} ∪ [λ, 1]` (see [Conductances in {0} ∪ [λ, 1]: Section 6, Lemmas 5.10 and 5.11, Propositions 5.2 and 5.13, and Theorem 1](#conductances-in-0--λ-1-section-6-lemmas-510-and-511-propositions-52-and-513-and-theorem-1)): every `d ≥ 2`, every `λ ∈ (0, 1]`, `𝔭_c(d) < 𝔭 ≤ 1` and `p' > 2`, with the continuum homogenized solution (`envCubeContinuumHomogenizationError_holds`) and with the lattice Dirichlet solution (`envCubeHomogenizationError_holds`), and constants `s, α, C` chosen before the law; `ā = σ I` with `C⁻¹ ≤ σ ≤ C`. **The paper's partition.** The four exports other than `planarHomogenizationError_holds` are stated on the crossing cluster of `□_m` (`crossingClusterVertices`) and with the matrix `cubeAhom 𝔭` (unit) or `envAhom` (conductances). Almost surely, above the larger of the export's random scale and the random scale `X` of `exists_sourcePartition_bridge`, that cluster is unique and is the paper's `C_*(□_m)` (`exists_sourcePartition_bridge`; with conductances through `environmentLaw_map_openEdges`). The matrix is, with no scale condition, the matrix of Definition 5.1 for the paper's partition (`isSourceAhom_iff`, `isSourceAhom_unitLaw_iff`). Almost surely, above a random scale, the paper's `ν(□_m, p)` equals the repository's (`exists_sourceNu_bridge`, part of the identification bridge, not used by the export proofs). `planarHomogenizationError_holds` uses the planar partition and `planarAhom` and is not covered. See the [bridge](#the-partition-of-armstrong-and-dario-and-the-bridge-to-the-librarys-partition). |
| Theorem 2 (i), (ii), and (iii), every degree including the fully open law | `Rigidity.Proofs.Regularity.higherOrderRegularity_unitBond_holds` | For a fixed unit-conductance Bernoulli law with `𝔭_c(d) < p ≤ 1`, all three conclusions use one common scale as in the declaration below. **The paper's partition.** Theorem 2 is stated on the infinite cluster and does not involve the partition. In the proof the matrix `ā = σ I` is `cubeAhom 𝔭` (unit) or `envAhom` (conductances), which is the matrix of Definition 5.1 for the paper's partition (`isSourceAhom_iff`, `isSourceAhom_unitLaw_iff`); see the [bridge](#the-partition-of-armstrong-and-dario-and-the-bridge-to-the-librarys-partition). |
| Theorem 2 (i), (ii), and (iii), every degree | `Rigidity.Proofs.Regularity.higherOrderRegularity_holds`, `Rigidity.Proofs.Regularity.ComponentPolynomialRegularityAt` | For `d ≥ 2` and one fixed unit-conductance Bernoulli law with `𝔭_c(d) < p < 1`, the same stretched-exponential random scale and positive approximation exponent work in all degrees. The global comparisons use (1.17) on nonempty origin balls. The local estimate uses one element of the order-`k` growth space on the entire radius interval and has exponent `k+1`. The continuum harmonic polynomials use the coordinate Laplacian. With conductances in `{0} ∪ [λ, 1]`: `Rigidity.Conductance.envHigherOrderRegularity_holds`, for every `d ≥ 2`, `λ ∈ (0, 1]` and `𝔭_c(d) < 𝔭 ≤ 1`, with `s, δ, θ` and `K k` chosen before the law (see [the section on Theorem 2 with conductances](#conductances-in-0--λ-1-lemma-73-the-case-𝔭--1-and-theorem-2)). **The paper's partition.** Theorem 2 is stated on the infinite cluster and does not involve the partition. In the proof the matrix `ā = σ I` is `cubeAhom 𝔭` (unit) or `envAhom` (conductances), which is the matrix of Definition 5.1 for the paper's partition (`isSourceAhom_iff`, `isSourceAhom_unitLaw_iff`); see the [bridge](#the-partition-of-armstrong-and-dario-and-the-bridge-to-the-librarys-partition). |
| Theorem 2 (iii), `k = 0` | `Rigidity.Proofs.Regularity.armstrongDarioOrderZeroTwo_holds`; `Rigidity.Proofs.Regularity.armstrongDarioOrderZero_holds` | `d = 2`; every `d ≥ 2` (the input `LatticeProb.External.ArmstrongDarioOrderZero`); no hypothesis |
| Theorem 2 (iii), `k = 1` | `Rigidity.Proofs.Regularity.armstrongDarioOrderOneOrigin_holds`, `Rigidity.Proofs.Regularity.armstrongDarioOrderOneOrigin_of_supercriticalBondCorrectorInput`, `Rigidity.Proofs.Regularity.armstrongDarioOrderOneOrigin_of_correctorSublinear`, `Rigidity.Proofs.Regularity.armstrongDarioOrderOneOrigin_of_mesoscopicDegreeTwo` | at the origin, every `d ≥ 2`, with no hypothesis; from the existence of the corrected planes alone; or from (1.18) |
| Theorem 2 (ii), `k = 1` | `Rigidity.Proofs.Regularity.planarCorrectedPlaneExistenceTwo_of_sublinearL2Ae`, `Rigidity.Proofs.Regularity.GeneralDim.correctedPlaneExistence_holds`, `Rigidity.Proofs.Regularity.correctorSublinearL2At_holds`, `Rigidity.Proofs.Regularity.GeneralDim.correctorSublinearL2Ae_holds` | `d = 2`, the corrected planes from the sublinearity (1.18); every `d ≥ 2` with no hypothesis, the corrected planes and (1.18) with a minimal scale of class `O_s` |
| Remark 1.1, (1.22) | `Rigidity.Proofs.Regularity.GeneralDim.correctorOscSublinear_holds` | every `d ≥ 2` with no hypothesis, in the oscillation form |
| Theorem 2 (i), `k = 1` | `Rigidity.Proofs.Regularity.orderOneGlobalApproximation_holds`, `Rigidity.Proofs.Regularity.GeneralDim.orderOneDimension_le`, `Rigidity.Proofs.Regularity.GeneralDim.supercriticalBondCorrectorInput_holds` | (1.17) for `d ≥ 2` and a fixed unit-conductance Bernoulli law with `𝔭_c(d) < p < 1`. One affine polynomial works at every radius above the random scale, where the cluster ball is nonempty. The tail exponent may depend on the law. The degree-one dimension bound and qualitative corrected-plane description are also recorded. |
| Proposition 2.1 | `Rigidity.Percolation.partition_estimates`, `Rigidity.Percolation.partition_estimates_general`, `Rigidity.Percolation.sourcePartition_estimates` | The repository partition, the paper's partition (`sourcePartition_estimates`, the exponential moment (2.17)) and a general construction for measurable families with stretched-exponential failure probabilities. The general result bounds the discrepancy with the restricted construction. |
| Lemma 2.2 | `Rigidity.Percolation.partition_estimates_general` | Discrepancy probability for the local partition. The stated moment exponent in (2.8) fails for `1<t′<d` in the general scheme. |
| Lemma 2.3 | `Rigidity.Percolation.exceptionalScale_exp_moment` | a related event-tail formulation of the exceptional-scale moment bound |
| Proposition 2.4 | `Rigidity.Percolation.exists_minimalScale`, `Rigidity.Percolation.exists_minimalScale_general`, `Rigidity.Proofs.Cluster.exists_planar_minimalScale`, `Rigidity.Dirichlet.cubeMinimalScales_holds`, `Rigidity.Proofs.Cluster.planarMinimalScales_holds` | The first two declarations use natural moment exponents and a strict threshold. The planar local-family variant has a non-strict threshold. The last two use real moment exponents and a non-strict threshold for the good-cube and planar partitions. They sum over the cube and give some positive stretched-exponential exponent. AD sum over the partition closure and specify a range of exponents. |
| Definition 2.5 | `Rigidity.Percolation.CrossableRegion`, `Rigidity.Percolation.HasCrossingComponent`, `Rigidity.Percolation.TriadicCube.crossingCluster` | Reachability across prescribed discrete faces and the union of all crossing components. |
| Definition 2.6 | `Rigidity.Percolation.TriadicCube.sourceWellConnectedCubes`, `Rigidity.Percolation.TriadicCube.sourceGoodCubes`; `Rigidity.Percolation.TriadicCube.wellConnectedCubes`, `Rigidity.Percolation.TriadicCube.goodCubes` | The first two are the paper's families (good cubes from side 3), with `3/4 □` the rounded cube `threeQuarterCube` ([erratum E4](ERRATA.md#e4-the-three-quarter-cube)). The proofs use the repository's families, whose good cubes have side at least 27; they are good cubes of the paper (`TriadicCube.goodCubes_subset_sourceGoodCubes`). By the [bridge](#the-partition-of-armstrong-and-dario-and-the-bridge-to-the-librarys-partition), the paper's cells refine the repository's cells; the closures, crossing clusters and `ν` built on the two families agree on the cubes `□_m` resolved by both partitions above a random scale; and the limits of the means of `ν`, which integrate bounded integrable extensions of `ν` off those cubes, agree, and hence so do the matrices `ā`. The two partitions differ: at `𝔭 = 1` the paper's cells have side 3 and the repository's side 27. |
| Lemma 2.7 | `Rigidity.Percolation.exists_measure_not_mem_goodCubes_le` | every `d` |
| Lemma 2.8 | `Rigidity.Percolation.TriadicCube.reachable_of_mem_goodCubes` | every `d` |
| Definition 2.9 | `Rigidity.Percolation.sourcePartitionCube`, `Rigidity.Percolation.IsSourceCellAt`; `Rigidity.Percolation.PartitionEvent`, `Rigidity.Percolation.partitionCube` | The paper's partition (`sourcePartitionCube`: the largest cube of `Ḡ` containing `x` with a successor outside `Ḡ`, AD18.tex:666) and the repository's maximal stopping partition. Both cube functions are total, with the singleton cube when no cell contains the vertex; on the repository's partition event the paper's cells exist, form a partition and lie inside the repository's cells (`isSourceCellAt_sourcePartitionCube`, `sourcePartitionCube_eq_of_mem`; see the [bridge](#the-partition-of-armstrong-and-dario-and-the-bridge-to-the-librarys-partition)). |
| Corollary 2.10 | `Rigidity.Percolation.reachable_partitionAnchor_of_walk` | every `d` |
| Definition 3.1 | `Rigidity.Percolation.CoarseData.coarsen`, `Rigidity.Percolation.partitionAnchor` | Evaluation of a vertex function at the anchor. AD use a function on the crossing cluster and define its coarsening on the partition closure. |
| Lemma 3.2 | `Rigidity.Percolation.partition_sum_abs_sub_coarseAnchor_rpow_le` | every `d`, on cubes resolved by the partition, with the reach weight |
| Lemma 3.3 | `Rigidity.Percolation.partition_sum_gradNormIn_coarseAnchor_rpow_le` | every `d`, on resolved cubes |
| Proposition 3.4 | `Rigidity.Percolation.exists_partition_sum_rpow_le_of_eq_zero_on_open_boundary_cell_size`, `Rigidity.Percolation.exists_partition_sum_rpow_le_of_sum_eq_zero`, and the coarsening variants below | All four trace or mean conditions on resolved cubes for `d ≥ 2`, `s ≥ d/(d − 1)`. The zero open-boundary trace of `w` uses the source cell-size weight. The other cases use reach weights. |
| Lemma 3.5 | `Rigidity.Proofs.Cluster.caccioppoli_cluster` | every `d` |
| Lemma 3.6 | `Rigidity.Proofs.Cluster.reverse_holder_partition_cube` | every `d`, deterministic part; the probability bound through the reverse Hölder cubes (Section 3 below) |
| Definition 3.7, Proposition 3.8 | `Rigidity.Proofs.Cluster.meyers_cluster`, `Rigidity.Proofs.Cluster.planar_meyers_rh_uniform` | deterministic part in every `d`; above the partition `𝓡` in every `d` and in `d = 2` |
| Definition 3.9 | `Rigidity.Proofs.Cluster.GeneralDim.meyersPartition_holds` | Repository `meyersGood` partition in `d ≥ 2`, with stretched-exponential scale bounds. Identification with the source family remains open. |
| Definition 4.1 | `Rigidity.Percolation.cubeMu`, `Rigidity.Percolation.cubeNu`; `Rigidity.Conductance.sourceNu` | every `d` (`planarMu`, `planarNu` in the planar modules); `sourceNu` is `ν` on the paper's partition with conductances where every point of `U` has an actual cell (`IsSourceCellAt`), `C_*(U)` is one component and `cl_𝒫(U)` is nonempty (at `U = ∅` Lean's real division gives `0`); it equals the repository's `envNu` on the repository's partition event `PartitionEvent` and a cube resolved by the repository's partition (`sourceNu_eq_envNu_of_resolved`, [bridge](#the-partition-of-armstrong-and-dario-and-the-bridge-to-the-librarys-partition)) |
| Lemma 4.2 | `Rigidity.Percolation.exists_cubeMu_minimizer`, `Rigidity.Percolation.exists_cubeNu_maximizer`, `Rigidity.Percolation.cubeMu_mul_latticeVolume_add_cubeForm_sub`, `Rigidity.Percolation.cubeFluxPairing_sub_add_cubeForm_sub` | every `d`, on resolved cubes: first variations at optimizers and second variations for functions satisfying the first variation equations |
| Lemma 4.3 | `Rigidity.Percolation.exists_cubeNu_maximizer_affine`, `Rigidity.Percolation.exists_cubeNu_eq_of_affine_boundary`, `Rigidity.Percolation.cubeNu_le_of_affine_boundary` | Every `d`, on resolved cubes. A maximizer has affine boundary values up to a constant. The latter two declarations give attainment and the lower bound for the cell problem. |
| Lemma 4.4 | `Rigidity.Percolation.neg_cubeMu_le`, `Rigidity.Percolation.cubeNu_le` | every `d`, on resolved cubes: deterministic upper bounds |
| Lemma 4.5 | `Rigidity.Percolation.abs_cubeCoarsePairing_sub_le` | A deterministic estimate for the coarse pairing on resolved cubes, assuming affine boundary values. AD use this step to obtain a stretched-exponential bound. |
| Corollary 4.6 | `Rigidity.Percolation.sum_mul_le_neg_cubeMu_add_cubeNu` | every `d`, with its face errors |
| Lemma 4.7 | `Rigidity.Percolation.exists_cubeMu_le_neg_sum_sq`, `Rigidity.Percolation.le_cubeNu_add_of_resolved`, `Rigidity.Percolation.exists_le_integral_cubeNu` | every `d`, deterministic bounds with boundary errors and a lower bound for `ν` in expectation |
| Lemma 4.8 | `Rigidity.Percolation.sum_cubeMu_subcubes_le`, `Rigidity.Percolation.cubeNu_mul_latticeVolume_le_sum_add` | every `d`, on resolved cubes, with exceptional-edge errors |
| Proposition 4.9 | `Rigidity.Percolation.exists_measure_planarCappedDiscrepancy_le`, `Rigidity.Percolation.exists_measure_cubeCappedDiscrepancy_le`, `Rigidity.Percolation.exists_measure_ne_cappedCube_goodCubes_le` | `d = 2` and every `d`, including comparison with a partition capped at an independently chosen scale |
| Proposition 4.10 | `Rigidity.Percolation.exists_planarNuLoc_localization`, `Rigidity.Percolation.exists_planarMuLoc_localization`, `Rigidity.Percolation.exists_cubeMuLoc_localization`, `Rigidity.Percolation.exists_osBound_translatedCubeMuEnergyDiscrepancy` | comparison in expectation for the energy quantities and the corrected stochastic optimizer-energy bound (4.44) on all `3ⁿℤᵈ` translates |
| Lemma 4.11 | `Rigidity.Percolation.exists_osBound_translatedCubeMuGradientDiscrepancy` | corrected coarsened-gradient localization on all `3ⁿℤᵈ` translates with the source rates and an exponent depending only on dimension |
| Definition 5.1, (5.1) | `Rigidity.Percolation.planarNuLimit_eq_planarAhom`, `Rigidity.Percolation.exists_planarAhom_bounds`, `Rigidity.Percolation.cubeAhom`; `Rigidity.Conductance.IsSourceAhom`, `Rigidity.Conductance.isSourceAhom_iff` | `d = 2` and every `d`; Definition 5.1 on the paper's partition characterizes exactly `envAhom`, and at `λ = 1` exactly `cubeAhom 𝔭` (`isSourceAhom_unitLaw_iff`, [bridge](#the-partition-of-armstrong-and-dario-and-the-bridge-to-the-librarys-partition)) |
| Proposition 5.2 | `Rigidity.Proofs.Cluster.planarMuLimit_eq`, `Rigidity.Proofs.Regularity.planarNuSubaddOsTwo_holds`; `Rigidity.Percolation.cubeMuLimit_eq`, `Rigidity.Percolation.exists_cubeSubaddErr_isOsBond` | `d = 2`: the qualitative part, the rate, and the `O_s` form; every `d`: the qualitative part, and (5.2) and (5.3) in the `O_s` form with `s = 1/(2d − 1)` |
| Lemma 5.3 | `Rigidity.Percolation.cube_minimalset` | Deterministic pointwise bounds on resolved cubes in every `d`, assuming an ℓ¹ operator bound for `ā⁻¹`. The estimate for `ν` is at slopes `ā⁻¹q`. AD state a stochastic bound for the supremum over slopes. |
| Lemma 5.4 | `Rigidity.Percolation.exists_lintegral_planarMuDefect_le`, `Rigidity.Percolation.exists_lintegral_cubeMuDefect_le_tau`, `Rigidity.Percolation.exists_lintegral_cubeNuDefect_le_tau` | Lower-integral bounds on the energy defects in terms of the finite-volume increments, for the planar partition and for the good-cube partition in every `d ≥ 2`; the latter `ν` bound uses slope `ā⁻¹q`. |
| Lemma 5.5 | `Rigidity.Proofs.Cluster.planarRestrictQuadCoarsenMu_holds`, `Rigidity.Proofs.Cluster.planarRestrictQuadCoarsenNu_holds`; `Rigidity.Percolation.exists_lintegral_cubeMuRestrictError_le`, `Rigidity.Percolation.exists_lintegral_cubeNuRestrictError_le` | `d = 2`; every `d`, for `□_m` and `2d ≤ n < m ≤ 2n`, `ν` at the slopes `ā⁻¹ q` |
| Definition 5.6 | `Rigidity.Percolation.cubeAhomInvFinite`, `Rigidity.Percolation.half_sum_mul_cubeAhomInvFinite_eq` | symmetric polarization of the finite-volume mean of `−μ`, with its quadratic identity |
| Lemma 5.7 | `Rigidity.Proofs.Cluster.planarWeakConvergence_holds`; `Rigidity.Percolation.exists_lintegral_cubeMuGradAvg_sub_le` | `d = 2`; every `d`, for every triadic cube |
| Lemma 5.8 | `Rigidity.Percolation.exists_lintegral_cubeMuFlatness_le`, `Rigidity.Percolation.exists_lintegral_cubeNuFlatness_le` | every `d`, in expectation, with the rate `3^{−n/4}` |
| Lemma 5.9 | `Rigidity.Proofs.Cluster.exists_planarOmegaD_decay_holds`; `Rigidity.Percolation.exists_cubeOmegaD_le_decay` | `d = 2`; every `d`, with the exponent `1/4` |
| Lemma 5.10 | `Rigidity.Percolation.exists_le_mul_pow_of_omega_iteration`, `Rigidity.Percolation.exists_planarOmegaD_le_pow_of_decay`, `Rigidity.Percolation.exists_cubeOmegaD_le_pow`, `Rigidity.Percolation.exists_abs_cubeAhomInvLimit_sub_le_pow`, `Rigidity.Percolation.cubeAhomInvLimit_eq` | for real sequences, for `D_n` in `d = 2`, and in every `d` |
| Lemma 5.11 | `Rigidity.Percolation.exists_cubeOmega_isOsBond`, `Rigidity.Percolation.exists_cubeRho_tail` | every `d`, in the `O_s` form with `s = 1/(2d − 1)` and in tail form |
| Definition 5.12, Proposition 5.13 | `Rigidity.Percolation.exists_cubeBoundN` | every `d`: a stretched-exponentially integrable scale controlling the subcube errors; the theorem constructs a suitable scale rather than identifying it with the displayed supremum |
| Proposition 6.1, Lemmas 6.2 to 6.4 | `Rigidity.Dirichlet.sum_sq_sub_le_of_inner_energy_chain`, `Rigidity.Dirichlet.innerEdgeEnergy_dirichletSolution_div_le_of_coarse`; `Rigidity.Dirichlet.cube_sum_sq_sub_uhom_le`, `Rigidity.Dirichlet.cube_lemmaSixTwo`, `Rigidity.Dirichlet.cube_lemmaSixThree`, `Rigidity.Dirichlet.cube_sum_abs_grad_boundaryInterpolation_rpow_div_le` | every `d`, deterministic steps on the lattice; every `d ≥ 2` on the cluster of the partition into good cubes |
| Lemma 6.4 | [Continuum estimates](#continuum-lemma-64) | Pointwise value and gradient bounds on a resolved cube, and normalized bounds above a random partition scale. |
| Proposition 6.5 | [`cubeAhom_dirichlet_regularity_of_two_le`](PercolationClusterHomogenization/Proofs/Continuum/HomogenizedDirichletRegularity.lean) | Corrected continuum bounds in dimensions at least two. The proof of Theorem 1 uses lattice interior estimates. |
| (6.21), (6.22) | [`exists_mollifiedHomogenized_averages_geometricMeyers_scale`](PercolationClusterHomogenization/Proofs/Continuum/MollifiedDirichletAverages.lean) | Bounds for the homogenized weak solution with the actual mollified trace, at the common geometric–Meyers scale. The gradient average uses the outer cube. The Hessian average uses the inner cube, with factor `3^l` for `1 ≤ l < m`. The [boundary-scale specialization](PercolationClusterHomogenization/Proofs/Continuum/MollifiedDirichletBoundaryScale.lean) sets `l = ⌈7m/8⌉` for `m ≥ 8`. |
| Lemma 7.1 | `Rigidity.Proofs.Regularity.planarHarmonicApproximationTwo_holds`; `Rigidity.Proofs.Regularity.cubeHarmonicApproximation_holds` | The lattice-ball form used in the proof of Lemma 7.3, for the planar partition in `d = 2` and the good-cube partition in every `d ≥ 2`. The statement in (7.2) concerns continuum harmonic approximation on triadic cubes. |
| Lemma 7.2 | `Rigidity.Proofs.Regularity.armstrongDario_lemma_7_2`, `Rigidity.Proofs.Regularity.armstrongDario_lemma_7_2_latticeNewtonHarmonic` | The abstract iteration assumes harmonic excess decay. The lattice result supplies that decay in every degree and retains the harmonic-approximation hypothesis. |
| Lemma 7.3 | `Rigidity.Proofs.Regularity.mesoscopicContinuumPolynomialDecay_unitBond_with_dimension_exponent` | (7.18) in every degree on origin balls above a common scale in the unit-conductance Bernoulli model, for `𝔭_c(d) < p ≤ 1`. The scale has a dimension-only stretched-exponential exponent. At `p = 1`, the proof uses the lattice harmonic polynomial comparison with decay exponent one and deterministic scale. |
| Proposition A.1 | [`exists_appendixA_weak_multiscalePoincare`](PercolationClusterHomogenization/Proofs/Continuum/AppendixAWeakPoincare.lean) | Continuum multiscale Poincaré on physical triadic cubes for weak Sobolev functions, with a dimension-only constant. |
| Proposition A.2 | `Rigidity.Proofs.Multiscale.multiscalePoincare_holds`, `Rigidity.Proofs.Multiscale.exists_multiscalePoincare_affine` | every `d` |

In the displayed definition of `𝒩` in AD Definition 5.12, the `μ` term has a minus sign
before `(1/2) q · ā⁻¹ q`. Since `μ ≤ 0` and `ā` is positive definite, that expression does not
converge to zero for nonzero `q`; the corresponding supremum is infinite. Replacing that minus by
a plus gives the error in (5.2). The scale constructed by `exists_cubeBoundN` controls the latter
error.

In AD (1.8), a bound independent of the mass of the integrating measure applies to an average
under a probability measure. For a finite measure, rescaling that average introduces a factor
equal to the total mass.

In AD (4.8), the coarse pairing lacks the factor `|cl_𝒫(U)|⁻¹` required by the definitions of
`μ` and `ν` and the second variation (4.4). The Lean identity `cubeNu_sub_cubeMu_eq` multiplies
the energy quantities by the lattice volume and leaves the pairing unnormalized.

In AD (2.7), the closure in the definition of `Λ_t` gives an exponent
`s/(d+t)`. For a singleton, `Λ_t` is the `(d+t)`-th power of the
side of its partition cube. With `s=1`, one can mark a cube of side
`L` bad when a fixed segment of `L−1` bonds is closed. On that event,
of probability `(1−p)^(L−1)`, the partition cube at its center is
larger than `L`. This rules out `1/t` in (2.7). In (2.8), the local
average for a fixed cube is bounded, so the same events rule out
`1/(t+t′)` when `t′<d`. Using `s/(d+t)` for `Λ_t` in the product
estimate gives `s/(d+t+t′)` for the local comparison.

Proposition 6.5 requires an interior qualification for the assertion `v ∈ H²(□_m)`.
For example, on a square in the first quadrant with a corner at zero,
`v(x, y) = Re((x + iy)^α)` and `f = v` satisfy the hypotheses for
`1 − 2/t < α < 1`. The Hessian fails to be square integrable near the corner.

The percolation results that these proofs use are proved as well: the concentration of the density
of the infinite cluster in triadic cubes (Dario and Gu, Proposition A.1;
`Rigidity.Proofs.S2.cluster_density_concentration` in every dimension and
`Rigidity.Proofs.S2.planar_cluster_density_concentration` for `d = 2`), slab connectivity above the
critical point for `d ≥ 3` (Grimmett and Marstrand), well-connected cubes for `d ≥ 3` and their
reduction to `d = 2`, the finite clusters for `d ≥ 3`, and the planar crossing estimates. The
sections below describe each part, with its departures from the paper.

## Slab connectivity above the critical point

For `d ≥ 3`, the theorem of Grimmett and Marstrand (G. R. Grimmett and J. M. Marstrand, *The
supercritical phase of percolation is well behaved*, Proc. R. Soc. Lond. A 430 (1990), 439–457;
Grimmett, Chapter 7) is proved for bond percolation, in the finite-volume form that the coarse
graining uses.

| Lean declaration | Statement |
| --- | --- |
| [`Rigidity.Percolation.uniformCubeSlabConnectivity_of_criticalProbability_lt`](PercolationClusterHomogenization/Percolation/Blocks/SlabConnectivity.lean) | If `3 ≤ d` and `criticalProbability d < p`, then `UniformCubeSlabConnectivity d p`. |

The proposition `UniformCubeSlabConnectivity d p`, defined in
[`PercolationClusterHomogenization/Percolation/SlabTriadicPartition.lean`](PercolationClusterHomogenization/Percolation/SlabTriadicPartition.lean),
states that there are a width `w ≥ 1` and a constant `ρ > 0` such that for every cube
`U = c + [0, n)ᵈ`, every direction `a` and every `k` with `(k + 1) w ≤ n`, any two vertices of the
slab `{x ∈ U : c_a + k w ≤ x_a < c_a + (k + 1) w}` are joined by an open path inside the slab with
probability at least `ρ`. The theorem depends on exactly `propext`, `Classical.choice` and
`Quot.sound`, and its axiom report is checked with those of the numbered results. The same file
derives from this bound the triadic stopping partition with its exponential size moment and its
localization bound
(`Rigidity.Percolation.triadic_partition_estimates_of_uniformCubeSlabConnectivity`), and the next
section derives from it Proposition 2.3 for `d ≥ 3`.

Steps 1 to 3 below follow Chapter 2 of D. Contreras, *Percolation on graphs of polynomial growth*,
ETH Zürich dissertation (2022), doi:10.3929/ethz-b-000585148, which proves the theorem of Grimmett
and Marstrand by a bootstrap. Step 4 is the route of the Lean proof from the bootstrap to slabs, a
static renormalization in slabs. The files are in
[`PercolationClusterHomogenization/Percolation/Bootstrap/`](PercolationClusterHomogenization/Percolation/Bootstrap/) and
[`PercolationClusterHomogenization/Percolation/Blocks/`](PercolationClusterHomogenization/Percolation/Blocks/).

1. **Local inputs** (`Bootstrap/LocalInputs.lean`), from the formal-math library (see
   [Copied code](README.md#copied-code)): the uniqueness zone and the fact that large finite sets meet the
   infinite cluster (S. Martineau and V. Tassion, *Locality of percolation for abelian Cayley
   graphs*, Ann. Probab. 45 (2017), proof of Lemma 3.7 and Lemma 3.6), and the connection of a large
   cube to each face orthant of a larger cube (Grimmett, (7.14)–(7.16)).
2. **Seeds and sprinkling** (dissertation, Lemmas 2.3.2–2.3.5): a seed is joined to each face
   orthant of a large cube (`Bootstrap/SeedFaceLink.lean`); connection estimates compose by
   sprinkling (`Bootstrap/SprinkledExit.lean`, `Bootstrap/Composition.lean`); and a left seed of
   scale `3m'` reaches the anchors of the two subregions of scale `m'` (`Bootstrap/Relay.lean`,
   `Bootstrap/AnchorReach.lean`).
3. **Bootstrap** (dissertation, Theorem 2.1.2): above `𝔭_c(d)`, for every `ε > 0` there is a seed
   radius such that at arbitrarily large scales `m` every left seed and every right seed of scale
   `m` are joined inside `Q_{6m}` with probability at least `1 − ε`
   (`Rigidity.Percolation.exists_seed_link`, `Bootstrap/Link.lean`). The step from scale `m'` to
   scale `3m'` is `Bootstrap/Recursion.lean`, and its iteration `Bootstrap/Iteration.lean`.
4. **Static renormalization.** In a slab box with two long sides and thin sides `12m + 1`, blocks
   centred on a square grid of mesh `10m` are good when the uniqueness zone holds at the centre and
   the block is linked to its four neighbours (`Blocks/LinkEvents.lean`, `Blocks/SlabBlocks.lean`).
   The good blocks form a dependent site percolation of finite range and high density on a
   rectangle of `ℤ²`. The Peierls bound for such percolation, from Leonardo Bonanno's library (see
   [Copied code](README.md#copied-code)), and a recursion over quadrants join any two vertices of the slab
   box with probability bounded below, uniformly in the size of the box
   (`Blocks/GridPeierls.lean`, `Blocks/SlabTwoPoint.lean`). Two vertices of a slab of a cube are
   joined through `d` intermediate vertices, changing one coordinate at a time inside a slab box,
   by Harris' inequality; small cubes are handled by finite energy (`Blocks/SlabConnectivity.lean`).

**Departure from the dissertation.** The probabilistic step of the bootstrap, Lemma 2.4.1, is proved
in a form with zones (`Bootstrap/TwoChances.lean`). Each of the two seeds lies in a zone of its
region and is conditioned to have its cut inside the zone closed at the level `p₀`. The two clusters
are explored, at the level `p₀` raised to `q = p₀ + δ` on the cut from the seed only, inside two
disjoint regions that meet the two subregions of the smaller scale exactly in their zones, and the
traces of the clusters in these zones are conditioned in the same way as the seeds. The recursion is
over seeds with this conditioning (`BootGood`, `Bootstrap/Recursion.lean`), so the conditioning of
the traces is the conditioning at the smaller scale. The levels `p₀` and `q` are the same at every
scale and each bond is sprinkled at most once, so the number of scales is not restricted.

## Well-connected cubes and finite clusters for d ≥ 3

For `d ≥ 3` and `𝔭_c(d) < p`, slab connectivity gives Proposition 2.3 of the paper and the
exponential decay of the radius of finite clusters (Grimmett, Theorem (8.21), due to J. T. Chayes,
L. Chayes, G. R. Grimmett, H. Kesten and R. H. Schonmann, *The correlation length for the
high-density phase of Bernoulli percolation*, Ann. Probab. 17 (1989), 1277–1302).

| Lean declaration | Statement |
| --- | --- |
| [`Rigidity.Percolation.wellConnected_of_three_le`](PercolationClusterHomogenization/Percolation/Pisztora/WellConnected.lean) | If `3 ≤ d` and `criticalProbability d < p`, there are `c, C, s > 0` such that every cube `x + Q_N` fails to be well-connected with probability at most `C exp(−c Nˢ)`: the statement of `WellConnectedInput` at `d`, here with `s = 1/(100d³)` and without the hypothesis `p < 1`. |
| [`Rigidity.Percolation.wellConnectedInput_of_planar`](PercolationClusterHomogenization/Percolation/Pisztora/WellConnected.lean) | The case `d = 2` of `WellConnectedInput` implies `WellConnectedInput`. |
| [`Rigidity.Percolation.exists_finite_cluster_radius_le`](PercolationClusterHomogenization/Percolation/Pisztora/FiniteClusters.lean) | If `3 ≤ d` and `criticalProbability d < p`, the open cluster of `x` is finite and reaches `ℓ^∞`-distance `l` from `x` with probability at most `C exp(−c l)`, for all `x` and `l`. |
| [`Rigidity.Percolation.exists_finite_cluster_card_le`](PercolationClusterHomogenization/Percolation/Pisztora/FiniteClusters.lean) | Under the same hypotheses, the open cluster of `x` is finite with at least `n` vertices with probability at most `C exp(−c n^{1/d})`. |

The four theorems depend on exactly `propext`, `Classical.choice` and `Quot.sound`.

1. **Crossing estimate** (`Rigidity.Percolation.crossing_fail_le`, `Pisztora/CubeEstimates.lean`).
   From the slab bound, a cube of side `n` has, for `10dw ≤ r < 10dn`, a crossing component joined
   inside the cube to every open path that leaves each `ℓ¹`-ball of radius `r/10`, except with
   probability at most `(d + 2)(n + 1)^{2d+1} exp(−c(⌊r/(10dw)⌋ − 1))`. The proof explores the
   slabs of the cube one at a time (`PercolationClusterHomogenization/Percolation/SlabRadiusCrossing.lean` and the modules
   it imports).
2. **Good cubes** (`Pisztora/GoodSubcube.lean`, `Pisztora/WellConnected.lean`). In `z + Q_M` take
   `t = ⌊M^{1/d}/(4 · 100^{1/d})⌋` and `r = 8t`. The crossing component is a largest cluster and
   contains every open path with at least `M/100` steps, because every other cluster has fewer than
   `(4t)^d ≤ M/100` vertices. So `z + Q_M` is good and crossing outside an event of probability at
   most `K exp(−κ M^{1/d})` (`Rigidity.Percolation.exists_not_goodSubcube_le`). A union bound over
   the cube `x + Q_N` and the at most `(4N + 1)^d (N + 1)` cubes `z + Q_M` that meet it with
   `N^{1/(10d)²}/2 ≤ M ≤ N/10` gives the statement. This is the derivation stated with the input,
   with Pisztora's box estimate replaced by the crossing estimate.
3. **Finite clusters** (`Pisztora/FiniteClusters.lean`). If `2t < l` and, for every `k`, the cube
   `x + Q_{M_k}`, `M_k = 2^{k+1} t`, has a crossing root joined inside it to every open path of
   coordinate diameter at least `M_k`, then the open path from `x` to distance `l` joins `x` to the
   first root, and a crossing path of the `k`-th cube, of diameter `M_{k+1}`, joins the `k`-th root
   to the next one; the cluster of `x` then meets every face of every cube and is infinite. By the
   crossing estimate the `k`-th condition fails with probability at most `A exp(−κ 2^k t)`, and the
   sum over `k` gives the bound. This route through the crossing estimate departs from the proof of
   Chayes, Chayes, Grimmett, Kesten and Schonmann. The volume bound follows, since a cluster of
   `ℓ^∞`-radius less than `l` has at most `(2l)^d` vertices.

## Proposition 2.3 and the density concentration for d = 2

For `d = 2` and `𝔭_c(2) < p < 1`, Kesten's rectangle-crossing estimate, which is proved (`Rigidity.Percolation.kesten_rectangle_crossing`,
[`KestenCrossing.lean`](PercolationClusterHomogenization/Proofs/Percolation/KestenCrossing.lean)), gives Proposition 2.3 of the paper and
the density concentration of Dario and Gu, Proposition A.1, in the plane. With the theorems of the
previous section, Proposition 2.3 holds in every dimension, and so does Theorem 6.5, with no
literature hypothesis.

| Lean declaration | Statement |
| --- | --- |
| [`Rigidity.Percolation.wellConnected_input_two`](https://github.com/nitromannitol/Percolation-Rigidity/blob/main/Rigidity/Proofs/Percolation/PlanarWellConnected.lean) | `WellConnectedInputTwo`, the statement of `WellConnectedInput` at `d = 2`, here with `s = 1/800`. |
| [`Rigidity.Percolation.wellConnected_input`](https://github.com/nitromannitol/Percolation-Rigidity/blob/main/Rigidity/Proofs/Percolation/WellConnected.lean) | `WellConnectedInput`: Proposition 2.3 for every `d ≥ 2`, from `wellConnected_input_two` and `wellConnected_of_three_le`. |
| [`Rigidity.Proofs.S2.planar_cluster_density_concentration`](PercolationClusterHomogenization/Proofs/Density/PlanarDensityConcentration.lean) | `ClusterDensityConcentrationInputTwo`, the statement of `ClusterDensityConcentrationInput` at `d = 2`: the density of the infinite cluster in a triadic square of side `3ᵐ` differs from `θ(𝔭)` by `O_{2/15}(C 3^{−m})`. |
| [`Rigidity.Assembly.Unconditional.slow_mixing`](https://github.com/nitromannitol/Percolation-Rigidity/blob/main/Rigidity/Proofs/Assembly/Unconditional.lean) | Theorem 6.5 for every `d ≥ 2` and `𝔭_c(d) < p < 1`, with no literature hypothesis. |

The four theorems depend on exactly `propext`, `Classical.choice` and `Quot.sound`.

1. **Well-connected squares** (`Rigidity/Proofs/Percolation/PlanarGoodCube.lean`,
   `PlanarWellConnected.lean` and the modules they import). In the square `z + Q_M`, `M ≥ 10⁴`, let
   `w = ⌊√M⌋/100`. Outside an event of probability at most a polynomial in `M` times `exp(−c w)`,
   every horizontal and vertical strip of width `w` of the square has an open crossing in its long
   direction, and the square has a unique crossing cluster. The strip crossings then lie in the
   crossing cluster, every other open cluster of the square lies in a square of side `2w + 1`, so
   the crossing cluster is a largest cluster, and every open path with at least `M/100` steps is
   joined to it by a transverse crossing. The square is then good, and the union bound over
   subcubes stated with the input gives the statement with `s = 1/800 = 1/(d(10d)²)`. This route
   replaces the estimate of Couronné and Messikh by Kesten's estimate.
2. **Density concentration** (`Rigidity/Proofs/S2/`, from `BondEfronStein.lean` to
   `PlanarDensityConcentration.lean`). Resampling one bond changes the number of vertices of the
   infinite cluster in the square by at most the sum of the sizes of the finite clusters at the
   endpoints of the bond, before and after resampling. These sizes have stretched-exponential
   tails, because a loop of the infinite cluster in an annulus, obtained from rectangle crossings,
   encloses every finite cluster that meets the inner square (`ClusterDensityInfluenceBound.lean`,
   `PercolationClusterHomogenization/Proofs/Percolation/PlanarFiniteCluster.lean`). The Efron–Stein inequality for the
   product of the Bernoulli bonds, applied to the powers of the centred density `X`, gives for
   `n ≥ 2` the recursion
   `E|X|^{2n} ≤ (E|X|ⁿ)² + C n^{14} 3^{−2m} (E|X|^{2n})^{(n−1)/n}`
   (`Rigidity.Proofs.S2.planar_density_moment_recursion`). Solving it bounds the tail of `X` at
   the scale `C 3^{−m}` with the exponent `1/7`, which gives the stated exponent `2/15`. Dario and
   Gu derive the estimate from a concentration inequality of Efron–Stein type beyond the variance;
   the Lean proof replaces it by this iteration of the variance inequality.

## Density concentration in every dimension

For `d ≥ 3` and `𝔭_c(d) < p`, the finite-cluster estimates of
[Well-connected cubes and finite clusters for d ≥ 3](#well-connected-cubes-and-finite-clusters-for-d--3)
give the density concentration of Dario and Gu, Proposition A.1. With the case `d = 2` of the
previous section, `ClusterDensityConcentrationInput` is proved, and the versions of Proposition 2.6
and Theorem 1.3 in `Rigidity.Assembly.WithProvedDensity` do not take it as a hypothesis.

| Lean declaration | Statement |
| --- | --- |
| [`Rigidity.Proofs.S2.cluster_density_concentration`](PercolationClusterHomogenization/Proofs/Density/ClusterDensityConcentration.lean) | `ClusterDensityConcentrationInput`: for `d ≥ 2` and `𝔭_c(d) < p < 1`, the density of the infinite cluster in a triadic cube of side `3ᵐ` differs from `θ(𝔭)` by `O_{2(d−1)/(3d²+2d−1)}(C 3^{−dm/2})`; from `planar_cluster_density_concentration` (`d = 2`) and `clusterDensityConcentrationAt_of_three_le` (`d ≥ 3`, without the hypothesis `p < 1`). |
| [`Rigidity.Assembly.WithProvedDensity.green_gradient_homogenization`](https://github.com/nitromannitol/Percolation-Rigidity/blob/main/Rigidity/Proofs/Assembly/ProvedDensity.lean) | Proposition 2.6 for every `d ≥ 2`, with the hypotheses `SupercriticalBondCorrectorInput`, `CorrectorQuantitativeInput`, `ArmstrongDarioOrderOneOrigin` and `SupercriticalBondGreenQuantitative`. |
| [`Rigidity.Assembly.WithProvedDensity.fast_decay`](https://github.com/nitromannitol/Percolation-Rigidity/blob/main/Rigidity/Proofs/Assembly/ProvedDensity.lean) | Theorem 1.3, with the hypotheses `SupercriticalBondCorrectorInput`, `CorrectorQuantitativeInput`, `ArmstrongDarioOrderZero`, `ArmstrongDarioOrderOneOrigin`, `SupercriticalBondGreenColumnExistence` and `SupercriticalBondGreenQuantitative`. |
| [`Rigidity.Assembly.WithProvedOrderZero.fastDecayWithProvedDensity`](https://github.com/nitromannitol/Percolation-Rigidity/blob/main/Rigidity/Proofs/Assembly/ProvedOrderZero.lean) | Theorem 1.3, with the hypotheses `SupercriticalBondCorrectorInput`, `CorrectorQuantitativeInput`, `ArmstrongDarioOrderOneOrigin`, `SupercriticalBondGreenColumnExistence` and `SupercriticalBondGreenQuantitative`; `ArmstrongDarioOrderZero` is supplied by `armstrongDarioOrderZero_holds` (see [Lemma 7.1 and the order-zero regularity in every dimension from Theorem 1](#lemma-71-and-the-order-zero-regularity-in-every-dimension-from-theorem-1)). |

The four theorems depend on exactly `propext`, `Classical.choice` and `Quot.sound`. The modules
are in [`PercolationClusterHomogenization/Proofs/Density/`](PercolationClusterHomogenization/Proofs/Density/), from `DensityResamplingEnergy.lean` to
`ClusterDensityConcentration.lean`, and
[`PercolationClusterHomogenization/Proofs/Percolation/BondShellExponential.lean`](PercolationClusterHomogenization/Proofs/Percolation/BondShellExponential.lean).

1. **Influences** (`FiniteClusterVolumeMoments.lean`, `InfluenceRadiusTail.lean`,
   `InfluenceRootBoundHigh.lean`). As in the plane, resampling a bond `e` changes the number of
   vertices of the infinite cluster in the cube by at most the sizes of the finite clusters at the
   endpoints of `e`, before and after resampling, and changes it only if one of these finite
   clusters meets the cube. The volume tail `C exp(−c n^{1/d})` of finite clusters gives the
   moments `E|Δ_e|^r ≤ 4^{r+1} (dr)! a^{−dr} C`. By the radius tail `C exp(−c l)`, a bond at
   coordinate distance `n` from the cube changes the count with probability at most `C exp(−cn)`,
   and by the Cauchy–Schwarz inequality the moments of its influence decay exponentially in `n`.
   Summing over the bond shells around the cube gives
   `Σ_e ‖Δ_e‖²_{L^{2r}} ≤ C r^{3d+2} (3ᵐ + 1)^d`
   (`Rigidity.Proofs.S2.densityInfluenceRootBound_of_three_le`).
2. **Moment recursion** (`DensityResamplingEnergy.lean`, `DensityRealEncoding.lean`,
   `DensityMomentGrowth.lean`, `DensityConcentrationOfRoots.lean`). The argument of the planar case,
   written for every `d` under the hypothesis `DensityInfluenceRootBound d p (2γ)` that this sum is
   at most `C r^{2γ} (3ᵐ + 1)^d`. The Efron–Stein inequality for the powers of the centred density
   `X` gives, for `n ≥ 2`,
   `E|X|^{2n} ≤ (E|X|ⁿ)² + C n^{2γ+2} 3^{−dm} (E|X|^{2n})^{(n−1)/n}`
   (`Rigidity.Proofs.S2.density_moment_recursion`), hence `‖X‖_{Lⁿ} ≤ C n^{γ+1} 3^{−dm/2}` and
   `|X| ≤ O_s(C 3^{−dm/2})` for every `0 < s ≤ 1/(γ + 1)`
   (`Rigidity.Proofs.S2.isOsBond_density_of_rootBound`; at the exponent of the source,
   `Rigidity.Proofs.S2.clusterDensityConcentrationAt_of_rootBound`). For `d ≥ 3` the Lean proof
   takes `γ = ⌊(3d + 3)/2⌋`, so that `2γ ≥ 3d + 2`; since `2(γ + 1) ≤ 3d + 5`, the exponent
   `1/(γ + 1)` is at least `2(d − 1)/(3d² + 2d − 1)` (for `d = 3`, `1/7 ≥ 1/8`).

**Departures from Dario and Gu.** Dario and Gu prove Proposition A.1 with an exponential
Efron–Stein inequality (their Proposition A.3, from S. Armstrong and J. Lin, *Optimal quantitative
estimates in stochastic homogenization for elliptic equations in nondivergence form*, Arch. Ration.
Mech. Anal. 225 (2017), Proposition 2.2) and the volume tail `exp(−c n^{(d−1)/d})` of finite clusters
(their Theorem 6, from H. Kesten and Y. Zhang, *The probability of a large finite cluster in
supercritical Bernoulli percolation*, Ann. Probab. 18 (1990), 537–555). The Lean
proof replaces the exponential inequality by the iteration of the Efron–Stein variance inequality
over the moments, as for `d = 2`. For `d ≥ 3` it replaces the tail of Kesten and Zhang by the
exponential decay of the radius of finite clusters (Grimmett, Theorem (8.21)) and the volume tail
`exp(−c n^{1/d})` that follows from it, both proved from slab connectivity in
[Well-connected cubes and finite clusters for d ≥ 3](#well-connected-cubes-and-finite-clusters-for-d--3).
It obtains the scale `3^{−dm/2}` of the source with the exponent `1/(⌊(3d + 3)/2⌋ + 1)` for
`d ≥ 3` and `1/7` for `d = 2`, which are at least the exponent `2(d − 1)/(3d² + 2d − 1)` of the
source, and it derives the stated exponent from them. The case `d = 2` is the planar proof of the
previous section. The modules for `d ≥ 3` and every `d` follow the planar modules of the previous
section; no code is copied from another repository.

## Multiscale Poincaré inequality

The proofs of Section 5 of Armstrong and Dario bound a function on a triadic cube by the spatial
averages of its gradient over the subcubes of every intermediate scale (AD, Proposition A.2).

| Lean declaration | Statement |
| --- | --- |
| [`Rigidity.Proofs.Multiscale.multiscalePoincare_holds`](PercolationClusterHomogenization/Proofs/Multiscale/Poincare.lean) | AD Proposition A.2 (`MultiscalePoincare d`, [`Defs.lean`](PercolationClusterHomogenization/Proofs/Multiscale/Defs.lean)): for every triadic cube `□_m` of `ℤᵈ`, every `n` with `m/2 ≤ n ≤ m` and every `u : ℤᵈ ∩ □_m → ℝ`, `‖u − (u)_{□_m}‖_{L̲²(□_m)} ≤ C 3^n ‖∇u‖_{L̲²(□_m)} + C Σ_{k=n}^{m−1} 3^k (the mean over the subcubes of size 3^k of the squared average of ∇u)^{1/2}` |
| [`Rigidity.Proofs.Multiscale.exists_multiscalePoincare_affine`](PercolationClusterHomogenization/Proofs/Multiscale/Affine.lean) | the same inequality for `u − ℓ_ξ`, with `ℓ_ξ(x) = ξ · x`, in the form used for Lemma 5.8 of AD |

The two theorems depend on exactly `propext`, `Classical.choice` and `Quot.sound`. The modules are
in [`PercolationClusterHomogenization/Proofs/Multiscale/`](PercolationClusterHomogenization/Proofs/Multiscale/).

Departures from Armstrong and Dario:

- **Route.** AD smooth `u` and apply the continuum multiscale Poincaré inequality (their
  Proposition A.1, from Armstrong, Kuusi and Mourrat). The Lean proof extends `u` to the closed
  lattice cube with one more layer by clamping, applies the lattice multiscale Poincaré inequality
  with face-weighted block means `LatticeHC.exists_sum_sq_sub_vertexMean_le_multiscale` (see
  [Copied code](README.md#copied-code)), and compares the block means with the subcube averages: the boundary
  layer contributes at most `C 3^{m/2}` times the gradient norm, which is at most `C 3^n` times it
  since `n ≥ m/2`.
- **Normalization.** The gradient sums count each edge once; AD's inner product as printed at AD18.tex:311
  counts both orientations, which changes only the constant here (erratum E2, [ERRATA.md](ERRATA.md)).
- **Affine form.** The averages of `∇u` are compared with `(1 − 3^{−k}) ξ`, the exact average of the
  gradient of `ℓ_ξ` over a subcube, where AD write `ξ`; the difference adds at most `(m − n)|ξ|` to
  the right side.

### Continuum Proposition A.1

The continuum estimate holds for an actual weak Sobolev graph on the open
centered cube of side $3^m$ and every cutoff $n<m$. The averages use Lebesgue
volume; the gradient mean on each translated subcube uses that subcube's
Lebesgue volume. The constant depends only on the dimension.
[`exists_appendixA_weak_multiscalePoincare`](PercolationClusterHomogenization/Proofs/Continuum/AppendixAWeakPoincare.lean)

The proof applies the lattice estimate to successively finer samples of a
smooth function, takes the limits of the normalized energies and finite
block means, and passes to weak Sobolev functions by smooth approximation
of the actual values and gradients.

## Partitions into good cubes and functional inequalities on the cluster

The proof of Theorem 2 of AD, from which Theorems 2.4 and 2.5 are quoted, starts from a random
partition of `ℤᵈ` into good triadic cubes (AD, §2) and from functional and elliptic inequalities on
the cluster above the scale of this partition (AD, §3). For every `d ≥ 2` and `𝔭_c(d) < p < 1`, the
partition and its stochastic integrability are proved, and so are the deterministic parts of the
inequalities of §3, with the Sobolev inequality on the cluster (AD, Proposition 3.4) for
`s ≥ d/(d − 1)` with reach weights and the trace conditions described below.

| Lean declaration | Statement |
| --- | --- |
| [`Rigidity.Percolation.partition_estimates`](PercolationClusterHomogenization/Proofs/Partition/AlmostSure.lean) | For the repository family, almost surely every vertex lies in exactly one maximal stopping cube `□_𝒫(x)` of the partition `𝒫`, `E[exp(size(□_𝒫(x))/θ)] ≤ 2` for every vertex `x`, and the partition is approximately local. |
| [`Rigidity.Percolation.partition_estimates_general`](PercolationClusterHomogenization/Proofs/Partition/GeneralPartition.lean) | For a measurable random family with failure probabilities at most `C exp(−c 3^{ns})`, gives almost-sure unique maximal stopping cubes, `E[exp((size/θ)^s)] ≤ 2`, and a probability bound for disagreement with the construction restricted to a box. Local-environment measurability of the restricted construction requires locality of the good-cube events. |
| [`Rigidity.Percolation.exists_minimalScale`](PercolationClusterHomogenization/Proofs/Partition/MinimalScaleCombined.lean) | For the repository partition `𝒫`, for every `t ∈ ℕ` there are `C` and a measurable random scale `M`, finite almost surely, with a stretched exponential moment such that, almost surely, `M < 3ᵐ` implies `Λ_t(□_m) ≤ C` and that every vertex of `□_m` lies in a partition cube of size at most `3^{dm/(d+t)}`. |
| [`Rigidity.Percolation.exists_minimalScale_general`](PercolationClusterHomogenization/Proofs/Partition/GeneralPartition.lean) | AD Proposition 2.4 for a random collection of good cubes satisfying AD (2.1) and (2.2) with `0 < s ≤ 1`. |
| [`Rigidity.Percolation.exists_measure_not_mem_goodCubes_le`](PercolationClusterHomogenization/Proofs/Partition/AlmostSure.lean) | For the repository family, a triadic cube of scale `n` fails to be good with probability at most `C exp(−c 3ⁿ)`. |
| [`Rigidity.Percolation.TriadicCube.reachable_of_mem_goodCubes`](PercolationClusterHomogenization/Proofs/Partition/Adjacent.lean) | For the repository family, the crossing clusters of two good cubes containing lattice neighbours, whose scales are equal or differ by one, are joined by an open path inside the union of the two cubes. |
| [`Rigidity.Percolation.reachable_partitionAnchor_of_walk`](PercolationClusterHomogenization/Proofs/Partition/Paths.lean) | For the repository partition, along every lattice walk from `x` to `y`, the anchors of `□_𝒫(x)` and `□_𝒫(y)` are joined by an open path inside the union of the partition cubes of the vertices of the walk. |
| [`Rigidity.Percolation.partition_sum_abs_sub_coarseAnchor_rpow_le`](PercolationClusterHomogenization/Proofs/Cluster/PartitionCoarseData.lean) | AD Lemma 3.2 on a triadic cube `U` resolved by the partition, for `1 ≤ s < ∞`: `Σ_{x ∈ C_*(U)} \|w(x) − [w]_𝒫(x)\|^s ≤ C^s Σ_{z ∈ C_*(U)} 3^{sdρ(z)} \|∇w 1_{𝐚≠0}\|^s(z)`, with `ρ(z) ≥ scale(□_𝒫(z))` the reach scale. |
| [`Rigidity.Percolation.partition_sum_gradNormIn_coarseAnchor_rpow_le`](PercolationClusterHomogenization/Proofs/Cluster/PartitionCoarseData.lean) | AD Lemma 3.3 on a resolved cube `U`, for `1 ≤ s < ∞`: `Σ_{x ∈ U} \|∇[w]_𝒫\|^s(x) ≤ C^s Σ_{z ∈ C_*(U)} size(□_𝒫(z))^{sd−1} \|∇w 1_{𝐚≠0}\|^s(z)`. |
| [`Rigidity.Percolation.exists_partition_sum_rpow_le_of_latticeSobolevOn`](PercolationClusterHomogenization/Proofs/Cluster/PartitionSobolev.lean) | AD Proposition 3.4 on a resolved cube `U`, for `1 ≤ t ≤ s` and `w` of mean zero on `C_*(U)`, given the Sobolev inequality `Σ_U \|f − (f)_U\|^s ≤ S (Σ_U \|∇f\|^t)^{s/t}` of the lattice cube: `Σ_{C_*(U)} \|w\|^s ≤ K (Σ_{z ∈ C_*(U)} 3^{tdρ(z)} \|∇w 1_{𝐚≠0}\|^t(z))^{s/t}`. |
| [`Rigidity.Percolation.exists_partition_sum_sq_le_two`](PercolationClusterHomogenization/Proofs/Cluster/PartitionSobolevTwo.lean) | AD Proposition 3.4 for `d = 2`, `s = 2` and `t = 1`, the Sobolev inequality of the planar lattice square being proved. |
| [`Rigidity.Percolation.IntegerCube.exists_latticeSobolevOn`](PercolationClusterHomogenization/Proofs/Cluster/SobolevCube.lean) | the Sobolev–Poincaré inequality of the integer cubes of `ℤᵈ`, `d ≥ 2`: for `s ≥ d/(d − 1)` and `t = sd/(s + d)` there is `S` with `Σ_B \|f − (f)_B\|^s ≤ S (Σ_B \|∇f\|^t)^{s/t}` on every cube `B`. |
| [`Rigidity.Percolation.exists_sum_rpow_le_of_eq_zero_on_boundary`](PercolationClusterHomogenization/Proofs/Cluster/SobolevZero.lean) | the Sobolev inequality with zero boundary values: `Σ_D \|f\|^s ≤ S (Σ_D \|∇f\|^t)^{s/t}` for every finite `D ⊆ ℤᵈ` and every `f` vanishing at the points of `D` with a lattice neighbour outside `D`. |
| [`Rigidity.Percolation.exists_partition_sum_rpow_le_of_sum_eq_zero`](PercolationClusterHomogenization/Proofs/Cluster/SobolevPartition.lean) | AD Proposition 3.4 on a resolved cube `U`, `d ≥ 2`, `s ≥ d/(d − 1)`, for `Σ_{C_*(U)} w = 0`: `Σ_{C_*(U)} \|w\|^s ≤ K (Σ_{z ∈ C_*(U)} 3^{tdρ(z)} \|∇w 1_{𝐚≠0}\|^t(z))^{s/t}`. |
| [`Rigidity.Percolation.exists_partition_sum_rpow_le_of_sum_coarsen_eq_zero`](PercolationClusterHomogenization/Proofs/Cluster/SobolevPartition.lean) | the same for `Σ_U [w]_𝒫 = 0`. |
| [`Rigidity.Percolation.exists_partition_sum_rpow_le_of_coarsen_eq_zero`](PercolationClusterHomogenization/Proofs/Cluster/SobolevCoarseZero.lean) | the same for `[w]_𝒫 = 0` at the points of `U` with a lattice neighbour outside `U`. |
| [`Rigidity.Percolation.exists_partition_sum_rpow_le_of_eq_zero_on_open_boundary`](PercolationClusterHomogenization/Proofs/Cluster/OpenBoundarySobolev.lean) | the same when `w = 0` at each vertex of `C_*(U)` with an open edge leaving `U`. Boundary cells use an anchor at such a vertex. |
| [`Rigidity.Percolation.exists_partition_sum_rpow_le_of_coarsen_eq_zero_on_open_boundary`](PercolationClusterHomogenization/Proofs/Cluster/OpenBoundarySobolev.lean) | the same when `[w]_𝒫 = 0` at each vertex of `C_*(U)` with an open edge leaving `U`. |
| [`Rigidity.Percolation.exists_clusterSobolevTwo`](PercolationClusterHomogenization/Proofs/Cluster/SobolevReverseHolder.lean) | AD Proposition 3.4 with `s = 2` in the form of the Sobolev hypothesis `ClusterSobolevTwo` of the reverse Hölder inequality, on `C_*(U)` for every resolved cube `U`, `d ≥ 2`. |
| [`Rigidity.Proofs.Cluster.caccioppoli_cluster`](PercolationClusterHomogenization/Proofs/Cluster/Caccioppoli.lean) | AD Lemma 3.5: if `V ⊆ U`, every point of `U` with an open edge leaving `U` is at `ℓ∞` distance at least `r > 0` from `V`, and `u` is harmonic at the points of `U` all of whose open edges stay in `U`, then `Σ_V \|∇u 1_{𝐚≠0}\|² ≤ (8d/r²) Σ_{U ∖ int V} u²`. |
| [`Rigidity.Proofs.Cluster.reverse_holder_partition_cube`](PercolationClusterHomogenization/Proofs/Cluster/ReverseHolderPartition.lean) | AD Lemma 3.6, deterministic part: on the crossing cluster of a resolved triadic cube `□` of scale `m + 1`, given the Sobolev inequality of the lattice cube with exponents `2` and `2_* = 2d/(d+2)` and `Σ_{C_*(□)} 3^{2dsρ} ≤ C_G \|□\|`, every `u` harmonic on `C_*(□)` has `3^{−md} Σ_{C_*(□) ∩ □'} \|∇u\|² ≤ C (\|□\|⁻¹ Σ_{C_*(□)} \|∇u\|^{t2_*})^{2/(t2_*)}`, `□'` the central subcube and `1/s + 1/t = 1`. |
| [`Rigidity.Proofs.Cluster.gehring_triadic`](PercolationClusterHomogenization/Proofs/Cluster/Gehring.lean) | Gehring's lemma on the triadic cubes of `ℤᵈ`: for `0 < θ < 1`, a reverse Hölder inequality `avg_Q g ≤ A (avg_{Q^j} g^θ)^{1/θ}` on every subcube `Q` of `□` whose enlargement `Q^j` lies in `3□` gives `ε > 0` with `avg_□ g^{1+ε} ≤ C (avg_{3□} g)^{1+ε}`. |
| [`Rigidity.Proofs.Cluster.meyers_cluster`](PercolationClusterHomogenization/Proofs/Cluster/MeyersCluster.lean) | AD Proposition 3.8, deterministic part: for `u` harmonic on `U₀` and a partition of `3□` into triadic cells of comparable neighbouring sizes, if the triadic cubes `□'` above the cells carry sets `U' ⊆ U₀ ∩ 3□'` with the Sobolev inequality and a moment bound, and `Σ_{x ∈ □} size(x)^t ≤ K\|□\|`, then `E = \|∇u 1_{𝐚≠0}\|²` has `avg_□ E^{1+ε/2} ≤ C (avg_{3□} E)^{1+ε/2}`. |

The declarations depend on the standard axioms. The modules
are in [`PercolationClusterHomogenization/Proofs/Partition/`](PercolationClusterHomogenization/Proofs/Partition/) and
[`PercolationClusterHomogenization/Proofs/Cluster/`](PercolationClusterHomogenization/Proofs/Cluster/).

1. **Good cubes and the partition** (`CrossingCluster.lean`, `Adjacent.lean`, `PartitionCube.lean`,
   `AlmostSure.lean`, `GeneralPartition.lean`, `Measurability.lean`, `GoodCubesLocal.lean`). The
   repository tests well-connectedness in a half-open region of rounded three-quarter side,
   placed at the geometric center. A good cube and each of its children pass those tests and
   have scale at least two, so good cubes have side at least 27. Its crossing cluster `C_*(Q)`
   is the union of the open components of `Q` meeting all its faces, which is then the
   component of a root. The repository family has exponentially small failure probabilities.
   Applying the stopping construction of AD Proposition 2.1 gives the partition `𝒫` and its
   exponential moments, approximate locality, and measurable cubes and anchors.
   The paper's family (good cubes from side 3) is `TriadicCube.sourceGoodCubes`; it contains the
   repository family. The cells of the paper's partition refine the repository's cells, and the
   [bridge](#the-partition-of-armstrong-and-dario-and-the-bridge-to-the-librarys-partition) proves that the closures, crossing clusters and `ν` built on the two agree on the cubes `□_m` resolved by both
   partitions above a random scale, and that the limits of the means of `ν` and `ā` agree. See the
   [dilation conventions](#continuum-lemma-64).
2. **Paths** (`Adjacent.lean`, `Paths.lean`, `Resolved.lean`, `Local.lean`, `SetCluster.lean`).
   The repository-family analogue of AD Lemma 2.8 joins the crossing clusters of two good
   cubes of comparable scales containing lattice neighbours. It yields the connection of
   the repository partition anchors along every lattice walk, corresponding to AD Corollary 2.10. On a cube `U` resolved by the partition (every partition cube meeting `U` lies in
   `U`), every vertex of `C_*(U)` is joined to the anchor of its partition cube by an open path inside
   `C_*(U)` and the `⌈s/10⌉`-neighbourhood of that cube of side `s`.
3. **Minimal scales** (`MinimalScale*.lean`, `Lambda*.lean`, `BadCubes.lean`, `PartitionSize.lean`,
   `StochasticAverage.lean`, `Resolution.lean`). Counting the bad cubes at every scale bounds the sums
   `Σ_{x ∈ □_m} size(□_𝒫(x))^τ` and `Λ_t(□_m)` above a random scale with a stretched exponential
   moment (AD, Proposition 2.4), and bounds the probability that a cube is not resolved.
4. **Coarsening** (`Rigidity/Proofs/Cluster/`: `CoarseData.lean`, `CoarseInequalities.lean`,
   `CoarseNear.lean`, `CoarseReach.lean`, `PartitionCoarseData.lean`, `PartitionReach*.lean`). The
   coarsened function `[w]_𝒫(x) = w(z̄(□_𝒫(x)))` (AD, Definition 3.1) is compared with `w` along the
   paths of step 2 and its gradient along the paths joining neighboring repository good cubes, which gives Lemmas 3.2 and 3.3 of
   AD with the weights described below; every moment of the reach of the partition is finite.
5. **Sobolev inequality** (`CoarseSobolev.lean`, `PartitionSobolev.lean`, `PlanarLatticeSobolev.lean`,
   `PartitionSobolevTwo.lean`, `Sobolev*.lean`). The Sobolev inequality of `ℤᵈ` with zero boundary
   values follows from the `ℓ¹` Sobolev inequality `LatticeHC.sum_rpow_le_sum_abs_grad` (see
   [Copied code](README.md#copied-code)) applied to powers of `\|f\|` and Hölder's inequality; on a cube, a
   function of mean zero is reflected into the triple cube, cut off, and its mean is controlled by
   the `Lᵖ` Poincaré inequality of the cube. Lemmas 3.2 and 3.3 and these inequalities applied to
   `[w]_𝒫` give AD, Proposition 3.4; in the plane the lattice inequality from `ℓ¹` to `ℓ²` is also
   proved directly by comparing the values along rows and columns.
6. **Caccioppoli, reverse Hölder, Gehring and Meyers** (`Caccioppoli.lean`, `ReverseHolder*.lean`,
   `Gehring*.lean`, `Meyers*.lean`). The Caccioppoli inequality on a cluster (AD, Lemma 3.5) uses the
   local Caccioppoli inequality `caccioppoli_of_support` of Lattice-Probability; with the Sobolev
   inequality it gives the reverse Hölder inequality (AD, Lemma 3.6). Gehring's lemma on triadic
   cubes, from a Vitali covering, level sets and the layer-cake formula, applied to the energy
   averaged over the cells of a partition, gives the Meyers estimate (AD, Proposition 3.8).

Departures from Armstrong and Dario:

- **Good cubes.** Cubes of side three are not well-connected in the Lean definition, so good cubes
  have scale at least three: the test cubes of a cube of side three are single points, and the
  uniqueness of the crossing cluster and Lemma 2.8 need not hold for it. The anchor is the point of
  `C_*(Q)` closest to the centre of `Q` in the `ℓ∞` norm, with ties broken lexicographically (AD,
  Definition 3.1); AD, §2, use the Manhattan distance inside the middle child.
- **Paths and the weights of Lemma 3.2.** The proof of AD, Lemma 3.2, joins a vertex to its anchor
  inside the partition cubes at distance at most one from its own, from the identity
  `C_*(□_{n+1}(z)) ∩ □_n(z) = C_∞ ∩ □_n(z)` stated after AD, Definition 2.9, which need not hold at
  the vertices near the boundary of `□_n(z)`. The reach-weighted form of Lemma 3.2
  uses the parent of the partition cell and the neighborhood of the starting vertex in
  `partitionRegion`. The reach scale `ρ(z)` records the largest scale of a cell whose region
  contains `z`. Lemma 3.3 keeps the weights of AD. The reach-weighted forms of Proposition 3.4
  use `3^{tdρ(z)}` on cubes resolved by the partition.
- **Proposition 3.4.** For zero open-boundary trace of `w`, each boundary cell has an anchor in the
  crossing cluster with an open edge leaving `U`. The coarsening with these anchors vanishes at
  every vertex of the lattice boundary, so the lattice Sobolev inequality applies.
  [`exists_partition_sum_rpow_le_of_eq_zero_on_open_boundary_cell_size`](PercolationClusterHomogenization/Proofs/Cluster/OpenBoundarySobolev.lean)
  uses one-point paths in the `⌈ℓ/10⌉`-neighborhood of each partition cell of side `ℓ`.
  All cells visited by these paths are neighboring cells with comparable scales. The resulting
  bounded overlap gives the weight `size(□_𝒫(z))^{sd}` with `t = sd/(s+d)` as printed in (3.5).
  For zero open-boundary trace of `[w]_𝒫`, the original coarsening is constant on each cell and therefore
  also vanishes on the lattice boundary.
- **The Sobolev inequality of `ℤᵈ`** is proved, where AD obtain it from that of `ℝᵈ` by affine
  interpolation: with zero boundary values from the `ℓ¹` inequality, and on cubes by reflection and
  the `Lᵖ` Poincaré inequality. It discharges the Sobolev hypothesis `ClusterSobolevTwo` of the
  reverse Hölder inequality in every dimension (`exists_clusterSobolevTwo`); the reverse Hölder and
  Meyers theorems of the table keep the Sobolev inequality as a hypothesis in their statements. The Sobolev inequality on the clusters of integer cubes, and the
  reverse Hölder and Meyers theorems that use it with this hypothesis proved, are in
  [Clusters of integer cubes, the Meyers estimate and the coarse energy bounds toward Lemma 5.5](#clusters-of-integer-cubes-the-meyers-estimate-and-the-coarse-energy-bounds-toward-lemma-55).
- **Proposition 2.4** is proved by counting bad cubes, with a stretched exponential moment of some
  order `r > 0` for the minimal scale in place of every `r < sd/(d + t + s)`. The bound
  `Λ_t(U, 𝒮) ≤ O_{s/t}(C)` stated after the proof of AD, Proposition 2.1, is proved in the form
  `O_{s/(t+d)}(C)`, uniformly in `U` (`LambdaOs.lean`); the order `s/t` cannot hold uniformly when
  `U` is a single vertex, and AD do not use it.
- **Caccioppoli inequality.** Unit conductances, the `ℓ∞` distance of AD, and the constant `8d`;
  for conductances in `[λ, 1]` the constant is `8d/λ` (`caccioppoli_of_distance`).
- **Gehring's lemma.** AD obtain the discrete Gehring lemma from the continuum one by affine
  interpolation; the Lean proof proves it on triadic cubes of `ℤᵈ` directly. The reverse Hölder
  inequality of Step 1 of the proof of AD, Proposition 3.8, is used on the cubes inside `□_{m+1}`
  only, which is all the local Gehring lemma needs, with the energy on `C_*(□_{m+1}) ∩ □`. The
  moment exponent of the Meyers estimate is `t = (2 + ε)(1 + ε)(d + 1)/ε`, twice that of AD.
- **Deterministic parts.** Lemma 3.6 and Proposition 3.8 are proved for every configuration, with
  the Sobolev inequality, the moment bounds and, for the Meyers estimate, the clusters of the
  triadic cubes as hypotheses; the probability bounds of Lemma 3.6 and Proposition 3.8 and the
  partition `ℛ` of AD, Definition 3.7, are not proved in this section; they are proved in
  [Section 3 and the isotropy of the homogenized matrix in every dimension](#section-3-and-the-isotropy-of-the-homogenized-matrix-in-every-dimension).

## The partition of Armstrong and Dario and the bridge to the library's partition

The proofs use the repository's partition, whose good cubes have side at least 27. The modules `SourcePartition`,
`SourcePartitionBridge`, `SourcePartitionMeasurability` and `SourcePartitionScale` of
[`PercolationClusterHomogenization/Proofs/Partition/`](PercolationClusterHomogenization/Proofs/Partition/) and
`SourcePartitionNu`, `SourcePartitionNuMeasurable` and `SourcePartitionAhom` of
[`PercolationClusterHomogenization/Proofs/Conductance/`](PercolationClusterHomogenization/Proofs/Conductance/) define
the paper's partition and the quantities built on it. The two partitions are different (at `𝔭 = 1` the paper's cells
have side 3 and the repository's side 27), and the bridge proves the following relations. On the repository's partition
event the paper's cells refine the repository's cells. Above a random scale `X` with an exponential moment, the cubes
`□_m` are resolved by both partitions, and on these common resolved cubes the closures, the crossing clusters and the
responses `ν` of the two partitions agree. The means of `ν(□_n, p)` integrate bounded integrable extensions of `ν`
on the event that `□_n` is not resolved by the repository's partition, which has probability at most `C exp(−c 3ⁿ)`, so
the limits of the means and the matrices `ā` of Definition 5.1 agree. The three-quarter cube is `threeQuarterCube`
([erratum E4](ERRATA.md#e4-the-three-quarter-cube)), `C_*(□)` is the union of the crossing clusters and `C_*(U)` the
union of the components of `cl_𝒫(U)` meeting the crossing clusters of the cells of `U`
([erratum E3](ERRATA.md#e3-the-crossing-cluster-of-a-good-cube)); on the cubes `□_m` above `X` the bridge proves that
`C_*(□_m)` is one component, the crossing cluster of `□_m`.

| Lean declaration | Statement |
| --- | --- |
| `TriadicCube.sourceWellConnectedCubes`, `TriadicCube.sourceGoodCubes` | Definition 2.6 (AD18.tex:1028–1037): well-connected cubes of any size, and good cubes: size at least `3`, well-connected, with all `3^d` successors well-connected. |
| `IsSourceStoppingAt`, `IsSourceCellAt`, `sourcePartitionCube` | Definition 2.9 through the construction of Proposition 2.1 (AD18.tex:632–666): with `Ḡ = stableGood (sourceGoodCubes ω)` (the cubes whose set `𝒦(□)` of AD18.tex:634–650 consists of good cubes), `□_𝒫(x)` is the largest cube of `Ḡ` containing `x` with a successor outside `Ḡ` (AD18.tex:666), and `{x}` if there is none (a total extension). |
| `sourcePartitionClosure`, `sourceClusterVertices` | `cl_𝒫(U)` (AD18.tex:1136–1139) and `C_*(U)` (AD18.tex:1140, erratum E3 (b)): the points of `cl_𝒫(U)` joined inside it by open edges to the crossing cluster of `□_𝒫(z)` for some `z ∈ U`, that is, the union of the components of `cl_𝒫(U)` meeting these crossing clusters; it is the paper's cluster where every point of `U` has an actual cell (`IsSourceCellAt`) and this union is one component, and a total extension elsewhere. |
| `sourceHarmonic`, `sourceNu`, `sourceNuMean`, `IsSourceAhom` | `A_*(U)` (AD18.tex:1721–1724), `ν(U, p)` of Definition 4.1 (AD18.tex:1743–1751, normalization `\|cl_𝒫(U)\|`, the pairing of erratum E2), `E[ν(□_n, p)]`, and Definition 5.1 (AD18.tex:2684–2689) as a predicate on matrices. |
| `TriadicCube.goodCubes_subset_sourceGoodCubes`, `isSourceCellAt_sourcePartitionCube`, `sourcePartitionCube_eq_of_mem` | the repository's good cubes are good cubes of the paper; on the repository's partition event the cell `□_𝒫(x)` exists at every point, lies in the repository's partition cube (the paper's cells refine the repository's), and the cells form a partition (AD18.tex:666). |
| `sourcePartition_resolved` | on a cube `U` of scale at least `2` (side at least `9`) containing the cell of each of its points, `cl_𝒫(U) = U`, the crossing cluster of `U` is nonempty and connected, and `C_*(U)` is the crossing cluster. The scale hypothesis `2 ≤ U.scale` is needed: a cell of side 3 can have two crossing clusters (erratum E3). |
| `sourcePartition_estimates`, `exists_sourcePartition_bridge` | (2.17) for the paper's partition (an exponential moment of the side length of `□_𝒫(x)`, uniform in `x`), and a random scale `X` with an exponential moment such that almost surely, for every `m` with `3^m ≥ X`, `□_m` is resolved by both partitions, its crossing cluster is one component, and the two partitions give the same closure `□_m` and the same `C_*(□_m)`, the crossing cluster of `□_m`. |
| `IsSourceCellAt.unique`, `measurable_sourcePartitionCube_scale`, `measurableSet_sourcePartitionClosure_cluster_eq`, `isGreatest_sourceNu`, `sourceNu_nonneg`, `sourceNu_le`, `measurable_sourceNu`, `integrable_sourceNu` | uniqueness of the cells; measurability of the cells, scales, closures and clusters; `ν` is attained, `0 ≤ ν(U, p) ≤ d \|p\|₁²` for every finite `U`, measurable and integrable. |
| `sourceNu_eq_envCubeNu`, `sourceNu_eq_envNu_of_resolved`, `exists_sourceNu_bridge` | on a cube of scale at least `2` resolved by the paper's partition, the paper's `ν(U, p)` is the cube formula `envCubeNu`; on the repository's partition event and a cube resolved by the repository's partition, it is the repository's `envNu`; almost surely both hold for every `□_m` with `3^m ≥ X`. |
| `exists_abs_sourceNuMean_sub_envNuMean_le`, `tendsto_sourceNuMean`, `isSourceAhom_iff`, `isSourceAhom_unitLaw_iff` | the means of `ν(□_n, p)` for the two partitions, each the integral of a bounded integrable `ν` over all environments, differ by at most `2 d \|p\|₁² C exp(−c 3ⁿ)`; `E[ν(□_n, p)] → ½ p · ā p` for the paper's partition, with `ā = envAhom`; a matrix satisfies Definition 5.1 for the paper's partition if and only if it is `envAhom`, and at `λ = 1`, `P₀ = 𝔭 δ₁ + (1 − 𝔭) δ₀`, if and only if it is `cubeAhom 𝔭`. |

The declarations on configurations are in `Rigidity.Percolation`; `sourceHarmonic`, `sourceNu`, `sourceNuMean`,
`IsSourceAhom` and the results about them are in `Rigidity.Conductance`. The reports are in the group "The partition of Armstrong and Dario with good cubes from side
three, and the bridge to the library's partition" of [`Audit/Axioms.lean`](Audit/Axioms.lean).

### Total extensions and their source domains

Lean functions are total, so the library's objects have values where the paper's objects do not exist. Their docstrings
name them as total extensions and give the source domain and the agreement lemmas. Some of them are integrated over all
configurations, including their values off the source domains. The library's matrix construction uses the means
`cubeNuMean` (unit) and `envNuMean` (conductances) of `ν`, whose limits define the matrices `cubeAhom` and `envAhom`
(`tendsto_cubeNuLimit`, `tendsto_envNuMean`); the planar matrix `planarAhom` (`d = 2`) is built from `planarNuMean`,
which integrates `planarNu` only on the planar partition event and the resolved cube. The identification bridge uses
`sourceNuMean`, which enters through its comparison with `envNuMean` (`exists_abs_sourceNuMean_sub_envNuMean_le`,
`tendsto_sourceNuMean`); the modules of the exports of Theorems 1 and 2 do not import `SourcePartitionNu` or
`SourcePartitionAhom`. All three means integrate the bounded responses `cubeNu`, `envNu` and `sourceNu` (`cubeNu_le`,
`envNu_le`, `sourceNu_le`) over their full laws, on the cubes `□_n` whether or not they are resolved by the partition;
the integrands are integrable (`integrable_cubeNu`, `integrable_envNu`, `integrable_sourceNu`).

| Lean declaration | Value off the source domain | Source domain and agreement |
| --- | --- | --- |
| `TriadicCube.crossingCluster`, `crossingClusterVertices` | the union of the crossing components, possibly empty or disconnected (erratum E3) | on the partition event and a resolved cube, nonempty, connected, and the component of each crossing root: `crossingCluster_unique_of_resolved` (`ResolvedCarriers.lean`); on a well-connected cube of scale at least `2`, the component of the root: `TriadicCube.IsWellConnectedRoot.crossingCluster_eq` |
| `partitionCube`, `sourcePartitionCube` | the singleton `⟨0, x⟩` | the maximal stopping cube on the partition event (`partitionCube_spec`); the paper's cell (`isSourceCellAt_sourcePartitionCube`) |
| `TriadicCube.anchor`, `partitionAnchor` | the centre of the cube if the crossing cluster is empty | the unique minimizer of the `ℓ∞` order of Definition 3.1 (AD18.tex:1143–1147; not the Manhattan convention of AD18.tex:1101): `TriadicCube.anchor_eq_iff`, `partitionAnchor_mem_crossingCluster` |
| `partitionClosure`, `setCluster`, `partitionClosureClusterVertices`, `envClosure`, `envCluster`, `envHarmonic`, `envNu` | the library's convention (empty carrier: `ν = 0`) | on the repository's partition event `PartitionEvent` and the cubes resolved by the repository's partition, `cl_𝒫(U) = U` and `C_*(U)` is the crossing cluster, nonempty and connected: `envCluster_unique_of_resolved`, `envNu_eq_envCubeNu`; on the repository's partition event and for lattice-connected `U`, `envCluster` satisfies the characterization `IsSourceCluster` of AD18.tex:1140 for the repository's closure and cells: `envCluster_isSourceCluster`, `eq_envCluster_of_isSourceCluster` |
| `sourceClusterVertices`, `sourceHarmonic`, `sourceNu` | the union of the components of `cl_𝒫(U)` meeting the crossing clusters of the cells of `U` (erratum E3 (b)), possibly disconnected, and `A_*(U)` and `ν` on it | where every point of `U` has an actual cell (`IsSourceCellAt`, as in erratum E3) and that union is one component, with `ν` read on a closure of positive cardinality (at `U = ∅` Lean's real division gives `ν = 0`); on a cube of scale at least `2` resolved by the paper's partition it is the crossing cluster, one component: `sourcePartition_resolved`; above the random scale `X`: `exists_sourcePartition_bridge`, `exists_sourceNu_bridge` |
| `CubeFun`, `cubeMu`, `cubeNu` | the quantities on the carrier `crossingClusterVertices ω U` | the partition event and a resolved cube: `joinedWithin_crossingClusterVertices` |
| `cubeNuLimit`, `cubeAhom` | `limUnder`, unspecified where the limit does not exist | `d ≥ 2`, `𝔭_c < 𝔭`: `tendsto_cubeNuLimit`, `cubeNuLimit_eq_cubeAhom`, and `Rigidity.Conductance.envAhom_unitLaw` (`envAhom` at `λ = 1`, whose type carries the hypotheses, is `cubeAhom 𝔭`) |

The reports for `ResolvedCarriers.lean` are in the group "Total extensions: the crossing cluster and the carriers of
the weighted quantities on resolved cubes" of [`Audit/Axioms.lean`](Audit/Axioms.lean).

## Localization of the subadditive quantities and the homogenized matrix for d = 2

Continuing the planar steps of the coarse-grained cluster in
[`PercolationClusterHomogenization/Proofs/Percolation/`](PercolationClusterHomogenization/Proofs/Percolation/)
(the partition into good triadic squares, the coarsening and the subadditive quantities, from
`PlanarTriadicMesh.lean` to `PlanarNuLowerBound.lean`), the localization and approximate stationarity of `μ` and `ν` (AD, §4.3) and the first step of AD,
§5, the limits of their expectations and the homogenized matrix `ā`, are proved for `d = 2` and
`𝔭_c(2) < p < 1`. Here `ν(□_m, ξ)` and `μ(□_m, q)` are the planar subadditive quantities on the
cluster of the triadic square `□_m` of scale `m` centred at the origin, and the expectations are
taken on the event that the partition exists and resolves `□_m`.

| Lean declaration | Statement |
| --- | --- |
| [`Rigidity.Percolation.exists_measure_planarCappedDiscrepancy_le`](PercolationClusterHomogenization/Proofs/Percolation/PlanarNuStationarity.lean) | AD Proposition 4.9 for `d = 2`: the planar partition differs somewhere in a triadic square `V` of scale `n` from the partition capped at scale `n` with probability at most `C exp(−c 3ⁿ)`. |
| [`Rigidity.Percolation.exists_planarNuLoc_localization`](PercolationClusterHomogenization/Proofs/Percolation/PlanarNuLocal.lean) | AD Proposition 4.10 for `ν`, `d = 2`: a version of `ν(V, ξ)` measurable with respect to the edges near `V` differs from it on an event of probability at most `C exp(−c 3ⁿ)`, and the expectations differ by at most `C\|ξ\|₁² exp(−c 3ⁿ)`. |
| [`Rigidity.Percolation.exists_planarMuLoc_localization`](PercolationClusterHomogenization/Proofs/Percolation/PlanarMuLocal.lean) | AD Proposition 4.10 for `μ`, `d = 2`, with the error `C\|q\|₁² exp(−c 3ⁿ)` in expectation. |
| [`Rigidity.Percolation.map_planarNuStat_shift`](PercolationClusterHomogenization/Proofs/Percolation/PlanarLocalStationary.lean) | AD (4.40) for `d = 2`: the law of the local version of `ν(z + □_n, ξ)` does not depend on `z ∈ 3ⁿℤ²`. |
| [`Rigidity.Percolation.map_planarMuStat_shift`](PercolationClusterHomogenization/Proofs/Percolation/PlanarLocalStationary.lean) | the same for `μ`. |
| [`Rigidity.Percolation.exists_tendsto_planarNuMean`](PercolationClusterHomogenization/Proofs/Percolation/PlanarNuConvergence.lean) | `E[ν(□_m, ξ)]` converges as `m → ∞`, to a limit between `c\|ξ\|²` and `(9/4)\|ξ\|₁²`. |
| [`Rigidity.Percolation.exists_tendsto_planarMuMean`](PercolationClusterHomogenization/Proofs/Percolation/PlanarMuConvergence.lean) | `E[−μ(□_m, q)]` converges as `m → ∞`, to a limit between `0` and `C\|q\|₁²`. |
| [`Rigidity.Percolation.planarNuLimit_eq_planarAhom`](PercolationClusterHomogenization/Proofs/Percolation/PlanarNuQuadratic.lean) | AD Definition 5.1 for `d = 2`: the limit is the quadratic form `(1/2) ξ · ā ξ` of a matrix `ā`. |
| [`Rigidity.Percolation.exists_planarAhom_bounds`](PercolationClusterHomogenization/Proofs/Percolation/PlanarNuQuadratic.lean) | AD (5.1) for `d = 2`: `c\|ξ\|² ≤ (1/2) ξ · ā ξ ≤ (9/4)\|ξ\|₁²` with `c > 0`. |
| [`Rigidity.Percolation.exists_planarMuLimit_two_sided`](PercolationClusterHomogenization/Proofs/Percolation/PlanarMuLimitBounds.lean) | `\|q\|²/18 ≤ lim_m E[−μ(□_m, q)] ≤ C\|q\|₁²`. |
| [`Rigidity.Percolation.sum_mul_le_planarMuLimit_add_planarNuLimit`](PercolationClusterHomogenization/Proofs/Percolation/PlanarDuality.lean) | for all slopes `q` and `ξ`, `q · ξ ≤ lim E[−μ(□_m, q)] + lim E[ν(□_m, ξ)]`. |

The eleven theorems depend on exactly `propext`, `Classical.choice` and `Quot.sound`. The modules
are in [`PercolationClusterHomogenization/Proofs/Percolation/`](PercolationClusterHomogenization/Proofs/Percolation/), from `PlanarLocality.lean`
and `TriadicCappedPartition.lean` to `PlanarDuality.lean`.

1. **Capped partition and translations** (`TriadicCappedPartition.lean`, `PlanarTranslation.lean`,
   `PlanarAnchorTranslation.lean`, `PlanarClusterTransport.lean`, `PlanarMuTransport.lean`). Declaring
   every cube of scale above `n` good caps the partition at scale `n`; the capped partition and the
   anchors move with the translations of `3ⁿℤ²`, and `μ` and `ν` are invariant under the relabellings
   of the cluster that respect the open edges.
2. **Localization** (`PlanarNuStationarity.lean`, `PlanarNuMeasurable.lean`, `PlanarMuMeasurable.lean`,
   `PlanarLocality.lean`, `PlanarNuLocal.lean`, `PlanarMuLocal.lean`). The partition and its capped
   version differ in `V` with probability at most `C exp(−c 3ⁿ)` (AD, Proposition 4.9). The local
   versions of `ν` and `μ` take the value of `ν` and `μ` at any configuration with the same capped
   cubes, anchors and open edges in the square of side `14 · 3ⁿ` around `V`; they are measurable with
   respect to these edges, hence independent for distant squares (AD, Proposition 4.10).
3. **Stationarity and limits** (`PlanarLocalStationary.lean`, `PlanarLocalLimits.lean`,
   `PlanarNuConvergence.lean`, `PlanarMuConvergence.lean`, `PlanarLimitCubes.lean`). The subadditivity
   of `ν` and `μ` over the resolved subsquares and the approximate stationarity of their expectations
   make `E[ν(□_m, ξ)]` and `E[−μ(□_m, q)]` approximately monotone, with errors
   `C\|ξ\|₁²(3^{−n/2} + exp(−c 3ⁿ))`, so they converge, along every sequence of squares of scale `m`.
4. **The homogenized matrix** (`PlanarNuQuadratic.lean`, `PlanarMuQuadratic.lean`,
   `PlanarMuLimitBounds.lean`, `PlanarDuality.lean`). `ν` and `μ` are quadratic in the slope, so the
   limits are quadratic forms; the limit of `E[ν]` defines `ā` (AD, Definition 5.1), with the bounds
   (5.1), and `q · ξ ≤ ν(U, ξ) − μ(U, q)` passes to the limits.

Departures from Armstrong and Dario:

- **Anchors.** The anchor of a planar partition square is chosen through its displacement from the
  centre of the square, so that anchors move with translations.
- **Localization.** AD define local quantities through the local partitions `𝒫_loc` of
  Proposition 2.1 and use their exact stationarity (4.40); the Lean proof caps the partition at the
  scale of `V`, proves the approximate stationarity of `E[ν]` and `E[−μ]` on resolved squares with
  error `C\|q\|₁² exp(−c 3ⁿ)`, and defines the local versions through the capped partition on the
  square of side `14 · 3ⁿ` around `V`; the stationary versions are taken through the origin square,
  where their laws are exactly invariant.
- **Section 5.** This section proves the convergence of the expectations, Definition 5.1 and (5.1),
  and the inequality `q · ξ ≤ lim E[−μ] + lim E[ν]`; the identification
  `lim E[−μ(□_m, q)] = (1/2) q · ā⁻¹ q` and the further parts of AD, §5, are in
  [Energy defects, finite-volume matrices and the identification of the limit for d = 2](#energy-defects-finite-volume-matrices-and-the-identification-of-the-limit-for-d--2).

## Energy defects, finite-volume matrices and the identification of the limit for d = 2

Continuing [the previous section](#localization-of-the-subadditive-quantities-and-the-homogenized-matrix-for-d--2),
the parts of AD, §5, that do not use the Meyers estimate on the cluster are proved for `d = 2` and
`𝔭_c(2) < p < 1`. Write `ε_k = 3^{−k/2} + exp(−c 3ᵏ)`. The quantity `τ_k` of AD, §5, is the sum of
the positive parts of the increments of `E[μ(□_k, ·)]` at the unit vectors and of `E[ν(□_k, ·)]` at
`ā⁻¹` applied to them. The matrix `ā_{□_n}⁻¹` of AD, Definition 5.6, is the matrix of the quadratic
form `2 E[−μ(□_n, ·)]`. The expectation of `ω(□_n, q)` is
`E[ν(□_n, ā⁻¹q)] + E[−μ(□_n, q)] − q · ā⁻¹q`, and `D_n` is the quantity of the proof of AD,
Lemma 5.10. The numbering is that of the arXiv v2 source: Definition 5.6 precedes the weak
convergence Lemma 5.7, the flatness Lemma 5.8, the decay of `ω` Lemma 5.9 and its iteration
Lemma 5.10.

| Lean declaration | Statement |
| --- | --- |
| [`Rigidity.Percolation.sum_clusterForm_sub_add_sum_planarMu_subcubes_le`](PercolationClusterHomogenization/Proofs/Percolation/PlanarSecondVariation.lean) | AD Lemma 4.2 and (5.11) for `μ`, `d = 2`: for the minimizer on a resolved cube and the minimizers on its subcubes of scale `n`, the energy of the differences plus the sum of `μ` over the subcubes is at most `μ` of the large cube. |
| [`Rigidity.Percolation.sum_clusterForm_sub_add_planarNu_le_sum_subcubes`](PercolationClusterHomogenization/Proofs/Percolation/PlanarSecondVariation.lean) | the same for `ν`, for any solution of the first variation equation on the large cube. |
| [`Rigidity.Percolation.exists_lintegral_planarMuDefect_le`](PercolationClusterHomogenization/Proofs/Percolation/PlanarMuEnergyDefect.lean) | AD Lemma 5.4, display (5.10), for `μ`: the expected energy of the differences between the restricted minimizer and the minimizers on the subcubes of scale `n` is at most the volume times the decrease of `E[−μ]` between the two scales, up to `C\|q\|₁² ε_n`. |
| [`Rigidity.Percolation.exists_lintegral_planarNuDefect_le`](PercolationClusterHomogenization/Proofs/Percolation/PlanarNuEnergyDefect.lean) | the same for `ν`, with maximizers. |
| [`Rigidity.Percolation.exists_planarMuDefect_le_planarMuTau`](PercolationClusterHomogenization/Proofs/Percolation/PlanarMuIncrements.lean) | AD (5.9) and (5.10) for `μ`: for `n ≤ m`, the expected energy of the differences, divided by the volume, is at most `2\|q\|² ∑_{n ≤ k < m} τ_k^μ` plus `C\|q\|₁² (∑_{n ≤ k < m} ε_k + ε_n)`. |
| [`Rigidity.Percolation.exists_planarNuDefect_le_planarNuTau`](PercolationClusterHomogenization/Proofs/Percolation/PlanarNuDefectTau.lean) | the same for `ν` at `ā⁻¹ q`, with `τ^ν`. |
| [`Rigidity.Percolation.summable_planarTau`](PercolationClusterHomogenization/Proofs/Percolation/PlanarTauSummable.lean) | `τ_k` is summable. |
| [`Rigidity.Percolation.exists_planarMuDefect_le_tendsto`](PercolationClusterHomogenization/Proofs/Percolation/PlanarTauSummable.lean), [`exists_planarNuDefect_le_tendsto`](PercolationClusterHomogenization/Proofs/Percolation/PlanarNuDefectTau.lean) | AD Lemma 5.4, qualitative form: the expected energy of the differences divided by the volume is at most `(\|q\|² + \|q\|₁²) R_n` with `R_n → 0`, uniformly in `m ≥ n`. |
| [`Rigidity.Percolation.planarMuLimit_eq_iff_planarOmegaLimit_eq_zero`](PercolationClusterHomogenization/Proofs/Percolation/PlanarOmegaLimit.lean), [`forall_planarOmegaLimit_eq_zero_iff`](PercolationClusterHomogenization/Proofs/Percolation/PlanarOmegaMatrix.lean) | AD Proposition 5.2: the limit of `E[ω(□_n, q)]` exists and is nonnegative, and `lim E[−μ(□_n, q)] = (1/2) q · ā⁻¹ q` for all `q` if and only if the limit of `E[ω]` vanishes, if and only if the finite-volume matrices converge to `ā⁻¹`. |
| [`Rigidity.Percolation.integral_coarsePairing_planarMuMinimizer`](PercolationClusterHomogenization/Proofs/Percolation/PlanarFiniteVolumeMatrix.lean) | AD (5.23), the centering in Lemma 5.7: the expected spatial average of the coarsened gradient of the minimizer of `μ(□_n, q)` against `r` is `r · ā_{□_n}⁻¹ q`. |
| [`Rigidity.Percolation.tendsto_planarAhomInvFinite`](PercolationClusterHomogenization/Proofs/Percolation/PlanarFiniteVolumeMatrix.lean) | the matrices `ā_{□_n}⁻¹` converge entrywise to twice the matrix of the limit of `E[−μ]`. |
| [`Rigidity.Percolation.exists_planarAhomInvFinite_bounds`](PercolationClusterHomogenization/Proofs/Percolation/PlanarFiniteVolumeBounds.lean), [`exists_abs_planarAhomInvFinite_sub_le`](PercolationClusterHomogenization/Proofs/Percolation/PlanarFiniteVolumeClose.lean) | AD (5.22) and (5.24): the matrices are uniformly elliptic from some scale on, and two of them differ by at most `2 ∑ τ_k` plus a vanishing error. |
| [`Rigidity.Percolation.tsum_sum_grad_mul_solenoidalField`](PercolationClusterHomogenization/Proofs/Percolation/PlanarSolenoidalPairing.lean), [`solenoidalField_eq`](PercolationClusterHomogenization/Proofs/Percolation/PlanarSolenoidalField.lean), [`abs_solenoidalField_le`](PercolationClusterHomogenization/Proofs/Percolation/PlanarSolenoidalField.lean) | AD Lemma 5.7, Step 1, and (5.28) with right side zero, `d = 2`: a finitely supported, exactly divergence free field, bounded by `10 \|e\|₁`, equal to `e` near `□_n`, is orthogonal to every gradient. |
| [`Rigidity.Percolation.exists_abs_planarNu_sub_planarMu_sub_le`](PercolationClusterHomogenization/Proofs/Percolation/PlanarQuadraticResponse.lean) | first display of the proof of AD Lemma 5.9, per cube: `ν(U, p) − μ(U, q) − q · p` differs from the energy of the difference between the maximizer and the minimizer, divided by twice the volume, by at most `\|q · p\|/L` plus the boundary error. |
| [`Rigidity.Percolation.exists_planarOmegaD_succ_le`](PercolationClusterHomogenization/Proofs/Percolation/PlanarOmegaStepOne.lean), [`exists_neg_le_planarOmegaD`](PercolationClusterHomogenization/Proofs/Percolation/PlanarOmegaDBounds.lean) | AD Lemma 5.10, Step 1 and the lower bound of `D_n`: from some scale on, `D_{n+1} ≤ D_n − c τ_n + C ε_n` and `D_n ≥ −C 3^{−n/2}`. |
| [`Rigidity.Percolation.exists_le_mul_pow_of_omega_iteration`](PercolationClusterHomogenization/Proofs/Percolation/PlanarOmegaIteration.lean), [`exists_le_mul_pow_of_omega_iteration_of_ge`](PercolationClusterHomogenization/Proofs/Percolation/PlanarOmegaIteration.lean) | AD Lemma 5.10, Steps 1 to 3, for real sequences, also when the hypotheses hold only from a starting scale on. |
| [`Rigidity.Percolation.exists_planarOmegaD_le_pow_of_decay`](PercolationClusterHomogenization/Proofs/Percolation/PlanarOmegaDecayIteration.lean), [`exists_planarTau_le_pow_of_decay`](PercolationClusterHomogenization/Proofs/Percolation/PlanarOmegaDecayIteration.lean), [`exists_abs_planarAhomInvLimit_sub_le_of_decay`](PercolationClusterHomogenization/Proofs/Percolation/PlanarFiniteVolumeRate.lean) | AD Lemma 5.10 with the bound of Lemma 5.9 as an explicit hypothesis `h59`: `D_n`, `τ_n` and the distance from `ā_{□_n}⁻¹` to its limit decay geometrically. |
| [`Rigidity.Percolation.planarMuLimit_eq_of_decay`](PercolationClusterHomogenization/Proofs/Percolation/PlanarIdentification.lean) | AD Proposition 5.2, qualitative part, with the bound of Lemma 5.9, `D_n ≤ C (σⁿ + ∑_{l ≤ n} ρ^{n−l} τ_l)` from some scale on with `σ, ρ < 1`, as an explicit hypothesis: `lim E[−μ(□_n, q)] = (1/2) q · ā⁻¹ q` for every `q`. |

The theorems of the table and their supporting results (the limit matrix is invertible, the matrices
`ā_{□_n}` converge to its inverse, `D_n` converges, the limit matrix is below `ā⁻¹`) depend on
exactly `propext`, `Classical.choice` and `Quot.sound`; thirty-five of them have axiom reports in
[`Audit/Axioms.lean`](Audit/Axioms.lean). The modules are in
[`PercolationClusterHomogenization/Proofs/Percolation/`](PercolationClusterHomogenization/Proofs/Percolation/), from `PlanarSecondVariation.lean`
and `PlanarMuEnergyDefect.lean` to `PlanarIdentification.lean`.

1. **Energy defects** (`PlanarSecondVariation.lean`, `PlanarMuEnergyDefect.lean`,
   `PlanarNuEnergyDefect.lean`). The second variation identities for `μ` and `ν` on a resolved
   cube and their subadditive form, summed over the subcubes of scale `n`, bound the energy of the
   differences between the restricted optimizer and the optimizers of the subcubes by the decrease
   of the expectation between the two scales.
2. **The quantity `τ`** (`PlanarMuIncrements.lean`, `PlanarNuIncrements.lean`,
   `PlanarNuDefectTau.lean`, `PlanarTauSummable.lean`). The increments of the expectations are
   almost nonnegative quadratic forms, controlled by their values at the unit vectors, so that the
   energy defects are controlled by the sums of `τ_k`, which are summable.
3. **Finite-volume matrices** (`PlanarFiniteVolumeMatrix.lean`, `PlanarFiniteVolumeInverse.lean`,
   `PlanarFiniteVolumeBounds.lean`, `PlanarFiniteVolumeClose.lean`,
   `PlanarFiniteVolumeInverseLimit.lean`, `PlanarCoarseGradientMean.lean`). The matrices
   `ā_{□_n}⁻¹` and their inverses, their ellipticity, their closeness at two scales and their
   limit.
4. **Solenoidal field** (`PlanarSolenoidalField.lean`, `PlanarSolenoidalPairing.lean`). The
   discrete curl of a cut off affine stream function on the plaquettes.
5. **The quantity `ω` and the identification** (`PlanarOmegaLimit.lean`, `PlanarOmegaMatrix.lean`,
   `PlanarOmegaDLimit.lean`, `PlanarQuadraticTrace.lean`, `PlanarOmegaStepOne.lean`,
   `PlanarOmegaDBounds.lean`, `PlanarOmegaIteration.lean`, `PlanarOmegaDecayIteration.lean`,
   `PlanarFiniteVolumeRate.lean`, `PlanarIdentification.lean`, `PlanarQuadraticResponse.lean`). The
   limit of `E[ω]` and its vanishing, the decrease of `D_n` along `τ_n`, the iteration of AD,
   Lemma 5.10, and the identification of the limit of `E[−μ]` from the bound of Lemma 5.9.

Departures from Armstrong and Dario:

- **Hypothesis of the identification.** In this section the bound of Lemma 5.9 for `D_n` is not proved
  (it is proved from Lemmas 5.5 and 5.7 in
  [Lemmas 5.8 and 5.9 and the qualitative part of Proposition 5.2 for d = 2](#lemmas-58-and-59-and-the-qualitative-part-of-proposition-52-for-d--2)). Its proof
  uses Lemmas 5.5 to 5.8, and Lemma 5.5, with Steps 2 and 3 of Lemma 5.7, needs the Meyers estimate
  of AD, Proposition 3.8, on the planar cluster, which is proved in a deterministic form with its
  good events as hypotheses in
  [Clusters of integer cubes, the Meyers estimate and the coarse energy bounds toward Lemma 5.5](#clusters-of-integer-cubes-the-meyers-estimate-and-the-coarse-energy-bounds-toward-lemma-55).
  The theorem `planarMuLimit_eq_of_decay` and the geometric rates derived from Lemma 5.10 therefore
  take the bound as the explicit hypothesis `h59`; without it, the identification is reduced to the
  vanishing of the limit of `E[ω]`. The rate of Proposition 5.2 in expectation, Lemma 5.10, Lemma 5.11 Step 2 and a deterministic form of
  Lemma 5.3 are proved for `p > 𝔭_c(2)` in [The rate of Proposition 5.2 and Lemmas 5.3, 5.10 and 5.11 (Step 2) in dimension two](#the-rate-of-proposition-52-and-lemmas-53-510-and-511-step-2-in-dimension-two); Proposition 5.2 in the `O_s` form, Lemma 5.11 and
  Proposition 5.13 are proved in [Propositions 5.2 and 5.13, Lemma 5.11 and the minimal scales in dimension two](#propositions-52-and-513-lemma-511-and-the-minimal-scales-in-dimension-two). Lemmas 5.5 and 5.7 in `d = 2` are proved in [Lemmas 5.5 and 5.7 in dimension two](#lemmas-55-and-57-in-dimension-two).
- **Lemma 5.4.** The estimate is proved for every `n ≤ m` with the error
  `C\|q\|₁² (∑_k ε_k + ε_n)`, `ε_k = 3^{−k/2} + exp(−c 3ᵏ)`, where AD take `n ∈ [m/2, m)` and the
  error `3^{−n/4}`; the quantity `τ^ν` is built at `ā⁻¹ e_i`, as in AD.
- **Lemma 5.7.** The field of Step 1 is the discrete curl of a cut off affine stream function, so
  it is exactly divergence free and supported in the square of half side `5/4 · 3ⁿ + 1`, whereas AD
  discretize a smooth field that is almost divergence free. Steps 2 and 3 are not proved in this
  section; see [Lemmas 5.5 and 5.7 in dimension two](#lemmas-55-and-57-in-dimension-two).
- **Lemma 5.10, Step 2.** The display for `D̃_n − D̃_{n+1}` has `D_k − D_{k−1}` where `D_k − D_{k+1}`
  is meant, and the bound of Lemma 5.9 is resummed over `l ∈ [N₀, n]` where `l ≤ k` is meant, the
  terms with `l < N₀` being `O(3^{N₀−k})`. The Lean proof uses the exact recursions
  `D̃_{n+1} = μ D̃_n + D_{n+1}` for the weighted averages instead.

## Clusters of integer cubes, the Meyers estimate and the coarse energy bounds toward Lemma 5.5

Armstrong and Dario use the reverse Hölder inequality of Lemma 3.6 on every triadic cube `□'`
above a cell of the Gehring partition, with the Sobolev inequality of Proposition 3.4 on the cluster
of the triple `3□'`, which is an integer cube of side `3^{k+1}` but in general not a triadic cube.
Here Lemmas 3.2 and 3.3 and Proposition 3.4 (with `s = 2` and `∑_{C(B)} w = 0`) are proved on the
cluster `C(B)` of every integer cube `B` resolved by the partition, in every dimension `d ≥ 2`, and
the deterministic part of the Meyers estimate (AD, Proposition 3.8) and of Step 3 of the proof of
Lemma 5.5 follow in `d = 2`. The results are conditional: each states, as hypotheses, exactly the
events and moment bounds listed in its row, which are not proved here.

| Lean declaration | Statement |
| --- | --- |
| [`Rigidity.Proofs.Cluster.reverse_holder_partition_cube_of_moment`](PercolationClusterHomogenization/Proofs/Cluster/ReverseHolderMoment.lean), [`reverse_holder_partition_of_moment`](PercolationClusterHomogenization/Proofs/Cluster/ReverseHolderMoment.lean) | AD Lemma 3.6, deterministic part, every `d ≥ 2`, with the Sobolev hypothesis proved: for a resolved cube `□_{m+1}` with `∑_{z ∈ C_*(□_{m+1})} (3^{ρ(z)})^{2ds} ≤ C_G \|□_{m+1}\|` and `u` harmonic on `C_*(□_{m+1})`, `3^{−md} ∑_{C_*(□_{m+1}) ∩ □_m} \|∇u 1_{𝐚≠0}\|² ≤ C (\|□_{m+1}\|⁻¹ ∑_{C_*(□_{m+1})} \|∇u 1_{𝐚≠0}\|^{t 2_*})^{2/(t 2_*)}`, as in `reverse_holder_partition_cube`. |
| [`Rigidity.Proofs.Cluster.planar_reverse_holder_cube_of_moment`](PercolationClusterHomogenization/Proofs/Cluster/ReverseHolderPlanar.lean) | the same for the planar partition, with the weight `((3^ρ)² + 3^{ρ'})^{1/4}` and the moment bound `∑ ((3^ρ)² + 3^{ρ'})^s ≤ C_G 3^{2(m+1)}`. |
| [`Rigidity.Percolation.exists_planarBox_sum_sq_le`](PercolationClusterHomogenization/Proofs/Cluster/PlanarBoxSobolev.lean), [`exists_clusterSobolevTwo_box`](PercolationClusterHomogenization/Proofs/Cluster/PartitionBoxSobolev.lean) | AD Proposition 3.4 with `s = 2`, with Lemmas 3.2 and 3.3 proved on the cluster of an integer square (`d = 2`) or integer cube (every `d ≥ 2`) `B` resolved by the partition, for `w` of mean zero on the cluster: `∑_{C(B)} w² ≤ K (∑_{z ∈ C(B)} w_ρ(z) \|∇w 1_{𝐚≠0}\|(z))²` with the weight `w_ρ` built from the reach scales of `B`, which are bounded by the reach of the partition (`three_pow_reachScale_le_planarReach_box`, `three_pow_reachScale_le_partitionReach_box`). |
| [`Rigidity.Proofs.Cluster.reverse_holder_clusterEnergy_local`](PercolationClusterHomogenization/Proofs/Cluster/MeyersPlanarBox.lean), [`meyers_cluster_of_local`](PercolationClusterHomogenization/Proofs/Cluster/MeyersPlanarBox.lean) | the reverse Hölder inequality for functions harmonic near the cube, and `meyers_cluster` with a weight chosen for each cube `□'`. |
| [`Rigidity.Proofs.Cluster.planar_meyers`](PercolationClusterHomogenization/Proofs/Cluster/MeyersPlanarBox.lean), [`planar_meyers_clusterHarmonic`](PercolationClusterHomogenization/Proofs/Cluster/PlanarMeyersHarmonic.lean) | AD Proposition 3.8, deterministic part, `d = 2`, with the Sobolev inequality on the clusters of the triples proved, for `u` harmonic on the cluster of a triadic cube `V ⊇ 3□` (for the extension by zero of a harmonic function of a smaller cube in the second form). Hypotheses: the planar partition event; a Gehring partition of `3□` into cells of comparable neighbouring sizes with `∑_{x ∈ □} (3^{s(x)})^t ≤ K \|□\|`; for every triadic `□' = cube k y` above a cell with `3□' ⊆ 3□`, the partition cubes of the vertices of `3□'` have scale at most `k` and `∑_{z ∈ 3□'} planarReach(z)^8 ≤ C_G \|3□'\|`. |
| [`Rigidity.Proofs.Cluster.partition_meyers`](PercolationClusterHomogenization/Proofs/Cluster/MeyersPartitionBox.lean) | the same in every dimension `d ≥ 2` on `C_*(V) ∩ 3□`, `V` resolved, with `∑_{z ∈ 3□'} partitionReach(z)^{2d(d+2)} ≤ C_G \|3□'\|` and the partition scales below `k`. |
| [`Rigidity.Proofs.Cluster.sum_mul_le_of_meyers_cells`](PercolationClusterHomogenization/Proofs/Cluster/PlanarCoarseMeyers.lean), [`planarBox_coarse_energy_le_of_meyers`](PercolationClusterHomogenization/Proofs/Cluster/PlanarCoarseMeyers.lean) | AD display (5.16), deterministic, `d = 2`: with the Meyers estimate on cells `□'` covering the cluster of a resolved square `B ⊆ V`, triples of overlap at most `N`, and cell averages of a weight `W ≥ 3^{ρ'}` with `(avg_{□'} W^{3q})^{1/q} ≤ A`, `∑_B \|∇[w]_𝒫\|² ≤ C² A C_M^{1/p} N ∑_V \|∇w 1_{𝐚≠0}\|²`. |
| [`Rigidity.Percolation.edgePairing_sq_le_of_subset`](PercolationClusterHomogenization/Proofs/Cluster/PlanarEdgePairing.lean), [`coarsePairing_eq_edgePairing`](PercolationClusterHomogenization/Proofs/Cluster/PlanarEdgePairing.lean) | AD Lemma 5.5, Step 2 (removal of the boundary layer): `⟨∇f, g⟩_V² ≤ 8 G² \|B\| E_B + 16 G² \|V ∖ B\| E_V` for `\|g\| ≤ G`. |
| [`Rigidity.Proofs.Cluster.edgePairing_clusterExtend_sq_le_clusterForm`](PercolationClusterHomogenization/Proofs/Cluster/PlanarCoarseEnergy.lean), [`edgePairing_innerCells_sq_le`](PercolationClusterHomogenization/Proofs/Cluster/PlanarInnerCells.lean) | AD Lemma 5.5, Steps 2 and 3 on one subcube, with the Hölder inequality inside the cells of scale `j` of the inner square: `⟨∇[w]_𝒫, g⟩_V² ≤ Λ B(w, w)`. Hypotheses: the partition scales on `V` are at most `j`, the Meyers estimate for `w` on the cells, the bound `A` on the cell averages of the weight, and `W ≥ 3 planarReach` on the cluster. |
| [`Rigidity.Proofs.Cluster.sum_edgePairing_sq_le_planarMuDefect`](PercolationClusterHomogenization/Proofs/Cluster/PlanarRestrictDefect.lean) | AD Lemma 5.5, deterministic part, summed over the resolved subcubes of scale `n`: `∑_V ⟨∇[w_V]_𝒫, g⟩_V² ≤ 2 Λ D_n(U, q)`, with the hypotheses of `edgePairing_innerCells_sq_le` on each subcube. |
| [`Rigidity.Percolation.exists_measure_partitionScale_gt_le`](PercolationClusterHomogenization/Proofs/Cluster/PlanarPartitionScaleTail.lean) | for every `m`, the probability that some vertex of a finite set `S` has a planar partition cube of scale larger than `j` is at most `C \|S\| 3^{−(j+1)(m+1)}`. |
| [`Rigidity.Proofs.Cluster.ofReal_sum_gradNormIn_coarse_planarMuMinimizer_le`](PercolationClusterHomogenization/Proofs/Cluster/PlanarCoarseMinimizer.lean), [`exists_lintegral_coarse_minimizer_le`](PercolationClusterHomogenization/Proofs/Cluster/PlanarCoarseEnergyMoments.lean), [`exists_lintegral_coarse_minimizer_sq_le`](PercolationClusterHomogenization/Proofs/Cluster/PlanarCoarseEnergySecondMoment.lean) | AD (4.24), `d = 2`: for the minimizer `u_V` of `μ(V, q)` on a resolved triadic cube, `∑_V \|∇[u_V]_𝒫\|² ≤ C \|q\|₁² (3 max_V R)³ ∑_V R⁴` with `R = planarReach`, `E[∑_V \|∇[u_V]_𝒫\|²] ≤ C_a \|q\|₁² \|V\|^{1+1/a}` for `a ≥ 2`, and the second moment `≤ C \|q\|₁⁴ \|V\|^{2+2/a}` for `a ≥ 3`. |
| [`Rigidity.Percolation.edgePairing_sub_sum_subcubes_sq_le`](PercolationClusterHomogenization/Proofs/Cluster/PlanarSubcubePairing.lean), [`Rigidity.Proofs.Cluster.exists_lintegral_edgePairing_sub_sum_subcubes_le`](PercolationClusterHomogenization/Proofs/Cluster/PlanarHolderAway.lean) | AD Lemma 5.7, Step 2, display (5.29), `d = 2`: the pairing of a bounded field with the coarsened gradient on `U` differs from the sum over the subcubes of scale `n` by at most the number of crossing edges times the energy, and in expectation `E[(⟨∇[u_U], g⟩_U − ∑_V ⟨∇[u_U], g⟩_V)²] ≤ C G² \|q\|₁² 3^{−n} \|U\|² \|U\|^{1/a}`. |

The theorems of the table and their supporting results depend only on axioms among `propext`, `Classical.choice`
and `Quot.sound`; sixty-five of them (sixty-one theorems and four definitions) have axiom reports in
[`Audit/Axioms.lean`](Audit/Axioms.lean). The modules are in
[`PercolationClusterHomogenization/Proofs/Cluster/`](PercolationClusterHomogenization/Proofs/Cluster/), from `ReverseHolderMoment.lean` to
`PlanarRestrictDefect.lean`.

1. **Windows and clusters of integer cubes** (`PlanarBoxWindows.lean`, `PlanarBoxCluster.lean`,
   `PartitionBoxPaths.lean`, `PartitionBoxCluster.lean`). A vertex joined to the anchor of its
   partition cube by a path that leaves the integer cube only far from the vertex is joined to it
   inside the window of the cube; the cluster `C(B)` of an integer cube resolved by the partition is
   the set of vertices of `B` joined inside `B` to the anchor of their partition cube, and its
   coarse-graining data are built from the windows and pair windows inside `B`.
2. **Sobolev inequality and Meyers estimate** (`PlanarBoxSobolev.lean`, `PartitionBoxSobolev.lean`,
   `ReverseHolder*.lean`, `Meyers*.lean`, `PlanarMeyersHarmonic.lean`). Lemmas 3.2 and 3.3 and the
   lattice Sobolev inequality on integer cubes give Proposition 3.4 on `C(B)`, and with it the
   reverse Hölder inequality at every cube used by the Gehring argument.
3. **Coarse energy of Lemma 5.5** (`PlanarCoarseMeyers.lean`, `PlanarEdgePairing.lean`,
   `PlanarInnerSquare.lean`, `PlanarInnerCells.lean`, `PlanarRestrictQuad.lean`,
   `PlanarRestrictCoarse.lean`, `PlanarCoarseEnergy.lean`, `PlanarRestrictDefect.lean`). The Meyers
   estimate on the cells of the inner square, Lemma 3.3 and the Hölder inequality bound the energy
   of the coarsened differences of the minimizers, and the pairing with a bounded field, by the
   energy defect of Lemma 5.4.
4. **Moments** (`PlanarCoarseMinimizer.lean`, `PlanarCoarseEnergyMoments.lean`,
   `PlanarCoarseEnergySecondMoment.lean`, `PlanarPartitionScaleTail.lean`,
   `PlanarSubcubePairing.lean`, `PlanarHolderAway.lean`). The reach of the planar partition has all
   moments, which bounds the coarsened energy of the minimizers in expectation (AD (4.24)) and the
   probability that a partition cube is larger than a given scale.

Departures from Armstrong and Dario:

- **Clusters of the triples.** AD apply Proposition 3.4 on `C_max(3□')`; the Lean proof uses the
  cluster `C(3□')` of the integer cube, the vertices joined to the anchor of their partition cube
  inside it. It lies in the crossing cluster of every resolved triadic cube containing `3□'`, is
  closed under open edges inside `3□'`, and contains the vertices of the crossing cluster in `□'`.
  The weight of the Sobolev inequality is the reach of the partition, not the size of the partition
  cube.
- **Reverse Hölder inequality at non-central cubes.** AD prove Lemma 3.6 for central subcubes of a
  triadic cube and obtain the other cubes of the proof of Proposition 3.8 by stationarity. The Lean
  proof of the Meyers estimate derives the inequality at every `□'` from the Caccioppoli
  inequality and the Sobolev inequality on `C(3□')`, and takes the good event of the partition
  `ℛ` at `□'` as a hypothesis in place of the stationarity.
- **Departure from AD18, Lemma 5.5 Step 3: Hölder inside the cells (AD, arXiv v2 numbering, display after "apply the proposition in each
  `Q'`").** The second inequality of the display,
  `(\|□_n\|⁻¹ ∑ \|Q'\|^{1−s/2} a_{Q'}^{s/2})^{2/s} ≤ \|□_n\|⁻¹ ∑ \|Q'\|^{2/s−1} a_{Q'}`, is not true
  as written: by concavity the right side carries `\|□_n\|^{−2/s}`, and for one charged unit cell
  the two sides differ by the factor `\|□_n\|^{1−2/s}`; the global Hölder inequality over the cells
  loses the power `(#cells)^{(s−2)/s}` (it is `sum_rpow_le_of_meyers_cells`). The repair is the
  Hölder inequality inside each cell with the cell average of the weight (`sum_mul_le_of_meyers_cells`),
  the cells being the triadic squares of scale `⌈n/2⌉` not touching the boundary of the subcube, on
  the event that the Meyers estimate holds on all cubes of scale at least `⌈n/2⌉` and the cell
  averages of the weight are bounded. The weight is the pair reach of the partition, bounded by
  three times the reach of the planar partition, in place of the sizes of the partition cubes.
- **Display (4.24) and the moments.** The bounds are proved with the reach of the planar partition
  and the factor `\|V\|^{1/a}` for every `a ≥ 2` in place of `3^{δ n}`, `δ > 0`; the second moment
  is added for the estimates off the good events.
- **Conditional statements.** The Meyers estimate (`planar_meyers`, `partition_meyers`), the
  per-subcube bound `edgePairing_innerCells_sq_le` and its sum over the subcubes
  `sum_edgePairing_sq_le_planarMuDefect` are deterministic: the good events they assume (the
  Gehring partition and the bounds on the reach over the triples, the partition scales and the
  Meyers estimate on the cells of the inner squares, the bounds on the cell averages of the weight)
  are not shown to hold with high probability in this section. Consequently Lemma 5.5 itself and
  Lemma 5.7 Step 3 are not proved here; they are proved for `p > 𝔭_c(2)` in [Lemmas 5.5 and 5.7 in dimension two](#lemmas-55-and-57-in-dimension-two). Lemmas 5.8 and 5.9 are proved from Lemmas 5.5 and 5.7 in
  [Lemmas 5.8 and 5.9 and the qualitative part of Proposition 5.2 for d = 2](#lemmas-58-and-59-and-the-qualitative-part-of-proposition-52-for-d--2).

## The subadditive quantities on the clusters of triadic cubes of Z^d

Section 4 of Armstrong and Dario defines `μ(U, q)` and `ν(U, p)` on the cluster `C_*(U)` of a
resolved triadic cube `U` of `ℤ^d`, and proves their basic properties. For `d = 2` this is in
[Localization of the subadditive quantities and the homogenized matrix for d = 2](#localization-of-the-subadditive-quantities-and-the-homogenized-matrix-for-d--2)
and the sections after it. Here the same results are proved in every dimension `d ≥ 2`, in
[`PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/), with the names
`cubeMu`, `cubeNu`, `cubeForm`, `cubeHarmonic` in place of the planar `planarMu`, `clusterForm`, and
so on. On the partition event and for a resolved cube, `cl_𝒫(U) = U` and `C_*(U)` is the crossing
cluster of `U`; the space `A_*(U)` of the paper is `cubeHarmonic`, the functions on `C_*(U)` harmonic
at the vertices of `C_*(U)` in the lattice interior of `U`. AD numbering below is that of the arXiv v2
source (Definition 4.1, Lemmas 4.2 to 4.5, Corollary 4.6, Lemmas 4.7 and 4.8, Definition 5.1).

| Lean declaration | Statement |
| --- | --- |
| [`Rigidity.Percolation.cubeMu`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/CubeEnergy.lean), [`cubeNu`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/CubeEnergy.lean), [`exists_cubeMu_minimizer`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/CubeEnergy.lean), [`exists_cubeNu_maximizer`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/CubeEnergy.lean) | AD Definition 4.1 and Lemma 4.2: `μ(U, q) = inf_{A_*(U)} (B(u, u)/2 − ℓ_q(u))/\|U\|` and `ν(U, p) = sup_{A_*(U)} (F_p(v) − B(v, v)/2)/\|U\|` are attained, at solutions of the first variation equations `B(w, u) = ℓ_q(w)` and `B(w, v) = F_p(w)` for `w ∈ A_*(U)`; here `B` is the Dirichlet form on the open edges of `C_*(U)`, `ℓ_q` the coarse pairing over the lattice edges inside `U`, and `F_p` the flux pairing. |
| [`cubeMu_mul_latticeVolume_add_cubeForm_sub`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/CubeVariations.lean), [`cubeFluxPairing_sub_add_cubeForm_sub`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/CubeVariations.lean), [`cubeMu_mul_latticeVolume_eq`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/CubeVariations.lean), [`cubeNu_mul_latticeVolume_eq`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/CubeVariations.lean), [`cubeNu_sub_cubeMu_eq`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/CubeVariations.lean), [`cubeMu_smul_add_smul`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/CubeVariations.lean), [`cubeNu_smul_add_smul`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/CubeVariations.lean) | AD Lemma 4.2, (4.4), (4.6), (4.7) and (4.8): the second variations, the values `\|U\| μ(U, q) = −B(u, u)/2` and `\|U\| ν(U, p) = B(v, v)/2` at the optimizers, the comparison identity of `ν` and `μ`, and the quadratic dependence of `μ` and `ν` on `q` and `p`. |
| [`cubeMu_nonpos`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/CubeEnergyBounds.lean), [`cubeNu_nonneg`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/CubeEnergyBounds.lean), [`cubeNu_le`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/CubeEnergyBounds.lean), [`neg_cubeMu_le`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/CubeMuUpperBound.lean), [`exists_lintegral_neg_cubeMu_le`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/CubeMuMoment.lean) | `μ(U, q) ≤ 0 ≤ ν(U, p) ≤ (3^d/4) \|p\|₁²` ((4.13)); the bound of `−μ` by the partition sizes, `−μ(U, q) ≤ d C₃² \|q\|₁² \|U\|⁻¹ ∑_{z ∈ C_*(U)} size(□_𝒫(z))^{2d−2}` ((4.12)), through AD Lemma 3.3 with `s = 1`; and `E[−μ(U, q); partition event, U resolved] ≤ C \|q\|₁²` ((4.16), in expectation). |
| [`exists_cubeNu_maximizer_affine`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/CubeNuDirichlet.lean), [`exists_cubeHarmonic_eq_on_boundary`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/CubeNuDirichlet.lean), [`cubeNu_le_of_affine_boundary`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/CubeNuDirichlet.lean), [`exists_cubeNu_eq_of_affine_boundary`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/CubeNuDirichlet.lean) | AD Lemma 4.3, (4.1) and (4.9): the functions vanishing outside the lattice interior of `U` are orthogonal to `A_*(U)`, the Dirichlet problem on `C_*(U)` with any boundary values is solvable, the maximizer of `ν(U, p)` is affine of slope `p` at the boundary vertices of `C_*(U)` up to a constant, and `ν(U, p) \|U\|` is the least half energy of a function with such boundary values. |
| [`cubeCoarsePairing_eq_faces`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/CubeStokes.lean), [`abs_cubeCoarsePairing_sub_le`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/CubeNablaAffine.lean), [`cubeBoundaryError_le`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/CubeBoundaryErrorBound.lean), [`cubeBoundaryWeight_le`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/CubeBoundaryWeightBound.lean), [`exists_integral_sum_faces_le`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/CubeSizeMoments.lean), [`exists_integral_sum_margin_le`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/CubeSizeMoments.lean) | AD Lemma 4.5, (4.27), in every dimension: by the discrete Stokes formula the coarse pairing is a sum of coarsened values over the faces of `U`; for the maximizer `v` of `ν(U, p)`, `\|ℓ_q(v) − (q · p) L^{d−1}(L − 1)\| ≤ \|q\|₁ E_p(v)`, the boundary error `E_p(v)` being a weighted variation of `v` over the partition cubes at the faces, bounded by the Hölder and Young inequalities through the weight `W_∂(z) ≤ ∑_i 2 size(□_𝒫(z))^{d−1} 1{margin_i(z) < size(□_𝒫(z))}`; and the expectations of the sums of the sizes over the faces and of the margin-weighted sums are at most `C L^{d−1}`. |
| [`exists_abs_cubeNu_sub_cubeMu_sub_le`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/CubeMuNuComparison.lean), [`exists_cubeMu_le_cubeNu_sub`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/CubeMuNuComparison.lean) | AD Corollary 4.6, (4.29): `\|ν(U, p) − μ(U, q) − q · p − B(v − u, v − u)/(2\|U\|)\| ≤ \|q · p\|/L + \|q\|₁ E_p(v)/\|U\|`, with `E_p(v)` the boundary error, and `μ(U, q) ≤ ν(U, p) − q · p` up to the same errors. |
| [`exists_cubeMu_le_neg_sum_sq`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/CubeMuLowerBound.lean), [`le_cubeNu_add_of_resolved`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/CubeNuLowerBound.lean), [`exists_le_integral_cubeNu`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/CubeNuLowerBoundMean.lean) | AD Lemma 4.7, (4.30) and (4.31): `μ(U, q) ≤ −\|q\|²/(3^d d) + t \|q\|²/L + \|q\|₁ E_{tq}(v)/\|U\|` with `t = 2/(3^d d)`; `κ \|p\|² ≤ ν(U, p)` up to explicit errors for every `κ > 0`; and, in expectation, `c \|p\|² ≤ E[ν(U, p)] + C \|p\|₁² 3^{−m/2}` for every triadic cube `U` of scale `m`. |
| [`sum_cubeMu_subcubes_le`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/CubeSubadditive.lean), [`cubeNu_le_sum_subcubes`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/CubeSubadditive.lean), [`flux_error_le`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/CubeNuSubadditiveError.lean), [`cubeNu_mul_latticeVolume_le_sum_add`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/CubeNuSubadditiveError.lean), [`sum_exp_neg_margin_le`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/CubeExceptionalTail.lean) | AD Lemma 4.8, (4.32) and (4.33): for a resolved `U` and `n ≤` the scale of `U`, the sum over the vertices `x` of `U` of `μ(V(x), q)` over the resolved subcubes `V(x)` of scale `n` is at most `\|U\| μ(U, q)` plus the coarse pairing of the minimizer over the exceptional lattice edges, and `\|U\| ν(U, p)` is at most the sum over `x` of `ν(V(x), p)` plus the flux pairing of the maximizer over the open edges not inside the cluster of a resolved subcube; the second is bounded by `(3^d/4) \|p\|₁² (s G + \|U\|/s)` for every `s > 0`, `G` the number of exceptional vertices. |
| [`sum_cubeForm_sub_add_sum_cubeMu_subcubes_le`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/CubeSecondVariation.lean), [`sum_cubeForm_sub_add_cubeNu_le_sum_subcubes`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/CubeSecondVariation.lean), [`cubeNuDefect_add_le`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/CubeNuEnergyDefect.lean), [`exists_lintegral_cubeNuDefect_le`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/CubeNuEnergyDefect.lean) | the subadditivity of `μ` and `ν` with the energies of the differences on the left side (AD, proof of Lemma 5.4, (5.11) and its analogue for `ν`): `∑_V B_V(u\|_V − u_V)/2 + ∑_V \|V\| μ(V, q) ≤ \|U\| μ(U, q) + E_q(u)` and `∑_V B_V(v\|_V − v_V)/2 + \|U\| ν(U, p) ≤ ∑_V \|V\| ν(V, p) + F_p^{exc}(v)`; and the expectation of the energy `D^ν_n(U, p)` of the differences of the maximizers of `ν` is at most `\|U\| (E[ν(V, p)] − E[ν(U, p)] + C \|p\|₁² 3^{−n/2})`. |
| [`cubeNu_eq_of_equiv`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/CubeNuLocal.lean), [`measurable_cubeNu`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/CubeNuLocal.lean), [`integral_cubeNu_eq_of_scale_eq`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/CubeNuLocal.lean), [`integrable_cubeNu`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/CubeNuLocal.lean) | `ν(U, p)` depends only on the open edges inside `U`, is a measurable and integrable function of the configuration, and `E[ν(U, p)]` is the same for all triadic cubes of a given scale (exact stationarity). |
| [`exists_integral_cubeNu_le_of_scale_le`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/CubeNuMonotone.lean) | AD (4.49), every `d ≥ 2`: `E[ν(U, p)] ≤ E[ν(V, p)] + C \|p\|₁² 3^{−n/2}` for triadic cubes `V`, `U` of scales `n ≤ m`. |
| [`cubeNu_eq_sum_polarization`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/CubeNuLimit.lean), [`exists_tendsto_cubeNuMean`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/CubeNuLimit.lean), [`tendsto_cubeNuLimit`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/CubeNuLimit.lean), [`cubeAhom`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/CubeNuLimit.lean), [`cubeNuLimit_eq_cubeAhom`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/CubeNuLimit.lean), [`cubeAhom_symm`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/CubeNuLimit.lean), [`cubeAhom_bounds`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/CubeNuLimit.lean), [`exists_cubeAhom_lower_bound`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/CubeNuLowerBoundMean.lean) | AD Definition 5.1 and (5.1), every `d ≥ 2`: `ν(U, ·)` is a quadratic form given by polarization; `E[ν(□_m, ξ)]` converges as `m → ∞`; the limit is `(1/2) ξ · ā ξ` for a symmetric matrix `ā = cubeAhom`, and `c \|ξ\|² ≤ (1/2) ξ · ā ξ ≤ (3^d/4) \|ξ\|₁²`. |

The theorems of the table and their supporting results depend only on axioms among `propext`,
`Classical.choice` and `Quot.sound`; fifty-seven of them (fifty-four theorems and three definitions)
have axiom reports in [`Audit/Axioms.lean`](Audit/Axioms.lean). The modules are the
twenty-four files of [`PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/`](PercolationClusterHomogenization/Proofs/Percolation/GeneralDim/).
The quantities `cubeMu` and `cubeNu` at `d = 2` are not identified with the planar `planarMu` and
`planarNu`: the planar quantities are built on the meshed family of good squares, the general ones
on the partition into good cubes of every dimension.

1. **Cluster and variational structure** (`CubeEnergy.lean`, `CubeVariations.lean`,
   `CubeEnergyBounds.lean`, `CubeNuDirichlet.lean`). The cluster, the Dirichlet form, the two
   pairings and the quantities `μ`, `ν`, with their first and second variations and the Dirichlet
   problem with affine data.
2. **Boundary terms and comparison** (`CubeStokes.lean`, `CubeNablaAffine.lean`,
   `CubeBoundaryErrorBound.lean`, `CubeBoundaryWeightBound.lean`, `CubeSizeMoments.lean`,
   `CubeMuNuComparison.lean`, `CubeMuUpperBound.lean`, `CubeMuLowerBound.lean`,
   `CubeNuLowerBound.lean`, `CubeNuLowerBoundMean.lean`, `CubeMuMoment.lean`). The coarse pairing as
   a sum over the faces, the boundary error of the maximizer of `ν`, the bounds on `μ` and `ν`
   and their expectations.
3. **Subadditivity and the limit** (`CubeSubcubes.lean`, `CubeSubadditive.lean`,
   `CubeSecondVariation.lean`, `CubeNuSubadditiveError.lean`, `CubeExceptionalTail.lean`,
   `CubeNuMonotone.lean`, `CubeNuEnergyDefect.lean`, `CubeNuLocal.lean`, `CubeNuLimit.lean`). The
   restriction of functions to resolved subcubes, the subadditivity inequalities, the exceptional
   vertices, the stationarity and approximate monotonicity of `E[ν]`, and the homogenized matrix.

Departures from Armstrong and Dario:

- **Resolved triadic cubes.** `μ` and `ν` are defined for the triadic cubes `U` resolved by the
  partition, where `cl_𝒫(U) = U` and `\|U\| = 3^{dn}`; `A_*(U)` is the space of functions on `C_*(U)`
  harmonic at the vertices of `C_*(U)` in the lattice interior of `U` (the interior of `U` for the
  lattice edges). On a cube that is not resolved `μ` is not used; `ν` is defined on every cube, through its
  crossing cluster, and its expectation is taken without an indicator (next item).
- **Locality of `ν`.** `ν(U, p)` is defined through the crossing cluster of `U` and the open edges
  inside it, hence is a local function of the configuration with exactly stationary expectation
  (`cubeNu_eq_of_equiv`, `integral_cubeNu_eq_of_scale_eq`). This replaces AD Proposition 4.9, Proposition 4.10 and
  (4.40) for `ν`. The expectation `E[ν(U, p)]` is taken without the indicator of the event that `U`
  is resolved. The quantity `μ`, which uses the anchors of the partition, is localized, and its
  stationarity and the limit of `E[−μ]` are proved, in
  [Localization, stationarity and the limit of μ, and Definition 3.9, in every dimension](#localization-stationarity-and-the-limit-of-μ-and-definition-39-in-every-dimension).
- **Rates.** (4.49) holds with the rate `3^{−n/2}` in place of `3^{−n}`, and the lower bound (4.31)
  in expectation is proved with a deterministic slope `κ p` in place of the random one of AD, with
  the error `3^{−m/2}`.
- **Boundary error (4.27).** The paths of the cluster of the partition cubes at the faces stay in
  the crossing clusters of the partition cubes of the boundary vertices; the Hölder step uses the
  weight `W_∂` above and the moments of the partition sizes.
- **Definition 5.1.** The homogenized matrix `ā` is defined by polarization of the limit of
  `E[ν(□_m, ξ)]`, and bounded above and below by (5.1).
- **Counting convention.** AD write `⟨q, ∇[u]_𝒫⟩` as a sum over ordered pairs; the coarse pairing here
  counts each lattice edge once, as in the planar modules, and so does the flux pairing `cubeFluxPairing`, which is
  the corrected inner product of erratum E2 ([ERRATA.md](ERRATA.md)). The first line of AD (4.19) has a sign
  misprint: `μ(U, q) = −(1/2) ⟨∇u, a ∇u⟩_{C_*(U)}/\|U\|`.

## Lemmas 5.8 and 5.9 and the qualitative part of Proposition 5.2 for d = 2

Lemma 5.8 (flatness of the coarsened minimizers of `μ` and maximizers of `ν`) and Lemma 5.9 (the
decay of `D_n`) of Armstrong and Dario are proved in `d = 2`, in
[`PercolationClusterHomogenization/Proofs/Percolation/`](PercolationClusterHomogenization/Proofs/Percolation/) from `PlanarFlatnessInputs.lean` to
`PlanarOmegaDecay.lean`, from the weak convergence of the spatial averages of the coarsened gradients
(Lemma 5.7, display (5.25)) and the almost additivity of these averages (Lemma 5.5, display (5.12))
alone. The proofs use the coarse energy bounds (4.24), (4.25) and the display (4.26) in `L²`, which are
proved here, not assumed. With Lemma 5.10 and `planarMuLimit_eq_of_decay` this gives the
identification `lim E[−μ(□_m, q)] = (1/2) q · ā⁻¹ q` (the qualitative part of Proposition 5.2) with
the following three hypotheses, for `𝔭_c(2) < p < 1`:

- [`PlanarWeakConvergence`](PercolationClusterHomogenization/Proofs/Percolation/PlanarFlatnessInputs.lean), display (5.25) of
  Lemma 5.7: `E[\|\|□\|⁻¹ ⟨∇[u(·, □, q)]_𝒫⟩_□ − ā_{□_n}⁻¹ q\|²] ≤ C \|q\|² (τ_n + 3^{−n/4})` for every
  triadic cube `□` of scale `n`;
- [`PlanarRestrictQuadCoarsenMu`](PercolationClusterHomogenization/Proofs/Percolation/PlanarFlatnessInputs.lean) and
  [`PlanarRestrictQuadCoarsenNu`](PercolationClusterHomogenization/Proofs/Percolation/PlanarFlatnessInputs.lean), display
  (5.12) of Lemma 5.5, for `n ∈ [(9/10) m, m)`, with the almost-sure measurability of the quantities
  of the display.

| Lean declaration | Statement |
| --- | --- |
| [`Rigidity.Percolation.exists_coarseEnergyMu_majorant`](PercolationClusterHomogenization/Proofs/Percolation/PlanarCoarseEnergyMajorant.lean), [`exists_coarseEnergyNu_majorant`](PercolationClusterHomogenization/Proofs/Percolation/PlanarCoarseEnergyMajorant.lean) | AD (4.24) and (4.25), `d = 2`: for every `δ > 0` the normalized energy of the coarsened minimizer of `μ` and of the coarsened maximizer of `ν` on a cube `□` is almost surely below a measurable function of expectation at most `C(δ) \|q\|² size(□)^δ`. |
| [`sum_sq_planarNuGradAvg_sub_le`](PercolationClusterHomogenization/Proofs/Percolation/PlanarNablaAffineSq.lean), [`exists_lintegral_planarNuGradAvg_sub_le`](PercolationClusterHomogenization/Proofs/Percolation/PlanarNablaAffineMoments.lean) | AD (4.26) in `L²(P)`, `d = 2`: the spatial average of the coarsened gradient of the maximizer of `ν(V, p)` is within `C \|p\|² 3^{−n/4}`, in the second moment, of `p`. |
| [`exists_flatness_le_multiscale`](PercolationClusterHomogenization/Proofs/Percolation/PlanarFlatnessBound.lean) | the multiscale Poincaré inequality (AD Proposition A.2) in the form of the first display of the proof of Lemma 5.8: the mean square of `w − ℓ_ξ` minus its mean is at most `C 3^{2n}(‖∇w‖² + \|ξ\|²) + C 3^m ∑_{k=n}^{m−1} 3^k (…)`. |
| [`exists_planarMuFlatness_majorant`](PercolationClusterHomogenization/Proofs/Percolation/PlanarFlatnessMu.lean), [`exists_lintegral_planarMuFlatness_le`](PercolationClusterHomogenization/Proofs/Percolation/PlanarFlatnessMu.lean), [`exists_planarNuFlatness_majorant`](PercolationClusterHomogenization/Proofs/Percolation/PlanarFlatnessNu.lean), [`exists_lintegral_planarNuFlatness_le`](PercolationClusterHomogenization/Proofs/Percolation/PlanarFlatnessNu.lean), [`exists_planarMuFlatness_majorant_ae`](PercolationClusterHomogenization/Proofs/Percolation/PlanarFlatnessAE.lean), [`exists_planarNuFlatness_majorant_ae`](PercolationClusterHomogenization/Proofs/Percolation/PlanarFlatnessAE.lean) | AD Lemma 5.8, (5.32) and (5.33), `d = 2`: `E[\|□_{n+1}\|⁻¹ ∑ \|[u]_𝒫(x) − x · ā_{□_n}⁻¹ q − c\|²] ≤ C \|q\|² 3^{2n}(3^{−n/10} + 3^{−n} ∑_{k ≤ n} 3^k τ_k)` and the same for `v` and `ξ`, `c` the mean; the `_ae` forms hold from Lemmas 5.7 and 5.5 alone, with an almost-sure measurable majorant. |
| [`caccioppoli_dist`](PercolationClusterHomogenization/Proofs/Percolation/PlanarOmegaCaccioppoli.lean), [`clusterForm_restrict_le_caccioppoli`](PercolationClusterHomogenization/Proofs/Percolation/PlanarOmegaCaccioppoli.lean) | AD Lemma 3.5 from `□_{n+1}` to `□_n` on planar clusters: `B_{□_n}(w, w) ≤ 16 (3^n − 1)⁻² ∑_{C_*(□_{n+1})} (w − c)²` for `w` harmonic in the interior (the Caccioppoli step (5.39) of the proof of Lemma 5.9). |
| [`planarNu_sub_planarMu_sub_le`](PercolationClusterHomogenization/Proofs/Percolation/PlanarOmegaPointwise.lean), [`planarOmega_chain`](PercolationClusterHomogenization/Proofs/Percolation/PlanarOmegaChain.lean), [`planarOmega_real_le`](PercolationClusterHomogenization/Proofs/Percolation/PlanarOmegaAssembly.lean), [`planarOmega_integral_le`](PercolationClusterHomogenization/Proofs/Percolation/PlanarOmegaAssembly.lean) | the pointwise chain of the proof of Lemma 5.9, (5.38) to (5.41): `ν(V, p) − μ(V, q) − q · p` is bounded by the boundary error, three times the energies of the differences of Lemma 5.4, and the Caccioppoli term in the coarsening errors and the flatness errors of Lemma 5.8, and then, summed over the subcubes, by the subadditivity gaps; its integrated form. |
| [`exists_boundaryMajorant`](PercolationClusterHomogenization/Proofs/Percolation/PlanarOmegaBad.lean), [`exists_lintegral_not_resolved_le`](PercolationClusterHomogenization/Proofs/Percolation/PlanarOmegaBad.lean), [`exists_badMajorant`](PercolationClusterHomogenization/Proofs/Percolation/PlanarOmegaBad.lean), [`exists_lintegral_subMuSum_le`](PercolationClusterHomogenization/Proofs/Percolation/PlanarOmegaIntegrals.lean), [`exists_lintegral_subNuSum_le`](PercolationClusterHomogenization/Proofs/Percolation/PlanarOmegaIntegrals.lean), [`exists_lintegral_nuSubGap_le`](PercolationClusterHomogenization/Proofs/Percolation/PlanarOmegaIntegrals.lean), [`exists_muSubGap_majorant`](PercolationClusterHomogenization/Proofs/Percolation/PlanarOmegaIntegrals.lean), [`exists_subadditivityMajorant`](PercolationClusterHomogenization/Proofs/Percolation/PlanarOmegaMajorants.lean), [`exists_coarseError_majorant`](PercolationClusterHomogenization/Proofs/Percolation/PlanarOmegaMajorants.lean), [`planarTau_le_weighted`](PercolationClusterHomogenization/Proofs/Percolation/PlanarOmegaRates.lean) | the expectations of the terms of the chain: the boundary term (`C \|p\|₁ 3^{−n/2}`), the event that `□_n` is resolved and `□_{n+1}` is not (`C 9^{−n}`), the sums of `−μ` and `ν` over the subcubes by approximate stationarity, the subadditivity gaps (`C \|ξ\|₁² \|U\| 3^{−n/2}`), and the coarsening error through the reach of the partition, each with a measurable majorant, and the comparison `τ_n ≤ 3^{−n} ∑_{k ≤ n} 3^k τ_k`. |
| [`exists_planarOmegaD_le_of_inputs`](PercolationClusterHomogenization/Proofs/Percolation/PlanarOmegaDecay.lean), [`exists_planarOmegaD_decay`](PercolationClusterHomogenization/Proofs/Percolation/PlanarOmegaDecay.lean) | AD Lemma 5.9, (5.37), `d = 2`, in the form used by Lemma 5.10: for `n ≥ N`, `D_n ≤ K (3^{−n/10} + 3^{−n} ∑_{k ≤ n} 3^k τ_k)`, that is `D_n ≤ C σⁿ + C ∑_{l ≤ n} ρ^{n−l} τ_l` with `σ = 3^{−1/10}` and `ρ = 1/3`, without the absolute value. |
| [`Rigidity.Percolation.planarMuLimit_eq_of_inputs`](PercolationClusterHomogenization/Proofs/Percolation/PlanarOmegaDecay.lean) | AD Proposition 5.2, qualitative part, `d = 2`: `lim E[−μ(□_m, q)] = (1/2) q · ā⁻¹ q` from `PlanarWeakConvergence`, `PlanarRestrictQuadCoarsenMu` and `PlanarRestrictQuadCoarsenNu`; the hypothesis `h59` of `planarMuLimit_eq_of_decay` is discharged by `exists_planarOmegaD_decay`. |

The theorems of the table and their supporting results depend only on axioms among `propext`,
`Classical.choice` and `Quot.sound`; thirty-three of them (thirty theorems and three definitions,
those of the three hypotheses) have axiom reports in
[`Audit/Axioms.lean`](Audit/Axioms.lean). The remaining hypotheses of the
identification are Lemma 5.7 (`PlanarWeakConvergence`) and Lemma 5.5
(`PlanarRestrictQuadCoarsenMu`, `PlanarRestrictQuadCoarsenNu`), which are the inputs that
[Clusters of integer cubes, the Meyers estimate and the coarse energy bounds toward Lemma 5.5](#clusters-of-integer-cubes-the-meyers-estimate-and-the-coarse-energy-bounds-toward-lemma-55)
reduces to the good events of the Meyers estimate; they are not proved in this section, and are theorems
for `p > 𝔭_c(2)` in [Lemmas 5.5 and 5.7 in dimension two](#lemmas-55-and-57-in-dimension-two).

Departures from Armstrong and Dario:

- **Index of the sum in (5.12).** AD print the sum `∑_{k=n}^{m+1} τ_k` in display (5.12) of
  Lemma 5.5; the last display of its proof and its use in the proof of Lemma 5.8 give
  `∑_{k=n}^{m−1} τ_k`, and the hypotheses `PlanarRestrictQuadCoarsenMu` and
  `PlanarRestrictQuadCoarsenNu` are stated with the sum over `k ∈ [n, m)`.
- **Lemma 5.7 for every cube.** `PlanarWeakConvergence` is stated for every triadic cube of scale `n`;
  AD state it for `□_n` and use it for every translate `z + □_n` by stationarity.
- **Flatness.** The flatness is measured with the mean of `w − ℓ_ξ` subtracted instead of AD's additive
  normalization of `u` and `v`; both rates in Lemma 5.8 are `3^{−n/10}` (AD print `3^{−2n/(2d+1)}` for
  `v`), which suffices for Lemma 5.9.
- **Lemma 5.9.** It is stated without the absolute value, as used in Lemma 5.10 and in the hypothesis
  `h59` of `planarMuLimit_eq_of_decay`.
- **The maximizer of `ν`.** `planarNuSolution` is the maximizer on the partition event for resolved
  cubes and `0` otherwise, a convention of this formalization (AD state `u ≡ 0` off the event, for `μ`); the
  values used agree.
- **(4.26) in `L²(P)`.** In `d = 2` the spatial average of the coarsened gradient of the maximizer of `ν` is within
  `C |p|² 3^{−n/4}` of `p` in the second moment, a weaker rate than printed; it is the rate the proof of Lemma 5.8 here uses.
- **Measurability.** Lower integrals are subadditive only for measurable summands. In the proof of
  Lemma 5.9 only one summand, the gap of `ν`, is not shown to be measurable; every other term has a
  measurable majorant, and measurability of the quantities of Lemma 5.5 is part of its hypothesis.

## Lemmas 5.5 and 5.7 in dimension two

Lemma 5.5 (display (5.12), for `μ` and for `ν`), Lemma 5.7 (display (5.25)) and the qualitative part of
Proposition 5.2 hold in `d = 2` for `𝔭_c(2) < p < 1` with no further hypothesis
([`planarRestrictQuadCoarsenMu_holds`](PercolationClusterHomogenization/Proofs/Cluster/PlanarRHRestrictQuad.lean),
[`planarRestrictQuadCoarsenNu_holds`](PercolationClusterHomogenization/Proofs/Cluster/PlanarRHRestrictQuad.lean),
[`planarWeakConvergence_holds`](PercolationClusterHomogenization/Proofs/Cluster/PlanarRHWeakConv.lean),
[`planarMuLimit_eq`](PercolationClusterHomogenization/Proofs/Cluster/PlanarRHWeakConv.lean)): the three hypotheses of the
identification in the previous section are discharged, and
`lim E[−μ(□_m, q)] = (1/2) q · ā⁻¹ q` for every `q`.

The partition `𝓡` of Definition 3.7 is obtained from Propositions 2.1 and 2.4 applied to a local family
[`planarRHGood`](PercolationClusterHomogenization/Proofs/Cluster/PlanarRHLocal.lean). A cube is good when, on each of its
children `□`, the reverse Hölder inequality with exponent `2d/(d+1)` holds for every set of `3□`
closed under its open edges and every function harmonic on it. Its failure events are determined by
the open edges inside the threefold enlargement (hypothesis (2.1);
`measurableSet_not_mem_planarRHGood_local`). As at (3.12), its failure probability is bounded through
the planar partition: when the planar cells of `3□` have scale at most `k − 2` and
`∑ planarReach⁸ ≤ C |3□|`, the planar Lemma 3.6 holds on the cluster of the triple
(`planarRHCube_of_scales`). The parts of a closed set that no open edge leaves carry no energy, by the
Caccioppoli inequality; the parts that leave the triple meet its cluster, by the anchor property of the
planar cells. The concentration of the averages of the powers of the reach (the analogue of AD
Proposition 2.4 for the planar partition) is proved as well (`planarReachConcentration_holds`). The
hypothesis `PlanarGehringPartition`, a Gehring partition in the form used by the planar Meyers estimate,
remains only as the hypothesis of the earlier theorems `planarRestrictQuadCoarsenMu_of_gehring`,
`planarRestrictQuadCoarsenNu_of_gehring`, `planarWeakConvergence_of_gehring` and
`planarMuLimit_eq_of_gehring_partition`, which the theorems above supersede.

| Lean declaration | Statement |
| --- | --- |
| [`Rigidity.Proofs.Cluster.measurableSet_not_mem_planarRHGood_local`](PercolationClusterHomogenization/Proofs/Cluster/PlanarRHLocal.lean) | the failure event of a cube `T` of the local family is determined by the open edges inside `3T`, as the hypothesis (2.1) of Proposition 2.1 requires. |
| [`planarRHCube_of_scales`](PercolationClusterHomogenization/Proofs/Cluster/PlanarRHEvent.lean), [`planarRHFailureBound_holds`](PercolationClusterHomogenization/Proofs/Cluster/PlanarRHProb.lean) | the planar form of AD Lemma 3.6 on the triple of a cube whose partition cubes are small, and the failure bound (2.2) of the local family, `C exp(−c 3^{ns})`, for `p > 𝔭_c(2)`. |
| [`planarRHPartition_of_failureBound`](PercolationClusterHomogenization/Proofs/Cluster/PlanarRHPartition.lean), [`planarRHPartition_holds`](PercolationClusterHomogenization/Proofs/Cluster/PlanarRHProb.lean) | the partition `𝓡` of AD Definition 3.7 in `d = 2`, with comparable neighbours, predecessors in the local family and, for every `t` and `B`, `∑_{x ∈ □} size(cell(x))^t ≤ K \|□\|` off an event of probability `C 3^{−Bk}` (Propositions 2.1 and 2.4). |
| [`Rigidity.Proofs.Cluster.planar_meyers_rh_uniform`](PercolationClusterHomogenization/Proofs/Cluster/PlanarRHMeyers.lean), [`meyers_triadic_uniform`](PercolationClusterHomogenization/Proofs/Cluster/MeyersUniform.lean), [`planar_meyers_uniform`](PercolationClusterHomogenization/Proofs/Cluster/MeyersUniform.lean), [`planar_meyers_clusterHarmonic_uniform`](PercolationClusterHomogenization/Proofs/Cluster/MeyersUniform.lean), [`partition_meyers_uniform`](PercolationClusterHomogenization/Proofs/Cluster/MeyersUniform.lean) | AD Proposition 3.8, deterministic part, in the form `∃ ε t, ∀ K, ∃ C`: the exponents `ε` and `t` depend only on the reverse Hölder constant (as the minimal scale `𝓜_t(𝓡)` requires) and only the constant depends on the moment bound `K`; for the local family `planarRHGood` in `planar_meyers_rh_uniform`. |
| [`planarReachConcentration_holds`](PercolationClusterHomogenization/Proofs/Cluster/PlanarReachConcentrationHolds.lean), [`Rigidity.Percolation.exists_measure_not_mem_planarCoarseGood_le`](PercolationClusterHomogenization/Proofs/Percolation/PlanarReachDomination.lean), [`planarReach_le_stoppingSize`](PercolationClusterHomogenization/Proofs/Percolation/PlanarReachDomination.lean) | the analogue of AD Proposition 2.4 for the planar partition: `∑_{x ∈ □} planarReach(x)^τ ≤ A \|□\|` off an event of probability `C 3^{−Bk}`, through the coarsely good cubes, whose failure is determined by the threefold enlargement and whose stopping size dominates the reach. |
| [`planarRestrictQuadCoarsenMu_holds`](PercolationClusterHomogenization/Proofs/Cluster/PlanarRHRestrictQuad.lean), [`planarRestrictQuadCoarsenNu_holds`](PercolationClusterHomogenization/Proofs/Cluster/PlanarRHRestrictQuad.lean) | AD Lemma 5.5, display (5.12), `d = 2`, `p > 𝔭_c(2)`: on the good event the deterministic bound of Step 3 applies, and off it the Cauchy–Schwarz inequality with a measurable majorant built from the moments of the reach. |
| [`Rigidity.Proofs.Cluster.exists_planarMuRestrictError_majorant`](PercolationClusterHomogenization/Proofs/Cluster/PlanarRestrictErrorMajorant.lean), [`exists_planarNuRestrictError_majorant`](PercolationClusterHomogenization/Proofs/Cluster/PlanarRestrictErrorMajorant.lean), [`measure_restrictBad_le`](PercolationClusterHomogenization/Proofs/Cluster/PlanarRestrictBad.lean), [`Rigidity.Percolation.measurable_planarMuRestrictError`](PercolationClusterHomogenization/Proofs/Percolation/PlanarRestrictErrorMeasurable.lean), [`measurable_planarNuRestrictError`](PercolationClusterHomogenization/Proofs/Percolation/PlanarRestrictErrorMeasurable.lean), [`measurable_planarMuGen_indicator`](PercolationClusterHomogenization/Proofs/Percolation/PlanarMuGeneral.lean) | the measurable majorants of the restriction errors, the probability of the bad event of the proof of Lemma 5.5, and the measurability of the errors (part of the hypothesis of the previous section, proved here). |
| [`Rigidity.Proofs.Cluster.exists_lintegral_sum_subcube_solenoidal_sq_le`](PercolationClusterHomogenization/Proofs/Cluster/PlanarOneVarEstBound.lean), [`exists_lintegral_planarMuRestrictFieldError_le`](PercolationClusterHomogenization/Proofs/Cluster/PlanarRestrictFieldQuad.lean) | AD Lemma 5.7, display (5.30), `d = 2`: for `n ≥ 9`, `E[\|∑_V \|□_n\|⁻¹ ⟨∇[u(·, V, q)]_𝒫, g⟩_V\|²] ≤ C \|e\|₁² \|q\|² (τ_n + 3^{−n/4})`, the sum over the subcubes `V` of scale `n` of `□_{n+1}` and `g` the solenoidal field of Step 1; the expectation of the error of the pairing of a bounded field with the coarsened gradient on `U` against its restriction to the subcubes (from the hypothesis `PlanarGehringPartition`; the same bounds with no further hypothesis, above the partition `𝓡` of `planarRHPartition_holds`, are [`exists_lintegral_sum_subcube_solenoidal_sq_le_rh`](PercolationClusterHomogenization/Proofs/Cluster/PlanarRHWeakConv.lean) and [`exists_lintegral_planarMuRestrictFieldError_le_rh`](PercolationClusterHomogenization/Proofs/Cluster/PlanarRHRestrictQuad.lean), on which `planarWeakConvergence_holds` rests). |
| [`Rigidity.Proofs.Cluster.exists_measure_not_planarCapGood_le`](PercolationClusterHomogenization/Proofs/Cluster/PlanarSwitchLocProb.lean), [`exists_lintegral_sq_sub_switchLoc_le`](PercolationClusterHomogenization/Proofs/Cluster/PlanarSwitchLocProb.lean), [`exists_variance_planarMuGradAvg_origin_le`](PercolationClusterHomogenization/Proofs/Cluster/PlanarWeakConvOrigin.lean) | AD Proposition 4.9 and Lemma 5.7, display (5.31), `d = 2`: the planar partition is determined by the edges of a neighbourhood at the cap `k`, off an event of probability at most `C (2 · 3^{n−k} + 29)² exp(−c 3^k)`; for `n ≥ 120` and `k = ⌊n/12⌋` the pairing and its local version differ in mean square by at most `C G² \|q\|₁² 3^{−n/4}`; the variance of the spatial average at the origin is at most `C \|q\|² (τ_n + 3^{−n/4})` (the last from `PlanarGehringPartition`; with no further hypothesis in [`exists_variance_planarMuGradAvg_origin_le_rh`](PercolationClusterHomogenization/Proofs/Cluster/PlanarRHWeakConv.lean), on which `planarWeakConvergence_holds` rests). |
| [`Rigidity.Percolation.exists_lintegral_planarMuDefect_le_tau`](PercolationClusterHomogenization/Proofs/Percolation/PlanarDefectTauCube.lean), [`exists_lintegral_planarNuDefect_le_tau`](PercolationClusterHomogenization/Proofs/Percolation/PlanarNuDefectTauCube.lean) | AD Lemma 5.4, display (5.10), `d = 2`, on every triadic cube `U`: `E[1{𝒫, U resolved} D_n(U, q)] ≤ \|U\| C \|q\|² (∑_{k=n}^{m−1} τ_k + 3^{−n/4})` for `μ` and for `ν`. |
| [`planarWeakConvergence_holds`](PercolationClusterHomogenization/Proofs/Cluster/PlanarRHWeakConv.lean), [`planarMuLimit_eq`](PercolationClusterHomogenization/Proofs/Cluster/PlanarRHWeakConv.lean) | AD Lemma 5.7, display (5.25), for every triadic cube, and AD Proposition 5.2, qualitative part, `d = 2`, `p > 𝔭_c(2)`: `lim E[−μ(□_m, q)] = (1/2) q · ā⁻¹ q`. |

The theorems of the table and the earlier theorems from `PlanarGehringPartition` depend only on axioms among
`propext`, `Classical.choice` and `Quot.sound`; forty reports (thirty-eight theorems and two definitions)
are in [`Audit/Axioms.lean`](Audit/Axioms.lean).

Departures from Armstrong and Dario:

- **The partition `𝓡`.** The good cubes ask the reverse Hölder inequality for all sets of the triple
  of each child closed under the open edges and all functions harmonic on them, not only for
  `𝒞_max(3□)` with the numerator `𝒞_*(□)` as in Definition 3.7. A cube of positive scale is good when
  the inequality holds on each of its nine children, with the energy of the closed set on the child as
  numerator; no well-connectedness is asked, and the cubes of scale zero are good. The family stays local, so that
  Propositions 2.1 and 2.4 apply to it; its failure probability is bounded through the planar
  partition, as AD bound (3.12) through the minimal scale of `𝒫`, with polynomial rates in place of
  the stretched exponentials of the tails of `𝓡`.
- **Moment exponent.** The Meyers estimate is restated with `ε` and `t` chosen before the moment
  bound `K`, the order that the minimal scale `𝓜_t(𝓡)` requires. The Lean uses
  `t = (2+ε)(1+ε)(d+1)/ε`, given by the Hölder inequality; the exponent printed at AD18.tex:1657-1663
  has a harmless factor-2 slip.
- **Lemma 5.5, Step 3.** The Hölder inequality is applied inside each cell, as in the section on the
  Meyers estimate; the cells are the triadic squares of scale `⌊n/2⌋ − 1` of the inner square, so that the
  triples and their lattice neighbourhoods lie inside the subcube, the weight is `W_t = 3 planarReach`, and
  `W = 3 √A₂ 3^k` on `U`. Off the good event the Cauchy–Schwarz inequality is used with a measurable
  majorant built from the moments of the reach; the decay is `C 3^{−Bk}`.
- **Proposition 2.4.** The concentration of the reach is proved for the planar partition through the
  coarsely good cubes (the subcubes five scales down are good; the failure of a cube is determined by
  its threefold enlargement and each subcube is ninefold local), whose stopping size dominates the reach.
- **Lemma 5.7, display (5.31).** The cap is at `k = n/12` (AD: `⌈n/2⌉`), with deterministic window bounds on
  the capped event in place of moments; the local version is the clamp to `[−M, M]` of the value at a
  configuration of the capped event with the same open edges in the neighbourhood, and `Ψ` is obtained by
  polarization of the matrix `planarMuGen` with the fields restricted to the interior (AD use `μ_loc`
  pairs on the interior). This route needs `n ≥ 120`; `n < 120` is covered by the deterministic bound, and
  every cube by translation on the local good events.

## The rate of Proposition 5.2 and Lemmas 5.3, 5.10 and 5.11 (Step 2) in dimension two

For `𝔭_c(2) < p < 1` and with no hypothesis, the rate of convergence of the expectations in
Proposition 5.2 (display (5.4)), Lemma 5.10 (display (5.42)), Step 2 of the proof of Lemma 5.11 and a
deterministic pointwise form of Lemma 5.3 are proved, in
[`PercolationClusterHomogenization/Proofs/Cluster/`](PercolationClusterHomogenization/Proofs/Cluster/). The decay of `D_n` of Lemma 5.9 holds
without the hypothesis `h59` (`exists_planarOmegaD_decay_holds`, from Lemmas 5.5 and 5.7 of the previous
section), `τ_n` and the finite-volume matrices `ā_{□_n}⁻¹` converge to `ā⁻¹` geometrically, and then
`|E[−μ(□_n, q)] − (1/2) q · ā⁻¹ q| + |E[ν(□_n, ξ)] − (1/2) ξ · ā ξ| ≤ C (|ξ|² + |q|²) 3^{−nα}` for
some `α ∈ (0, 1/4]`. The quantity `ρ = sup_q |q|⁻² ω₊` has a measurable majorant of expectation at
most `C 3^{−nα}`, its truncated stationary version has expectation at most `C (1 + C₁) 3^{−nα}`, and
sums of truncated versions over the subcubes of a cube of scale `n + 3 + j` satisfy the Chernoff
bound of Step 2. Proposition 5.2 in the `O_s` form, Steps 1 and 3 of Lemma 5.11 and
Proposition 5.13 (`p.boundN`) are not proved in this section: Step 1 of Lemma 5.11 needs a stretched
exponential tail of the minimal scale (the averages of the sizes of the cells over a cube, AD18.tex:1958
through Proposition 2.4), whereas the concentration of the partition proved here
(`planarReachConcentration_holds`, `planarRHPartition_holds`) has the polynomial tail `C 3^{−Bk}`. They are
proved in [Propositions 5.2 and 5.13, Lemma 5.11 and the minimal scales in dimension two](#propositions-52-and-513-lemma-511-and-the-minimal-scales-in-dimension-two).

| Lean declaration | Statement |
| --- | --- |
| [`Rigidity.Proofs.Cluster.exists_planarOmegaD_decay_holds`](PercolationClusterHomogenization/Proofs/Cluster/PlanarConvergenceRate.lean), [`exists_planarOmegaD_le_geometric`](PercolationClusterHomogenization/Proofs/Cluster/PlanarConvergenceRate.lean), [`exists_planarTau_le_geometric`](PercolationClusterHomogenization/Proofs/Cluster/PlanarConvergenceRate.lean) | AD Lemma 5.9 with no hypothesis, and the geometric decay `D_n, τ_n ≤ K l^n` for `n ≥ N`, `l < 1`. |
| [`planarAhomInvLimit_eq_inv`](PercolationClusterHomogenization/Proofs/Cluster/PlanarConvergenceRate.lean), [`exists_abs_planarAhom_inv_sub_planarAhomInvFinite_le`](PercolationClusterHomogenization/Proofs/Cluster/PlanarConvergenceRate.lean) | AD Lemma 5.10, Step 4, `d = 2`: the limit of the finite-volume matrices is `ā⁻¹`, and `\|(ā⁻¹)_{ij} − (ā_{□_n}⁻¹)_{ij}\| ≤ K l^n` for `n ≥ N`. |
| [`planar_convexp`](PercolationClusterHomogenization/Proofs/Cluster/PlanarConvergenceRate.lean) | AD Proposition 5.2, display (5.4), `d = 2`: there are `α ∈ (0, 1/4]` and `C` with `\|E[−μ(□_n, q)] − (1/2) q · ā⁻¹ q\| + \|E[ν(□_n, ξ)] − (1/2) ξ · ā ξ\| ≤ C (\|ξ\|² + \|q\|²) 3^{−nα}` for all `n`, `ξ`, `q`. |
| [`planar_omegadecayrate`](PercolationClusterHomogenization/Proofs/Cluster/PlanarOmegaSupRate.lean) | AD Lemma 5.10, display (5.42), `d = 2`: for each `n` there is a measurable `M`, at least `ρ(□_n) = sup_q \|q\|⁻² ω₊(□_n, q)` almost surely, with `E[M] ≤ C 3^{−nα}`. |
| [`exists_integral_min_planarRhoStat_le`](PercolationClusterHomogenization/Proofs/Cluster/PlanarSIStepTwo.lean) | AD Lemma 5.11, Step 2: the truncated stationary version `ρ_stat` of `ρ` on a cube `V` satisfies `E[min(ρ_stat, C₁)] ≤ C (1 + C₁) 3^{−nα}`. |
| [`measureReal_sum_ge_le_of_bounded`](PercolationClusterHomogenization/Proofs/Cluster/BoundedChernoff.lean), [`planar_SIupgrade_step2`](PercolationClusterHomogenization/Proofs/Cluster/PlanarSIStepTwo.lean) | the Chernoff bound of Step 2 (variables in `[0, A]` with expectations at most `ε`, each independent of the sum of any set of the others not containing it: `P[∑ ≥ \|s\| t] ≤ exp(−\|s\|(t − (e − 1)ε)/A)`), and AD Lemma 5.11, Step 2, the display at AD18.tex:3944-3947: the sum of `min(ρ_stat, C₁)` over the 729 groups of subcubes of scale `n` of a cube of scale `n + 3 + j`, `9^j` per group, exceeds `729 · 9^j t` with probability at most `729 exp(−9^j (t − (e − 1) C (1 + C₁) 3^{−nα})/C₁)`. |
| [`abs_quadratic_sub_half_le`](PercolationClusterHomogenization/Proofs/Cluster/PlanarMinimalSet.lean), [`planar_minimalset`](PercolationClusterHomogenization/Proofs/Cluster/PlanarMinimalSet.lean) | AD Lemma 5.3, `d = 2`, in a deterministic pointwise form: on the partition event for a resolved cube `U`, `\|μ(U, q) + (1/2) q · ā⁻¹ q\| ≤ (4 Y S + √(8 (Λ + 1)(ρ + Y S))) \|q\|²` and the corresponding bound for `ν(U, ā⁻¹ q) − (1/2) q · ā⁻¹ q`, with `Y` the random error of the comparison of Corollary 4.6, `Λ` the bound of `−μ`, `ρ` of Lemma 5.10 and `S` an `ℓ¹` operator bound of `ā⁻¹` (`‖ā⁻¹ v‖₁ ≤ S ‖v‖₁`); the statement assumes `Y(U) < ∞`, which holds almost surely since `E[Y] < ∞`. |

The twelve declarations of the table have axiom reports in
[`Audit/Axioms.lean`](Audit/Axioms.lean), and depend only on axioms among `propext`,
`Classical.choice` and `Quot.sound`.

Departures from Armstrong and Dario, which are choices of the formalization:

- **Display (5.4).** The `μ` part follows from the rate of `ā_{□_n}⁻¹` (Lemma 5.10, Step 4, display (5.24)); the `ν` part is obtained by
  summing the increments bounded by `τ_k` through (5.9), with `α ≤ 1/4`. AD derive (5.4) from (5.5) and Lemma 5.3.
- **Zero off the event.** `μ` and `ν` are set to `0` off the partition event and for unresolved cubes
  (AD set `u = 0` there); `ω` is then `−q · ā⁻¹ q`, so that `ω₊` and `ρ` are `0`.
- **A measurable majorant for `ρ`.** The supremum over the uncountably many `q` is not shown measurable;
  Lemma 5.10 is stated through a measurable majorant `M`.
- **The random error of Corollary 4.6.** The error `Y` of the comparison, of expectation at most `C 3^{−n/2}`, is kept random
  in Step 4 of Lemma 5.10 and in `planar_minimalset`.
- **Independence in Lemma 5.11.** Each local quantity is independent of the sums of the others only
  over pairwise disjoint local regions (of side `14 · 3^n`). The subcubes are therefore grouped by their
  position modulo `27`, and a union bound over the `729` groups replaces the single product of Step 2.
- **Lemma 5.3.** A gradient step replaces the minimizer `q₀` (so no `k(□)` is needed), and the random factor
  `√(Λ(U) + 1)` multiplies `ρ^{1/2}`; the statement is deterministic and pointwise, with the errors named.

Misprints in the source whose meaning is clear: AD18.tex:2232 (`|q|²` appears twice); :3929 (`t := 1/K` with
`K` undefined, `t = 1/C`); :3975 and :4003-4029 (`μ − (1/2) q · ā⁻¹ q` for `μ + (1/2) q · ā⁻¹ q`); :4003, :4012-4016,
:4018-4025 and :4029 (`exp(−C⁻¹ 3^{−αm})` for `exp(−C⁻¹ 3^{αm})`); :4195 (`(1/2) p · ā p + ν` for `(1/2) p · ā p − ν`).

## Propositions 5.2 and 5.13, Lemma 5.11 and the minimal scales in dimension two

For `𝔭_c(2) < p < 1` and with no other hypothesis, the stretched exponential form of the convergence of
the subadditive quantities (Proposition 5.2, displays (5.2) and (5.3)), Lemma 5.11, the random scale of
Proposition 5.13 and the minimal scales of Proposition 2.4 are proved, in
[`PercolationClusterHomogenization/Proofs/Cluster/`](PercolationClusterHomogenization/Proofs/Cluster/). The bounds are stated with `IsOsBond`, the
stretched exponential moment (`X ≤ O_r(θ)`) of the source, and are stable statements that the later results of
the dimension-two chain take as hypotheses
([`PlanarScaleStatements.lean`](PercolationClusterHomogenization/Proofs/Cluster/PlanarScaleStatements.lean)).

| Lean declaration | Statement |
| --- | --- |
| [`Rigidity.Proofs.Cluster.exists_planar_minimalScale`](PercolationClusterHomogenization/Proofs/Cluster/PlanarMinimalScales.lean) | AD Proposition 2.4 for a family of cubes with the local measurability (2.1) and the failure bound (2.2): for every `τ` and `α > 0` a minimal scale `M ≤ O_r(θ)` such that, whenever `M ≤ 3^m`, the `τ`-th moment of the sizes on `□_m` is at most `K \|□_m\|` and every size is at most `3^{α m}`. |
| [`Rigidity.Proofs.Cluster.planarMinimalScales_holds`](PercolationClusterHomogenization/Proofs/Cluster/PlanarMinimalScales.lean) | the statement `PlanarMinimalScales p` ([`PlanarScaleStatements.lean`](PercolationClusterHomogenization/Proofs/Cluster/PlanarScaleStatements.lean)): the partition `𝓡` of Definition 3.7 (maximal stopping cubes of the local family `planarRHGood`), with, for all `t, α > 0`, a minimal scale `M ≤ O_r(θ)` above which on `□_m` the `t`-th moments of the sizes of the cells of `𝓡`, of the planar partition cubes and of `planarReach` are at most `K \|□_m\|` and these sizes are at most `3^{α m}`. |
| [`planarMinimalScales_partition_holds`](PercolationClusterHomogenization/Proofs/Cluster/PlanarScaleForms.lean), [`planarMesoscopicConvergence_holds`](PercolationClusterHomogenization/Proofs/Cluster/PlanarScaleForms.lean) | the two statements `Rigidity.Dirichlet.PlanarMinimalScales` and `Rigidity.Dirichlet.PlanarMesoscopicConvergence`, in the form of the inputs of the proof of Theorem 1 in dimension two: both bounds of (2.13) for the planar partition (`t ≥ 1`), and Proposition 5.13 on the triadic subcubes of `□_m` of scale `⌈m/8⌉`. |
| [`exists_measure_not_planarReachLe_le`](PercolationClusterHomogenization/Proofs/Cluster/PlanarReachEvent.lean), [`planarRho_le_avg_of_planarReachLe`](PercolationClusterHomogenization/Proofs/Cluster/PlanarReachErrors.lean), [`planarComparisonError_le_of_planarReachLe`](PercolationClusterHomogenization/Proofs/Cluster/PlanarReachErrors.lean), [`sum_subcubesAt_eq_sum_sum`](PercolationClusterHomogenization/Proofs/Cluster/PlanarSubcubeIndex.lean) | the event that the reach is at most `3^ℓ` on a cube and the deterministic bounds on it: `-μ`, the error of the comparison of Corollary 4.6, the subadditivity errors and the subadditivity (5.56) of `ρ`; the subcubes of `□_{n+3+j}` are the cubes `⟨n, a + 27 b⟩`. |
| [`exists_planarRho_tail`](PercolationClusterHomogenization/Proofs/Cluster/PlanarSIUpgrade.lean) | AD Lemma 5.11, Steps 1 to 3: the stretched exponential tail of `ρ(□_{n+3+j})` at an explicit threshold, together with the event that the reach is at most `3^ℓ`. |
| [`exists_planarSubaddGood_tail`](PercolationClusterHomogenization/Proofs/Cluster/PlanarSubaddTail.lean), [`exists_planarSubaddGood_tail_cube`](PercolationClusterHomogenization/Proofs/Cluster/PlanarBoundN.lean) | AD Proposition 5.2 as a tail bound: `\|μ(V, q) + (1/2) q · ā⁻¹ q\| ≤ K \|q\|² 3^{−β scale V}` and `\|ν(V, ξ) − (1/2) ξ · ā ξ\| ≤ K \|ξ\|² 3^{−β scale V}` on the partition event with `V` resolved, off an event of probability at most `K' exp(−c 3^{m s})`, for `□_m` and then for every triadic cube and every translate. |
| [`planar_subadd_os`](PercolationClusterHomogenization/Proofs/Cluster/PlanarSubaddOsMain.lean) | AD Proposition 5.2, displays (5.2) and (5.3), `d = 2`: there are `r, α, C > 0` such that, for every triadic cube `V`, the random error `X(V)` of `μ(V, ·) + (1/2) q · ā⁻¹ q` and `ν(V, ·) − (1/2) ξ · ā ξ` (with `μ = ν = 0` off the event that the partition exists and resolves `V`) is measurable with `X(V) ≤ O_r(C 3^{−α scale V})`, `\|μ-error(q)\| ≤ X \|q\|²` and `\|ν-error(ξ)\| ≤ X \|ξ\|²`. |
| [`planar_SIupgrade_os`](PercolationClusterHomogenization/Proofs/Cluster/PlanarSIUpgradeOs.lean) | AD Lemma 5.11, `d = 2`: `sup_q \|q\|⁻² \|ω(V, q)\| ≤ O_r(C 3^{−α scale V})`, with a measurable majorant, for every triadic cube `V`. |
| [`planar_muupbound_os`](PercolationClusterHomogenization/Proofs/Cluster/PlanarSIUpgradeOs.lean) | AD (4.17), `d = 2`, with the rate `size^{−α}` in place of `size^{−1}`: `−μ(V, q) ≤ (K + Z(V)) \|q\|²` with `Z(V) ≤ O_r(C 3^{−α scale V})`. |
| [`planarBoundN_holds`](PercolationClusterHomogenization/Proofs/Cluster/PlanarBoundN.lean), [`exists_planarBoundN_general`](PercolationClusterHomogenization/Proofs/Cluster/PlanarBoundN.lean) | AD Proposition 5.13, `d = 2` (the statement `PlanarBoundN p`): a random scale `N ≤ O_r(θ)` such that, whenever `N ≤ 3^m` and `n = ⌈m/4⌉`, on the triadic cubes `V` of scale `n` in `□_m`, and on `□_n` in the configuration translated by `−z` for every `z ∈ □_m`, the partition event holds, the cube is resolved, and `\|μ + (1/2) q · ā⁻¹ q\| ≤ C \|q\|² 3^{−mα}`, `\|ν − (1/2) ξ · ā ξ\| ≤ C \|ξ\|² 3^{−mα}`; the second theorem allows any `n(m)` with `n(m) ≤ m ≤ L n(m)`. |
| [`osBound_indicator`](PercolationClusterHomogenization/Proofs/Cluster/OsTailCalculus.lean), [`OsBound.add`](PercolationClusterHomogenization/Proofs/Cluster/OsTailCalculus.lean), [`OsBound.mul`](PercolationClusterHomogenization/Proofs/Cluster/OsTailCalculus.lean), [`isOsBond_of_osBound`](PercolationClusterHomogenization/Proofs/Cluster/OsTailCalculus.lean) | the calculus of the stretched exponential bounds used above, in the tail form: indicators, sums, products (AD (1.9)) and the passage to `IsOsBond`. |

The twenty-three reports of the declarations of this section and of the `O_s` calculus are in
[`Audit/Axioms.lean`](Audit/Axioms.lean).

Departures from Armstrong and Dario:

- **Lemma 5.11, Step 1.** The bad event is that the reach exceeds `3^ℓ` somewhere on `□_m`, of probability
  at most `9^m · 2 exp(−3^ℓ/θ)`, with the constant `C₁ = C 81^ℓ` growing with `ℓ` and `3^ℓ ≈ 3^{nα/24}`. AD obtain a
  fixed constant `C₁` through the minimal scales ((4.17)).
- **Lemma 5.11, Step 3.** On that event the errors of the subadditivity (5.56) are bounded deterministically,
  by `C (ℓ + 1) 531441^ℓ 3^{−n/2}`, in place of an `O_s(C 3^{−k/4})` bound.
- **Proposition 5.2.** It is proved first as a tail bound and transported from `□_m` to every triadic cube and
  every translate; the `O_s` form follows from the bound `X ≤ 12 K 3^{−βm} + c (1 + M⁴) 1_{bad}`, with `M` the
  largest size of a partition cube meeting `V` and the tail calculus at the exponent `r = 1/5`. Lemma 5.11 in the
  `O_s` form is derived from Proposition 5.2, whereas AD derive Proposition 5.2 from Lemma 5.11 and Lemma 5.3.
- **Proposition 5.13.** The translates `z + □_n` are taken for every `z ∈ □_m` (AD take `z ∈ 3^k ℤ²` with
  `k = ⌈m/8⌉`), as `□_n` in the translated configuration, together with the triadic subcubes of scale `n` for the
  partition of `ω`; the scale is `N = 3 sup{3^m : the bound fails at m}`, controlled through the exponential
  moment of the exceptional scale of Lemma 2.3; and the scales are `n = ⌊m/2⌋` in Lemma 5.11 (AD take `⌈m/2⌉`).
- **Signs in Proposition 5.13.** The statement uses the signs of Proposition 5.2, `μ + (1/2) q · ā⁻¹ q` and
  `ν − (1/2) ξ · ā ξ`.

## The Dirichlet problem and the excess-decay iteration

The proof of Theorem 2 of AD compares a solution on the cluster with the solution of the homogenized
Dirichlet problem on a cube (AD, §6) and iterates this comparison over the scales to obtain the
large-scale regularity (AD, §7). The deterministic steps of both are proved, for every `d`: the
comparison of the energies and the error chain of AD, Proposition 6.1, with the inputs on the
cluster (the subadditive quantities `μ` and `ν` in every dimension and the convergence rates of
AD, §5) as hypotheses; and the iteration of AD, Lemma 7.2, with its excess-decay and
harmonic-approximation hypotheses, the excess decay being proved for the harmonic functions of
`ℤᵈ` and of the plane.

| Lean declaration | Statement |
| --- | --- |
| [`Rigidity.Dirichlet.innerEdgeEnergy_dirichletSolution_div_le_of_coarse`](PercolationClusterHomogenization/Proofs/Dirichlet/LemmaSixTwoCoarse.lean) | AD Lemma 6.2 on the lattice: the normalized homogenized energy of the solution `u_hom` of the discrete `ā`-Dirichlet problem on a cube `Q` of side `L`, with the boundary interpolation `w̃` of the coarsened function as datum, is at most the energy of `u` in `Q` plus the errors of the `μ` test and `C((r + N)/L)^{1−2/s}` times the bound of Lemma 6.4 (iii). |
| [`Rigidity.Dirichlet.patch_cubeCutoff_of_not_mem`](PercolationClusterHomogenization/Proofs/Dirichlet/CutoffRegions.lean) | AD Lemma 6.3 (i) on the lattice: off the cube the patched function is the outer function. |
| [`Rigidity.Dirichlet.innerEdgeEnergy_patch_div_le_of_coarse`](PercolationClusterHomogenization/Proofs/Dirichlet/LemmaSixThreeCoarse.lean) | AD Lemma 6.3 (ii) on the lattice: the energy on the cluster of the patch `ũ` of the `ν`-maximizers and of `u_hom` is at most the homogenized energy of `u_hom` plus the boundary-layer and patching errors. |
| [`Rigidity.Dirichlet.exists_sum_sq_patch_sub_div_le_of_coarse`](PercolationClusterHomogenization/Proofs/Dirichlet/LemmaSixThreeCoarse.lean) | AD Lemma 6.3 (iii) on the lattice: `L^{−d} Σ (ũ − u_hom)²` is at most the `L²` distances of the maximizers to their affine functions plus `C N⁴ r^{−2}` times the bound of Lemma 6.4 (iii). |
| [`Rigidity.Dirichlet.sum_abs_grad_boundaryInterpolation_rpow_div_le`](PercolationClusterHomogenization/Proofs/Dirichlet/Interpolation.lean) | AD Lemma 6.4 (iii) on the lattice: for `1 ≤ s < p`, the normalized `Lˢ` norm of `∇w̃` is at most the moments of the partition sizes times `(V⁻¹ Σ_{C_*} \|∇u 1_{𝐚≠0}\|^p)^{s/p}`. |
| [`Rigidity.Dirichlet.sum_sq_sub_le_of_inner_energy_chain`](PercolationClusterHomogenization/Proofs/Dirichlet/PropSixOne.lean) | AD Proposition 6.1 on the lattice, from the energy comparisons: if `u` is harmonic in `Q`, `ũ = u` off the interior of `Q`, `E_hom(u_hom) ≤ E(u) + δ₁` and `E(ũ) ≤ E_hom(u_hom) + δ₂`, then `Σ (u − u_hom)² ≤ 2P(δ₁ + δ₂)/λ + 2δ₃`, with `P` a Poincaré constant for `ũ − u` and `δ₃` a bound for `Σ (ũ − u_hom)²`. |
| [`Rigidity.Dirichlet.sum_energy_cubeLayer_div_le`](PercolationClusterHomogenization/Proofs/Dirichlet/LayerEnergyBound.lean) | the energy of the discrete homogenized solution in the boundary layer of width `ℓ + 1` of a cube of side `N` is at most twice that of its datum plus `C((ℓ + 1)/N)^γ (N^{−d} Σ \|∇f\|^p)^{2/p}`, for `p > 2` and small `γ > 0`. |
| [`Rigidity.Proofs.Regularity.armstrongDario_lemma_7_2`](PercolationClusterHomogenization/Proofs/Regularity/KIterationGeneral.lean) | AD Lemma 7.2 for every `k`, for abstract seminorms with the excess-decay hypothesis: `D_k(r) ≤ C(r/R)^{k+1} D_k(R) + C r^{1−α}(D_0(R)/R + E/r)` for `r ∈ [X ∨ C, R/2]`. |
| [`Rigidity.Proofs.Regularity.armstrongDario_lemma_7_2_latticeNewtonHarmonic`](PercolationClusterHomogenization/Proofs/Regularity/LatticeNewtonKIteration.lean) | AD Lemma 7.2 on balls of `ℤᵈ` for every degree, with lattice harmonic approximants and globally harmonic centered Newton polynomials. The normalized excess decay of the approximants is proved in `LatticeNewtonBallExcess.lean`. |
| [`Rigidity.Proofs.Regularity.armstrongDario_lemma_7_2_zero`](PercolationClusterHomogenization/Proofs/Regularity/KIteration.lean) | AD Lemma 7.2 for `k = 0`: `D_0(r) ≤ C(r/R) D_0(R) + C r^{1−α}(D_0(R)/R + E/r)`. |
| [`Rigidity.Proofs.Regularity.armstrongDario_lemma_7_2_one`](PercolationClusterHomogenization/Proofs/Regularity/KIteration.lean) | AD Lemma 7.2 for `k = 1`, with the quadratic polynomials: `D_1(r) ≤ C(r/R)² D_1(R) + C r^{1−α}(D_0(R)/R + E/r)`. |
| [`Rigidity.Proofs.Regularity.harmonicRegularity_latticeHarmonicClass`](PercolationClusterHomogenization/Proofs/Regularity/LatticeHarmonicExcess.lean) | the excess decay of order one of the harmonic functions on the balls of `ℤᵈ`, above a fixed radius. |
| [`Rigidity.Proofs.Regularity.harmonicRegularity_planarHarmonicClass`](PercolationClusterHomogenization/Proofs/Regularity/PlanarHarmonicRegularity.lean) | the excess decay of order one of the harmonic functions on the discs of `ℝ²`, in the normalized `L²` norms, with the constant `1024`. |
| [`Rigidity.Proofs.Regularity.armstrongDario_lemma_7_2_zero_latticeHarmonic`](PercolationClusterHomogenization/Proofs/Regularity/LatticeHarmonicExcess.lean) | AD Lemma 7.2 for `k = 0` with the harmonic functions on the balls of `ℤᵈ`, from the harmonic-approximation hypothesis alone. |
| [`Rigidity.Proofs.Regularity.armstrongDario_lemma_7_2_one_latticeHarmonic`](PercolationClusterHomogenization/Proofs/Regularity/LatticeHarmonicExcessTwo.lean) | AD Lemma 7.2 for `k = 1` with the harmonic functions and the harmonic quadratic functions on the balls of `ℤᵈ`, from the harmonic-approximation hypothesis alone. |
| [`Rigidity.Proofs.Regularity.armstrongDario_lemma_7_2_zero_planar`](PercolationClusterHomogenization/Proofs/Regularity/PlanarHarmonicRegularity.lean) | AD Lemma 7.2 for `k = 0` in the plane, in the normalized `L²` norms of Lebesgue measure with the harmonic functions on discs, from the harmonic-approximation hypothesis alone. |
| [`Rigidity.Proofs.Regularity.armstrongDario_lemma_7_2_one_planar`](PercolationClusterHomogenization/Proofs/Regularity/PlanarHarmonicRegularityTwo.lean) | AD Lemma 7.2 for `k = 1` in the plane, from the harmonic-approximation hypothesis alone. |
| [`Rigidity.Proofs.Regularity.armstrongDario_lemma_7_3_zero_planar`](PercolationClusterHomogenization/Proofs/Regularity/PlanarMesoscopicRegularity.lean) | the iteration of AD Lemma 7.3 for `k = 0` in the plane, from the harmonic-approximation hypothesis. |
| [`Rigidity.Proofs.Regularity.armstrongDario_lemma_7_3_one_planar`](PercolationClusterHomogenization/Proofs/Regularity/PlanarMesoscopicRegularity.lean) | the same for `k = 1`. |
| [`Rigidity.Proofs.Regularity.armstrongDario_orderZero_origin_planar`](PercolationClusterHomogenization/Proofs/Regularity/PlanarMesoscopicRegularity.lean) | order-zero regularity at the origin in the plane: one constant `φ` with `‖u − φ‖_{L̲²(B_r)} ≤ C(r/R)B` for `r ∈ [X ∨ C, R/2]`, under the harmonic-approximation hypothesis. |

The nineteen theorems depend on exactly `propext`, `Classical.choice` and `Quot.sound`. The modules
are in [`PercolationClusterHomogenization/Proofs/Dirichlet/`](PercolationClusterHomogenization/Proofs/Dirichlet/) and
[`PercolationClusterHomogenization/Proofs/Regularity/`](PercolationClusterHomogenization/Proofs/Regularity/).

1. **The discrete Dirichlet problem** (`BoundaryData.lean`, `BoundaryLayer.lean`, `Hardy*.lean`,
   `WeightedEnergy.lean`, `LayerEnergy*.lean`). Existence and uniqueness, the Dirichlet principle,
   the energy identity and the maximum principle on lattice cubes, and the energy of the
   homogenized solution in a boundary layer through a Hardy-weighted energy estimate.
2. **Lemma 6.2** (`LemmaSixTwo*.lean`, `TrialEnergy*.lean`, `MuTest.lean`, `Mesoscopic*.lean`,
   `CubeTiling.lean`, `CubeStokes.lean`). The coarsened function, cut off near the boundary and
   averaged over the translates of a mesoscopic cube, is a trial function for the homogenized
   energy, compared with the energy of `u` through the `μ` test.
3. **Lemma 6.3** (`LemmaSixThree*.lean`, `Patching*.lean`, `Tile*.lean`, `AffinePatch.lean`,
   `InteriorH2.lean`, `SecondDifferences.lean`, `BoundaryCaccioppoli.lean`). The `ν`-maximizers on
   the tiles are patched along the affine approximations of `u_hom`, with the interior second
   differences of `u_hom` and the boundary-layer energy.
4. **Lemma 6.4 and Proposition 6.1** (`Interpolation.lean`, `EnergyComparison.lean`,
   `DirichletError.lean`, `PropSixOne.lean`). The boundary interpolation of the coarsened function is
   bounded by Lemmas 3.2 and 3.3, and the two energy comparisons give the `L²` error by the
   Pythagorean identity for harmonic functions.
5. **The iteration** (`BallExcess.lean`, `KIteration*.lean`, `SinglePolynomial.lean`). Lemma 7.2 is
   proved for abstract seminorms with a reverse monotonicity, Poincaré and excess-decay hypotheses,
   for every `k`, and for `k = 0, 1` in cluster, lattice and continuum instances.
6. **Excess decay** (`LatticeHarmonic*.lean`, `MixedDifferenceSobolev.lean`, `DiscreteTaylor.lean`,
   `PlanarHarmonic*.lean`). For harmonic functions on the balls of `ℤᵈ` by discrete Taylor
   expansions and Sobolev bounds of mixed differences; in the plane from the harmonic functions as
   real parts of holomorphic functions, the Borel–Carathéodory and Cauchy estimates and the
   mean-value property.

Departures from Armstrong and Dario:

- **The homogenized problem is discrete.** `u_hom` is the solution of the discrete Dirichlet problem
  for the constant conductance `ā` on the lattice cube, with the boundary interpolation `w̃` of the
  coarsened function as datum; AD use the continuum problem on the cube with a mollified datum.
  Lemma 6.4 (i) and (ii) are therefore not needed and (iv) is not used; Lemma 6.2 averages over all
  translates of the mesoscopic cube, and the energies are those of the edges inside `Q`.
- **No Meyers estimate for `u_hom`.** AD bound the boundary-layer energy of `u_hom` by the Meyers and
  `H²` estimates of AD, Proposition 6.5 (from Giusti); the Lean proof uses the interior second
  differences and a Hardy-weighted energy estimate on the lattice.
- **Lemma 6.3, Step 1.** Testing `v_y` in `μ(y + □_n, q)` gives a lower bound for the energy of
  `v_y`; the upper bound needed is obtained from the first variation of `ν` at its maximizer `v_y`,
  `E(v_y) = ⟨p, 𝐚∇v_y⟩`, so that `ν = E(v_y)/(2\|cl\|)` (`energy_le_of_nu_maximizer`).
- **Inputs on the cluster.** The `μ` test, the `ν`-maximizers and their Poincaré bounds, the
  convergence rates of AD, §5, and the Poincaré inequality for `ũ − u` enter as hypotheses.
- **Lemma 7.2.** The lattice proof gives excess decay in every degree using the centered Newton
  interpolant. The planar continuum estimates cover degrees through two. Both applications use
  the harmonic-approximation hypothesis stated in the abstract iteration.

## Theorem 1 of Armstrong and Dario in dimension two

Theorem 1 of Armstrong and Dario (the homogenization error for the Dirichlet problem on the cluster of a cube)
is proved in `d = 2` for every `𝔭_c(2) < p < 1` and every exponent `p' > 2`, with no further hypothesis
([`Rigidity.Dirichlet.planarHomogenizationError_holds`](PercolationClusterHomogenization/Proofs/Dirichlet/PlanarTheoremOneHolds.lean)),
in the form `PlanarHomogenizationError p p'`
([`PlanarStatements.lean`](PercolationClusterHomogenization/Proofs/Dirichlet/PlanarStatements.lean)): `ā = σ I` with `σ > 0`, and there
are `s, α, C > 0` and a measurable random scale `X ≤ O_s(C)` such that, whenever `X ≤ 3^m`, the partition event
holds, the cube `□_m` is resolved and, for every `u` harmonic on the cluster `𝒞_*(□_m)` off the boundary of the
cube, there is a discrete harmonic function `u_hom` on the lattice cube (for the constant conductance `1`) that
equals `u` on `𝒞_*(□_m)` off the interior of the cube, with
`|□_m|⁻¹ Σ_{edges of □_m} |∇u_hom|² ≤ C M²` and
`3^{−m} (|□_m|⁻¹ Σ_{𝒞_*(□_m)} (u − u_hom)²)^{1/2} ≤ C 3^{−mα} M`,
where `M = (|□_m|⁻¹ Σ_{𝒞_*(□_m)} |∇u 1_{𝐚≠0}|^{p'})^{1/p'}`. The rate is `α' = c₀/32` with
`c₀ = min(8α, 1/2, 4(1 − 2/t), 4γ)`, `t = (2 + p')/2` and `γ = min(1/16, (t − 2)/(2t))`, where `α` is the exponent of
the convergence of `μ` and `ν`.

The proof is the chain of Section 6, with the two inputs of the source in Section 5 and Section 2 supplied by
theorems:

* the convergence of `μ` and `ν` on the mesoscopic cubes, Definition 5.12, Proposition 5.13 and (6.4)–(6.5)
  (`planarMesoscopicConvergence_holds`, from
  [Propositions 5.2 and 5.13, Lemma 5.11 and the minimal scales in dimension two](#propositions-52-and-513-lemma-511-and-the-minimal-scales-in-dimension-two));
* the minimal scales of the planar partition, both bounds of (2.13) (`planarMinimalScales_partition_holds`, from
  the same section).

| Lean declaration | Statement |
| --- | --- |
| [`Rigidity.Dirichlet.planarHomogenizationError_of_inputs`](PercolationClusterHomogenization/Proofs/Dirichlet/PlanarTheoremOne.lean), [`planarHomogenizationError_holds`](PercolationClusterHomogenization/Proofs/Dirichlet/PlanarTheoremOneHolds.lean) | AD Theorem 1, `d = 2`, `PlanarHomogenizationError p p'` for `p' > 2`: from the two inputs `PlanarMesoscopicConvergence p` and `PlanarMinimalScales p`, and then with no hypothesis. |
| [`Rigidity.Percolation.exists_planarAhom_eq_smul_one`](PercolationClusterHomogenization/Proofs/Cluster/PlanarAhomIsotropic.lean), [`planarNuLimit_signedPermSlope`](PercolationClusterHomogenization/Proofs/Cluster/PlanarSignedPermCluster.lean) | the remark after (5.22): `ā = σ I` with `σ > 0`, from the invariance of the limit of the expectations of `ν` under the reflection and the transposition of the coordinates, which carry the planar partition, the cluster of a resolved cube and `ν` to those of the transported configuration. |
| [`Rigidity.Dirichlet.planarMu_le_test`](PercolationClusterHomogenization/Proofs/Dirichlet/PlanarMuTest.lean), [`exists_mu_test_of_subcubes`](PercolationClusterHomogenization/Proofs/Dirichlet/SubcubeMuTest.lean), [`sum_subcube_errors_le`](PercolationClusterHomogenization/Proofs/Dirichlet/SubcubeMuTest.lean) | the `μ` test of display (6.9) on a resolved subcube, the `μ` test on a translate of a mesoscopic cube from the tests on a block of its subcubes, and the sum of the errors of these tests over the translates. |
| [`planar_lemmaSixTwo`](PercolationClusterHomogenization/Proofs/Dirichlet/PlanarLemmaSixTwo.lean), [`planar_lemmaSixThree`](PercolationClusterHomogenization/Proofs/Dirichlet/PlanarLemmaSixThree.lean) | AD Lemma 6.2 (the `μ` test at every translate of the mesoscopic cube from the tests on its triadic tiles) and Lemma 6.3 (ii) (the patch of the maximizers of `ν` on the tiles), `d = 2`, with explicit errors. |
| [`planar_sum_abs_grad_boundaryInterpolation_rpow_div_le`](PercolationClusterHomogenization/Proofs/Dirichlet/PlanarInterpolation.lean), [`sum_three_pow_pairReachScale_rpow_le`](PercolationClusterHomogenization/Proofs/Dirichlet/PlanarInterpolation.lean), [`exists_planar_sum_sq_le_of_eq_zero`](PercolationClusterHomogenization/Proofs/Dirichlet/PlanarPoincareZero.lean) | AD Lemma 6.4 (iii) for the planar partition with the reach scales, the bound of the moments of the pair reach scales by the moments of the sizes of the partition cubes, and the Poincaré inequality on the cluster of a planar cube for functions vanishing on its boundary (Proposition 3.4 with `s = 2`). |
| [`planar_sum_sq_sub_uhom_le`](PercolationClusterHomogenization/Proofs/Dirichlet/PlanarPropSixOne.lean), [`planar_error_chain`](PercolationClusterHomogenization/Proofs/Dirichlet/PlanarErrorChain.lean), [`chain_le`](PercolationClusterHomogenization/Proofs/Dirichlet/PlanarChainBound.lean) | AD Proposition 6.1 in `d = 2` from Lemmas 6.2 and 6.3, the error chain `Σ_{𝒞_*} (u − u_hom)² ≤ 2 P (δ₁ + δ₂) + 2 δ₃` with explicit errors, and its bound by a power of the tile size, `B Λ¹² L⁴ M² K^{−c₀}`. |

The seventeen reports for the declarations of this section are in
[`Audit/Axioms.lean`](Audit/Axioms.lean).

Departures from Armstrong and Dario:

- **The homogenized solution is discrete.** `u_hom` is the solution of the discrete Dirichlet problem for the
  constant conductance `σ = ā` on the lattice cube, with the datum built from the coarsened `u` (as in
  [The Dirichlet problem and the excess-decay iteration](#the-dirichlet-problem-and-the-excess-decay-iteration)); AD
  take an `ā`-harmonic function on the continuum cube. That form is proved in every dimension `d ≥ 2` in
  [Theorem 1 of Armstrong and Dario with the continuum homogenized solution](#theorem-1-of-armstrong-and-dario-with-the-continuum-homogenized-solution).
- **Triadic mesoscopic cubes.** The cubes are `z + □_k` with `z ∈ 3^k ℤ²` and `k = ⌈m/8⌉`, the triadic subcubes of
  `□_m`, in place of `z + □_n` with `n = ⌈m/4⌉` of Definition 5.12; Lemma 6.2 then averages the triadic tests over all
  translates.

Erratum E1 ([ERRATA.md](ERRATA.md#e1-the-energy-bound-114-of-theorem-1)): the display (1.14) at AD18.tex:446
(`e.homogbnd`) prints on the right side the mean of `|∇u 1_{𝐚≠0}|^{p'}` with coefficient one. As printed it cannot
hold together with (1.15): applied to `t u` with `t → 0` it forces the homogenized solution to be nearly constant,
and (1.15) then fails for an affine `u` on the fully open lattice. The bound proved is the corrected
`|□_m|⁻¹ Σ |∇u_hom|² ≤ C M²`, with `M` the normalized `p'`-norm of the open gradient of `u`, which is what the proof
of Theorem 1 gives: the datum is controlled by `M` (AD18.tex:4064–4067, Lemma 6.4 (iii) at 4245–4248) and the
homogenized solution by its datum through the Dirichlet principle (the same bound is used at AD18.tex:5183–5191).

## Theorem 1 of Armstrong and Dario in every dimension

Theorem 1 of Armstrong and Dario is proved in every dimension `d ≥ 2`, for every `𝔭_c(d) < p ≤ 1` and
every exponent `p' > 2`, for the partition into good cubes, with no further hypothesis
([`Rigidity.Dirichlet.cubeHomogenizationError_holds`](PercolationClusterHomogenization/Proofs/Dirichlet/GeneralScaleForms.lean)),
in the form `CubeHomogenizationError d p p'`
([`GeneralStatements.lean`](PercolationClusterHomogenization/Proofs/Dirichlet/GeneralStatements.lean)), the
statement of the planar section above with `|□_m| = 3^{dm}`. The proof is the chain of Section 6 on the cluster of the
partition into good cubes, assembled as in dimension two, with the inputs of Section 5 and Section 2 in every
dimension: Proposition 5.13 on the triadic subcubes of scale `⌈m/8⌉` (`cubeMesoscopicConvergence_holds`, from
`exists_cubeBoundN_general_of_decay` and Lemma 5.9) and both bounds of (2.13) (`cubeMinimalScales_holds`, from
`exists_minimalScale`).

| Lean declaration | Statement |
| --- | --- |
| [`Rigidity.Dirichlet.cubeMu_le_test`](PercolationClusterHomogenization/Proofs/Dirichlet/GeneralMuTest.lean), [`cubeForm_le_sum_cubeEnergy`](PercolationClusterHomogenization/Proofs/Dirichlet/GeneralClusterEdges.lean), [`card_sdiff_crossingClusterVertices_le`](PercolationClusterHomogenization/Proofs/Dirichlet/GeneralClusterTiles.lean) | the `μ` test of display (6.9) on a resolved subcube, the cluster of a cube as a conductance on the lattice edges, and the vertices of `C_*(□_m)` in a resolved tile outside the cluster of the tile, in a boundary layer of width `3^{k+1} + 1`. |
| [`exists_cube_sum_sq_le_of_eq_zero`](PercolationClusterHomogenization/Proofs/Dirichlet/GeneralPoincareZero.lean) | Proposition 3.4 with `s = 2` for functions vanishing off the vertices of `C_*(U)` whose lattice neighbours lie in `U`, with the size of the partition cubes entering through their maximum `3^k`. |
| [`cube_sum_abs_grad_boundaryInterpolation_rpow_div_le`](PercolationClusterHomogenization/Proofs/Dirichlet/GeneralInterpolation.lean), [`sum_three_pow_reachScale_partition_rpow_le`](PercolationClusterHomogenization/Proofs/Dirichlet/GeneralInterpolation.lean), [`sum_abs_grad_cubeDatum_rpow_div_le`](PercolationClusterHomogenization/Proofs/Dirichlet/GeneralDatumBounds.lean) | Lemma 6.4 (iii) for the partition into good cubes, the moments of the reach scales by those of the partition sizes, and the bound of the datum under the moment bounds of (2.13). |
| [`cube_lemmaSixTwo`](PercolationClusterHomogenization/Proofs/Dirichlet/GeneralLemmaSixTwo.lean), [`cube_lemmaSixThree`](PercolationClusterHomogenization/Proofs/Dirichlet/GeneralLemmaSixThree.lean), [`innerEdgeEnergy_cubeTilePatch_le`](PercolationClusterHomogenization/Proofs/Dirichlet/GeneralTilePatch.lean), [`sum_sq_cubeTilePatch_sub_le`](PercolationClusterHomogenization/Proofs/Dirichlet/GeneralTilePatch.lean) | Lemma 6.2 and Lemma 6.3 (ii) on the cluster, with the patch of the maximizers of `ν` on the tiles and its `L²` distance to the affine approximations. |
| [`cube_sum_sq_sub_uhom_le`](PercolationClusterHomogenization/Proofs/Dirichlet/GeneralPropSixOne.lean), [`cube_error_chain`](PercolationClusterHomogenization/Proofs/Dirichlet/GeneralErrorChain.lean), [`cube_chain_le`](PercolationClusterHomogenization/Proofs/Dirichlet/GeneralChainBound.lean) | Proposition 6.1 from Lemmas 6.2 and 6.3, the error chain with explicit errors, and its bound `B Λ^{6d} L^{d+2} M² K^{-c₀}`. |
| [`cubeMinimalScales_holds`](PercolationClusterHomogenization/Proofs/Dirichlet/GeneralScaleForms.lean), [`cubeMesoscopicConvergence_holds`](PercolationClusterHomogenization/Proofs/Dirichlet/GeneralScaleForms.lean), [`cubeHomogenizationError_of_inputs`](PercolationClusterHomogenization/Proofs/Dirichlet/GeneralTheoremOne.lean), [`cubeHomogenizationError_holds`](PercolationClusterHomogenization/Proofs/Dirichlet/GeneralScaleForms.lean) | the two inputs, and Theorem 1 in every dimension from them and then with no hypothesis. |

The eighteen reports for the declarations of this section are in
[`Audit/Axioms.lean`](Audit/Axioms.lean).

Departures from Armstrong and Dario, besides those of the planar section above:

- **Harmonicity at the lattice interior.** `u` is harmonic on `C_*(□_m)` at the vertices whose lattice neighbours lie in
  `□_m` (`cubeHarmonic`), the interior of AD, Section 1.2; the planar statement asks it at the vertices whose square of
  side three lies in `□_m`.
- **Proposition 3.4 for functions vanishing on the boundary.** The mean-zero Sobolev inequality of exponent
  `t = 2d/(d + 2)` is combined with the power-mean inequality `(Σ G^t)^{2/t} ≤ |C|^{2/d} Σ G²`, which gives the factor
  `(3^{scale+1})²` of the Poincaré inequality; in dimension two `t = 1` and the planar proof uses Cauchy–Schwarz.
- **The rate.** The constants of the chain grow like `Λ^{6d}`, `Λ = 3^{k₀}`, so the scale of the partition cubes is
  taken as `k₀ = ⌊c₀ (m + 1)/(96 d)⌋` (from the minimal scales with the exponent `96 d²/c₀`); the rate is `α' = c₀/32`
  as in dimension two.
- **Shared lattice lemmas.** The lattice lemmas of the planar proof that do not involve the cluster (the triadic grid
  and the tiles, the faces of the tiles, the block of Lemma 6.3, the sums of the increments of the datum, the
  homogenized solution for `σ I`) are stated in every dimension and used by both proofs.

## Theorem 1 of Armstrong and Dario with the continuum homogenized solution

Theorem 1 of Armstrong and Dario holds in every dimension `d ≥ 2`, for every `𝔭_c(d) < p ≤ 1` and every exponent
`p' > 2`, with the continuum homogenized solution of the paper
([`Rigidity.Dirichlet.cubeContinuumHomogenizationError_holds`](PercolationClusterHomogenization/Proofs/Dirichlet/ContinuumTheoremOne.lean)),
in the form `CubeContinuumHomogenizationError d p p'` of the same file. It keeps the random scale, the event and the
harmonicity of `u` of `CubeHomogenizationError` and changes what concerns `u_hom`: for `3^m ≥ 𝒳` and every `u`
harmonic on `C_*(□_m)` at the vertices whose lattice neighbours lie in `□_m`, there are `u_hom : ℝᵈ → ℝ` and a weak
Sobolev graph `v` on the open cube `Q = (−(3^m − 1)/2, (3^m − 1)/2)ᵈ` such that `u_hom` is continuous on the closure
of `Q`, `v = u_hom` almost everywhere on `Q` and `v` solves the homogenized equation against every zero-trace graph
(`IsHomogenizedHarmonic`), `u_hom(x) = u(x)` at the points `x` of `C_*(□_m)` outside the lattice interior of `□_m`,
`3^{−dm} ∫_Q |∇v|² ≤ C M²` (1.14), and `3^{−m} (3^{−dm} Σ_{x ∈ C_*(□_m)} (u(x) − u_hom(x))²)^{1/2} ≤ C 3^{−αm} M`
(1.15), with `M = cubeGradNorm ω m p' u`.

Points of the statement:

- **The closed cube.** Every admissible scale has `m ≥ 3`, so the closure of `triadicOpenCube` is the closed cube
  `[−(3^m − 1)/2, (3^m − 1)/2]ᵈ` of the source. Continuity on the closure together with the almost-everywhere
  agreement with `v` pins the boundary values of `u_hom`, so the boundary condition cannot be met by changing `u_hom`
  on the boundary alone.
- **The energy.** (1.14), in the corrected form `C M²` of erratum E1, is normalized by `3^{dm}`; the source takes
  the mean over the cube of side `3^m − 1`. The two
  differ by at most the factor `(3/2)ᵈ`, which is absorbed in `C`.
- **The error.** The error clause is (1.15) with `|□_m| = 3^{dm}` and the values `u_hom(x)` at the cluster points.
- **The datum.** The boundary datum of `v` is the lattice datum `cubeDatum` of the discrete proof mollified by a cell
  kernel of radius `1/8` (`narrowCellKernel`); it equals the lattice datum on the boxes of half-width `1/4` about the
  lattice points of `□_m`, so `u_hom = u` at the cluster points of the boundary.

The proof compares the continuum solution with the lattice Dirichlet solution `u_d` of the discrete form
(`canonicalCubeHomogenizationError_holds`), which has the same boundary values; the two are Laplace problems since
`ā = σ I`.

- **Regularity of `u_hom`.** `v` is the weak Dirichlet solution (`exists_sameTrace_isHomogenizedHarmonic`). It agrees
  almost everywhere with a function that is smooth and harmonic in `Q` (Weyl's lemma), and that function extends
  continuously to the closed cube by the datum (`exists_continuousOn_closure_of_sameTrace`): the difference with the
  datum is in the zero-trace closure, and the weak comparison principle in that closure against the barriers
  `K (x_i − a_i)(a_i + 3^m − 1 − x_i)/2`, one per coordinate, bounds it by `C dist(x, ∂Q)`. The comparison principle
  uses truncations `G(E − b)` of zero-trace graphs, which stay in the zero-trace closure with the chain-rule gradient.
- **The comparison.** With `e = u_d − u_hom` at the lattice points of `□_m`, which vanishes outside the lattice interior,
  summation by parts gives `Σ |∇e|² = Σ_{int} e Δ_h u_hom`. On the interior shells at distance `[3^k, 3^{k+1})` from the
  boundary, `k ≥ l`, the lattice Laplacian of the samples of `u_hom` at `x` is at most `C r^{−d−2}` times the integral
  of `|∇u_hom|` over the ball of radius `r + 1` about `x`, with `r` of order `3^k`, by the mean value property for
  scaled radial kernels, so its square sum over the shell is at most `C 81^{−k} E`; within distance `3^l`
  of the boundary it is controlled by `u_hom − F` at the lattice points, sampled by the mean value property and bounded
  by the thin-layer Poincaré inequality for the zero-trace difference `v − F`, and by the edge differences of the
  datum. Young's inequality and the layer Poincaré inequality on the lattice give
  `Σ_{□_m} (u_d − u_hom)² ≤ 2·9^m (4·9^l A + 96 C E 9^{−l})`, `E = ∫_Q |∇u_hom|²`.
- **The rate.** Hölder's inequality with the higher integrability of `∇v`
  (`exists_mollifiedHomogenized_regularity_geometricMeyers_scale`, exponent `r > 2`), of the gradient of the mollified
  datum (6.21) and of the lattice datum (exponent `t = (p' + 2)/2`, from the moment bounds of (2.13)) bounds the layer
  terms by `(3^l/3^m)^κ`, `κ = min(1 − 2/r, 1 − 2/t)`. The layer scale `l = ⌊κm/8⌋` gives
  `Σ_{□_m} (u_d − u_hom)² ≤ C 3^{dm} 9^m 3^{−κm/4} M²` for `3^m ≥ 3^{⌈16/κ⌉}`, and the triangle inequality with the
  discrete theorem gives the rate `min(α, κ/8)`, where `α` is the rate of the discrete form. The random scale is the
  maximum of the scale of the discrete form, the two higher-integrability scales, two minimal scales of (2.13) and
  `3^{⌈16/κ⌉}`.

| Lean declaration | Statement |
| --- | --- |
| [`exists_truncation_mem_zeroTraceSubmodule`](PercolationClusterHomogenization/Proofs/Continuum/ZeroTraceTruncation.lean), [`ae_le_of_sum_integral_nonpos`](PercolationClusterHomogenization/Proofs/Continuum/WeakComparison.lean), [`ae_abs_sub_le_barrier`, `exists_continuousOn_closure_of_sameTrace`](PercolationClusterHomogenization/Proofs/Continuum/BoundaryContinuity.lean) | truncations in the zero-trace closure, the weak comparison principle, the barrier bound near the faces and the continuous extension of the Dirichlet solution with a smooth compactly supported datum to the closed cube. |
| [`integral_mul_scaledKernel_eq`](PercolationClusterHomogenization/Proofs/Continuum/ScaledRadialKernel.lean), [`exists_abs_latticeLaplacian_le`](PercolationClusterHomogenization/Proofs/Continuum/DiscreteLaplacianConsistency.lean), [`setIntegral_layer_sq_le`](PercolationClusterHomogenization/Proofs/Continuum/ThinLayerPoincare.lean), [`ae_eq_partialDeriv_of_ae_eq`, `sq_sub_le_integral_of_harmonic`](PercolationClusterHomogenization/Proofs/Continuum/SmoothRepresentative.lean) | the local mean value property for scaled radial kernels, the lattice Laplacian of a harmonic function at a point by the gradient integrals over a ball, the Poincaré inequality in thin layers for the zero-trace closure, the weak derivatives of a smooth representative and the sampling bound `(h(x) − F(x))² ≤ K ∫_{B(x, r)} (h − F)²`. |
| [`sum_sq_cubeLayer_le`](PercolationClusterHomogenization/Proofs/Dirichlet/LatticeLayerPoincare.lean), [`sum_sq_sub_le_of_shell_bounds`](PercolationClusterHomogenization/Proofs/Dirichlet/LatticeErrorEnergy.lean), [`exists_sum_sq_latticeSecondDifference_shell_le`](PercolationClusterHomogenization/Proofs/Dirichlet/ContinuumShellBounds.lean), [`sum_sq_latticeSecondDifference_near_le`](PercolationClusterHomogenization/Proofs/Dirichlet/LatticeNearBounds.lean), [`exists_sum_sq_sample_sub_layer_le`](PercolationClusterHomogenization/Proofs/Dirichlet/ContinuumNearBounds.lean), [`exists_sum_sq_discrete_sub_continuum_le`](PercolationClusterHomogenization/Proofs/Dirichlet/ContinuumComparison.lean) | the layer Poincaré inequality on the lattice, the energy bound for the difference from the shell bounds, the shell and near-boundary bounds of the lattice Laplacian of the samples, and the comparison of the discrete and the continuum solutions. |
| [`setIntegral_sq_le_of_lintegral_rpow`, `volume_triadicOpenCube_inter_slab_le`](PercolationClusterHomogenization/Proofs/Continuum/CubeLayerHolder.lean), [`narrowCellKernel`, `cellMollification_narrow_comp_eq`](PercolationClusterHomogenization/Proofs/Continuum/NarrowCellKernel.lean), [`rate_layer_le`, `rate_shell_le`](PercolationClusterHomogenization/Proofs/Dirichlet/ContinuumRates.lean), [`continuum_slab_integral_le`, `lattice_edge_layer_le`](PercolationClusterHomogenization/Proofs/Dirichlet/ContinuumAssembly.lean) | Hölder's inequality on layers of the cube, the cell kernel of radius `1/8`, the rates at the layer scale and the layer bounds. |
| [`exists_sum_sq_discrete_sub_continuum_rate_le`, `error_combine`, `cubeContinuumHomogenizationError_holds`](PercolationClusterHomogenization/Proofs/Dirichlet/ContinuumTheoremOne.lean) | the comparison with the rate, the triangle inequality for the error, and Theorem 1 with the continuum homogenized solution. |

The reports for the declarations of this section are in the three groups of [`Audit/Axioms.lean`](Audit/Axioms.lean)
that follow the group of the radial mean value property.

## Continuum results, separate from the discrete Theorem 1

The continuum estimates concern the mollified datum on the real cube and
the scalar Dirichlet equation. The discrete form of Theorem 1 uses the lattice Dirichlet solution; the form with the
continuum solution is in [the section above](#theorem-1-of-armstrong-and-dario-with-the-continuum-homogenized-solution).

### Continuum Lemma 6.4

| Paper | Lean declaration | Form |
| --- | --- | --- |
| Lemma 6.4 (i) and (ii) | [`mollifiedCubeDatum_pointwise_le`](PercolationClusterHomogenization/Proofs/Continuum/LemmaSixFourPointwise.lean) | The value and Euclidean gradient estimates on a resolved origin cube. |
| Lemma 6.4 (iii) | [`exists_normalized_gradient_mollifiedCubeDatum_le_of_partitionMoment`](PercolationClusterHomogenization/Proofs/Continuum/MollifiedGradientUniform.lean), [`exists_mollifiedBoundaryGradient_scale`](PercolationClusterHomogenization/Proofs/Continuum/MollifiedGradientStochastic.lean) | The normalized Euclidean gradient estimate under a partition moment bound and above a random partition scale. The constant may depend on the fixed kernel. |
| Lemma 6.4 (iv) | [`exists_normalized_mollifiedBoundaryDatum_le_of_partitionMoment`](PercolationClusterHomogenization/Proofs/Continuum/LemmaSixFourLp.lean), [`exists_mollifiedBoundaryDatum_scale`](PercolationClusterHomogenization/Proofs/Continuum/LemmaSixFourLpStochastic.lean) | The mean-zero datum estimate for a bounded partition moment and above a random partition scale for supercritical unit-bond percolation. |

Use the setting of AD18 v2 Section 6, lines 4044–4095 and 4179–4254.
For $m\geq 1$, let $Q=[-(3^m-1)/2,(3^m-1)/2]^d$,
$D=Q\cap\mathbb Z^d$, and $N_m=3^{dm}=\#D$.
Take $u\in\mathcal A_*(D)$ and write $g=[u]_{\mathcal P}$ on
the resolved box $D$. The normalization is
$\sum_{z\in D}g(z)=0$, as in the choice of additive constant in
line 1762. For the exponent $p>2$, put
$$
G(z)=|\nabla u\,\mathbf 1_{\{\mathbf a\ne0\}}|(z)
\quad(z\in\mathcal C_*(D)),\qquad
M=\left(N_m^{-1}\sum_{z\in\mathcal C_*(D)}G(z)^p\right)^{1/p}.
$$
The modified lattice datum is $u(z)$ at
$z\in\mathcal C_*(D)\cap\partial Q$ and $g(z)$ elsewhere in
$D$. Denote its constant extension on the half-open cells
$z+(-1/2,1/2]^d$ by $\widetilde w$, extended by zero outside
their union. Take $\rho\geq0$ smooth with compact support in
$(-1/2,1/2)^d$ and integral one. The function in the estimates is
$w(y)=\int\widetilde w(z)\rho(y-z)\,dz$.
For $y\in Q$, the convolution uses only the unit cells indexed
by $D$.

For $x\in D$, let
$$
 A_x=\sum_{\substack{z\in D\\ |z-x|_\infty\leq1}}|\nabla g|(z),
 \qquad
 B_x=\sum_{\substack{P\in\mathcal P,\ P\subseteq D\\
                \operatorname{dist}(P,P_{\mathcal P}(x))\leq1}}
                   \sum_{z\in P\cap\mathcal C_*(D)}G(z).
$$
The gradients are those of AD18 v2 (1.4) on their indicated sets.
Distance uses the coordinate maximum norm, as in line 400.

- **(i)** For every $x\in D$ and
  $y\in Q\cap(x+[-1/2,1/2]^d)$,
  $$
  |w(y)-g(x)|\leq A_x+
    \mathbf 1_{\{\operatorname{dist}(x,\partial Q)\leq1\}}B_x.
  $$
- **(ii)** At the same points,
  $$
  |\nabla w(y)|\leq C_\rho\left(A_x+
    \mathbf 1_{\{\operatorname{dist}(x,\partial Q)\leq1\}}B_x\right),
    \qquad C_\rho=\sup_{\mathbb R^d}|\nabla\rho|.
  $$
- **(iii)** Under the partition moment condition, for
  $2\leq p'\leq(p+2)/2$, the continuum bound is
  $$
  \left(N_m^{-1}\int_Q |\nabla w(y)|^{p'}\,dy\right)^{1/p'}\leq C M.
  $$
  For a fixed kernel, the Lean constant is uniform in $m$, $u$ and $p'$.
- **(iv)** With the Section 6 partition moment condition
  $3^m\geq\mathcal M_\tau(\mathcal Q)$ for a sufficiently large
  moment index $\tau$, there is a constant $C$ depending on
  the dimension, the percolation parameters and $p$, uniform in
  $m$ and $u$, such that for $2\leq p'\leq(p+2)/2$,
  $$
  \left(N_m^{-1}\int_Q |w(y)|^{p'}\,dy\right)^{1/p'}
      \leq C M 3^m .
  $$

The value and gradient bounds hold for all lattice data on the resolved
cube. For the boundary term, the anchor path stays in cells at distance at
most one from the cell of the base point. The narrower test cube in the
path proof keeps this support, including when the donor belongs to a
different partition cell. The width-two lattice layer is the set of
centres within distance one of the boundary of the real cube. The norm of
the Fréchet derivative of the kernel equals the Euclidean gradient norm.

For (iii) and (iv), put $q=(p+2)/2$. The deterministic Lean estimates use
a bound on the average of the cell sizes to power $qdp/(p-q)+d$ over $D$.
The extra $d$ accounts for the reach-scale moment. In the paper's setting,
refinement bounds this local moment by the moment of the coarser partition
$\mathcal Q$ over its closure. The stochastic Lean declarations obtain the
local moment and resolution above a scale for $\mathcal P$ through
`exists_partitionMomentScale`. For (iii), the intersection of the geometric
and Meyers good families also defines a common coarsening. Its measurable
threshold controls the moment and resolution of the actual partition
used for the datum.
[Gradient bound at the common partition scale](PercolationClusterHomogenization/Proofs/Continuum/GeometricMeyersGradient.lean)
A formal comparison between this threshold and the paper's scale for the
Meyers partition $\mathcal Q$ remains open.

The geometric-center construction rounds the side length and uses left-closed,
right-open intervals. For this construction, translating the center to the
origin identifies the triple and its three-quarter test regions, including
those of its children. The goodness predicate tests the translated
configuration at the origin. It agrees with `goodCubes` in that configuration
when the base scale is at least two.

AD18.tex lines 404–408 call the lower corner the center. Applying that rule
to `[-4,5)^2` gives the three-quarter cube `[-4,2)^2`. Geometric centering gives
`[-3,3)^2`. The singleton at `(-4,0)` distinguishes the test selections.
The two readings of the triple of `[-1,2)^2` give `[-1,8)^2` and `[-4,5)^2`,
respectively. The interpretation of dilation and goodness for triples off
the triadic grid in the source, and the original threshold comparison,
remain open.
[Centered triple and its three-quarter test regions](PercolationClusterHomogenization/Proofs/Cluster/CenteredThreeQuarter.lean)

The centered goodness event is measurable using the edges in the translated
threefold enlargement of the triple. For base scales at least two its failure
probability is bounded by $C\exp(-c\,3^k)$ uniformly in the center, under the
supercritical unit-bond law.
[Centered triple failure bound](PercolationClusterHomogenization/Proofs/Cluster/CenteredTripleGoodTail.lean)

For the centered-triple construction in positive dimension and at positive
base scale, a well-connected root determines a finite open component.
That component contains the base crossing cluster and equals the reachable
set of any vertex of that cluster. Under the repository's `MeyersCube`
estimate, the centered root-form bound uses harmonicity on the open interior
of this component, the base crossing cluster in the numerator, and the
component in the denominator. Each average is normalized by the cardinality
of its ambient cube. If the denominator energy vanishes, the numerator
also vanishes.
[Finite component Meyers estimate](PercolationClusterHomogenization/Proofs/Cluster/FiniteClusterMeyersBridge.lean)

The centered finite test combines the geometric guard with the root estimate
for every harmonic function on the component identified by the base crossing
cluster. Its failure has a uniform stretched-exponential outer-measure bound
at base scales at least two. In positive dimension and at positive base scale,
the test is measurable using open edges with both endpoints in the translated
threefold enlargement of the centered triple. The comparison with the
paper's original threshold remains open.
[Local measurability of the centered finite test](PercolationClusterHomogenization/Proofs/Cluster/CenteredFiniteMeyersMeasurable.lean)
[Centered finite test and failure bound](PercolationClusterHomogenization/Proofs/Cluster/CenteredFiniteMeyersTail.lean)

Applying the centered finite test to the central child of a triadic cube
makes the determining region the cube's centered triple. At cube scales
at least three, membership implies geometric goodness of the cube, and
failure has a uniform stretched-exponential bound in the cube scale.
[Central-child test on triadic cubes](PercolationClusterHomogenization/Proofs/Cluster/CenteredFiniteMeyersCube.lean)

The central-child family contains only cubes of scale at least three.
An enlarged deterministic prefactor gives its failure bound at every cube
scale. For the same exponent and root constant as in the failure bound,
the central-child stopping partition exists almost surely, and each of its
cells contains the geometric partition cell at the same vertex. Identification
with the paper's bare family and the minimal-scale comparison remain open.
[Central-child stopping partition](PercolationClusterHomogenization/Proofs/Cluster/CenteredFiniteMeyersPartition.lean)

For the centered finite test applied to the cube itself at scale at least two,
the determining region has side nine times the cube side. Its failure has an
all-scale stretched-exponential bound and its maximal stopping cubes partition
the lattice almost surely. For a parent of scale at least three, its
central-child family membership is equivalent to membership of the central
child in this unshifted family with the same test parameters. A comparison or
binding of the two minimal scales is not established by this equivalence. The
source's literal dilation and the identification of its bare family with this
centered interpretation remain open.
[Unshifted centered stopping partition](PercolationClusterHomogenization/Proofs/Cluster/UnshiftedCenteredFiniteMeyersPartition.lean)

An auxiliary family tests every grandchild of each cube of scale at least
four. The translated determining regions lie inside the centered triple
of the testing cube. The auxiliary and unshifted families satisfy uniform
all-scale failure bounds for the same test parameters.
[Auxiliary family for the centered tests](PercolationClusterHomogenization/Proofs/Cluster/JointCenteredFiniteMeyersGood.lean)

At each vertex of a cube stable for this auxiliary family, both centered
stopping constructions have maximal cubes. Their sides are bounded by
the side of the auxiliary cube. This uses preservation of influence
under taking parents and the corresponding stability of children and
grandchildren.
[Comparison of centered stopping cubes](PercolationClusterHomogenization/Proofs/Cluster/JointCenteredFiniteMeyersTransfer.lean)

For each real $t \geq 1$, one nonnegative measurable scale with a
stretched-exponential bound controls both centered stopping partitions. Above
it, each partition has the origin-cube $t$-moment bound and the pointwise
size bound with exponent $d/(d+t)$ on the same full-measure event. This is a
common upper threshold; the order of the original minimal scales remains open.
[Common centered stopping scale](PercolationClusterHomogenization/Proofs/Cluster/JointCenteredFiniteMeyersMinimalScales.lean)

For each real moment exponent $t \geq 1$, the central-child partition has a
nonnegative measurable scale with a stretched-exponential moment. Above
that scale, the normalized $t$-moment of the cell sides is bounded on origin
cubes of side $3^m$, and each cell meeting the cube has side at most
$(3^m)^{d/(d+t)}$. The exponent and constant of the central-child test are
chosen before $t$.
[Central-child scale and moment bounds](PercolationClusterHomogenization/Proofs/Cluster/CenteredFiniteMeyersMinimalScales.lean)

Containment of the geometric cells transfers the moment and size bounds to
the partition used to construct the boundary datum. In particular, above
the central-child minimal scale the actual mollification satisfies the
normalized gradient bound in Lemma 6.4 (iii) for $2 \leq s \leq (p+2)/2$.
[Gradient bound at the central-child scale](PercolationClusterHomogenization/Proofs/Continuum/CenteredFiniteMeyersGradient.lean)

At the same central-child scale, the homogenized weak solution with the
mollified trace satisfies (6.21) and (6.22) in physical cube averages. The
exponent in (6.21) is fixed before the law and the mollifier. The inner
Hessian bound uses $3^l$ for $1 \leq l < m$, and the specialization takes
$l=\lceil 7m/8\rceil$ for $m \geq 8$.
[Homogenized solution estimates at the central-child scale](PercolationClusterHomogenization/Proofs/Continuum/CenteredFiniteMeyersDirichletAverages.lean)

### Proposition 6.5, corrected strength

[`cubeAhom_dirichlet_regularity_of_two_le`](PercolationClusterHomogenization/Proofs/Continuum/HomogenizedDirichletRegularity.lean)
gives the corrected estimates below for the homogenized matrix of
supercritical unit-bond percolation. The weak equation is the integral
against the gradients of zero-trace tests. The positive scalar identity
for the homogenized coefficient reduces it to the scalar equation.
The exponent and common constant are uniform in the cube, law and
functions. The zero-trace cube estimate is proved in
[`cubeDivergenceMeyers_of_two_le`](PercolationClusterHomogenization/Proofs/Continuum/CubeDivergenceMeyers.lean).
The quantitative interior estimate follows from the proved
[`cube_interior_hessian_estimate_one`](PercolationClusterHomogenization/Proofs/Continuum/InteriorHessianEstimate.lean).

Fix $d\geq2$ and $t>2$ with the ellipticity parameters of the
homogenized matrix $\overline{\mathbf a}$ fixed. There are
$r\in(2,t)$ and $C<\infty$, depending only on $d,t$ and the
ellipticity parameters, such that the following holds for every
source cube $Q$ above. Let $f\in W^{1,t}(Q)$ and $v\in H^1(Q)$
with $v-f\in H^1_0(Q)$, and suppose
$\int_Q\nabla\phi\cdot\overline{\mathbf a}\nabla v=0$
for every $\phi\in H^1_0(Q)$. The Sobolev spaces are on the
open cube. Then $v\in W^{1,r}(Q)$ and
$$
  \left(N_m^{-1}\int_Q|\nabla v|^r\right)^{1/r}
      \leq C\left(N_m^{-1}\int_Q|\nabla f|^t\right)^{1/t}.
$$
For every cube $Q'$ compactly contained in the interior of $Q$,
$v|_{Q'}\in H^2(Q')$ and, with
$\delta=\operatorname{dist}(Q',\partial Q)$ in the coordinate maximum metric,
$$
  \delta\left(N_m^{-1}\int_{Q'}|D^2v|^2\right)^{1/2}
      \leq C\left(N_m^{-1}\int_Q|\nabla f|^t\right)^{1/t}.
$$
Equivalently, when the Hessian is averaged using the volume of
$Q'$, multiply the right-hand side by
$(N_m/\operatorname{Leb}(Q'))^{1/2}$. With Lebesgue normalization
on both cubes the ratio is
$(\operatorname{Leb}(Q)/\operatorname{Leb}(Q'))^{1/2}$.

In AD18 v2 lines 4639–4658, the displayed right-hand sides use
$\nabla v$ with exponent $t$, although the $W^{1,t}$ datum
is $f$. The Hessian expression uses $\widetilde w$, while
the proposition concerns $v$. The application at lines
4660–4669 uses the datum's gradient and the Hessian of the
solution on a comparable-volume inner cube. These facts give
the replacements above.

For the spatial corrections, take the square $(0,1)^2$ and
$f=v=\operatorname{Re}(z^\alpha)$ on the first quadrant, where
$1-2/t<\alpha<1$. This is harmonic with its own boundary trace.
At radius $|z|$, the gradient has size comparable to
$|z|^{\alpha-1}$ and belongs to $L^t$. The Hessian has size
comparable to $|z|^{\alpha-2}$ and has infinite global $L^2$ norm.
On $Q'_\delta=[\delta,2\delta]^2$ its local mean $L^2$ norm
is comparable to $\delta^{\alpha-2}$. Thus the distance
$\delta$ times that mean norm grows as $\delta^{\alpha-1}$,
with fixed finite $\|\nabla f\|_{L^t(Q)}$. The global
$H^2(Q)$ conclusion and a uniform inner-volume Hessian mean
over all interior cubes both fail in the printed form.

The zero-trace cube estimate applies to the difference between solution
and datum. This difference has zero trace and satisfies the scalar
equation with the negative datum gradient as divergence-form forcing.
The interior Hessian estimate bounds the local weak Hessian by the
outer gradient energy. Testing the homogeneous equation with the zero-trace
difference bounds that energy by the energy of the datum. The cube has
side $3^m-1$, so its volume divided by $N_m$ is at most one. This gives
the normalized comparison between the $L^2$ and $L^t$ gradient norms.

### The homogenized Dirichlet solution

The paper takes $v$ in Proposition 6.5 and $u_{\mathrm{hom}}$ in Theorem 1 to be
the solution of the Dirichlet problem. For supercritical unit-bond percolation
in dimension at least two, every datum $f\in H^1(Q)$ on a triadic open cube has
a graph $v$ with $v-f$ in the zero-trace closure that solves the homogenized
equation against every zero-trace graph, and two such graphs agree almost
everywhere with their gradients.
[`exists_sameTrace_isHomogenizedHarmonic`, `ae_eq_of_sameTrace_isHomogenizedHarmonic`](PercolationClusterHomogenization/Proofs/Continuum/DirichletExistence.lean)
The scalar forms hold on every domain of bounded width in one coordinate.
Integration by parts against $x_i-c$ gives
$\|\varphi\|_{L^2}^2=-2\int(x_i-c)\varphi\,\partial_i\varphi$ for supported
tests, hence $\|\varphi\|_{L^2}\le 2R\|\partial_i\varphi\|_{L^2}$ when
$|x_i-c|\le R$ on the domain, and the inequality passes to the zero-trace
closure.
[Zero-trace Poincaré inequality](PercolationClusterHomogenization/Proofs/Continuum/ZeroTracePoincare.lean)
The zero-trace gradients therefore form a closed subspace of the $L^2$
gradient fields, and the solution subtracts from the datum the zero-trace
graph whose gradient is the orthogonal projection of the datum gradient.

The paper treats $u_{\mathrm{hom}}$ as a classical $\overline{\mathbf a}$-harmonic
function. The homogenized solution agrees almost everywhere on the open cube
with a function that is smooth there and has vanishing Laplacian.
[`exists_sameTrace_isHomogenizedHarmonic_smooth`](PercolationClusterHomogenization/Proofs/Continuum/HomogenizedSolutionSmooth.lean)
This is Weyl's lemma for the scalar equation on open sets of finite measure.
[Weyl's lemma](PercolationClusterHomogenization/Proofs/Continuum/WeylLemma.lean)
Its proof uses a mean value property for radial kernels $z\mapsto G'(|z|^2)$
with $G$ smooth and vanishing on $[r^2,\infty)$: differentiating
$s\mapsto\int H(x-sz)G'(|z|^2)\,dz$ and integrating by parts against
$G(|z|^2)$ gives the derivative $-\tfrac s2\int\Delta H(x-sz)G(|z|^2)\,dz$.
[Radial mean value property](PercolationClusterHomogenization/Proofs/Continuum/RadialMeanValue.lean)
For a normalized radial kernel $\rho$ of radius $r$ and a normalized bump $\varphi$
of radius at most $r$, the mean value property for the harmonic mollification
$v\star\varphi$ and the identity $(v\star\varphi)\star\rho=(v\star\rho)\star\varphi$
give $(v\star\varphi)(x)=((v\star\rho)\star\varphi)(x)$ when the closed ball of
radius $2r$ about $x$ lies in the set. As $\varphi$ shrinks, the left side tends
to $v(x)$ almost everywhere and the right side to $(v\star\rho)(x)$.

## Lemma 7.1 and the order-zero regularity in dimension two from Theorem 1

Lemma 7.1 of Armstrong and Dario, the harmonic approximation of the coarsening `[u]_𝒫` on the balls of the
cluster, holds in `d = 2` for `𝔭_c(2) < p < 1` with no hypothesis, and so does the order-zero regularity of
Theorem 2(iii) at `k = 0` ([`planarHarmonicApproximationTwo_holds`, `armstrongDarioOrderZeroTwo_holds`](PercolationClusterHomogenization/Proofs/Regularity/PlanarHarmonicApproximationHolds.lean)).
The three estimates on the squares `□_j` of the proof of Lemma 7.1 (the statement `PlanarSquareEstimatesTwo p`, with
`L = 6`) are proved almost surely above one minimal scale `X ≤ O_s(θ)`, from Theorem 1
([Theorem 1 of Armstrong and Dario in dimension two](#theorem-1-of-armstrong-and-dario-in-dimension-two)) and the
minimal scales of Proposition 2.4
([Propositions 5.2 and 5.13, Lemma 5.11 and the minimal scales in dimension two](#propositions-52-and-513-lemma-511-and-the-minimal-scales-in-dimension-two)):
the statements `PlanarMinimalScalesTwo p` and `PlanarHomogenizationErrorTwo p p'` of the files on Lemma 7.1 are the
statements `Rigidity.Proofs.Cluster.PlanarMinimalScales p` and `Rigidity.Dirichlet.PlanarHomogenizationError p p'`
(`planarMinimalScalesTwo_holds`, `planarHomogenizationErrorTwo_holds`).
Theorem 2(iii) at `k = 1` at the origin in dimension two follows from this and from the named hypothesis
`DarioOptimalCorrectorTwo` (Theorem 1 of Dario) alone, since `PlanarCorrectedPlaneExistenceTwo` and
`PlanarOrderOneDimensionTwo` are proved (`armstrongDarioOrderOneOriginTwo_of_dario` and
`armstrongDarioOrderOneOriginTwo_of_darioOptimalCorrector`; see
[Corrected planes, the dimension of the harmonic functions of linear growth and the corrector input in dimension two](#corrected-planes-the-dimension-of-the-harmonic-functions-of-linear-growth-and-the-corrector-input-in-dimension-two)).

| Lean declaration | Statement |
| --- | --- |
| [`Rigidity.Proofs.Regularity.planarHarmonicDistTwo_of_homogenizationError`](PercolationClusterHomogenization/Proofs/Regularity/PlanarHarmonicDistTwo.lean) | AD (7.7) on the planar squares above a minimal scale: the coarsening `[u]_𝒫` is within `C 3^{−jα} Γ_{j+3}` of a lattice harmonic function on `□_j`. The function is `u_hom` of Theorem 1 on `□_{j+1}`; its gradient is bounded by the interior estimate for the lattice Laplacian, the anchors are counted with the sizes at most `(3^{j+1})^{α'/2}`, `α' = min(α, 1)`, and the gradient norm of Theorem 1 is bounded by the Meyers estimate from `□_{j+1}` to `□_{j+2}` and the Caccioppoli inequality on `𝒞_*(□_{j+3})` (`PlanarGradNormBound`, `PlanarHarmonicComparison`, `PlanarHomogenizedGradient`). |
| [`planarCoarseComparisonTwo_of_minimalScales`](PercolationClusterHomogenization/Proofs/Regularity/PlanarCoarseComparisonTwo.lean), [`coarseComparison_on_square`](PercolationClusterHomogenization/Proofs/Regularity/PlanarCoarseComparison.lean) | AD (7.8) in the `L²` form on the planar squares above a minimal scale: `3^{−j} ‖u − [u]_𝒫‖_{L²(𝒞_*(□_j))} ≤ K Γ_{j+3}` from Lemma 3.2 with the reach scales, the Hölder inequality, the planar Meyers estimate on the cells of the minimal scales, and the Caccioppoli inequality. |
| [`planarCoarseBoundTwo_of_minimalScales`](PercolationClusterHomogenization/Proofs/Regularity/PlanarCoarseBoundTwo.lean), [`sum_sq_coarse_sub_mean_le`](PercolationClusterHomogenization/Proofs/Regularity/PlanarCoarseBound.lean), [`squareL2_coarse_sub_le`](PercolationClusterHomogenization/Proofs/Regularity/PlanarCoarseBound.lean) | the bound of Step 2 of the proof of Lemma 7.1 for a constant `w = a`: the coarsened function minus its mean on `□_j` by the Poincaré inequality, Lemma 3.3 with the pair reach scales, the Meyers and Caccioppoli inequalities; and minus a constant by averaging over the cluster of the square, which carries a fixed proportion of it, with (7.8). |
| [`planarSquareEstimatesTwo_of_parts`](PercolationClusterHomogenization/Proofs/Regularity/PlanarHarmonicApproximationInputs.lean), [`planarSquareEstimatesTwo_holds`](PercolationClusterHomogenization/Proofs/Regularity/PlanarHarmonicApproximationHolds.lean) | the three estimates combined into `PlanarSquareEstimatesTwo p`, with the common minimal scale the maximum of the three, and then with no hypothesis. |
| [`planarHarmonicApproximationTwo_of_inputs`](PercolationClusterHomogenization/Proofs/Regularity/PlanarHarmonicApproximationInputs.lean), [`planarHarmonicApproximationTwo_holds`](PercolationClusterHomogenization/Proofs/Regularity/PlanarHarmonicApproximationHolds.lean) | AD Lemma 7.1 in dimension two, from `PlanarMinimalScalesTwo` and `PlanarHomogenizationErrorTwo` for every supercritical `p`, and then with no hypothesis. |
| [`armstrongDarioOrderZeroTwo_of_inputs`](PercolationClusterHomogenization/Proofs/Regularity/PlanarHarmonicApproximationInputs.lean), [`armstrongDarioOrderZeroTwo_holds`](PercolationClusterHomogenization/Proofs/Regularity/PlanarHarmonicApproximationHolds.lean) | AD Theorem 2(iii) at `k = 0` in dimension two (`ArmstrongDarioOrderZeroTwo`), from the same inputs and then with no hypothesis. |
| [`planarPartitionSizeScale_of_minimalScales`](PercolationClusterHomogenization/Proofs/Regularity/PlanarPartitionSizeScale.lean) | the partition cubes of the vertices of `□_m` have scale at most `m − 2` above a minimal scale, from the minimal scales of Proposition 2.4 with `t = 1` and `α = 1/2`. |
| [`armstrongDarioOrderOneOriginTwo_of_dario`](PercolationClusterHomogenization/Proofs/Regularity/PlanarHarmonicApproximationHolds.lean) | AD Theorem 2(iii) at `k = 1` at the origin in dimension two (`ArmstrongDarioOrderOneOriginTwo`), from `DarioOptimalCorrectorTwo`, `PlanarCorrectedPlaneExistenceTwo` and `PlanarOrderOneDimensionTwo`, by the route of the section on Lemma 7.3 at `k = 2`. |

The sixteen reports for the declarations of this section are in
[`Audit/Axioms.lean`](Audit/Axioms.lean).

Departures from Armstrong and Dario: those of the section on order-zero regularity above (the lattice route, with
`Ā` the lattice harmonic functions and the discrete `u_hom` of Theorem 1), and the following.

- **One minimal scale.** The three estimates share the scale `X`, the maximum of the minimal scales of the three
  estimates, in the form `PlanarSquareEstimatesTwo` with `L = 6`.
- **The `L²` form of (7.8).** The comparison of `u` with `[u]_𝒫` is proved in `L²`, in place of the exponent `p'`
  of the source.

Misprint in the source whose meaning is clear: AD18.tex:5137-5146 (the squares of (7.2)), as noted in the section on
order-zero regularity above.

## Lemma 7.1 and the order-zero regularity in every dimension from Theorem 1

Lemma 7.1 of Armstrong and Dario, the harmonic approximation of the coarsening `[u]_𝒫` on the balls of the
cluster, holds in every dimension `d ≥ 2` for `𝔭_c(d) < p < 1` with no hypothesis, for the partition into good
cubes of `Rigidity.Percolation.partitionCube`, and so does the order-zero regularity of Theorem 2(iii) at
`k = 0` in the form of the input `LatticeProb.External.ArmstrongDarioOrderZero`
([`cubeHarmonicApproximation_holds`, `armstrongDarioOrderZero_holds`](PercolationClusterHomogenization/Proofs/Regularity/GeneralOrderZeroHolds.lean)).
The proof is the one of the planar section above
([Lemma 7.1 and the order-zero regularity in dimension two from Theorem 1](#lemma-71-and-the-order-zero-regularity-in-dimension-two-from-theorem-1)),
on the triadic cubes `□_j` of `ℤᵈ`, from Theorem 1 in every dimension
([Theorem 1 of Armstrong and Dario in every dimension](#theorem-1-of-armstrong-and-dario-in-every-dimension)),
the minimal scales of Proposition 2.4 (`cubeMinimalScales_holds`, and `cubeRegularityScales_holds` for the
cells of Definition 3.7 and the reach of the partition), the Meyers estimate on the reverse Hölder cells
(`meyers_rh_uniform`), Lemmas 3.2 and 3.3 for the partition (`partition_sum_abs_sub_coarseAnchor_rpow_le`,
`partition_sum_gradNormIn_coarseAnchor_rpow_le`), the Caccioppoli inequality on clusters and the density of
the infinite cluster (Dario–Gu, Proposition A.1).

| Lean declaration | Statement |
| --- | --- |
| [`CubeHarmonicApproximation`, `CubeHarmonicApproximationAt`, `partitionCoarse`](PercolationClusterHomogenization/Proofs/Regularity/GeneralHarmonicApproximation.lean) | AD Lemma 7.1 in dimension `d` in the form used for Lemma 7.3: the coarsening `[u]_𝒫(y) = u(z̄(𝒫(y)))` satisfies the harmonic approximation hypothesis of Lemma 7.2 on the balls of `ℤᵈ` with the lattice harmonic functions, the `L²` form of (7.8) and the bound of Step 2 with `w` constant, above a minimal scale `𝒳 ≤ O_s(θ)`. |
| [`harmonicApproximation_of_cubes`](PercolationClusterHomogenization/Proofs/Regularity/GeneralHarmonicApproximationBalls.lean) | Step 4 of the proof of Lemma 7.1 and the passage from cubes to balls: for `2r ≤ 3^m < 6r`, `B_r ⊆ □_m` and `□_{m−d−2} ⊆ B_r`, with the factor `(3^{d+2})^{d/2}` between the normalized norms. |
| [`exists_cubeOrderZeroDecay`](PercolationClusterHomogenization/Proofs/Regularity/GeneralOrderZero.lean) | the proof of Lemma 7.3 at `k = 0`: the order-zero decay with one constant above `A² max(X, M₀, c₁)`, from `CubeHarmonicApproximationAt` and `|C ∩ B_s| ≥ κ s^d`. |
| [`cubeHarmonicApproximationAt_of_cubeEstimates`](PercolationClusterHomogenization/Proofs/Regularity/GeneralHarmonicApproximationCubes.lean), [`cubeHarmonicApproximation_of_cubeEstimates`](PercolationClusterHomogenization/Proofs/Regularity/GeneralHarmonicApproximationAS.lean) | Lemma 7.1 from the three estimates on cubes (`CubeEstimates`) and the inclusions `C_*(□_j) ⊆ 𝒞_∞`, `𝒞_∞ ∩ □_m ⊆ C_*(□_{m+1})` (`GeneralClusterInclusions`). |
| [`cubeHarmonicDistAS_holds`](PercolationClusterHomogenization/Proofs/Regularity/GeneralHarmonicDistAS.lean) | AD (7.7) on the cubes above a minimal scale: `inf_{w ∈ Ā(□_j)} ‖[u]_𝒫 − w‖_{L̲²(□_j)} ≤ C 3^{−jβ/2} Γ_{j+3}`, `β = min(α, 1)/(2d)`, with `w = u_hom` of Theorem 1 on `□_{j+1}`, its gradient bounded by the interior estimate for the lattice Laplacian (`abs_grad_le_of_cubeInterior_cube`), and the gradient norm of Theorem 1 by the Meyers and Caccioppoli inequalities (`cubeGradNorm_le`). |
| [`cubeCoarseComparisonAS_holds`](PercolationClusterHomogenization/Proofs/Regularity/GeneralCoarseComparisonAS.lean), [`coarseComparison_on_cube`](PercolationClusterHomogenization/Proofs/Regularity/GeneralCoarseComparison.lean) | AD (7.8) in the `L²` form on the cubes above a minimal scale, from Lemma 3.2 with the reach scales, the Hölder inequality, the Meyers estimate and the Caccioppoli inequality. |
| [`cubeCoarseBoundAS_holds`](PercolationClusterHomogenization/Proofs/Regularity/GeneralCoarseBoundAS.lean), [`sum_sq_coarse_sub_mean_le_cube`, `cubeL2_coarse_sub_le`](PercolationClusterHomogenization/Proofs/Regularity/GeneralCoarseBound.lean) | the bound of Step 2 for a constant `w = a`, by the Poincaré inequality on `□_j`, Lemma 3.3 with the weights `size(□_𝒫)^{2d−1}`, the Meyers and Caccioppoli inequalities, and the averaging over `C_*(□_j)`. |
| [`cubeEstimatesAS_holds`](PercolationClusterHomogenization/Proofs/Regularity/GeneralOrderZeroHolds.lean) | the three estimates combined with `L = 3√d` and one minimal scale. |
| [`armstrongDarioOrderZero_of_cubeHarmonicApproximation`](PercolationClusterHomogenization/Proofs/Regularity/GeneralOrderZeroInput.lean), [`armstrongDarioOrderZero_holds`](PercolationClusterHomogenization/Proofs/Regularity/GeneralOrderZeroHolds.lean) | AD Theorem 2(iii) at `k = 0` in every dimension (`LatticeProb.External.ArmstrongDarioOrderZero`), through `ArmstrongDarioOrderZeroDecay` and the Liouville argument `armstrongDarioOrderZero_of_decay`. |

Departures from Armstrong and Dario: those of the planar section (the lattice route, with `Ā` the lattice
harmonic functions and the discrete `u_hom` of Theorem 1; one minimal scale; the `L²` form of (7.8)), and the
following.

- **Dimensional constants.** The normalized norms on balls and cubes are compared with the factors
  `(3^m/3^j)^{d/2}`, `((2s+3)/3^j)^{d/2}` and `5^d`; the ball `B_r` contains `□_{m−d−2}` (the cube `□_j` lies in
  the ball of radius `√d 3^j/2`); the domain condition is `3√d 3^{j+3} ≤ R`.
- **The rate in (7.7).** The sides of the partition cubes on `□_{j+1}` are bounded by `(3^{j+1})^β`,
  `β = min(α, 1)/(2d)` (Proposition 2.4 with `t = d/β − d`), and the interior gradient bound for `u_hom` uses
  cubes of side `3^{j−2−d}`; the rate of (7.7) is `3^{−jβ/2}`, and the exponent of the harmonic
  approximation hypothesis of Lemma 7.2 obtained from it on balls is `β/4`.
- **Step 2.** Lemma 3.3 is used in the form proved for the partition, with the weights `size(□_𝒫(z))^{2d−1}`
  and the moments of the sizes of Proposition 2.4, in place of the pair reach scales of the planar proof.

The twenty-three reports for the declarations of this section are in
[`Audit/Axioms.lean`](Audit/Axioms.lean).

## Lemma 7.3 in every degree

[`mesoscopicContinuumPolynomialDecay_unitBond_with_dimension_exponent`](PercolationClusterHomogenization/Proofs/Regularity/UnitBondMesoscopicFixedTail.lean)
proves (7.18) on balls about the origin. For each dimension `d ≥ 2`, it chooses a
positive exponent `s` before quantifying over the strictly supercritical
unit-bond parameters `𝔭_c(d) < p ≤ 1`. For each law the same measurable scale and
almost-sure event serve all degrees. On that event the infinite cluster is unique.
The scale satisfies `𝒳 ≤ O_s(Θ)`. The radius-decay exponent and constants can
depend on the law. The norm divides
the square sum by `R^d`, which differs from the Euclidean volume normalization
`|B_R|` by a dimensional factor that cancels in (7.18).

The dimension-only tail uses fixed orders for the partition and reach moments.
The harmonic comparison is the discrete Dirichlet solution of a cube average
of the coarsening. Its energy comparisons use the variational estimates for
`μ` and `ν` and a cutoff at the boundary of the comparison cube.
The transfer to polynomial excess decay preserves the scale exponent through
the density and partition moment bounds.

At `p = 1`, the law is concentrated on the full lattice. The deterministic
lattice estimate uses the inverse-radius error and one scale for all degrees.
The same fully open inputs give all three parts of Theorem 2 through
[`higherOrderRegularity_unitBond_holds`](PercolationClusterHomogenization/Proofs/Regularity/HigherOrderRegularityUnitBond.lean).

The coarsened function is compared with lattice harmonic polynomials at an
intermediate radius using the lattice form of Lemma 7.2. A partition-moment
bound controls the top excess in the ambient-volume norm. Factorial-normalized
coefficients pair the lattice Newton expansions with continuum polynomials and
preserve the respective harmonicity equations. The scaled coefficients bound
the difference of these evaluations by the order-zero error in the two excess
comparisons. The analytic Laplacian agrees with the coordinate polynomial
Laplacian, and the homogenized matrix of this model is a positive scalar multiple
of the identity.

## Lemma 7.3 at k = 2 in every dimension

The order-two form of AD Lemma 7.3, display (7.18), holds on balls centered at the origin for bond
percolation with `d ≥ 2` and `𝔭_c(d) < p < 1` (`armstrongDarioMesoscopicDegreeTwo_holds`, the statement
`ArmstrongDarioMesoscopicDegreeTwo`). The tail exponent may depend on the bond parameter `p`.
AD specify `s(d)`. The proof uses the lattice-ball form of Lemma 7.1
(`cubeHarmonicApproximation_holds`),
the minimal scales of Proposition 2.4 (`cubeMinimalScales_holds`) and the density of the infinite cluster
in cubes, by the proof of AD (AD18.tex:5489-5650), as in the plane. Lemma 7.2 at `k = 2` for the coarsening
`[u]_𝒫` on the balls of `ℤᵈ` needs the excess decay of order three of lattice harmonic functions and the
comparison of the harmonic cubic polynomials `Ā_3` with `Ā_2`, proved here in every dimension. Theorem 2 (iii)
at `k = 1` follows from (7.18) at `k = 2` and the sublinearity (1.18) of the correctors (AD Theorem 2 (ii) at
`k = 1`, `CorrectorSublinearL2At`), with no other input (`armstrongDarioOrderOneOrigin_of_correctorSublinear`),
and (1.18) with a minimal scale of class `O_s` follows from (7.18) at `k = 2` and the existence of the corrected
planes (`correctorSublinearL2At_of_correctedPlanes`), so that Theorem 2 (iii) at `k = 1` needs only that existence
(`armstrongDarioOrderOneOrigin_of_supercriticalBondCorrectorInput`).

| Lean declaration | Statement |
| --- | --- |
| [`latticeHarmonicCubicPoly`, `tensorCubicPart`, `fwd_fwd_fwd_tensorCubicPart`, `latticeLaplacian_tensorCubicPart`, `corrTensor`](PercolationClusterHomogenization/Proofs/Regularity/GeneralLatticeCubic.lean) | the lattice harmonic cubic polynomials `q + t(x, x, x) / 6`, `t` symmetric and trace-free, `q` lattice harmonic quadratic; the cubic part `t(y − c, y − c, y − c) / 6` has third differences `t_{abe}` and lattice Laplacian `∑ₖ (∑ₐ tₐₐₖ)(y − c)ₖ`. |
| [`abs_sub_latticeHarmonicTaylorThree_le`, `harmonicRegularity_cubicPoly_latticeHarmonicClass`](PercolationClusterHomogenization/Proofs/Regularity/GeneralLatticeExcessThree.lean) | the harmonic third-order expansion at a corner with the error `C S⁴ M₄`, and the excess decay of order three of lattice harmonic functions on the balls of `ℤᵈ`. |
| [`le_componentBallL2_of_fwd3`, `polynomialComparison_latticeHarmonicCubicPoly`](PercolationClusterHomogenization/Proofs/Regularity/GeneralLatticeCubicComparison.lean) | the lower bound `|t_{abe}| ρ³ ≤ C ‖G‖_{L̲²(B_ρ)}` from mixed third differences with a step, and `PolynomialComparison` for `Ā_2 ≤ Ā_3` with degree `3`. |
| [`armstrongDario_lemma_7_2_two_latticeHarmonicD`, `armstrongDario_lemma_7_3_two_latticeHarmonicD`](PercolationClusterHomogenization/Proofs/Regularity/GeneralLatticeKIterationTwo.lean) | AD Lemma 7.2 at `k = 2` and its Lemma 7.3 form for lattice harmonic functions on the balls of `ℤᵈ`. |
| [`abs_le_sum_abs_of_latticeHarmonicD`, `componentBallL2_le_sum_abs_of_latticeHarmonicD`](PercolationClusterHomogenization/Proofs/Regularity/GeneralLatticeMeanValue.lean) | the `ℓ^∞`–`ℓ¹` bound of lattice harmonic functions on boxes and the `ℓ²`–`ℓ¹` bound on balls, used to pass from `ℓ¹` to `ℓ²` in Step 2. |
| [`componentBallL2_coarse_sub_const_leD`, `sum_abs_coarse_sub_leD`](PercolationClusterHomogenization/Proofs/Regularity/GeneralCoarseTransfer.lean) | the crude bound of the coarse oscillation and the `ℓ¹` step of Step 2 (Cauchy–Schwarz over the fibres of the anchor map), for the partition into good cubes. |
| [`abs_latticeQuadFunD_sub_le`, `quadSlopeD_le_of_clusterCubeDensity`](PercolationClusterHomogenization/Proofs/Regularity/GeneralQuadraticLipschitz.lean) | the slope of a quadratic polynomial on boxes and the bound (7.23) of its coefficients by its oscillation on the cluster ball. |
| [`clusterExcess_two_leD`, `componentBallL2_coarse_sub_quad_leD`](PercolationClusterHomogenization/Proofs/Regularity/GeneralMesoscopicTwoSteps.lean), [`harmonicApproximation_error_leD`](PercolationClusterHomogenization/Proofs/Regularity/GeneralMesoscopicTwoTop.lean), [`coarse_top_boundsD`](PercolationClusterHomogenization/Proofs/Regularity/GeneralMesoscopicTwoTopBounds.lean) | Steps 1 and 2 of the proof of Lemma 7.3 ((7.21)–(7.23)) and the top-scale bounds. |
| [`mesoscopicDegreeTwo_coreD`](PercolationClusterHomogenization/Proofs/Regularity/GeneralMesoscopicTwoMain.lean) | (7.18) at `k = 2` for one configuration, on `[r₀X, R/2]`, from Lemma 7.1 in the form of the proof of Lemma 7.3, partition cubes of side `S'` in `B_R` with `(4√d S')^{d/2} ≤ c R^{α/2}`, `√d S' ≤ R/4`, moments `∑ 3^s ≤ K₁ R^d`, `∑ 3^{ds} ≤ K₂ R^d`, and the density of the cluster in cubes. |
| [`cube_boundsD`, `mesoscopicDegreeTwoAt_holds`, `armstrongDarioMesoscopicDegreeTwo_holds`](PercolationClusterHomogenization/Proofs/Regularity/GeneralMesoscopicDegreeTwo.lean) | the bounds on the partition cubes in `B_R` from the minimal scales (exponents `t = 1`, `t = d` and `t = d²/α`), and (7.18) at `k = 2` almost surely, with `δ = α/2`, in every dimension. |
| [`CorrectorSublinearL2At`, `orderOneEndpointData_clusterL2`, `orderOneOrigin_of_mesoscopicDegreeTwoAt_of_sublinear`, `armstrongDarioOrderOneOrigin_of_correctorSublinear`](PercolationClusterHomogenization/Proofs/Regularity/OrderOneOriginSublinear.lean) | (1.18) for one dimension and law; the endpoint data with the lift bound in `L̲²`; Theorem 2 (iii) at `k = 1` from (7.18) and (1.18). |
| [`excess_two_le_of_slopeAsymptotics`, `quadSlopeD_mul_le_clusterBallVolumeL2`, `exists_const_sublinear_of_excess`, `correctorSublinearL2At_of_correctedPlanes`, `armstrongDarioOrderOneOrigin_of_supercriticalBondCorrectorInput`](PercolationClusterHomogenization/Proofs/Regularity/CorrectorSublinearFromRegularity.lean) | the excess of order two of a corrected plane of slope `q` on `B_r`, `r ≥ X`, is at most `A 5^d |q|₁ r^{1−δ}` (letting `R → ∞` in (7.18)); the bound (7.23) in the normalized `L²` norm; the telescoping of the near-best harmonic quadratic polynomials on the balls `B_{2^k X}`; (1.18) with a minimal scale of class `O_s` in every dimension; Theorem 2 (iii) at `k = 1` from the existence of the corrected planes. |

The thirty-one reports for the declarations of this section (two groups) are in
[`Audit/Axioms.lean`](Audit/Axioms.lean) and depend only on `propext`, `Classical.choice` and `Quot.sound`.

Departures from Armstrong and Dario:

- **`Ā_3`.** The approximating class of degree three is the lattice harmonic cubic polynomials. The harmonic
  third-order expansion at a corner `c` is the cubic part of the third differences of `f` at `c` with the
  trace removed by `corrTensor`, plus the harmonic second-order expansion of the remainder; the trace is a
  sum of fourth differences because the first differences of `f` are harmonic.
- **The `ℓ^∞`–`ℓ¹` bound on balls.** The bound on a ball `B_ρ` uses the box bound on a box centred at each
  point of `B_ρ`, of half-side `⌊ρ/√d⌋`, inside `B_{4ρ}`.
- **The partition cubes.** The sides of the partition cubes in `B_R` are bounded by `9 R^{α/d}` and the
  moments of orders one and `d` by `9^d K R^d`, from Proposition 2.4 with the exponents `t = 1`, `d` and
  `d²/α`; the loss `(R^{α/d})^{d/2} = R^{α/2}` of the crude bound of the coarse oscillation at the top scale
  is absorbed by the factor `(4T)^{−α}` of the harmonic approximation error, leaving `δ = α/2` as in the plane.
- **Theorem 2 (iii) at `k = 1`.** The lifts of the affine functions are the functions of (1.18) for the slopes
  `eᵢ`, whose correctors are at most `ε t / √d` in `L̲²(𝒞_∞ ∩ B_t)` above the scale `(C √d / ε + 1)^{1/δ}`;
  the endpoint iteration of the section on regularity of order one uses them in `L̲²`.
- **(1.18) from (7.18).** AD prove (1.18) as Armstrong, Kuusi and Mourrat, Proposition 3.1, by constructing
  the corrected planes from the approximations of affine functions given by Theorem 1, with the minimal scale
  of the flatness (5.33); in every dimension (5.33) is proved here in expectation only. Instead (1.18) is
  derived from (7.18) at `k = 2` and the existence of the corrected planes: for a corrected plane `u` of slope
  `q`, letting `R → ∞` in (7.18) with `‖u‖_{L̲²(B_R)} ≤ C (|q|₁ + o(1)) R` bounds its excess of order two on
  `B_r` by `C |q|₁ r^{1−δ}`; the near-best harmonic quadratic polynomials on the balls `B_{2^k X}` then have
  slopes converging to `q` and quadratic parts converging to `0`, with increments bounded by (7.23), and the
  telescoping gives `‖u − q · x − c‖_{L̲²(B_r)} ≤ C |q|₁ r^{1−δ}` for `r ≥ X`. The minimal scale is that of (7.18)
  and of the density of the cluster in cubes, of class `O_s`, and `δ` is `min(α/2, 1/2)`.

## Regularity of order one at the origin from the mesoscopic estimate

`Rigidity.External.ArmstrongDarioOrderOneOrigin` (Theorem 2.4, part (iii) at `k = 1`; AD Theorem 2(iii)
at `k = 1`) is a theorem from one new hypothesis and two inputs that are already assumed:
[`ArmstrongDarioMesoscopicDegreeTwo`](PercolationClusterHomogenization/Proofs/Regularity/OrderOneOrigin.lean), AD Lemma 7.3, display (7.18) at `k = 2`
for bond percolation at the origin, with `Ā₂` the harmonic quadratic polynomials and the normalization
`r^{−d/2} ‖·‖_{L²(𝒞_∞ ∩ B_r)}`, together with `Rigidity.External.CorrectorQuantitativeInput` and
`LatticeProb.External.SupercriticalBondCorrectorInput`. The mesoscopic estimate itself is proved in every
dimension `d ≥ 2` (`armstrongDarioMesoscopicDegreeTwo_holds`, see
[Lemma 7.3 at k = 2 in every dimension](#lemma-73-at-k--2-in-every-dimension)), and the two corrector
inputs are replaced there by the sublinearity (1.18) of the correctors
(`armstrongDarioOrderOneOrigin_of_correctorSublinear`), and (1.18) by the existence of the corrected planes, the
first part of `LatticeProb.External.SupercriticalBondCorrectorInput`
(`armstrongDarioOrderOneOrigin_of_supercriticalBondCorrectorInput`); in dimension two (7.18) is also proved from the
estimates on squares of Lemma 7.1 (see
[Lemma 7.3 at k = 2 and regularity of order one at the origin in dimension two](#lemma-73-at-k--2-and-regularity-of-order-one-at-the-origin-in-dimension-two)).

| Lean declaration | Statement |
| --- | --- |
| [`Rigidity.Proofs.Regularity.armstrongDarioOrderOneOrigin_of_mesoscopicDegreeTwo`](PercolationClusterHomogenization/Proofs/Regularity/OrderOneOrigin.lean) | `ArmstrongDarioOrderOneOrigin` from `ArmstrongDarioMesoscopicDegreeTwo`, `CorrectorQuantitativeInput` and `SupercriticalBondCorrectorInput`. |
| [`Rigidity.Proofs.Regularity.ballExcess_le_of_clusterBallVolumeL2`](PercolationClusterHomogenization/Proofs/Regularity/OrderOneOrigin.lean) | the change of normalization from `r^{−d/2} ‖·‖_{L²}` to the ball excess, under the volume comparison `K` of the cluster balls, with the constant multiplied by `√K`. |
| [`Rigidity.Proofs.Regularity.orderOneEndpointData_cluster`](PercolationClusterHomogenization/Proofs/Regularity/ClusterOrderOne.lean), [`clusterLiftMap_mem_harmonicGrowthSpace`](PercolationClusterHomogenization/Proofs/Regularity/ClusterOrderOne.lean) | the hypotheses of the endpoint iteration on the cluster: the lifts of the affine functions by the corrected planes, with relative error `C t^{−1/2}` on `B_t` (absolute error `C t^{1/2}`), the trace-free quadratic polynomials, and the comparison of sizes from the density of the infinite cluster in cubes. |
| [`Rigidity.Proofs.Regularity.weighted_endpoint_step`](PercolationClusterHomogenization/Proofs/Regularity/OrderOneEndpoint.lean), [`orderOneEndpoint_step`](PercolationClusterHomogenization/Proofs/Regularity/OrderOneEndpoint.lean), [`orderOneEndpoint_iterate`](PercolationClusterHomogenization/Proofs/Regularity/OrderOneEndpoint.lean), [`orderOneEndpoint_fit`](PercolationClusterHomogenization/Proofs/Regularity/OrderOneEndpoint.lean), [`exists_forall_le_of_orderOneEndpoint`](PercolationClusterHomogenization/Proofs/Regularity/OrderOneEndpoint.lean) | the endpoint iteration for abstract data: one step at the endpoint of the scale range, the product of the step factors bounded by `exp(c r^{−δ}/(1 − θ^δ))`, the fit `N_t(u − Lℓ₀) ≤ C (t/R)² N_R(u)` at each radius `t ∈ [𝒳, R/2]`, and one lifted affine function `Lℓ` for all such radii. |

`ArmstrongDarioMesoscopicDegreeTwo` is a definition of a proposition, not an axiom. The nine theorems of the
table and the definition, which have axiom reports in [`Audit/Axioms.lean`](Audit/Axioms.lean),
depend only on `propext`, `Classical.choice` and `Quot.sound`.

Departures from Armstrong and Dario:

- **The deduction of Theorem 2(iii).** AD deduce Theorem 2 from Lemma 7.3 through Proposition 3.1 of
  Armstrong, Kuusi and Mourrat, which lifts the polynomials of degree two. Here an endpoint iteration is
  used, which lifts only the affine functions, and the quadratic coefficient stays an ordinary trace-free
  quadratic polynomial; the case `k = 0` (order zero) is not used.
- **The lifts.** The affine functions are lifted by the corrected planes of slope `e_i` normalized at a vertex
  `a_0` of the cluster in `B_{X−1}` (`SupercriticalBondCorrectorInput`), with the error
  `|g_i − x_i| ≤ C t^{1/2}` from `CorrectorQuantitativeInput`, with the edge `(a_0, a_1)` in `B_X`.
  The literature proof of `CorrectorQuantitativeInput` (DG, Proposition 2.12) rests on the regularity theory of
  AD, so this route cannot later serve as a proof of that input.
- **Normalization.** The statement (7.18) is used with `|B_r| = r^d`; the Lebesgue measure
  `ω_d r^d` gives the same statement, and `Ā₂` is the space of the trace-free quadratic polynomials, as the
  homogenized matrix is a multiple of the identity.
- **The random scale.** `X = c_0 max(X_{(7.18)}, M_cube, M_corr(0), 1)` with `c_0` deterministic, and the
  exponent `s` is the minimum of the three exponents.

## Order-zero regularity and the planar corrector input from Lemma 7.1

Two reductions of the planar inputs are proved in
[`PercolationClusterHomogenization/Proofs/Regularity/`](PercolationClusterHomogenization/Proofs/Regularity/), together with deterministic steps of the proof of
AD Lemma 7.1 in dimension two. Lemma 7.1 itself, with the estimates on squares
(`PlanarSquareEstimatesTwo`), is proved in [Lemma 7.1 and the order-zero regularity in dimension two from Theorem 1](#lemma-71-and-the-order-zero-regularity-in-dimension-two-from-theorem-1). The bound on the
scales of the partition cubes (`PlanarPartitionSizeScale`) follows from the minimal scales of Proposition 2.4
(`planarPartitionSizeScale_of_partCubeMoments`, see
[Lemma 7.3 at k = 2 and regularity of order one at the origin in dimension two](#lemma-73-at-k--2-and-regularity-of-order-one-at-the-origin-in-dimension-two)).

* **Theorem 2.4 (iii) at `k = 0` in dimension two** (`ArmstrongDarioOrderZeroTwo`, AD Theorem 2(iii) at `k = 0`) from
  `PlanarHarmonicApproximationTwo`, the statement of Lemma 7.1: for `𝔭_c(2) < p < 1` there are `s, θ, A, α, K`
  and a measurable scale `X ≥ 1` with `X ≤ O_s(θ)` such that almost surely, for every `R` with `A X ≤ R` and
  every `u` harmonic on `𝒞_∞ ∩ B_R`, the coarsening `[u]_𝒫(x) = u(anchor of the planar partition cube of x)`
  satisfies the harmonic approximation against the lattice harmonic functions on the balls of `ℤ²`, and its
  `L²` comparison with `u` and with constants holds on the balls.
* **`PlanarHarmonicApproximationTwo` from the estimates on squares.**
  `planarHarmonicApproximationTwo_of_squareEstimates` derives it from `PlanarSquareEstimatesTwo p` (the
  estimate (7.7), the `L²` form of (7.8) and the bound of Step 2 for constant `w`, on the squares `□_j` above a
  minimal scale `X ≤ O_s(θ)`, for the functions harmonic on balls of `𝒞_∞`) and `PlanarPartitionSizeScale p`
  (the partition cubes of the vertices of `□_m` have scale at most `m − 2` above a minimal scale
  `M ≤ O_s(θ)`). Both are proved for `𝔭_c(2) < p < 1` (see the sections on Lemma 7.1 and on Lemma 7.3 at `k = 2`).
* **The qualitative corrector input in dimension two** (`SupercriticalBondCorrectorInputTwo`, Theorem 2.5) from `ArmstrongDarioOrderZeroTwo`,
  `PlanarCorrectedPlaneExistenceTwo` (every slope has a corrected plane on the planar infinite cluster, AD
  Theorem 2(ii) at `k = 1`, with the sublinearity in the uniform norm of the remark after (1.19), AD18.tex:527-562,
  whose conclusion is (1.22)) and `PlanarOrderOneDimensionTwo` (`dim 𝒜₁ ≤ 3`, AD Theorem 2(i) at `k = 1`).
  The last two are proved for `𝔭_c(2) < 𝔭 < 1`, so `supercriticalBondCorrectorInputTwo_holds` is the qualitative corrector input in dimension two
  with no hypothesis (see
  [Corrected planes, the dimension of the harmonic functions of linear growth and the corrector input in dimension two](#corrected-planes-the-dimension-of-the-harmonic-functions-of-linear-growth-and-the-corrector-input-in-dimension-two)).

| Lean declaration | Statement |
| --- | --- |
| [`Rigidity.Proofs.Regularity.armstrongDarioOrderZeroTwo_of_planarHarmonicApproximation`](PercolationClusterHomogenization/Proofs/Regularity/PlanarOrderZeroInput.lean) | `PlanarHarmonicApproximationTwo → ArmstrongDarioOrderZeroTwo`; the other inputs it uses (the density of the infinite cluster in cubes and its concentration) are proved. |
| [`exists_planarOrderZeroDecay`](PercolationClusterHomogenization/Proofs/Regularity/PlanarOrderZero.lean), [`le_of_geometric_step`](PercolationClusterHomogenization/Proofs/Regularity/PlanarOrderZero.lean) | the Campanato iteration on the lattice balls of `𝒞_∞` that turns the harmonic approximation into the decay of the oscillation of `u`, and its elementary step. |
| [`planarHarmonicApproximationTwo_of_squareEstimates`](PercolationClusterHomogenization/Proofs/Regularity/PlanarHarmonicApproximationTwo.lean), [`planarHarmonicApproximationAt_of_squareEstimates`](PercolationClusterHomogenization/Proofs/Regularity/PlanarHarmonicApproximationSquares.lean), [`harmonicApproximation_of_squares`](PercolationClusterHomogenization/Proofs/Regularity/PlanarHarmonicApproximationBalls.lean) | Lemma 7.1 in dimension two from the estimates on the squares `□_j`, by the iteration of Step 4 (`le_sum_squareIterCoeff`) and the comparison of the norms on squares and on lattice balls (`componentBallL2_le_squareL2`, `squareL2_le_componentBallL2`). |
| [`mem_clusterVertices_succ`](PercolationClusterHomogenization/Proofs/Regularity/PlanarClusterInclusions.lean), [`mem_supp_of_mem_clusterVertices`](PercolationClusterHomogenization/Proofs/Regularity/PlanarClusterInclusions.lean) | the inclusions of the clusters used in the proof: `𝒞_*(□_j) ⊆ 𝒞_∞` for a resolved square meeting `𝒞_∞`, and `𝒞_∞ ∩ □_m ⊆ 𝒞_*(□_{m+1})` when the partition scales on `□_m` are at most `m − 2`. |
| [`clusterRestrictTo_mem_clusterHarmonic`](PercolationClusterHomogenization/Proofs/Regularity/PlanarClusterRestriction.lean), [`clusterForm_clusterRestrictTo_le`](PercolationClusterHomogenization/Proofs/Regularity/PlanarClusterRestriction.lean) | the restriction of a function harmonic on `𝒞_∞` to `𝒞_*(V)`, for a resolved `V` with `𝒞_*(V) ⊆ 𝒞_∞`, is harmonic there, and the Caccioppoli inequality from `□_{n+1}` to `□_n` for it. |
| [`supercriticalBondCorrectorInputTwo_of_orderOne`](PercolationClusterHomogenization/Proofs/Regularity/PlanarCorrectorReduction.lean), [`eq_zero_of_slopeAsymptotics_zero`](PercolationClusterHomogenization/Proofs/Regularity/PlanarCorrectorReduction.lean) | `ArmstrongDarioOrderZeroTwo → PlanarCorrectedPlaneExistenceTwo → PlanarOrderOneDimensionTwo → SupercriticalBondCorrectorInputTwo`, with the fact that on a cluster with the cap density the zero function determines its slope. |

The nineteen reports for the declarations of this section are in
[`Audit/Axioms.lean`](Audit/Axioms.lean).

Departures from Armstrong and Dario:

- **The lattice route.** `Ā` is the space of the lattice harmonic functions on the balls of `ℤ²` (the discrete
  `u_hom` of the Dirichlet problem section, with `ā = σ I`), not the continuum `ā`-harmonic functions; the
  coarsening `[u]_𝒫(x)` is `u` at the anchor of the planar partition cube of `x`, with `u` extended by `0` off the
  cluster.
- **Order zero.** `ArmstrongDarioOrderZeroTwo` is obtained from the lattice form of Lemma 7.2 at `k = 0` by a
  Campanato iteration, and the transfer from `[u]_𝒫` to `u` by the iteration over the radii `A^k s`.

Misprint in the source whose meaning is clear: in the iteration of Step 4 of the proof of Lemma 7.1
(AD18.tex:5292-5316) the squares are `□_{m+3(k+1)}`, with the factor `3^{−k(m + 3(k+1)/2)}`, where
AD18.tex:5137-5146 prints `□_{m+3k}`. It does not affect Lemma 7.3.

## Lemma 7.3 at k = 2 and regularity of order one at the origin in dimension two

AD Lemma 7.3, display (7.18) at `k = 2`, is proved for planar bond percolation
(`ArmstrongDarioMesoscopicDegreeTwoPlanar`, the planar case of `ArmstrongDarioMesoscopicDegreeTwo`) from the
estimates on squares of the proof of Lemma 7.1 (`PlanarSquareEstimatesTwo`). With it,
`Rigidity.External.ArmstrongDarioOrderOneOriginTwo` (AD Theorem 2(iii) at `k = 1`, at the origin, in the plane)
is proved from `PlanarSquareEstimatesTwo`, Theorem 1 of Dario in dimension two (`DarioOptimalCorrectorTwo`),
`PlanarCorrectedPlaneExistenceTwo` and `PlanarOrderOneDimensionTwo`; the estimates on squares are proved
in [Lemma 7.1 and the order-zero regularity in dimension two from Theorem 1](#lemma-71-and-the-order-zero-regularity-in-dimension-two-from-theorem-1), and the last two in
[Corrected planes, the dimension of the harmonic functions of linear growth and the corrector input in dimension two](#corrected-planes-the-dimension-of-the-harmonic-functions-of-linear-growth-and-the-corrector-input-in-dimension-two),
so that only `DarioOptimalCorrectorTwo` is a hypothesis (`armstrongDarioOrderOneOriginTwo_of_dario`,
`armstrongDarioOrderOneOriginTwo_of_darioOptimalCorrector`). The other inputs are proved: the minimal
scales of AD Proposition 2.4 (`Rigidity.Proofs.Cluster.planarMinimalScales_holds`), which also give the
hypothesis `PlanarPartitionSizeScale` of Lemma 7.1, and the density of the infinite cluster in cubes.

The proof follows AD on the lattice. Lemma 7.2 at `k = 2` is applied to the coarsening `[u]_𝒫` on the balls of
`ℤ²`, with the lattice harmonic functions as `Ā`, the lattice harmonic quadratic functions as `Ā₂` and the
lattice harmonic cubic polynomials as `Ā₃`, up to the top scale `T = R/(8A)`; the excesses of `[u]_𝒫` are then
transferred to `u` on the cluster balls (Steps 1 and 2 of the proof of Lemma 7.3, (7.21)–(7.23)).

| Lean declaration | Statement |
| --- | --- |
| [`Rigidity.Proofs.Regularity.armstrongDarioOrderOneOriginTwo_of_squareEstimates`](PercolationClusterHomogenization/Proofs/Regularity/PlanarOrderOneOriginInputs.lean) | `ArmstrongDarioOrderOneOriginTwo` from `PlanarSquareEstimatesTwo`, `DarioOptimalCorrectorTwo`, `PlanarCorrectedPlaneExistenceTwo` and `PlanarOrderOneDimensionTwo`. |
| [`armstrongDarioMesoscopicDegreeTwoPlanar_of_squareEstimates`](PercolationClusterHomogenization/Proofs/Regularity/PlanarOrderOneOriginInputs.lean), [`planarHarmonicApproximationTwo_of_squareEstimates_holds`](PercolationClusterHomogenization/Proofs/Regularity/PlanarOrderOneOriginInputs.lean) | (7.18) at `k = 2` in the plane, and `PlanarHarmonicApproximationTwo`, from `PlanarSquareEstimatesTwo` alone. |
| [`planarPartCubeMoments_holds`](PercolationClusterHomogenization/Proofs/Regularity/PlanarOrderOneOriginInputs.lean), [`planarPartitionSizeScale_of_partCubeMoments`](PercolationClusterHomogenization/Proofs/Regularity/PlanarOrderOneOriginInputs.lean), [`planarCoarseHarmonicApproximationTwo_iff`](PercolationClusterHomogenization/Proofs/Regularity/PlanarOrderOneOriginInputs.lean) | the moments and the maxima of the sizes of the planar partition cubes on `□_m` above a minimal scale (part of Proposition 2.4), the bound `PlanarPartitionSizeScale` on their scales (with `t = 1`, `α = 1/2`, above `max(M, 81)`), and the identity of the two statements of Lemma 7.1 in dimension two. |
| [`mesoscopicDegreeTwoAt_of_inputs`](PercolationClusterHomogenization/Proofs/Regularity/PlanarMesoscopicDegreeTwo.lean), [`armstrongDarioMesoscopicDegreeTwoPlanar_of_inputs`](PercolationClusterHomogenization/Proofs/Regularity/PlanarMesoscopicDegreeTwo.lean), [`armstrongDarioOrderOneOriginTwo_of_inputs`](PercolationClusterHomogenization/Proofs/Regularity/PlanarMesoscopicDegreeTwo.lean) | (7.18) at `k = 2` almost surely, for one law and for every supercritical law, from Lemma 7.1 (`PlanarCoarseHarmonicApproximationTwo`) and the minimal scales of the partition cubes (`PlanarPartCubeMoments`), with `δ = α/2`; and Theorem 2(iii) at `k = 1` in the plane with the planar corrector inputs. |
| [`mesoscopicDegreeTwo_core`](PercolationClusterHomogenization/Proofs/Regularity/PlanarMesoscopicTwoMain.lean) | (7.18) at `k = 2` for one configuration, on `[r₀X, R/2]`, from Lemma 7.1 in the form of the proof of Lemma 7.3, partition cubes of side at most `c R^{α/2}` in `B_R` whose sizes have moments of orders one and two at most `K R²`, and the density of the cluster in cubes. |
| [`coarse_top_bounds`](PercolationClusterHomogenization/Proofs/Regularity/PlanarMesoscopicTwoTopBounds.lean), [`harmonicApproximation_error_le`](PercolationClusterHomogenization/Proofs/Regularity/PlanarMesoscopicTwoTopBounds.lean) | the excesses of `[u]_𝒫` over the lattice harmonic quadratic functions and over the constants at the top scale `T` bounded by the cluster excesses of `u` on `B_R` and the harmonic-approximation error at `4T`; that error bounded through the crude bound of the coarse oscillation at `R/2`. |
| [`armstrongDario_lemma_7_2_two_latticeHarmonic`](PercolationClusterHomogenization/Proofs/Regularity/LatticeKIterationTwo.lean), [`armstrongDario_lemma_7_3_two_latticeHarmonic`](PercolationClusterHomogenization/Proofs/Regularity/LatticeKIterationTwo.lean) | AD Lemma 7.2 at `k = 2` and its iteration for the harmonic functions on the balls of `ℤ²`, from the harmonic-approximation hypothesis alone. |
| [`harmonicRegularity_three_latticeHarmonicClass`](PercolationClusterHomogenization/Proofs/Regularity/LatticeHarmonicExcessThree.lean), [`polynomialComparison_latticeHarmonicCubic`](PercolationClusterHomogenization/Proofs/Regularity/LatticeCubicComparison.lean) | the excess decay of order three of the harmonic functions on the balls of `ℤ²` (harmonic third-order expansion at a corner and fourth differences), and the comparison of the excesses of the lattice harmonic cubic polynomials over the harmonic quadratic functions on two balls (third differences). |
| [`componentBallL2_le_sum_abs_of_latticeHarmonic`](PercolationClusterHomogenization/Proofs/Regularity/LatticeHarmonicMeanValue.lean) | the `ℓ^∞`–`ℓ¹` bound `‖g‖_{L̲²(B_ρ)} ≤ C ρ^{−2} Σ_{B_{4ρ}} \|g\|` for `g` lattice harmonic on `B_{4ρ}`, by an absorption over boxes. |
| [`orderOneOrigin_of_mesoscopicDegreeTwoAt`](PercolationClusterHomogenization/Proofs/Regularity/OrderOneOriginTwo.lean), [`armstrongDarioOrderOneOriginTwo_of_mesoscopicDegreeTwoPlanar`](PercolationClusterHomogenization/Proofs/Regularity/OrderOneOriginTwo.lean) | the reduction of Theorem 2(iii) at `k = 1` to (7.18) at `k = 2` for one dimension and one law, and its planar case. |
| [`armstrongDario_lemma_7_2_two_planar`](PercolationClusterHomogenization/Proofs/Regularity/PlanarHarmonicRegularityThree.lean), [`armstrongDario_lemma_7_3_two_planar`](PercolationClusterHomogenization/Proofs/Regularity/PlanarHarmonicRegularityThree.lean) | AD Lemma 7.2 at `k = 2` and its iteration in the plane for the continuum norms, with the harmonic cubic polynomials as `Ā₃`. |

The twenty-one reports for the declarations of this section are in
[`Audit/Axioms.lean`](Audit/Axioms.lean); they depend only on `propext`, `Classical.choice` and
`Quot.sound`.

Departures from Armstrong and Dario:

- **The lattice route.** As for Lemma 7.1, `Ā` is the space of the lattice harmonic functions on the balls of
  `ℤ²`, and `Ā₃` is the space of the lattice harmonic cubic polynomials. The passage from the `L²` excess of
  `[u]_𝒫` to its `L¹` excess (the display after (7.19), from (7.11)) uses the `ℓ^∞`–`ℓ¹` bound of lattice
  harmonic functions.
- **The exponent.** `δ = α′/2` with `α′ = min(α, 1)` and `α` the exponent of Lemma 7.1; the
  harmonic-approximation hypothesis for `α` implies it for `α′` above the scale `1`.
- **The order of the steps.** The Lipschitz bound `D̃_0(s) ≤ C s R^{−1} D̃_0(R)` (the case `k = 0` of the same
  argument) is proved first, by an induction over the scales `s, As, A²s, …`; it bounds the coarsening error
  `K s^{−1} D̃_0(As)` of (7.8) in Step 1, for `k = 0` and `k = 2`.
- **The random scale.** `X = c₀ max(X_{L7.1}, M₁, M₂, M_cube)` with `c₀` deterministic, `M₁`, `M₂` the minimal
  scales of the moments of orders one and two of the sizes of the partition cubes with the exponent `α′/2`, and
  `M_cube` the scale of the density of the cluster in cubes.

A step of the source is repaired. After (7.19), AD18.tex:5525-5528 states
`D_k(cR) ≤ C inf_w ‖[u]_𝒫 − w‖_{L̲¹(B_{cR})}` "using (7.11)"; but (7.11) has a second term, the
harmonic-approximation error `inf_v ‖[u]_𝒫 − v‖_{L̲²}` at the top scale, which is dropped. By (7.2) that error
contains `sup_{s ∈ [Ac′R, R]} D_0([u]_𝒫; s)/s`, and the term `D_0(cR)/(cR)` of (7.19) and (7.20) is not bounded
by `D̃_0(R)/R` in Step 3 either. Here the coarse oscillations at the top scales are bounded crudely through the
largest partition cube in `B_R`, of side at most `c R^{α′/2}` above the minimal scale
(`harmonicApproximation_error_le`); the loss `R^{α′/2}` is absorbed by the factor `(4T)^{−α′}` of the
harmonic-approximation error, which leaves `δ = α′/2` in (7.18).

## Corrected planes, the dimension of the harmonic functions of linear growth and the corrector input in dimension two

For `𝔭_c(2) < 𝔭 < 1` the qualitative corrector input `SupercriticalBondCorrectorInputTwo` (Theorem 2.5, qualitative part) is proved with no further
hypothesis, in [`PercolationClusterHomogenization/Proofs/Regularity/`](PercolationClusterHomogenization/Proofs/Regularity/), by the route of Armstrong, Kuusi and
Mourrat (arXiv:1602.00512, called AKM2 here, numbered as in that paper), Proposition 3.1, Steps 3 and 4, which AD18.tex:5658
cites for Theorem 2 (i)–(iii) at `k = 1`.

* **The corrected planes** (`PlanarCorrectedPlaneExistenceTwo`, AD Theorem 2 (ii) at `k = 1`, with the sublinearity in the
  uniform norm of the remark after (1.19), AD18.tex:527-562). From the approximation of affine functions on the balls
  `B_{3^m}` of the cluster by harmonic functions `u_m` with `‖u_m − q·x‖ ≤ K |q|₁ 3^{m(1−δ)}`
  (`PlanarAffineApproximationAeTwo`), the corrector of the slope `q` is the diagonal limit of the `u_m`, by the telescoping
  bound and the Lipschitz estimate at the origin of the order-zero regularity (`exists_harmonic_of_approximations`, Step 3 of
  AKM2 Proposition 3.1). This gives (1.18), `|χ_q|` in `L̲²(𝒞_∞ ∩ B_r)` at most `C |q| r^{1−δ}` above a scale, with the scale
  almost surely finite (`PlanarCorrectorSublinearL2AeTwo`), and then the bound in the uniform norm
  (`abs_corrector_le_at_scale`, `componentSlopeAsymptotics_of_scales`).
* **The approximation of affine functions** (`planarAffineApproximationAeTwo_of_minimalScales`) by the maximizers of `ν`:
  `u_m = q₀ v(·, □_{j+3}, e₀) + q₁ v(·, □_{j+3}, e₁) − c` on `B_{3^{j+1}}`, with the bound on the energy of `ν`
  (`clusterForm_planarNuSolution_le`, `ν ≤ (9/4)|ξ|₁²`), the coarsening errors by Lemma 3.2 with reach scales at most the
  scale `D` (`sum_sq_extend_sub_coarsen_le`), the flatness of the combination (`sum_sq_coarsen_combo_le`), and (5.33)
  (AD18.tex:3413), proved from Lemmas 5.5 and 5.8, in expectation, with the geometric decay of `τ_n` from Lemma 5.10; all are
  proved in the sections on those lemmas above.
* **`dim 𝒜₁ ≤ 3`** (`planarOrderOneDimensionTwo_of_mesoscopic`, AD Theorem 2 (i) at `k = 1`), from (7.18) at `k = 2` of
  Lemma 7.3 (AD18.tex:5490-5497), the density of the cluster in cubes and the existence of the corrected planes: for one
  configuration, every `u ∈ 𝒜₁` is `a + Σᵢ ξᵢ gᵢ` for the corrected planes `gᵢ` of slopes `eᵢ`
  (`eq_clusterLiftMap_of_orderOne`, Step 4 of AKM2 Proposition 3.1), so `𝒜₁` lies in the range of a linear map from
  `ℝ × ℝ²`.
* **The inputs are discharged in dimension two** (`Rigidity/Proofs/Regularity/PlanarCorrectorHolds.lean`). The statement
  `MesoscopicDegreeTwoPlanarInput` used for the dimension is `ArmstrongDarioMesoscopicDegreeTwoPlanar` (by `Iff.rfl`,
  `mesoscopicDegreeTwoPlanarInput_iff`), and (7.18) at `k = 2` follows from the estimates on squares
  (`mesoscopicDegreeTwoPlanarInput_holds`, from `planarSquareEstimatesTwo_holds`); the minimal scales are
  `planarMinimalScalesTwo_holds` and the order-zero regularity `armstrongDarioOrderZeroTwo_holds`. Hence
  `planarCorrectedPlaneExistenceTwo_holds`, `planarOrderOneDimensionTwo_holds`, `supercriticalBondCorrectorInputTwo_holds`,
  `supercriticalBondGreenColumnExistenceTwo_holds` (by `supercriticalBondGreenColumnExistenceTwo_of_correctorInput`), and
  `armstrongDarioOrderOneOriginTwo_of_darioOptimalCorrector` from `DarioOptimalCorrectorTwo` alone. There is no circularity: (7.18)
  at `k = 2` uses the estimates on squares, not the corrector estimate.
  `darioOptimalCorrectorTwo_of_oscillation` is Theorem 1 of Dario with the qualitative corrector input and the order-zero regularity discharged.

| Lean declaration | Statement |
| --- | --- |
| [`exists_planar_all_centres_constant_approximation`](PercolationClusterHomogenization/Proofs/Regularity/PlanarCorrectorL2.lean), [`ae_eventually_scale_le_three`](PercolationClusterHomogenization/Proofs/Regularity/PlanarScaleMaxima.lean) | the order-zero approximation by constants at every centre of the ball, and the almost sure bound of the minimal scales over the triadic boxes at all large scales. |
| [`abs_corrector_le_at_scale`](PercolationClusterHomogenization/Proofs/Regularity/PlanarCorrectorSupNorm.lean), [`componentSlopeAsymptotics_of_scales`](PercolationClusterHomogenization/Proofs/Regularity/PlanarCorrectorSupNorm.lean), [`planarCorrectedPlaneExistenceTwo_of_sublinearL2`](PercolationClusterHomogenization/Proofs/Regularity/PlanarCorrectedPlaneExistence.lean), [`supercriticalBondCorrectorInputTwo_of_sublinearL2`](PercolationClusterHomogenization/Proofs/Regularity/PlanarCorrectedPlaneExistence.lean) | the corrector bounded uniformly on a box by powers of the minimal scale, from (1.18) and the Lipschitz estimate; the sublinearity in the uniform norm; the corrected planes and the qualitative corrector input from (1.18) with an almost surely finite scale. |
| [`exists_harmonic_of_approximations`](PercolationClusterHomogenization/Proofs/Regularity/PlanarCorrectorConstruction.lean), [`planarCorrectorSublinearL2Two_of_affineApproximation`](PercolationClusterHomogenization/Proofs/Regularity/PlanarCorrectorFromApproximation.lean), [`planarCorrectedPlaneExistenceTwo_of_affineApproximation`](PercolationClusterHomogenization/Proofs/Regularity/PlanarCorrectorFromApproximation.lean), [`planarCorrectedPlaneExistenceTwo_of_affineApproximationAe`](PercolationClusterHomogenization/Proofs/Regularity/PlanarCorrectorFromApproximation.lean) | Step 3 of AKM2 Proposition 3.1: the harmonic function on the cluster from approximations on growing balls, (1.18), and the corrected planes. |
| [`clusterForm_planarNuSolution_le`](PercolationClusterHomogenization/Proofs/Regularity/PlanarNuEnergy.lean), [`sum_sq_extend_sub_coarsen_le`](PercolationClusterHomogenization/Proofs/Regularity/PlanarNuEnergy.lean), [`sum_sq_coarsen_combo_le`](PercolationClusterHomogenization/Proofs/Regularity/PlanarNuEnergy.lean), [`affineApproximation_at_scale`](PercolationClusterHomogenization/Proofs/Regularity/PlanarAffineApproximationNu.lean), [`radicand_le`](PercolationClusterHomogenization/Proofs/Regularity/PlanarAffineApproximationNu.lean) | the energy of the maximizers of `ν` and of their combinations, their coarsening errors, and the approximation of affine functions at one scale. |
| [`ae_eventually_planarNuFlatness_le`](PercolationClusterHomogenization/Proofs/Regularity/PlanarNuFlatnessAS.lean), [`planarAffineApproximationAeTwo_of_nuFlatness`](PercolationClusterHomogenization/Proofs/Regularity/PlanarAffineApproximationNu.lean), [`planarCorrectedPlaneExistenceTwo_of_nuFlatness`](PercolationClusterHomogenization/Proofs/Regularity/PlanarAffineApproximationNu.lean), [`planarAffineApproximationAeTwo_of_minimalScales`](PercolationClusterHomogenization/Proofs/Regularity/PlanarAffineApproximationHolds.lean), [`planarCorrectedPlaneExistenceTwo_of_minimalScales`](PercolationClusterHomogenization/Proofs/Regularity/PlanarAffineApproximationHolds.lean) | the Markov inequality and the Borel–Cantelli lemma for the flatness (5.33) in expectation, giving an almost sure bound at all large scales; the approximation of affine functions with an almost surely finite scale; the corrected planes from the minimal scales and the order-zero regularity. |
| [`eq_clusterLiftMap_of_orderOne`](PercolationClusterHomogenization/Proofs/Regularity/OrderOneLift.lean), [`planarOrderOneDimensionTwo_of_mesoscopic`](PercolationClusterHomogenization/Proofs/Regularity/PlanarOrderOneDimension.lean), [`planarOrderOneDimensionTwo_of_minimalScales`](PercolationClusterHomogenization/Proofs/Regularity/PlanarOrderOneDimension.lean), [`supercriticalBondCorrectorInputTwo_of_mesoscopic`](PercolationClusterHomogenization/Proofs/Regularity/PlanarOrderOneDimension.lean) | Step 4: every element of `𝒜₁` is a constant plus a combination of corrected planes; `dim 𝒜₁ ≤ 3`; the qualitative corrector input from (7.18) at `k = 2`, the minimal scales and the order-zero regularity. |
| [`mesoscopicDegreeTwoPlanarInput_iff`](https://github.com/nitromannitol/Percolation-Rigidity/blob/main/Rigidity/Proofs/Regularity/PlanarCorrectorHolds.lean), [`mesoscopicDegreeTwoPlanarInput_holds`](https://github.com/nitromannitol/Percolation-Rigidity/blob/main/Rigidity/Proofs/Regularity/PlanarCorrectorHolds.lean), [`planarCorrectedPlaneExistenceTwo_holds`](https://github.com/nitromannitol/Percolation-Rigidity/blob/main/Rigidity/Proofs/Regularity/PlanarCorrectorHolds.lean), [`planarOrderOneDimensionTwo_holds`](https://github.com/nitromannitol/Percolation-Rigidity/blob/main/Rigidity/Proofs/Regularity/PlanarCorrectorHolds.lean), [`supercriticalBondCorrectorInputTwo_holds`](https://github.com/nitromannitol/Percolation-Rigidity/blob/main/Rigidity/Proofs/Regularity/PlanarCorrectorHolds.lean), [`supercriticalBondGreenColumnExistenceTwo_holds`](https://github.com/nitromannitol/Percolation-Rigidity/blob/main/Rigidity/Proofs/Regularity/PlanarCorrectorHolds.lean), [`armstrongDarioOrderOneOriginTwo_of_darioOptimalCorrector`](https://github.com/nitromannitol/Percolation-Rigidity/blob/main/Rigidity/Proofs/Regularity/PlanarCorrectorHolds.lean), [`darioOptimalCorrectorTwo_of_oscillation`](https://github.com/nitromannitol/Percolation-Rigidity/blob/main/Rigidity/Proofs/Regularity/PlanarCorrectorHolds.lean) | (7.18) at `k = 2`, the corrected planes, `dim 𝒜₁ ≤ 3`, the qualitative corrector input and the Green columns in dimension two with no hypothesis beyond `𝔭_c(2) < 𝔭 < 1`; Theorem 2 (iii) at `k = 1` at the origin from `DarioOptimalCorrectorTwo` alone; Theorem 1 of Dario from the multiscale Poincaré inequality, the concentration inequality, (1.22) and Lemma 3.3. |

The thirty-two reports for the declarations of this section are in
[`Audit/Axioms.lean`](Audit/Axioms.lean).

Departures from Armstrong and Dario and from Armstrong, Kuusi and Mourrat:

- **The scale of (1.18) is almost surely finite, not `O_s`.** The flatness (5.33) is proved in expectation only. The Markov
  inequality gives `P[Φ_n ≥ (|ξ|² + 1) 9ⁿ μⁿ] ≤ C B (n + 1) μⁿ` with `μ = μ₁^{1/2}`
  (`ae_eventually_planarNuFlatness_le`), a scale with a polynomial tail, and the Borel–Cantelli lemma over
  the scales (with `τ_n ≤ K l^n`) gives a scale that is almost surely finite. This is enough for the qualitative statements
  (corrected planes, sublinearity in the uniform norm, `dim 𝒜₁ ≤ 3`) but not for the quantitative statements (1.18) and (1.22)
  with `O_s` scales. These are proved by a second route, with Lemma 5.5 and the subadditivity defect in place of `τ_k`, in
  [The quantitative sublinearity of the correctors in dimension two](#the-quantitative-sublinearity-of-the-correctors-in-dimension-two).
- **Step 4 of AKM2 Proposition 3.1 without orthogonality.** AKM2 uses the orthogonality of the `ā`-harmonic monomials to
  lift `𝒜₁`. Here the endpoint iteration of the order-one regularity gives, for each radius `R`, one lifted affine function
  `ℓ_R` with error `C (t/R)² ‖u‖_R = o(1)` for `u ∈ 𝒜₁`; the sizes of `ℓ_R` are bounded, and a limit point `ℓ` gives
  `u = Lℓ`. Only the qualitative statement that each `eᵢ` has a corrected plane is used, so the scale is almost surely finite.
- **Step 3 of AKM2 Proposition 3.1 and the remark after (1.19).** The Lipschitz estimate is used in the form of the order-zero regularity (`k = 0`) at the
  centre, Borel–Cantelli over the triadic boxes replaces the stochastic integrability, and the sublinearity in the uniform
  norm uses a staircase interpolation on `x + [0, t]²`.
- **The lattice route.** The harmonic functions in the approximation are on the balls of the cluster, and the approximation
  uses the maximizers of `ν` on `□_{j+3}` (AD Lemma 5.8 (5.33) and Lemma 5.10 in place of the energy of the continuum
  corrector), with reach at most `3^{(j+3)/4}` from the minimal scales with `α = 1/4`.

## Corrected planes in every dimension from the sublinearity (1.18)

AD Theorem 2 (ii) at `k = 1`, with the sublinearity in the uniform norm of the remark after (1.19)
(AD18.tex:527-562), is proved in every dimension `d ≥ 2` from (1.18) with an almost surely finite scale
(`correctedPlaneExistence_of_sublinearL2Ae`), and (1.18) with an almost surely finite scale from the
approximation of affine functions on growing balls (`correctorSublinearL2Ae_of_affineApproximationAe`), by
Step 3 of AKM2 Proposition 3.1 (`exists_harmonic_of_approximations`, the planar construction stated for every
`d`) and the order-zero regularity in every dimension (`armstrongDarioOrderZero_holds`). The declarations are in
the namespace `Rigidity.Proofs.Regularity.GeneralDim`.

| Lean declaration | Statement |
| --- | --- |
| [`componentCorrector`, `abs_corrector_sub_le`, `card_componentEuclideanBall_ge`, `exists_origin_constant_approximation`, `exists_all_centres_constant_approximation`](PercolationClusterHomogenization/Proofs/Regularity/GeneralCorrectorBasic.lean) | the corrector, its increments from the approximation by constants, the density of the cluster in the balls around the vertices of a box, and the order-zero regularity at the origin and, by stationarity, at every centre. |
| [`CubeAffineApproximationAe`, `CorrectorSublinearL2Ae`, `exists_corrector_of_scales`, `correctorSublinearL2Ae_of_affineApproximationAe`](PercolationClusterHomogenization/Proofs/Regularity/GeneralCorrectorFromApproximation.lean) | (1.18) with an almost surely finite scale from the approximation of affine functions on growing balls. |
| [`abs_sub_le_of_fwd_box`, `sum_coarsen_sq_le`, `abs_le_of_coarseData`](PercolationClusterHomogenization/Proofs/Regularity/GeneralCorrectorSupBound.lean) | the uniform bound at a vertex of a cluster by the open increments and the sum of squares, through the coarsening on coarse-graining data and the interpolation inequality on a box. |
| [`triScaleBox`, `ae_eventually_scale_le_three`](PercolationClusterHomogenization/Proofs/Regularity/GeneralScaleMaxima.lean) | the maximum of the minimal scales over the boxes `{|z_i| ≤ 3^{k+2}}`, almost surely for all large `k`, by Borel–Cantelli. |
| [`partitionCoarseData_card_bounds`, `abs_corrector_sub_le_of_lipschitz`, `componentBallL2_le_of_density`, `componentSlopeAsymptotics_of_scale_bound`](PercolationClusterHomogenization/Proofs/Regularity/GeneralCorrectorScaleBounds.lean) | the sizes of the regions of the coarse-graining data, the increments from the Lipschitz estimate at every centre, the ball norms, and the slope asymptotics from bounds at the triadic scales. |
| [`abs_corrector_le_at_scale`](PercolationClusterHomogenization/Proofs/Regularity/GeneralCorrectorAtScale.lean) | the uniform bound of the corrector on the box of side `3^m`. |
| [`corrector_scale_arith`, `CorrectedPlaneExistence`, `correctedPlaneExistence_of_sublinearL2Ae`](PercolationClusterHomogenization/Proofs/Regularity/GeneralCorrectedPlaneExistence.lean) | the bound `c |q|₁ E^{1-η}`, `η = δ/(2d)`, at the scale `E = 3^m`, and the corrected planes. |

The approximation of affine functions on growing balls (`CubeAffineApproximationAe d`) is proved in every
dimension (`cubeAffineApproximationAe_holds`), from the flatness (5.33) almost surely at all large scales, the
minimal scales and the density of the cluster, so the corrected planes and (1.18) hold with no hypothesis. With
`dim 𝒜₁ ≤ d + 1` from (7.18) at `k = 2` (`orderOneDimension_le`) and the Liouville theorem of order zero, the
qualitative corrector input `LatticeProb.External.SupercriticalBondCorrectorInput` is proved in every dimension
(`supercriticalBondCorrectorInput_holds`), and with it Theorem 2 (iii) at `k = 1` (`armstrongDarioOrderOneOrigin_holds`).

| Lean declaration | Statement |
| --- | --- |
| [`flatness_bracket_le`, `ae_eventually_cubeNuFlatness_le`, `cubeAhom_inv_mulVec_mulVec`](PercolationClusterHomogenization/Proofs/Regularity/GeneralNuFlatnessAS.lean) | the flatness of the maximizers of `ν` almost surely at all large scales, from (5.33) in expectation and the decay of `τ`. |
| [`harmonicOnBall_of_cubeHarmonic`, `cubeForm_cubeNuSolution_le`, `sum_sq_extend_sub_anchor_le`, `sum_sq_coarsen_combo_le`, `componentBallL2_le_of_sums`, `affineApproximation_at_scale`](PercolationClusterHomogenization/Proofs/Regularity/GeneralAffineFromNu.lean) | the approximation of affine functions on a ball by combinations of the maximizers of `ν` at one scale. |
| [`affine_scale_arith`, `cubeAffineApproximationAe_holds`, `correctorSublinearL2Ae_holds`, `correctedPlaneExistence_holds`](PercolationClusterHomogenization/Proofs/Regularity/GeneralAffineApproximationHolds.lean) | the approximation of affine functions on growing balls, (1.18) and the corrected planes, with no hypothesis. |
| [`eq_zero_of_slopeAsymptotics_zero`, `orderOneDimension_le`, `supercriticalBondCorrectorInput_holds`](PercolationClusterHomogenization/Proofs/Regularity/GeneralCorrectorInput.lean) | the slope of a function on a cluster with the cap density, `dim 𝒜₁ ≤ d + 1`, and the qualitative corrector input. |
| [`armstrongDarioOrderOneOrigin_holds`, `correctorSublinearL2At_holds`](PercolationClusterHomogenization/Proofs/Regularity/GeneralOrderOneHolds.lean) | Theorem 2 (iii) at `k = 1` and (1.18) with a minimal scale of class `O_s`, with no hypothesis. |
| [`exists_isOsBond_scale_le_three_os`, `exists_corrector_sup_os`, `CorrectorOscSublinear`, `correctorOscSublinear_holds`](PercolationClusterHomogenization/Proofs/Regularity/GeneralCorrectorOsc.lean) | the local minimal scales over the boxes and the uniform bound of the correctors above a minimal scale of class `O_s`, and (1.22) in the oscillation form, with no hypothesis. |

The seventeen further reports for the declarations of this section are in [`Audit/Axioms.lean`](Audit/Axioms.lean)
and depend only on `propext`, `Classical.choice` and `Quot.sound`.

Departures from Armstrong and Dario:

- **The approximation of affine functions.** The harmonic approximation of `q · x` at the scale `3^{j+1}` is the
  combination `Σᵢ qᵢ v(·, □_{j+3}, eᵢ)` of the maximizers of `ν` minus a constant; Lemma 3.2 is applied to each
  `v(·, □_{j+3}, eᵢ)` with the partition cubes of `□_{j+3}` of side at most `3^{(j+3)/(2d+1)}` (the minimal scales
  with the exponent `t = 2d²`), and the flatness (5.33) is used almost surely at all large scales.
- **The uniform bound.** As in the plane, the uniform norm comes from the comparison with the coarsening `[χ]_𝒫`
  along the local open paths of the partition into good cubes (the pointwise forms of Lemmas 3.2 and 3.3) and the
  interpolation inequality on a box `x + [0, t]ᵈ`, with the increments of `χ` along the open edges bounded by the
  Lipschitz estimate at their endpoints. The scales are chosen qualitatively: with `δ` the exponent of (1.18),
  the minimal scales and the partition cubes of `□_{m+3}` are at most `3 E^γ`, `γ = δ/(2d(2d+1))`, and the box has
  side `⌊E^{1-δ/d}⌋`; this gives `|χ| ≤ c |q|₁ E^{1-δ/(2d)}` on `{|x_i| ≤ E}`, enough for the slope asymptotics.
- **The scale of (1.18) is almost surely finite.** The input `CubeAffineApproximationAe d` and the conclusion
  `CorrectorSublinearL2Ae d` carry an almost surely finite scale, not a scale of class `O_s`; this suffices for the
  corrected planes.

## The quantitative sublinearity of the correctors in dimension two

For `𝔭_c(2) < 𝔭 < 1` the bound (1.18) of Armstrong and Dario (`PlanarCorrectorSublinearL2Two`) and the quantitative
sublinearity (1.22) in the oscillation form (`PlanarCorrectorOscSublinearTwo`, which is the statement
`CorrectorOscSublinearTwo` of Percolation-Rigidity, for Theorem 1 of Dario in dimension two (see its
[correspondence with Dario](https://github.com/nitromannitol/Percolation-Rigidity/blob/main/CORRESPONDENCE.md#dario)), by `Iff.rfl`,
`planarCorrectorOscSublinearTwo_iff`) are proved with minimal scales of class `O_s` and no further hypothesis, in
[`PercolationClusterHomogenization/Proofs/Regularity/`](PercolationClusterHomogenization/Proofs/Regularity/).

* **(5.33) of Lemma 5.8 above a minimal scale of class `O_s`** (`exists_planarNuFlatness_os`), from Proposition 5.2 for
  `ν` in the form `O_s` (`PlanarNuSubaddOsTwo p`). For one configuration, the flatness error of the coarsened maximizer
  of `ν(□_{n+1}, eᵢ)` is bounded by the reach, the subadditivity errors of `ν` and the constant of Lemma 5.5
  (`exists_planarFlatness_le_of_reach`): Lemma 5.5 is applied off its bad event, with the energy of the differences of the
  maximizers bounded by the subadditivity errors in place of `τ` (`planarNuDefect_le_of_errors`), the exceptional vertices
  counted by the reach, and the coarse energy and (4.26) bounded with the reach at most `(3^{n+1})^{1/40}`. This bound is
  at most `2 · 9ⁿ μⁿ` for some `μ < 1` and all large `n` (`exists_flatnessBound_le`). The bad event of Lemma 5.5 lies
  almost surely in a measurable event on the stopping sizes of the coarsely good and reverse Hölder partitions, of
  stretched-exponential probability (`exists_restrictBad_os`); with union bounds over the vertices, the subcubes and the
  scales, the exceptional event at the scale `n` has probability at most `C exp(−c 3^{nσ})`
  (`exists_measure_flatnessBad_le`), and the supremum of the `3ⁿ` on these events is of class `O_s`
  (`exists_isOsBond_of_events`).
* **(1.18) with a minimal scale of class `O_s`** (`planarAffineApproximationTwo_of_subaddOs`,
  `planarCorrectorSublinearL2Two_of_subaddOs`): the approximation of affine functions and the construction of the
  correctors of
  [Corrected planes, the dimension of the harmonic functions of linear growth and the corrector input in dimension two](#corrected-planes-the-dimension-of-the-harmonic-functions-of-linear-growth-and-the-corrector-input-in-dimension-two),
  with (5.33) above this minimal scale.
* **(1.22)** (`planarCorrectorOscSublinearTwo_of_sublinearL2`). The correctors `u₀, u₁` of the slopes `e₀, e₁` are bounded
  on the boxes of side `2N`, `N = 9 · 3^m`, by `C (3^m)^{1−7η}` above a minimal scale of class `O_s`
  (`exists_corrector_sup_os`, with the local minimal scales on the triadic boxes, `exists_isOsBond_scale_le_three`); a
  corrected plane of slope `q` is a constant plus `q₀ u₀ + q₁ u₁`, by the Liouville theorem of order zero
  (`eq_add_of_isCorrectedPlane`); and `Z_R = 2 (C + 1) max(R, 9 max(X, 1))^{1−7η}` is at most
  `18 (C + 1) R^{1−7η} max(X, 1)`, of class `O_s(C R^{1−δ})`.
* **The inputs are discharged** (`PercolationClusterHomogenization/Proofs/Regularity/PlanarCorrectorOscHolds.lean`). `PlanarNuSubaddOsTwo p` is
  the part on `ν` of Proposition 5.2 (`planar_subadd_os`, `planarNuSubaddOsTwo_holds`), the minimal scales are
  `planarMinimalScalesTwo_holds` and the order-zero regularity is `armstrongDarioOrderZeroTwo_holds`. Hence
  `planarAffineApproximationTwo_holds`, `planarCorrectorSublinearL2Two_holds` and `planarCorrectorOscSublinearTwo_holds`.
  With (1.22), Lemma 3.2 of Dario holds with no hypothesis (`darioLemmaThreeTwo_holds`, by `darioLemmaThreeTwo_of_osc`, in
  `Rigidity/Proofs/Corrector/DarioLemmaThreeTwoHolds.lean`), and Theorem 1 of Dario in dimension two and the quantitative
  corrector input of Dario and Gu (Proposition 2.12) follow from the multiscale Poincaré inequality, the concentration
  inequality and Lemma 3.3 of Dario (`darioOptimalCorrectorTwo_of_lemmaThreeThree`,
  `correctorQuantitativeInputTwo_of_lemmaThreeThree`). There is no circularity: the route uses Proposition 5.2, the
  minimal scales and the order-zero regularity, not the corrector estimate of Dario.

| Lean declaration | Statement |
| --- | --- |
| [`exists_isOsBond_of_events`](PercolationClusterHomogenization/Proofs/Regularity/PlanarStretchedScales.lean), [`exists_restrictBad_os`](PercolationClusterHomogenization/Proofs/Regularity/PlanarRestrictErrorOs.lean), [`planarNuDefect_le_of_errors`](PercolationClusterHomogenization/Proofs/Regularity/PlanarRestrictErrorOs.lean) | a minimal scale of class `O_s` from events of stretched-exponential probability; the bad event of Lemma 5.5 inside a measurable event of stretched-exponential probability; the energy of the differences of the maximizers of `ν` bounded by the subadditivity errors. |
| [`exists_planarFlatness_le_of_reach`](PercolationClusterHomogenization/Proofs/Regularity/PlanarFlatnessPathwise.lean), [`exists_flatnessBound_le`](PercolationClusterHomogenization/Proofs/Regularity/PlanarFlatnessDecay.lean), [`exists_measure_flatnessBad_le`](PercolationClusterHomogenization/Proofs/Regularity/PlanarFlatnessOs.lean), [`exists_planarNuFlatness_os`](PercolationClusterHomogenization/Proofs/Regularity/PlanarFlatnessOs.lean) | the flatness error (5.33) for one configuration by its reach and the subadditivity errors, its decay, the probability of the exceptional event at each scale, and (5.33) above a minimal scale of class `O_s`. |
| [`planarAffineApproximationTwo_of_subaddOs`](PercolationClusterHomogenization/Proofs/Regularity/PlanarAffineApproximationOs.lean), [`planarCorrectorSublinearL2Two_of_subaddOs`](PercolationClusterHomogenization/Proofs/Regularity/PlanarAffineApproximationOs.lean) | the approximation of affine functions and (1.18) with minimal scales of class `O_s`, from Proposition 5.2 for `ν` in the form `O_s`, the minimal scales and the order-zero regularity. |
| [`exists_isOsBond_scale_le_three`](PercolationClusterHomogenization/Proofs/Regularity/PlanarLocalScalesOs.lean), [`exists_corrector_sup_os`](PercolationClusterHomogenization/Proofs/Regularity/PlanarCorrectorSupOs.lean), [`eq_add_of_isCorrectedPlane`](PercolationClusterHomogenization/Proofs/Regularity/PlanarCorrectorOsc.lean), [`planarCorrectorOscSublinearTwo_of_sublinearL2`](PercolationClusterHomogenization/Proofs/Regularity/PlanarCorrectorOsc.lean), [`planarCorrectorOscSublinearTwo_of_subaddOs`](PercolationClusterHomogenization/Proofs/Regularity/PlanarCorrectorOsc.lean) | the local minimal scales on the triadic boxes, the bound of the correctors on the boxes, the corrected planes as combinations of `u₀, u₁`, and (1.22) from (1.18) and from Proposition 5.2 for `ν` in the form `O_s`. |
| [`planarNuSubaddOsTwo_holds`](PercolationClusterHomogenization/Proofs/Regularity/PlanarCorrectorOscHolds.lean), [`planarCorrectorOscSublinearTwo_iff`](PercolationClusterHomogenization/Proofs/Regularity/PlanarCorrectorOscHolds.lean), [`planarAffineApproximationTwo_holds`](PercolationClusterHomogenization/Proofs/Regularity/PlanarCorrectorOscHolds.lean), [`planarCorrectorSublinearL2Two_holds`](PercolationClusterHomogenization/Proofs/Regularity/PlanarCorrectorOscHolds.lean), [`planarCorrectorOscSublinearTwo_holds`](PercolationClusterHomogenization/Proofs/Regularity/PlanarCorrectorOscHolds.lean) | Proposition 5.2 for `ν` in the form `O_s`, the identity of the two statements of (1.22), and the approximation of affine functions, (1.18) and (1.22) with no hypothesis beyond `𝔭_c(2) < 𝔭 < 1`. |
| [`Rigidity.Corrector.correctorOscSublinearTwo_holds`](https://github.com/nitromannitol/Percolation-Rigidity/blob/main/Rigidity/Proofs/Corrector/DarioLemmaThreeTwoHolds.lean), [`darioLemmaThreeTwo_holds`](https://github.com/nitromannitol/Percolation-Rigidity/blob/main/Rigidity/Proofs/Corrector/DarioLemmaThreeTwoHolds.lean), [`darioOptimalCorrectorTwo_of_lemmaThreeThree`](https://github.com/nitromannitol/Percolation-Rigidity/blob/main/Rigidity/Proofs/Corrector/DarioLemmaThreeTwoHolds.lean), [`correctorQuantitativeInputTwo_of_lemmaThreeThree`](https://github.com/nitromannitol/Percolation-Rigidity/blob/main/Rigidity/Proofs/Corrector/DarioLemmaThreeTwoHolds.lean) | (1.22) in the form used by Dario, Lemma 3.2 of Dario with no hypothesis, and Theorem 1 of Dario and Proposition 2.12 of Dario and Gu from the multiscale Poincaré inequality, the concentration inequality and Lemma 3.3. |

The twenty-three reports for the declarations of this section are in
[`Audit/Axioms.lean`](Audit/Axioms.lean).

Departures from Armstrong and Dario:

- **(5.33) in the form `O_s`.** Lemma 5.5 and (5.33) of Lemma 5.8 are printed in expectation (AD18.tex:2936-2950,
  AD18.tex:3402-3418). The form above a minimal scale of class `O_s` is assembled from printed ingredients: the pathwise
  inequalities of the proof of Lemma 5.5, Proposition 5.2 in the form `O_s` and the minimal scales of Proposition 2.4. The
  energy of the differences of the maximizers is bounded by the subadditivity errors, not by `τ_k`, and the exceptional
  vertices are counted by the reach.
- **(1.22) from the uniform bound.** The bound in the uniform norm of the remark after (1.19) is proved with a minimal
  scale of class `O_s` by a union bound over the triadic boxes, with the Lipschitz estimate in the form of the order-zero
  regularity at the centre, and the corrected planes of every slope are reduced to those of `e₀, e₁` by the Liouville
  theorem of order zero. The exponent obtained is `R^{1−δ/4}` (`7η = δ/4`, with `δ = min(δ₁, 1)` for the exponent `δ₁`
  of (1.18)), against `r^{1−δ/2}` in the remark after (1.19) (AD18.tex:554-559). This does not affect the statement,
  which asks only for some `δ ∈ (0, 1]`.

## The subadditive quantities of Armstrong and Dario in every dimension: Lemmas 5.3 and 5.4, (5.21) to (5.24) and Step 1 of Lemma 5.10

For every `d ≥ 2` and `𝔭_c(d) < p < 1`, the following are proved in [`PercolationClusterHomogenization/Proofs/Cluster/`](PercolationClusterHomogenization/Proofs/Cluster/)
(namespace `Rigidity.Percolation`; the files `GeneralSlopeQuadratic`, `GeneralMinimalSet`, `GeneralMuEnergyDefect`,
`GeneralTauIncrements` and `GeneralFiniteVolumeMatrix`), with the quadratic forms in the slope handled by the polarization
identity (`IsSlopeQuadratic`) and by the cube quantities `cubeMu`, `cubeNu` and `cubeAhom` of the previous sections.

| Lean declaration | Statement |
| --- | --- |
| [`abs_slopeQuadratic_sub_half_le`](PercolationClusterHomogenization/Proofs/Cluster/GeneralSlopeQuadratic.lean), [`IsSlopeQuadratic.le_of_nonneg`](PercolationClusterHomogenization/Proofs/Cluster/GeneralSlopeQuadratic.lean), [`IsSlopeQuadratic.comp_mulVec`](PercolationClusterHomogenization/Proofs/Cluster/GeneralSlopeQuadratic.lean) | the deterministic gradient step behind Lemma 5.3, and the closure of slope quadratic forms under sums and linear changes of the slope. |
| [`sum_mul_le_neg_cubeMu_add_cubeNu_add_mul`](PercolationClusterHomogenization/Proofs/Cluster/GeneralMinimalSet.lean) | the homogeneous form of Corollary 4.6, (4.29): `q · ξ ≤ −μ(U, q) + ν(U, ξ) + \|q\|₁ \|ξ\|₁ Y(U)`, with `Y(U) = cubeComparisonError`. |
| [`cube_minimalset`](PercolationClusterHomogenization/Proofs/Cluster/GeneralMinimalSet.lean) | AD Lemma 5.3, (5.6), on resolved cubes, in every dimension. |
| [`exists_lintegral_cubeMuDefect_le`](PercolationClusterHomogenization/Proofs/Cluster/GeneralMuEnergyDefect.lean) | AD Lemma 5.4, (5.10), for `μ`, before summing the increments: `E[D^μ_n(U)] ≤ \|U\| (E[−μ(W)] − E[−μ(U)] + C \|q\|₁² (3^{−n/4} + exp(−c 3ⁿ)))`, `W` of scale `n ≤` that of `U`. |
| [`exists_lintegral_cubeMuDefect_le_tau`](PercolationClusterHomogenization/Proofs/Cluster/GeneralTauIncrements.lean), [`exists_lintegral_cubeNuDefect_le_tau`](PercolationClusterHomogenization/Proofs/Cluster/GeneralTauIncrements.lean) | AD Lemma 5.4, (5.10), for `μ` and for `ν`: `E[D_n(□_m)]/\|□_m\| ≤ C \|q\|² (∑_{k=n}^{m−1} τ_k + 3^{−n/4})`. |
| [`exists_cubeMuIncrement_le`](PercolationClusterHomogenization/Proofs/Cluster/GeneralTauIncrements.lean), [`exists_cubeNuIncrement_le`](PercolationClusterHomogenization/Proofs/Cluster/GeneralTauIncrements.lean), [`summable_cubeTau`](PercolationClusterHomogenization/Proofs/Cluster/GeneralFiniteVolumeMatrix.lean) | the increments (5.9) for `μ` and for `ν`, and the summability of `τ_k`. |
| [`cubeAhomInvFinite`](PercolationClusterHomogenization/Proofs/Cluster/GeneralFiniteVolumeMatrix.lean), [`half_sum_mul_cubeAhomInvFinite_eq`](PercolationClusterHomogenization/Proofs/Cluster/GeneralFiniteVolumeMatrix.lean) | the matrix `ā_n^{−1}` of (5.21) and its defining identity. |
| [`exists_cubeAhomInvFinite_bounds`](PercolationClusterHomogenization/Proofs/Cluster/GeneralFiniteVolumeMatrix.lean) | the bounds (5.22): for `n` at least some `N`, `c \|q\|² ≤ ½ q · ā_n^{−1} q ≤ C \|q\|²`. |
| [`integral_cubeCoarsePairing_cubeMuMinimizer`](PercolationClusterHomogenization/Proofs/Cluster/GeneralFiniteVolumeMatrix.lean), [`cubeCoarsePairing_cubeMuMinimizer_div`](PercolationClusterHomogenization/Proofs/Cluster/GeneralFiniteVolumeMatrix.lean) | (5.23): the expectation of the pairing of the coarse gradient at `q'` with the minimizer at `q`, divided by the volume, on the resolved cube of scale `n`, is `q' · ā_n^{−1} q`. |
| [`exists_abs_cubeMuMean_sub_le`](PercolationClusterHomogenization/Proofs/Cluster/GeneralFiniteVolumeMatrix.lean), [`exists_abs_cubeAhomInvFinite_sub_le`](PercolationClusterHomogenization/Proofs/Cluster/GeneralFiniteVolumeMatrix.lean), [`exists_abs_cubeAhomInvLimit_sub_le`](PercolationClusterHomogenization/Proofs/Cluster/GeneralFiniteVolumeMatrix.lean), [`tendsto_cubeAhomInvFinite`](PercolationClusterHomogenization/Proofs/Cluster/GeneralFiniteVolumeMatrix.lean) | (5.24): `\|E[−μ(□_n, q)] − E[−μ(□_m, q)]\| ≤ C \|q\|² (∑_{k=n}^{m−1} τ_k + 3^{−n/4})`, the same bound entrywise for `ā_n^{−1}` and `ā_m^{−1}`, and for `ā_n^{−1}` and its limit with `∑_{k ≥ n} τ_k`. |
| [`exists_cubeAhomInvFinite_mul_cubeAhomFinite`](PercolationClusterHomogenization/Proofs/Cluster/GeneralFiniteVolumeMatrix.lean), [`cubeMuMean_cubeAhomFinite_sub_le`](PercolationClusterHomogenization/Proofs/Cluster/GeneralFiniteVolumeMatrix.lean), [`cubeOmegaD_succ_le`](PercolationClusterHomogenization/Proofs/Cluster/GeneralFiniteVolumeMatrix.lean) | `ā_n^{−1}` is invertible from some scale on, `x ↦ E[−μ(□_n, x)] − ξ · x` is minimal at `x = ā_n ξ`, and the first part of Step 1 of Lemma 5.10: `D_{n+1} ≤ D_n` minus the increments of `E[ν]` at the unit vectors and of `E[−μ]` at `ā_n e_i`. |

The thirty-five reports for the declarations of this section are in [`Audit/Axioms.lean`](Audit/Axioms.lean).
The second part of Step 1 of Lemma 5.10 and the rest of Lemma 5.10, Lemmas 5.5, 5.7, 5.8, 5.9 and 5.11 and Proposition 5.2
are not yet proved in every dimension; in dimension two they are proved in the planar sections above.

Departures from Armstrong and Dario:

- **Lemma 5.3** is stated deterministically on resolved cubes, with a gradient step in place of the minimizer `q₀` (no
  `k(□)`), and the random factor `√(Λ + 1)` on `ρ^{1/2}`, as in dimension two; the tails of `Y` and `Λ` are not part of the statement.
- **(4.29)** is used with Young's parameter chosen for each slope, giving the error `|p|₁ |q|₁ Y(U)`.
- **Lemma 5.4**: the forms with `τ_k` are stated for the cube at the origin only.
- **Lemma 5.4** for `ν` is stated at the slopes `ā^{−1} q` (Armstrong and Dario state it for every slope; the two are equivalent
  since `ā = σ I` with `σ > 0`). For `μ` the energy is on the clusters `𝒞_*(V)`, as in dimension two, with the rate `3^{−n/4}` of
  (4.32) in expectation and the term `exp(−c 3ⁿ)` from the approximate stationarity of `E[−μ]`.

## Section 3 and the isotropy of the homogenized matrix in every dimension

For every `d ≥ 2` and `𝔭_c(d) < p < 1`, with no further hypothesis, the partition `𝓡` of Definition 3.7 of Armstrong and
Dario, the Meyers estimate of Proposition 3.8 above it, and the isotropy of the homogenized matrix are proved, in
[`PercolationClusterHomogenization/Proofs/Cluster/`](PercolationClusterHomogenization/Proofs/Cluster/) (namespace `Rigidity.Proofs.Cluster.GeneralDim` for
`GeneralRHLocal`, `GeneralRHEvent`, `GeneralRHProb`, `GeneralRHPartition` and `GeneralRHMeyers`, and
`Rigidity.Percolation` for `GeneralRHExit`, `GeneralReachDomination` and `GeneralAhomIsotropic`). The construction is that of the planar section
[Lemmas 5.5 and 5.7 in dimension two](#lemmas-55-and-57-in-dimension-two) in every dimension: Propositions 2.1 and 2.4 are
applied to a local family of cubes, the cubes on whose children the reverse Hölder inequality holds, whose failure is
bounded through the partition into good cubes.

* **The local family** (`rhGood`, from `RHCube`, the reverse Hölder inequality with exponent `2d/(d+1)` for every set of
  the triple closed under the open edges and every function harmonic on it): its failure events are determined by the open
  edges of the threefold enlargement, the hypothesis (2.1) of Proposition 2.1 (`measurableSet_not_mem_rhGood_local`).
* **Lemma 3.6, deterministic part** (`rhCube_of_scales`): a cube whose triple has partition cubes of scale at most `k − 2`
  and `∑_{3□} partitionReach^{2d(d+2)} ≤ C_G 3^{(k+1)d}` is a reverse Hölder cube. A vertex joined by an open path to the
  boundary of the box of its partition cube is joined to its anchor inside the parent of the partition cube and the box
  (`reachable_partitionAnchor_of_exit`, `mem_partitionBoxCluster_of_exit`), and a part of a closed set that no open edge
  leaves carries no energy (`clusterGradSq_eq_zero_of_closed`).
* **The failure bound (2.2)** (`rhFailureBound_holds`): the scale tail of the partition cubes, the stretched exponential
  concentration of the reach on a triple (`exists_measure_sum_reach_enl_gt_le`, with the exponent `1/(2(d + 2d(d+2) + 1))`),
  and Lemma 3.6. The reach of the partition is dominated by the stopping size of the partition into coarsely good cubes,
  whose failure events are local and of probability at most `C exp(−c 3^n)`
  (`partitionReach_le_stoppingSize_coarseGood`, `exists_measure_not_mem_coarseGood_le`, Lemma 2.7).
* **The partition `𝓡`** (`rhPartition_holds`): the maximal stopping cubes of the local family form almost surely a partition
  with comparable neighbours, every predecessor of a cell is in the local family, and for every exponent the moments of the
  sizes of the cells over a triadic cube are at most `K |□|` off an event of probability `C 3^{−Bk}`
  (`rhPartition_of_failureBound`).
* **Proposition 3.8 above `𝓡`** (`meyers_rh_uniform`): the Meyers estimate with exponents `ε, t` depending only on the
  reverse Hölder constant, for every set `U₀` closed under the open edges inside the triple `3□`
  (`avg_clusterEnergy_le_of_rhGood`, with the constant `3^{d+1} max(1, A₀)`).
* **Isotropy** (`exists_cubeAhom_eq_smul_one`, `Rigidity.Percolation`): `ā = σ I` with `σ > 0`, for `d ≥ 2` and
  `𝔭_c(d) < p < 1` (the remark after (5.22) of Armstrong and Dario). The signed permutations of `ℤ^d` carry crossing
  clusters to crossing clusters and leave `ν`, its expectations on the cube at the origin and their limit invariant
  (`cubeNu_signedPerm`, `cubeNuLimit_signedPermSlope`); only the crossing cluster is used, since the rounded three-quarter
  cubes of the good cubes are not reflection-symmetric, so no goodness is needed.

| Lean declaration | Statement |
| --- | --- |
| [`Rigidity.Proofs.Cluster.GeneralDim.measurableSet_not_mem_rhGood_local`](PercolationClusterHomogenization/Proofs/Cluster/GeneralRHLocal.lean) | the failure event of a cube of the local family `rhGood` is determined by the open edges of the threefold enlargement, as the hypothesis (2.1) of Proposition 2.1 requires. |
| [`rhCube_of_scales`](PercolationClusterHomogenization/Proofs/Cluster/GeneralRHEvent.lean), [`mem_partitionBoxCluster_of_exit`](PercolationClusterHomogenization/Proofs/Cluster/GeneralRHEvent.lean), [`Rigidity.Percolation.reachable_partitionAnchor_of_exit`](PercolationClusterHomogenization/Proofs/Cluster/GeneralRHExit.lean) | AD Lemma 3.6, deterministic part, in every dimension, in the form of a reverse Hölder cube for every closed set of the triple, with the exit lemma that joins a vertex to its anchor. |
| [`Rigidity.Percolation.partitionReach_le_stoppingSize_coarseGood`](PercolationClusterHomogenization/Proofs/Cluster/GeneralReachDomination.lean), [`exists_measure_not_mem_coarseGood_le`](PercolationClusterHomogenization/Proofs/Cluster/GeneralReachDomination.lean), [`Rigidity.Proofs.Cluster.GeneralDim.exists_measure_sum_reach_enl_gt_le`](PercolationClusterHomogenization/Proofs/Cluster/GeneralRHProb.lean) | the reach of the partition into good cubes is at most the stopping size of the partition into coarsely good cubes, the failure bound of the coarsely good cubes (Lemma 2.7), and the concentration of the sums of the powers of the reach on a triple. |
| [`rhFailureBound_holds`](PercolationClusterHomogenization/Proofs/Cluster/GeneralRHProb.lean), [`rhPartition_holds`](PercolationClusterHomogenization/Proofs/Cluster/GeneralRHPartition.lean) | the failure bound (2.2) of the local family and the partition `𝓡` of Definition 3.7 with its minimal scales (Propositions 2.1 and 2.4), `d ≥ 2`, `p > 𝔭_c(d)`. |
| [`meyers_rh_uniform`](PercolationClusterHomogenization/Proofs/Cluster/GeneralRHMeyers.lean) | AD Proposition 3.8 above the partition `𝓡`, in every dimension, with `ε` and `t` depending only on the reverse Hölder constant. |
| [`Rigidity.Percolation.cubeNu_signedPerm`](PercolationClusterHomogenization/Proofs/Cluster/GeneralAhomIsotropic.lean), [`cubeNuLimit_signedPermSlope`](PercolationClusterHomogenization/Proofs/Cluster/GeneralAhomIsotropic.lean), [`exists_cubeAhom_eq_smul_one`](PercolationClusterHomogenization/Proofs/Cluster/GeneralAhomIsotropic.lean) | the invariance of `ν` and of the limit of its expectations under the signed permutations of the coordinates, and `ā = σ I` with `σ > 0` in every dimension `d ≥ 2`. |

The thirteen reports for the declarations of this section are in
[`Audit/Axioms.lean`](Audit/Axioms.lean). The repository analogue of the Meyers partition
and the localization of `μ` are described in
[Localization, stationarity and the limit of μ, and Definition 3.9, in every dimension](#localization-stationarity-and-the-limit-of-μ-and-definition-39-in-every-dimension).

Departures from Armstrong and Dario: the good cubes of the local family ask the reverse Hölder inequality for all sets of
the triple of each child closed under the open edges and all functions harmonic on them, not only for `𝒞_max(3□)` with the
numerator `𝒞_*(□)`; the failure probability is bounded through the partition into good cubes with polynomial rates in
place of the stretched exponentials of the tails of `𝓡`, as in the planar section.

## Localization, stationarity and the limit of μ, and Definition 3.9, in every dimension

For every `d ≥ 2` and `𝔭_c(d) < p < 1`, the localization of the partition and of `μ` (Propositions 4.9 and 4.10),
the locality (4.39) and stationarity (4.40), the subadditivity error (4.32) in expectation, the approximate
monotonicity (4.48) and the limit of `E[−μ(□_m, q)]`, with the duality inequality and the bounds (5.1) for `μ`, and the
repository `meyersGood` partition with its scale bounds, are proved in
[`PercolationClusterHomogenization/Proofs/Cluster/`](PercolationClusterHomogenization/Proofs/Cluster/) (the eleven files `GeneralMu*.lean` and
`GeneralMeyersPartition.lean`; namespace `Rigidity.Percolation`, and `Rigidity.Proofs.Cluster.GeneralDim` for the last
file). They continue the section
[The subadditive quantities on the clusters of triadic cubes of Z^d](#the-subadditive-quantities-on-the-clusters-of-triadic-cubes-of-zd)
and
[Section 3 and the isotropy of the homogenized matrix in every dimension](#section-3-and-the-isotropy-of-the-homogenized-matrix-in-every-dimension).

| Lean declaration | Statement |
| --- | --- |
| [`Rigidity.Percolation.exists_measure_ne_cappedCube_goodCubes_le`](PercolationClusterHomogenization/Proofs/Cluster/GeneralMuLocal.lean), [`Rigidity.Percolation.exists_measure_cubeCappedDiscrepancy_le`](PercolationClusterHomogenization/Proofs/Cluster/GeneralMuLocal.lean) | AD Proposition 4.9 in every dimension `d ≥ 2`: the partition into good cubes differs at some vertex of a triadic cube `A` of scale `m` from the partition capped at the scale `n` with probability at most `C (2·3^{m−n} + 29)^d exp(−c 3ⁿ)`; the second form is for `n` the scale of the cube `V` on which the discrepancy is read. |
| [`Rigidity.Percolation.measurable_cubeMuLoc_localBondSigma`](PercolationClusterHomogenization/Proofs/Cluster/GeneralMuLocal.lean), [`Rigidity.Percolation.indepFun_cubeMuLoc`](PercolationClusterHomogenization/Proofs/Cluster/GeneralMuLocal.lean), [`Rigidity.Percolation.measurable_cubeNu_localBondSigma`](PercolationClusterHomogenization/Proofs/Cluster/GeneralMuLocal.lean), [`Rigidity.Percolation.indepFun_cubeNu`](PercolationClusterHomogenization/Proofs/Cluster/GeneralMuLocal.lean) | AD (4.39), every `d ≥ 2`: the local version of `−μ(V, q)` is measurable for the bonds inside the local region of `V` (the cube of side `14·3ⁿ + 1` around it), `ν(V, ξ)` for the bonds inside `V`, and the versions on two cubes with disjoint regions are independent (pairs of cubes only). |
| [`Rigidity.Percolation.exists_cubeMuLoc_localization`](PercolationClusterHomogenization/Proofs/Cluster/GeneralMuLocal.lean) | AD Proposition 4.10 for `μ`, every `d ≥ 2`: the expectations of the local version and of `1{𝒫, V res}(−μ(V, q))` differ by at most `C \|q\|₁² exp(−c 3ⁿ)`, `n` the scale of `V`. For `ν` no localization is needed, because `ν` is local (`measurable_cubeNu_localBondSigma`). |
| [`Rigidity.Percolation.map_cubeMuStat_shift`](PercolationClusterHomogenization/Proofs/Cluster/GeneralMuStationary.lean), [`Rigidity.Percolation.exists_cubeMuStat_localization`](PercolationClusterHomogenization/Proofs/Cluster/GeneralMuStationary.lean), [`Rigidity.Percolation.exists_lintegral_neg_cubeMu_le_of_scale_eq`](PercolationClusterHomogenization/Proofs/Cluster/GeneralMuStationary.lean) | AD (4.40), every `d ≥ 2`: the law of the stationary local version of `−μ(z + V, q)` does not depend on `z ∈ 3ⁿ ℤ^d`; the same localization error for the stationary version; hence `E[−μ]` is stationary up to `C \|q\|₁² exp(−c 3ⁿ)`. |
| [`Rigidity.Percolation.exists_lintegral_sum_cubeMu_subcubes_sub_le`](PercolationClusterHomogenization/Proofs/Cluster/GeneralMuSubadditiveMoments.lean), [`Rigidity.Percolation.sum_cubeMu_subcubes_sub_le`](PercolationClusterHomogenization/Proofs/Cluster/GeneralMuSubadditiveError.lean), [`Rigidity.Percolation.exceptionalEdgeCount_le`](PercolationClusterHomogenization/Proofs/Cluster/GeneralMuSubadditiveError.lean) | AD (4.32) in expectation, every `d ≥ 2`: the error of the subadditivity of `μ` over the subcubes is at most `C \|q\|₁² \|U\| 3^{−n/4}` in expectation, from a deterministic bound by the number of exceptional edges. |
| [`Rigidity.Percolation.exists_lintegral_neg_cubeMu_le_of_scale_le`](PercolationClusterHomogenization/Proofs/Cluster/GeneralMuConvergence.lean) | AD (4.48), every `d ≥ 2`: for triadic cubes `V`, `U` with the scale `n` of `V` at most that of `U`, `E[−μ(U, q); 𝒫, U res] ≤ E[−μ(V, q); 𝒫, V res] + C \|q\|₁² (3^{−n/4} + exp(−c 3ⁿ))`. |
| [`Rigidity.Percolation.exists_tendsto_cubeMuMean`](PercolationClusterHomogenization/Proofs/Cluster/GeneralMuConvergence.lean), [`Rigidity.Percolation.tendsto_lintegral_neg_cubeMu_of_scale`](PercolationClusterHomogenization/Proofs/Cluster/GeneralMuConvergence.lean), [`Rigidity.Percolation.tendsto_lintegral_cubeMuLoc_of_scale`](PercolationClusterHomogenization/Proofs/Cluster/GeneralMuConvergence.lean), [`Rigidity.Percolation.tendsto_lintegral_cubeMuStat_of_scale`](PercolationClusterHomogenization/Proofs/Cluster/GeneralMuConvergence.lean) | The limit `lim E[−μ(□_m, q)]` exists, lies between `0` and `C \|q\|₁²`, and is the limit of `E[−μ(V_m, q)]` for every sequence of cubes of scales `m`, and of the expectations of the local and stationary local versions. |
| [`Rigidity.Percolation.cubeMuLimit_smul_add_smul`](PercolationClusterHomogenization/Proofs/Cluster/GeneralMuQuadratic.lean), [`Rigidity.Percolation.exists_cubeMuLimit_bounds`](PercolationClusterHomogenization/Proofs/Cluster/GeneralMuQuadratic.lean) | The limit of `E[−μ(□_m, q)]` is a quadratic form in `q`, bounded above by `C \|q\|₁²`. |
| [`Rigidity.Percolation.sum_mul_le_neg_cubeMu_add_cubeNu`](PercolationClusterHomogenization/Proofs/Cluster/GeneralMuDuality.lean), [`Rigidity.Percolation.sum_mul_le_cubeMuLimit_add_cubeNuLimit`](PercolationClusterHomogenization/Proofs/Cluster/GeneralMuDuality.lean) | AD Corollary 4.6 with its face errors, and the duality inequality between the limits, every `d ≥ 2`: `q · ξ ≤ lim E[−μ(□_m, q)] + lim E[ν(□_m, ξ)]`. |
| [`Rigidity.Percolation.exists_cubeMuLimit_two_sided`](PercolationClusterHomogenization/Proofs/Cluster/GeneralMuDuality.lean) | The bounds (5.1) for `μ`, every `d ≥ 2`: `c \|q\|² ≤ lim E[−μ(□_m, q)] ≤ C \|q\|₁²`, from the duality inequality and `ā = σ I`. |
| [`Rigidity.Proofs.Cluster.GeneralDim.exists_meyersFailureBound`](PercolationClusterHomogenization/Proofs/Cluster/GeneralMeyersPartition.lean), [`Rigidity.Proofs.Cluster.GeneralDim.exists_measure_stoppingScale_large_le`](PercolationClusterHomogenization/Proofs/Cluster/GeneralMeyersPartition.lean) | The analogue of AD (3.17) for the repository `meyersGood` family, `C₁ exp(−c 3^{ns})` for a cube of scale `n`, and the tail bound of the minimal scales of a local family (Propositions 2.1 and 2.4). |
| [`Rigidity.Proofs.Cluster.GeneralDim.meyersPartition_holds`](PercolationClusterHomogenization/Proofs/Cluster/GeneralMeyersPartition.lean) | For `d ≥ 2` and `p > 𝔭_c(d)`, the repository `meyersGood` partition has scale bounds `P[cells near □_k too large, or Σ size^t > K \|□_k\|] ≤ C exp(−c 3^{kr})` are stretched exponential, for every `t > 0`. |

The axiom reports for this section are in [`Audit/Axioms.lean`](Audit/Axioms.lean).
[`exists_osBound_translatedCubeMuEnergyDiscrepancy`](PercolationClusterHomogenization/Proofs/Cluster/GeneralMuBoxEnergyTail.lean)
proves the corrected (4.44) for the unit-bond law on every `U = z + □_m` with
`z ∈ 3ⁿℤᵈ`. It uses the source exponent `1/(2d−1)` and rate
`3^{−(m−n)/2} + 3^{−n}`, with the energy divided by the cardinality of `U`
and set to zero when the clusters differ.
[`exists_osBound_translatedCubeMuGradientDiscrepancy`](PercolationClusterHomogenization/Proofs/Cluster/GeneralMuBoxGradientTail.lean)
proves the corrected Lemma 4.11 on the same family. It uses the mean over the trim, the
source rate `3^{−(m−n)/4} + 3^{−n/4}`, and exponent `1/(4d−3)`. Both use the tail
form `OsBound` and include the fully open endpoint. The corresponding guarded
triadic-cube estimates are `exists_osBound_cubeMuLocalEnergyDiscrepancy` and
`exists_osBound_cubeMuLocalGradientDiscrepancy`.

Departures from Armstrong and Dario

- **Harmonic space for (4.44) and Lemma 4.11.** AD18 v2 line 2377 uses
  `A(C_*^(n)(U))`. Lines 267 and 326 define the test vertices by the open-edge
  interior. For example, in `U = {0,1,2}²` take the cluster consisting of
  `x = (0,0)` and `y = (1,0)` joined by their open edge. Give `y` an open edge
  leaving `U`. When all outward edges at `x` are closed, its harmonic equation
  requires `w(x) = w(y)`. Opening one outward edge at `x` removes this equation
  while preserving all bonds in `F(U)`. Line 2403 asserts `F(U)` locality, and
  the proof subtracts first variations on a common space. The corrected results
  use `boxLocalHarmonic` for the local optimizer, with tests at cluster vertices
  in the lattice interior of `U`. The global optimizer uses
  `partitionClosureHarmonic` on the lattice interior of the full partition
  closure. These test sets agree on the common cluster when the local
  and global cells agree on the trim and the global cells meeting the box have
  scale below `n`.
- **Other conventions for these estimates.** Lemma 4.11 uses `n < m` so that
  the trim is nonempty, as in Proposition 4.10. The linear pairing counts each
  edge once, which is the paper's pairing under
  [erratum E2](ERRATA.md#e2-the-inner-product-of-vector-fields).

- **Localization of the energy quantities.** The comparison of `μ` and its local version
  in Proposition 4.10 is proved in expectation. The local version agrees with `μ` exactly off a small
  event (`cubeMuLoc_eq_of_good`). `μ` is localized, as in dimension two, through the partition capped at the scale of `V` on the
  region of side `14·3ⁿ + 1` around `V`, in place of `𝒫_loc^{(n)}(□)` and `𝒞_*^{(n)}(□)`; the error is
  `exp(−c 3ⁿ)`. The exact stationarity (4.40) holds for the stationary local versions `cubeMuStat`; for `E[−μ]` it holds
  up to `C \|q\|₁² exp(−c 3ⁿ)`.
- **Subadditivity error (4.32).** The error in expectation is bounded through the exceptional edges (those that leave
  the subcube or are unresolved), counted at exceptional vertices, with Young's inequality at the parameter
  `3^{−n/4}`; the rate in (4.48) is `3^{−n/4}`, as printed.
- **Definition 3.9.** The repository `meyersGood` family tests the estimate on each child, for every
  edge-closed set in its triple and every function harmonic on that set. The paper's `ME_ε(□)` tests
  the maximal open cluster containing the base crossing cluster and includes a geometric guard on
  the triple. The scale bounds in the table apply to the repository partition. Identification with
  the paper's partition and the comparison of its threshold remain open.

## Propositions 5.2 and 5.13, Definition 5.12 and Lemma 5.11 in every dimension, from the bound of Lemma 5.9

For every `d ≥ 2` and `𝔭_c(d) < p < 1`, the stochastic forms of Proposition 5.2, Lemma 5.11 and
Proposition 5.13 are proved from the bound of Lemma 5.9, the hypothesis `h59`:
`D_n ≤ C₉ σ₉ⁿ + C₉ Σ_{l ≤ n} ρ₉^{n−l} τ_l` for `n ≥ N₉`, with `σ₉, ρ₉ ∈ [0, 1)`, the same hypothesis
as for Lemma 5.10 in every dimension. The hypothesis is discharged by Lemma 5.9 in
[Lemmas 5.8 and 5.9 in every dimension, and Section 5 without hypothesis](#lemmas-58-and-59-in-every-dimension-and-section-5-without-hypothesis).
The modules are the thirteen files `GeneralBoundN`,
`GeneralFieldPairing`, `GeneralFlatnessNuExpect`, `GeneralOmegaSupRate`, `GeneralRhoLocal`,
`GeneralRhoSubadditive`, `GeneralSIStepTwo`, `GeneralSIUpgrade`, `GeneralSIUpgradeOs`,
`GeneralSubaddOs`, `GeneralSubaddRates`, `GeneralSubaddTail` and `GeneralSubaddTailMain` of
[`PercolationClusterHomogenization/Proofs/Cluster/`](PercolationClusterHomogenization/Proofs/Cluster/)
(namespace `Rigidity.Percolation`).

| Lean declaration | Statement |
| --- | --- |
| `exists_cubeRho_majorant_of_decay` | AD (5.42), given `h59`: the quantity `ρ(V) = sup_q \|q\|⁻² ω₊(V, q)` has an almost surely integrable majorant with expectation at most `C rⁿ`. |
| `exists_cubeRho_tail_of_decay` | AD Lemma 5.11, tail form, given `h59`: the tail of `ρ(□_{n+3+j})` off the event that the partition cubes have scale at most `l`. |
| `exists_cubeSubaddGood_tail_of_decay` | AD Proposition 5.2, tail form, given `h59`: the event that `\|μ(□_m, q) + (1/2) q · ā⁻¹ q\|` and `\|ν(□_m, ā⁻¹ q) − (1/2) q · ā⁻¹ q\|` are at most `K \|q\|² λᵐ` fails with probability at most `K' exp(−c (3ᵐ)ˢ)`. |
| `exists_cubeBoundN_of_decay` | AD Definition 5.12 and Proposition 5.13, given `h59`: a random scale `N ≤ O_r(θ)` above which the bounds of Proposition 5.2 hold at the mesoscopic scales `n(m) ≤ m ≤ L n(m)`. |
| `exists_cubeSubaddErr_isOsBond_of_decay` | AD Proposition 5.2, (5.2) and (5.3), given `h59`: for every triadic cube `V` the random error `X(V)` of `μ(V, q) + (1/2) q · ā⁻¹ q` and `ν(V, ā⁻¹ q) − (1/2) q · ā⁻¹ q` is measurable and `X(V) ≤ O_r(C 3^{−α scale V})` with `r = 1/(2d − 1)`. |
| `exists_cubeOmega_isOsBond_of_decay` | AD Lemma 5.11, given `h59`: `sup_q \|q\|⁻² \|ω(V, q)\| ≤ O_r(C 3^{−α scale V})` with `r = 1/(2d − 1)` and a measurable majorant, which also bounds `ρ(V)`. |
| `exists_neg_cubeMu_le_isOsBond_of_decay` | AD (4.17), given `h59`: `−μ(V, q) ≤ (K + Z(V)) \|q\|²` with `Z(V) ≤ O_r(C 3^{−α scale V})`, `r = 1/(2d − 1)`. |

Departures from Armstrong and Dario:

- **Hypothesis.** The three results are proved from the bound of Lemma 5.9 (`h59`), which is not proved in every
  dimension; in `d = 2` it is proved (`exists_planarOmegaD_decay_holds`).
- **Order.** AD prove Lemma 5.11 first and derive Proposition 5.2 from it; here, as in `d = 2`, both come from the
  tail bounds of `GeneralSubaddTailMain.lean`, and Lemma 5.11 is the difference of the two error forms of
  Proposition 5.2.
- **Exponents.** The exponent of the `O_s` bounds is `1/(2d − 1)`, which depends only on `d`, as the `s(d)` of AD.
  For (4.17) AD print `O_{1/(2d+1)}(C |q|² size(□)⁻¹)` with no hypothesis; the Lean bound has the rate
  `size(□)^{−α}` of Proposition 5.2 in place of `size(□)⁻¹`, and the exponent `1/(2d − 1) ≥ 1/(2d + 1)`.
- **`ν` at `ā⁻¹ q`.** `ν` is evaluated at the slopes `ā⁻¹ q`; this is equivalent to AD's statement for every slope,
  since `ā = σ I` with `σ > 0` (`exists_cubeAhom_eq_smul_one`).
- **Rates.** The rate of (5.42) is `C rⁿ` for some `r < 1` (AD: `C 3^{−nα}`); Lemma 5.11 in tail form is stated on
  the event that the partition cubes have scale at most `l`, with a constant `C₁(l)` (AD: the constant through the
  minimal scales).


## Lemma 5.7 in every dimension

For every `d ≥ 2` and `𝔭_c(d) < p < 1`, display (5.25) of Lemma 5.7 holds for every triadic cube `V`
of scale `n` and every slope `q`:
`E[Σ_j (|V|⁻¹ ⟨e_j, ∇[u(·, V, q)]_𝒫⟩_V − (ā_{□_n}⁻¹ q)_j)²] ≤ C |q|² (τ_n + 3^{−n/4})`. The modules are
`GeneralSolenoidalField`, `GeneralSubcubeCrossing`, `GeneralRestrictField`, `GeneralOneVarEst`,
`GeneralSwitchLocLocal`, `GeneralSwitchLocCompare`, `GeneralSwitchLocProb`, `GeneralWeakConvOrigin` and
`GeneralWeakConvHolds` of
[`PercolationClusterHomogenization/Proofs/Cluster/`](PercolationClusterHomogenization/Proofs/Cluster/)
(namespace `Rigidity.Percolation`).

| Lean declaration | Statement |
| --- | --- |
| `cubeSolenoidalField`, `latticeEdgePairing_cubeSolenoidalField_eq_zero`, `latticeEdgePairing_cubeSolenoidalField_origin` | AD Lemma 5.7, Step 1, and (5.28) with right side zero: for a coordinate direction `e_k` and `l ≠ k`, the plane curl of `z_l χ_n(z)` in the coordinates `k, l` is exactly divergence free, bounded by `10`, equal to `e_k` on the edges of `□_n` and zero off the edges of `□_{n+1}`; its pairing with every gradient over `□_{n+1}` vanishes. |
| `exists_lintegral_coarse_cubeMuMinimizer_le` | AD (4.24) in expectation: `E[Σ_V \|∇[u(·, V, q)]_𝒫\|²] ≤ C \|q\|² \|V\|^{1+1/a}` for every `a ≥ 1`. |
| `latticeEdgePairing_sub_sum_subcubesAt_sq_le`, `exists_lintegral_latticeEdgePairing_sub_sum_subcubesAt_le` | AD Lemma 5.7, Step 2, (5.29): the pairing of a bounded field over `U` minus the sum over the subcubes is the pairing over the edges between subcubes, at most `d \|U\|/3ⁿ` of them. |
| `exists_lintegral_cubeMuRestrictFieldError_le` | AD Lemma 5.5 for the pairings with a field `g`, `\|g\| ≤ G`, as used in Step 3 of the proof of Lemma 5.7: the bound of (5.12) with the factor `G²`. |
| `exists_lintegral_sum_subcube_cubeSolenoidal_sq_le` | AD (5.30): `E[\|Σ_V \|□_n\|⁻¹ ⟨∇[u(·, V, q)]_𝒫, g⟩_V\|²] ≤ C \|q\|² (τ_n + 3^{−n/4})` for the solenoidal field `g` and the subcubes `V` of scale `n` of `□_{n+1}`, `n ≥ 2d`. |
| `cubeSwitchLoc`, `indepFun_cubeSwitchLoc`, `exists_lintegral_sq_sub_cubeSwitchLoc_le` | AD (5.31): local versions of the subcube pairings, measurable for the bonds inside the subcube and so independent across disjoint subcubes, close in mean square, `C G² \|q\|₁² 3^{−n/4}`, for `n ≥ 8d`. |
| `exists_variance_cubeMuGradAvg_origin_le`, `exists_lintegral_cubeMuGradAvg_origin_le` | AD Lemma 5.7 for `□_n`, `n ≥ 8d`: the variance bound and (5.25). |
| `cubeMuGradAvg_shift_eq_of_good`, `exists_lintegral_cubeMuGradAvg_sub_le` | AD Lemma 5.7, (5.25), for every triadic cube, by translation from `□_n`. |

Departures from Armstrong and Dario:

- **Step 1.** AD take a smooth divergence-free continuum field from the proof of Lemma 3.2 of Armstrong and
  Smart and discretize it, with an error `C 3^{−n}` in (5.28). The Lean field is an exactly divergence-free
  lattice field: the field `G_i = Σ_j D_j^− A_{ij}` of the antisymmetric potential with `A_{kl} = −A_{lk} = z_l χ_n(z)`
  and the other entries zero. It vanishes on the edges not inside `□_{n+1}` (AD's printed support
  `[−3, 3]^d`, rescaled, does not lie inside `□_{n+1}`, whose faces are at `3/2`), so the right side of (5.28) is `0`.
- **Lemma 5.5 with a field.** The restriction step at the line `⟨∇ f_U, g⟩` of AD is proved by the proof of
  Lemma 5.5 itself, with the pairing with `g` in place of the pairings with the directions `e_i`, which gives
  the factor `G²` in place of `d`.
- **Localization.** AD localize with Lemma 4.11. Here the subcube pairing is compared with a local version
  built from the partition capped at the scale `⌊n/(8d)⌋` and the field and the slope restricted to the inner
  cube at distance `3^{k+2}`, by the second variation and Lemma 3.3; the local version depends only on the bonds
  inside the subcube on the event that the partition agrees with the capped partition, whose complement has
  probability at most `C (2·3^{n−k} + 29)^d exp(−c 3^k)`.
- **Small scales.** For `n < 8d` the bound follows from the deterministic bound
  `\|V\|⁻¹ \|⟨∇[u]_𝒫, e_j⟩_V\| ≤ 2d K² 3^{(2d−1)n} \|q\|₁`.

## Lemmas 5.8 and 5.9 in every dimension, and Section 5 without hypothesis

For every `d ≥ 2` and `𝔭_c(d) < p < 1`, Lemma 5.8 for `μ` (display (5.32)) and Lemma 5.9 hold, and
with them the results of Section 5 stated with the bound of Lemma 5.9 as a hypothesis hold without
it. The modules are `GeneralFlatnessMu`, `GeneralOmegaCaccioppoli`, `GeneralOmegaChain`,
`GeneralOmegaMeasurable`, `GeneralOmegaExpect`, `GeneralOmegaBound`, `GeneralOmegaIntegral`,
`GeneralOmegaTerm`, `GeneralOmegaRate` and `GeneralSectionFive` of
[`PercolationClusterHomogenization/Proofs/Cluster/`](PercolationClusterHomogenization/Proofs/Cluster/)
(namespace `Rigidity.Percolation`).

| Lean declaration | Statement |
| --- | --- |
| `exists_lintegral_cubeMuFlatness_le` | AD Lemma 5.8 for `μ`, (5.32), in expectation: the flatness error of the coarsened minimizer `[u(·, □_{n+1}, q)]_𝒫` at the slope `ā_{□_n}⁻¹ q` is at most `C \|q\|² 9ⁿ (3^{−n/4} + 3^{−n} Σ_{k ≤ n} 3^k τ_k)`. |
| `cubeForm_restrict_le_caccioppoli` | AD Lemma 3.5 (Caccioppoli) in the form of (5.39): `B_V(w) ≤ 8d (3ⁿ − 1)^{−2} Σ_{C_*(U)} (w − c)²` for `w` harmonic in `□_{n+1}`. |
| `cubeNu_sub_cubeMu_chain` | the pointwise chain (5.38) to (5.41): `ν(□_n, p) − μ(□_n, q) − q · p` is bounded by the quadratic-response error, the boundary error, the energies `D^ν_n`, `D^μ_n` and the Caccioppoli term with the coarsening and flatness errors. |
| `measurable_cubeFlatnessError_cubeMuMinimizer`, `measurable_cubeFlatnessError_cubeNuSolution` | the flatness errors are measurable, through the measurability of the edge differences and lattice paths. |
| `cubeCoarseningError_le_of_sizeLe`, `cubeOmega_le_of_sizeLe` | on the event that the partition cubes of `□_{n+1}` have scale at most `ℓ ≤ n`: AD Lemma 3.2 with `s = 2` for the coarsening error, and the chain with deterministic boundary and coarsening errors. |
| `integral_cubeOmegaX_le`, `exists_integral_nuDefectMajorant_le`, `exists_measure_omegaBad_le`, `exists_integral_omegaBad_le`, `omegaConst_le` | the expectation of the chain at the cap scale `⌊n/(4d)⌋`, and the bounds of its terms. |
| `exists_cubeOmegaD_term_le`, `exists_cubeOmegaD_le_decay` | AD Lemma 5.9: `D_n ≤ C 3^{−n/4} + C Σ_{l ≤ n} 3^{l−n} τ_l` for `n ≥ N`. |
| `exists_h59`, `exists_cubeOmegaD_le_pow`, `exists_cubeTau_le_pow`, `exists_abs_cubeAhomInvLimit_sub_le_pow`, `cubeAhomInvLimit_eq` | AD Lemma 5.10 without hypothesis. |
| `cubeMuLimit_eq`, `exists_abs_cubeMuMean_sub_le_pow`, `exists_abs_cubeNuMean_sub_le_pow` | AD Proposition 5.2, qualitative part, and (5.4) in expectation, without hypothesis. |
| `exists_cubeRho_majorant`, `exists_cubeRho_tail`, `exists_cubeOmega_isOsBond`, `exists_neg_cubeMu_le_isOsBond` | AD (5.42) and Lemma 5.11 without hypothesis. |
| `exists_cubeSubaddGood_tail`, `exists_cubeSubaddErr_isOsBond`, `exists_cubeBoundN` | AD Proposition 5.2, (5.2) and (5.3), Definition 5.12 and Proposition 5.13, without hypothesis. |

Departures from Armstrong and Dario:

- **Exponent.** AD state Lemma 5.9 with `3^{−n s}` for some `s(d, 𝔭) > 0`; the proof here gives `s = 1/4`
  and the weights `3^{l−n}` on `τ_l`.
- **The slopes.** The term `i` of `D_n` is tested with `p = eᵢ` and `q = ā_{□_n} eᵢ`. The flatness error of
  `u` is taken at `ā_{□_n}⁻¹ q = eᵢ` and that of `v` at `ā⁻¹ (σ eᵢ) = eᵢ`, using `ā = σ I`.
- **Measurability.** The energy of the differences of the maximizers of `ν` enters through its
  subadditivity majorant, which is integrable; the energy of the differences of the minimizers of `μ`
  enters through its lower integral (Lemma 5.4). The other terms are integrable majorants.
- **The bad event.** AD bound the chain on the event where the partition resolves `□_n` and `□_{n+1}`.
  Here the event is that the partition cubes of `□_{n+1}` have scale at most `⌊n/(4d)⌋`, on which the
  boundary and coarsening errors are deterministic; its complement has probability at most `C 9^{−n}`,
  and its contribution is bounded with `1_E S ≤ T 1_E + S²/T` and the moments of the partition sizes.

## The resampling of one bond and the planar partition of meshed cubes

For two configurations of `ℤ²` equal off one bond `e = {x, y}`, the partition of meshed cubes changes
only near `e`. This is the planar part of Lemma 3.5 of Dario (*Optimal corrector estimates on
percolation clusters*) for the partition of this repository, whose goodness is the strip-mesh
condition `planarMeshed`; it is used in Percolation-Rigidity. The modules are `PlanarAnchorInterior`,
`PlanarResampleStopping`, `PlanarStripDuality`, `PlanarFaceWalks`, `PlanarWalkLevels`,
`PlanarFaceSwap`, `PlanarStripFlip` and `PlanarMeshFlip` of
[`PercolationClusterHomogenization/Proofs/Percolation/`](PercolationClusterHomogenization/Proofs/Percolation/)
(namespace `Rigidity.Percolation`).

| Lean declaration | Statement |
| --- | --- |
| `exists_dualWalk_of_not_crossing`, `exists_faceWalk_of_not_crossing` | planar duality for a translated rectangle (from `lrCrossing_xor_dualTBCrossing_holds` of the vendored planar duality): without an open left-right crossing there is a walk of faces from the top to the bottom crossing only closed edges. |
| `exists_dart_open_of_crossing`, `exists_dart_open_of_vcrossing` | such a walk of faces crosses every open left-right walk of the rectangle at an open edge; the same for top-bottom walks, by the exchange of the coordinates. |
| `crossing_iff_of_flip`, `vcrossing_iff_of_flip`, `planarMesh_iff_of_flip` | if a square of side `M + 1` around `x` has open crossings of its four outer strips of width `w`, the crossings of rectangles of width at least `M + 3`, hence the strip meshes of width at least `M + 3`, are the same for the two configurations. |
| `meshedFlipBound_of_flip` | with `s` the side of the partition cube of `x`, the meshed cubes agree except for cubes of side below `101 s` whose square of side `9 × side` contains `x`. |
| `MeshedFlipBound.good`, `MeshedFlipBound.stable`, `MeshedFlipBound.stopping` | the good, stable and stopping cubes then agree except for cubes of side below `3L`, `3L`, `9L` within `5`, `39 L`, `42 L` of `x`. |
| `planarPartCube_eq_of_meshedFlipBound`, `side_planarPartCube_le_of_meshedFlipBound` | the partition cubes agree at the vertices `z` with `|z − x|_∞ ≥ 47 L`, and have side at most `max(9L, 3 max(s, M + 1))` at the vertices with `|z − x|_∞ ≤ M`. |
| `TriadicCube.isPlanarAnchor_iff_of_meshed`, `TriadicCube.planarAnchor_eq_of_adj_iff_vertices` | for a meshed cube of side at least `1000`, the condition in `9Q` of the anchor follows from the condition in `Q`, so the anchor depends only on the open edges inside the cube. |

Departures from Dario:

- **Goodness.** Dario's proof of Lemma 3.5 uses large cubes crossable by clusters avoiding a given cube,
  which the strip meshes do not provide. Here a change of a crossing of a strip of width at least `s + 2`
  would give, by planar duality, a walk of faces through closed edges from the flipped bond to a side of
  the strip; it leaves the square of side `s` around `x`, whose outer strip crossings block it.
- **Anchors.** The anchors of the repository depend on the bonds of the square `9Q`; for a meshed cube
  the dependence reduces to the bonds inside the cube.
- **Constants.** The constants are explicit: `L = 101 s`, the radius `47 L = 4747 s` and the bound of the
  sides `14244 s` in Percolation-Rigidity.

## Conductances in {0} ∪ [λ, 1]: the setting and Definition 4.1

The modules `Occupation`, `Environment`, `Form`, `Quantities`, `CubeTools` and `UnitBridge` of
[`PercolationClusterHomogenization/Proofs/Conductance/`](PercolationClusterHomogenization/Proofs/Conductance/)
(namespace `Rigidity.Conductance`) formalize the setting of Section 1.2 with conductances in
`{0} ∪ [λ, 1]` and the quantities of Definition 4.1. Theorem 1 is proved for this setting (section "Conductances in
{0} ∪ [λ, 1]: Section 6, Lemmas 5.10 and 5.11, Propositions 5.2 and 5.13, and Theorem 1" below); the other main
theorems are not. The unit statements above are unchanged.

| Lean declaration | Statement |
| --- | --- |
| `conductanceValues`, `Environment`, `openEdges`, `openProbability` | the values `{0} ∪ [λ, 1]` for `λ ∈ (0, 1]` (the type of `lam`), the fields `Ω = ({0} ∪ [λ, 1])^{𝔹_d}`, the occupied edges `a(e) > 0` and `𝔭 = P₀[a(e) ≠ 0]` (AD18:254–267). |
| `conductanceLaw`, `environmentLaw`, `environmentLaw_map_toReal`, `environmentLaw_map_openEdges`, `IsOsBond.comp_openEdges`, `ae_openEdges`, `SourceAssumptions` | `P = P₀^{𝔹_d}` on `Ω` for a law `P₀` on `ℝ` carried by `{0} ∪ [λ, 1]`; its image in `ℝ^{𝔹_d}` is the product, the occupied edges have the Bernoulli bond law of parameter `𝔭`, and bounds `O_s` (`IsOs`) and almost sure statements transfer; the standing assumptions `d ≥ 2`, `P₀` carried, `𝔭 > 𝔭_c(d)`. |
| `edgeConductance`, `envForm`, `envOperatorAt`, `envFlux` | the coefficient `1_{x∼y} a({x, y})`, `⟨∇u, a∇v⟩_S` with each edge counted once (AD18:320), `−∇·a∇` with the sign of AD18:324, and `⟨p, a∇v⟩_S` with the same normalization (erratum E2). |
| `envClosure`, `envCluster`, `IsSourceCluster`, `envCluster_isSourceCluster`, `eq_envCluster_of_isSourceCluster` | `cl_𝒫(U)` and `C_*(U)`; on the partition event and for lattice-connected `U` the carrier is the printed `C_*(U)` (AD18:1136–1140). |
| `envHarmonic`, `envMu`, `envNu`, `isLeast_envMu`, `isGreatest_envNu`, `envMu_nonpos`, `envNu_nonneg`, `envNu_le` | `A_*(U)` and `μ(U, q)`, `ν(U, p)` of Definition 4.1 on the closure (AD18:1721–1752); on the partition event the infimum is attained for every finite `U`, the supremum always, and `μ ≤ 0 ≤ ν ≤ d (Σ_i |p_i|)²`. |
| `envCubeHarmonic`, `envCubeMu`, `envCubeNu`, `envMu_eq_envCubeMu`, `envNu_eq_envCubeNu` | the cube formulas, equal to `μ` and `ν` on resolved cubes on the partition event. |
| `unitLaw`, `unitEnvironmentEquiv`, `envForm_one`, `envHarmonic_one`, `envCubeMu_one`, `envCubeNu_one`, `sourceAssumptions_unitLaw` | at `λ = 1` the environments are the bond configurations, `p δ₁ + (1 − p) δ₀` gives the Bernoulli bond law, and the weighted objects are the unit objects of the library. |

Conventions:

- **Domain of Definition 4.1.** `envClosure`, `envCluster`, `envHarmonic`, `envMu` and `envNu` are the
  source's objects on the partition event and for `U` whose clusters `C_*(𝒫(z))` are joined in `cl_𝒫(U)`;
  elsewhere their values are conventions of the library.
- **Normalization (erratum E2, [ERRATA.md](ERRATA.md#e2-the-inner-product-of-vector-fields)).** The pairings with
  the constant field count each edge once, as the Dirichlet form of AD18:320. AD18:311–313 prints the inner product
  `⟨F, G⟩_U` as a sum over ordered pairs without the factor `1/2`, which disagrees by a factor `2` with the identity
  printed at AD18:318–320; the library uses the corrected `⟨F, G⟩_U = (1/2) Σ` over ordered pairs. With the printed
  flux and the form of line 320, `ν` would be multiplied by `4` and Definition 5.1 would give `4 ā`.
  [`FluxConvention.lean`](PercolationClusterHomogenization/Proofs/Conductance/FluxConvention.lean) proves that the
  flux counts each edge once and that the homogenized matrix of the fully open lattice is the identity.

The 101 reports for the declarations of this section are in the two groups "Conductances in
{0} ∪ [λ, 1]" of [`Audit/Axioms.lean`](Audit/Axioms.lean).

## Conductances in {0} ∪ [λ, 1]: measurability, integrability and the cube formulas of Section 4

The modules `Duality`, `Measurability`, `MuBound`, `Integrability`, `Means`, `CubeVariations`, `CubeLocal`,
`CubeSubadditive`, `CubeMuUpperBound`, `CubeNuDirichlet`, `CubeNuSubadditiveError`, `CubeNuMonotone` and `CubeNuLimit`
of [`PercolationClusterHomogenization/Proofs/Conductance/`](PercolationClusterHomogenization/Proofs/Conductance/)
continue the setting of the previous section. Each weighted file is written beside its unit model in
`Proofs/Percolation/GeneralDim/`, with the same proof structure; the conductance-free declarations of the unit files
(partition, closure, exceptional vertices, coarse pairings, affine data) are used as they are, with `ω = openEdges a`.

| Lean declaration | Statement |
| --- | --- |
| `measurable_envNu_indicator`, `measurable_envMu_indicator` | `ν(U, p)` and `μ(U, q)` of Definition 4.1 for a triadic cube `U`, set to `0` off the partition event, are measurable functions of the environment (AD18:1733–1752). |
| `exists_isGreatest_eq_iInf_iSup`, `envNu_eq_iInf_iSup`, `envMu_eq_neg_iInf_iSup`, `measurable_of_measurable_on_fibres` | the dual formula behind the measurability: the value of a finite quadratic problem with positive weights is an infimum over rational multipliers of suprema over rational test functions, a measurable function of the finitely many conductances on each of the countably many fibres of closures and occupied patterns. |
| `abs_envMu_le`, `exists_integrable_majorant_envMu`, `integrable_envMu_of_aestronglyMeasurable` | `|μ(U, q)|` is at most `λ⁻¹ |q|₁²` times an average of powers of the partition sizes over `cl_𝒫(U)` (the argument of Lemma 3.3, AD18:1214–1227, and Corollary 2.10, AD18:1115–1120, for the weighted minimizer), a majorant integrable under `P`. |
| `integrable_envNu`, `integrable_envMu`, `envNuMean`, `envNegMuMean` | `ν(U, p)` and `μ(U, q)` are integrable under `P`; the means `E[ν(□_n, p)]` and `E[−μ(□_n, q)]` (AD18:2674–2696). |
| `exists_envCubeMu_minimizer`, `exists_envCubeNu_maximizer`, `envCubeMu_mul_latticeVolume_eq`, `envCubeNu_mul_latticeVolume_eq`, `envCubeNu_sub_envCubeMu_eq`, `envCubeMu_smul_add_smul`, `envCubeNu_smul_add_smul` | Lemma 4.2 (first and second variations, AD18:1786–1850), (4.7) and the first line of (4.19) for the cube formulas with conductances, and their quadratic dependence on the slope. |
| `envCubeNu_le`, `envCubeNu_eq_of_edgeConductance_eq`, `measurable_envCubeNu`, `environmentLaw_map_envTranslation`, `integral_envCubeNu_eq_of_scale_eq`, `integrable_envCubeNu` | `0 ≤ ν(U, p) ≤ d |p|₁²`; `ν(U, p)` depends only on the conductances of the edges of `U`, is measurable and integrable; `P` is invariant under the lattice translations, so cubes of equal scale have equal expectations. |
| `envCubeNu_le_of_affine_boundary`, `exists_envCubeNu_eq_of_affine_boundary` | Lemma 4.3 (AD18:1851–1870): `ν(U, p)` is the energy of the cell problem with the affine boundary data `x ↦ p · x`. |
| `neg_envCubeMu_le`, `envForm_envCubeMu_minimizer_le` | the weighted form of (4.19)–(4.20) (AD18:1953–1999), with the factor `λ⁻¹`. |
| `sum_envCubeMu_subcubes_le`, `envCubeNu_le_sum_subcubes`, `envCubeNu_mul_latticeVolume_le_sum_add` | Lemma 4.8, (4.32)–(4.33) (AD18:2227–2240) over the resolved subcubes, with the error of (4.33) carried by the exceptional vertices. |
| `exists_integral_envCubeNu_le_of_scale_le` | the approximate monotonicity (4.49) of `E[ν(□, p)]` in the scale (AD18:2602), with the rate `3^{-n/2}`. |
| `envCubeNu_eq_sum_polarization`, `envCubeNuMean`, `exists_tendsto_envCubeNuMean`, `envCubeAhom`, `envCubeNuLimit_eq_envCubeAhom`, `envCubeAhom_bounds` | `ν(U, ·)` is a quadratic form; the expectations on the cubes `□_m` converge to `½ ξ · Aξ` for a symmetric matrix `A` with `0 ≤ ½ ξ · Aξ ≤ d |ξ|₁²` (AD18:2672–2689). The lower bound and the identification with `ā` of Definition 5.1 are not part of this section. |

The 134 reports for the declarations of this section are in the two groups "Conductances in {0} ∪ [λ, 1]: the
dual formula, ..." and "Conductances in {0} ∪ [λ, 1]: the cube formulas of Section 4 ..." of
[`Audit/Axioms.lean`](Audit/Axioms.lean).

## Conductances in {0} ∪ [λ, 1]: the homogenized matrix of Definition 5.1

The modules `CubeMuNuComparison`, `CubeNuLowerBound`, `CubeNuLowerBoundMean`, `NuMeans` and `Ahom` of
[`PercolationClusterHomogenization/Proofs/Conductance/`](PercolationClusterHomogenization/Proofs/Conductance/)
prove part F of the conductance setting except the convergence of the means of `μ`.

| Lean declaration | Statement |
| --- | --- |
| `existsUnique_envAhom`, `envAhom`, `eq_envAhom_iff`, `tendsto_envNuMean` | Definition 5.1 (AD18:2684–2689): there is exactly one positive definite matrix `ā` with `½ p · ā p = lim_n E[ν(□_n, p)]`, for the means of `ν` of Definition 4.1 on the closure of `□_n`; `envAhom` is that matrix. |
| `envAhom_unitLaw` | at `λ = 1` and `P₀ = 𝔭 δ₁ + (1 − 𝔭) δ₀`, `ā` is the matrix `cubeAhom 𝔭` of the unit statements. |
| `envFlux_eq_sum_edges`, `cubeNu_allOpen`, `cubeNuLimit_one`, `cubeAhom_one`, `envAhom_unitLaw_one` | the normalization of [erratum E2](ERRATA.md#e2-the-inner-product-of-vector-fields) (`FluxConvention.lean`): the flux counts each edge of `S` once; at the fully open configuration `ν(□_m, ξ) = (1 − 3^{−m}) \|ξ\|² / 2`, attained at the affine function (the cell problem of AD18:1851–1860), so the homogenized matrix of the fully open lattice is `I` in the unit library and in the weighted one at `λ = 1`; with the flux pairing printed at AD18:311 and the Dirichlet form of AD18:320 it would be `4 I`. |
| `exists_abs_envNuMean_sub_envCubeNuMean_le`, `tendsto_envNuMean_envCubeAhom` | the means of `ν` on the closure and on the cube `□_n` differ by at most `2d |p|₁² C exp(−c 3ⁿ)`, the probability that `□_n` is not resolved, so they have the same limit. |
| `exists_abs_envCubeNu_sub_envCubeMu_sub_le`, `exists_envCubeMu_le_envCubeNu_sub`, `exists_envCubeMu_le_neg_sum_sq` | Corollary 4.6, (4.29), and Lemma 4.7, (4.30), with conductances on resolved cubes; the lower bound of `−μ` holds with the constant `1/(4d²)` in place of `1/(3^d d)`. |
| `le_envCubeNu_add_of_resolved`, `exists_le_integral_envCubeNu`, `exists_envCubeAhom_lower_bound` | Lemma 4.7, (4.31), on resolved cubes and in expectation, with constants depending on `λ`, and the lower bound `c |ξ|² ≤ ½ ξ · A ξ` of (5.1) for the matrix of the limits of the cube means. |

The convergence `E[−μ(□_n, q)] → ½ q · ā⁻¹ q` of AD18:2696 (`tendsto_envNegMuMean` in the plan) needs the estimates
of Section 5 and is not stated. The reports for the declarations of this section are in the two groups
"Conductances in {0} ∪ [λ, 1]: the comparison of μ and ν, ..." and "Conductances in {0} ∪ [λ, 1]: the homogenized
matrix of Definition 5.1, ..." of [`Audit/Axioms.lean`](Audit/Axioms.lean).
The reports for `FluxConvention.lean` are in the group "Conductances in {0} ∪ [λ, 1]: the flux convention and the
homogenized matrix of the fully open lattice".

## Conductances in {0} ∪ [λ, 1]: the convergence of the means of μ

The modules `CubeMuMeasurable`, `CubeMuMoment`, `CubeMuLocal`, `CubeMuSubadditiveError`, `CubeMuSubadditiveMoments`,
`CubeMuStationary`, `CubeMuConvergence`, `MuMeans`, `Independence`, `CubeMuLoc` and `CubeMuLocalization` of
[`PercolationClusterHomogenization/Proofs/Conductance/`](PercolationClusterHomogenization/Proofs/Conductance/)
prove that the means of `−μ` converge with conductances, and the locality and independence that Section 5 uses.

| Lean declaration | Statement |
| --- | --- |
| `measurable_envCubeMu_indicator`, `exists_lintegral_neg_envCubeMu_le` | `1{P, □ resolved} (−μ(□, q))` is measurable, and its expectation is at most `C |q|₁²` with `C` depending on `d`, `λ` and the law. |
| `envCubeMu_eq_of_equiv`, `envCubeMu_eq_of_bond_eq_of_anchor_eq`, `envCubeMu_envTranslation_of_partition` | `μ(□, q)` with conductances depends only on the conductances of the bonds of `□` and the anchors of its partition cubes, and is covariant under the translations by multiples of the side of `□` when the partition cubes move with the translation. |
| `sum_envCubeMu_subcubes_sub_le`, `exists_lintegral_sum_envCubeMu_subcubes_sub_le` | Lemma 4.8, (4.32), with conductances: the error in the subadditivity of `μ` over the subcubes, deterministically by the exceptional edges (constant `8d²C₃²λ⁻² + d² 9^d`) and in expectation `C |q|₁² |□| 3^{−n/4}`. |
| `exists_lintegral_neg_envCubeMu_le_of_scale_eq`, `exists_lintegral_neg_envCubeMu_le_of_scale_le` | the means of `−μ` on triadic cubes of one scale agree up to a small error, and are almost monotone in the scale. |
| `envCubeMuMean`, `exists_tendsto_envCubeMuMean`, `envCubeMuLimit`, `tendsto_envCubeMuLimit` | the means `E[1{P, □_n resolved} (−μ(□_n, q))]` converge as `n → ∞` (Section 5, after Definition 5.1, AD18:2696). |
| `exists_abs_envNegMuMean_sub_envCubeMuMean_le`, `tendsto_envNegMuMean_envCubeMuLimit` | the means of `−μ` on the closure of `□_n` (`envNegMuMean`) and on the resolved cube differ by at most `C |q|₁² exp(−c 3ⁿ)`, so they converge to the same limit. |
| `indep_envBondSigma_of_disjoint`, `indep_envLocalBondSigma`, `indepFun_envCubeMuLoc`, `indepFun_envCubeNu` | under the environment law the conductances on disjoint sets of bonds are independent, and so are the local versions of `μ` on cubes with disjoint local regions and the values of `ν` on cubes with disjoint sets of vertices. |
| `envCubeMuLoc`, `envCubeMuLoc_eq_of_good`, `exists_envCubeMuLoc_localization` | the local version of `μ` equals `μ` on the event that the partition near the cube is good, and the two means differ by a small error. |

The limit is identified with `½ q · ā⁻¹ q` (AD18:2696) by `tendsto_envNegMuMean` in the section "Conductances in
{0} ∪ [λ, 1]: Lemmas 5.5, 5.7, 5.8 and 5.9 and the limit of the means of μ" below. The reports for the declarations of this section are in the two
groups "Conductances in {0} ∪ [λ, 1]: measurability, moments, ..." and "Conductances in {0} ∪ [λ, 1]: independence of
the conductances ..." of [`Audit/Axioms.lean`](Audit/Axioms.lean).

## Conductances in {0} ∪ [λ, 1]: isotropy, regularity on clusters and the identification of the limit given Lemma 5.9

The modules `Symmetry`, `AhomIsotropic`, `CubeNuEnergyDefect`, `MuQuadratic`, `MuEnergyDefect`, `MuDuality`, `MinimalSet`,
`MinimalSetBounds`, `TauIncrements`, `TauDefects`, `FiniteVolumeMatrix`, `FiniteVolumeOmega`, `OmegaStepOne`,
`OmegaDecayIteration`, `Identification`, `FieldPairingEnv`, `CaccioppoliEnv`, `ReverseHolderEnv`, `MeyersClusterEnv`,
`MeyersUniformEnv`, `RHEventEnv` and `RHScalesEnv` of
[`PercolationClusterHomogenization/Proofs/Conductance/`](PercolationClusterHomogenization/Proofs/Conductance/)
state with conductances the results of the sections "The subadditive quantities of Armstrong and Dario in every
dimension: ...", "Section 3 and the isotropy of the homogenized matrix in every dimension" and "Propositions 5.2
and 5.13, ... from the bound of Lemma 5.9" above. Each statement
is the one of the unit case with `h : SourceAssumptions d lam P₀` in place of the occupation probability, the
weighted `μ`, `ν`, energies and means in place of the unit ones, and constants depending on `λ` where noted.

| Lean declaration | Statement |
| --- | --- |
| `envMap`, `environmentLaw_map_envMap`, `envCubeNu_signedPerm` | the lattice automorphisms act on environments through their action on bonds; the law of the environment is invariant, and `ν(φ·a, φ(U), φ_* p) = ν(a, U, p)` for the signed permutations of the coordinates. |
| `exists_envCubeAhom_eq_smul_one`, `envAhom_eq_envCubeAhom`, `exists_envAhom_eq_smul_one` | `ā = σ I` with `σ > 0` (isotropy), and `ā` of Definition 5.1 is the matrix of the limits of the cube means. |
| `envCubeNuDefect_add_le`, `exists_lintegral_envCubeNuDefect_le`, `exists_lintegral_envCubeMuDefect_le` | Lemma 5.4, (5.10), before summing the increments, with the constant `3^d/2` in place of `3^d/4` for `ν` and the constant `8d²C₃²λ⁻² + d² 9^d` of the subadditivity error for `μ`. |
| `envCubeMuMean_smul_add_smul`, `envCubeMuLimit_smul_add_smul`, `exists_envCubeMuLimit_bounds`, `exists_sum_mul_le_envCubeMuMean_add_envCubeNuMean`, `exists_envCubeMuLimit_two_sided` | the means of `−μ` and their limit are quadratic in the slope, with two-sided bounds; the error of the duality inequality is `2dλ⁻¹ \|q\|₁ \|ξ\|₁² / √L` in place of `3^d \|q\|₁ \|ξ\|₁² / (2√L)`. |
| `env_cube_minimalset` | Lemma 5.3, (5.6), on resolved cubes, with `Λ = λ⁻¹ · cubeMuBound` and the last term of `Y` equal to `4d √(3^d λ⁻¹ M / \|U\|)`. |
| `envCubeTau`, `exists_envCubeMuIncrement_le`, `exists_envCubeNuIncrement_le`, `exists_lintegral_envCubeMuDefect_le_tau`, `exists_lintegral_envCubeNuDefect_le_tau` | Lemma 5.4, (5.10), with the increments `τ_n`. |
| `envCubeAhomInvFinite`, `exists_envCubeAhomInvFinite_bounds`, `envCubeAhomInvLimit`, `envCubeOmegaD`, `envCubeOmegaD_succ_le`, `exists_envCubeOmegaD_succ_le` | the matrices `ā_n^{−1}` of (5.21) with the bounds (5.22), their limit, the quantity `D_n` and Step 1 of Lemma 5.10. |
| `exists_envCubeOmegaD_le_pow_of_decay`, `exists_envCubeTau_le_pow_of_decay`, `envCubeMuLimit_eq_of_decay`, `envCubeMuLimit_eq_envAhom_of_decay` | Lemma 5.10, Steps 2 and 3 and the bound of `τ_n` of Step 4, and Proposition 5.2, qualitative part, given the bound `h59` of Lemma 5.9: the limit of the means of `−μ(□_n, q)` is `½ q · ā⁻¹ q`. In the lower bound `exists_neg_le_envCubeOmegaD` of `D_n` the term `3^d R/2` of the duality error becomes `2dλ⁻¹ R`. |
| `envCubeMuGen`, `cubeFieldPairing_eq_envCubeMuGen` | the first variation and the polarization of the minimization of the energy against a field. |
| `envLaplacian`, `caccioppoli_env` | the Laplacian with conductances on the open edges, and the Caccioppoli inequality on clusters with the constant `8d/(λ r²)` (Lemma 3.5). |
| `reverse_holder_env`, `reverse_holder_env_triadic`, `reverse_holder_env_partition`, `meyers_cluster_env`, `partition_meyers_env`, `meyers_cluster_env_uniform`, `partition_meyers_env_uniform` | the reverse Hölder inequality and the Meyers estimate on clusters and on the partition into good cubes (Lemma 3.6 and Proposition 3.8, deterministic parts), with the reverse Hölder constant divided by `λ`; in the uniform forms `ε` and `t` are chosen before the moment bound. |
| `RHCubeLam`, `rhGoodLam`, `RHCubeLam.env`, `rhCubeLam_of_scales`, `measurableSet_mem_rhGoodLam` | the reverse Hölder event, required of every environment with the given open edges, so that it is an event of the open edges; it gives the inequality for the environment itself, holds on cubes whose partition cubes are small (Lemma 3.6, deterministic part, constant `rhConst/λ`) and is local and measurable. |

The bound `h59` of Lemma 5.9 with conductances (`exists_envH59`) and the limit `½ q · ā⁻¹ q` of the means of `−μ`
(`tendsto_envNegMuMean`) are in the next section. The reports for the declarations of this
section are in the three groups "Conductances in {0} ∪ [λ, 1]: the signed permutations ...", "... the energy defects,
..." and "... the Caccioppoli, reverse Hölder and Meyers inequalities ..." of [`Audit/Axioms.lean`](Audit/Axioms.lean).

## Conductances in {0} ∪ [λ, 1]: Lemmas 5.5, 5.7, 5.8 and 5.9 and the limit of the means of μ

The modules `RHMeyersEnv`, `RHProbEnv`, `RHPartitionEnv`, `RestrictQuadEnv`, `RestrictErrorGoodEnv`,
`RestrictOffBadEnv`, `RestrictMajorantEnv`, `RestrictMomentsEnv`, `RestrictQuadCoarsenEnv`, `RestrictFieldEnv`,
`RestrictFieldBoundsEnv`, `FieldPairingLocalEnv`, `CoarseEnergyMomentsEnv`, `SubcubeCrossingEnv`, `NablaAffineMomentsEnv`,
`NablaAffineExpectEnv`, `FlatnessNuEnv`, `FlatnessNuMeasurableEnv`, `FlatnessNuExpectEnv`, `OneVarEstEnv`,
`SwitchLocLocalEnv`, `SwitchLocCompareEnv`, `SwitchLocProbEnv`, `WeakConvOriginEnv`, `WeakConvHoldsEnv`, `FlatnessMuEnv`,
`FlatnessMuMeasurableEnv`, `FlatnessMuExpectEnv`, `SubaddTailEnv`, `OmegaCaccioppoliEnv`, `OmegaChainEnv`,
`OmegaMeasurableEnv`, `OmegaBoundEnv`, `OmegaIntegralEnv`, `OmegaTermEnv`, `OmegaRateLemmasEnv`, `OmegaRateEnv` and
`MuLimit` of [`PercolationClusterHomogenization/Proofs/Conductance/`](PercolationClusterHomogenization/Proofs/Conductance/)
state with conductances the results of the section "Lemmas 5.8 and 5.9 in every dimension, and Section 5 without
hypothesis" above and of the lemmas it uses. As in the previous section, each statement is the one of the unit case
with `h : SourceAssumptions d lam P₀`, the law of the environment and the weighted quantities; constants depend on `λ`
where noted, and the conductance-free unit lemmas are used at the open edges `openEdges a`.

| Lean declaration | Statement |
| --- | --- |
| `meyers_rh_uniform_env`, `rhFailureBoundEnv_environmentLaw`, `RHPartitionLam`, `rhPartitionLam_holds`, `exists_environmentLaw_cubeRestrictBad_le` | the Meyers estimate on the partition with constants uniform in the environment, the failure bound of the reverse Hölder event under the law of the environment (constant `rhConst/λ`), and the partition of Definition 3.7 for this event with the tail of its bad cubes. |
| `exists_lintegral_envCubeMuRestrictError_le`, `exists_lintegral_envCubeNuRestrictError_le`, `exists_lintegral_envCubeMuRestrictFieldError_le` | Lemma 5.5, (5.12), in expectation, for `μ`, for `ν` and for the pairings with a field `g`, `\|g\| ≤ G`; the off-bad constant is `λ⁻¹ Λ₀` and the majorants carry `λ⁻²` for `μ` and `16 d³ λ⁻¹` in place of `4 d² 3^d` for `ν`. |
| `exists_lintegral_sum_subcube_cubeSolenoidal_sq_le_env` | (5.30) with conductances. |
| `envSwitchLoc`, `indepFun_envSwitchLoc`, `exists_lintegral_sq_sub_envSwitchLoc_le` | (5.31) with conductances: the local versions of the subcube pairings are measurable for the conductances of the bonds inside the subcube, independent across disjoint subcubes and close in mean square, with a constant carrying `λ⁻²`. |
| `exists_variance_envCubeMuGradAvg_origin_le`, `exists_lintegral_envCubeMuGradAvg_origin_le`, `exists_lintegral_envCubeMuGradAvg_sub_le` | Lemma 5.7, (5.25), for `□_n` and for every triadic cube, with constants carrying `λ⁻²`. |
| `exists_lintegral_envCubeNuFlatness_le`, `exists_lintegral_envCubeMuFlatness_le` | Lemma 5.8, (5.32), in expectation, for `ν` at the slope `ā⁻¹ q` and for `μ` at the slope `ā_{□_n}⁻¹ q`, with the rate `3^{−n/4}`. |
| `envCubeComparisonError_le_of_sizeLe`, `envCubeMuBound_le_of_sizeLe` | the comparison error of Lemma 5.3 and the bound of `−μ` on the event of small partition cubes, with the cap `envComparisonCap`. |
| `caccioppoli_harm_env`, `envCubeNu_sub_envCubeMu_chain`, `envCubeNu_sub_envCubeMu_le_of_sizeLe`, `integral_envCubeOmegaX_le`, `exists_integral_envOmegaBad_le` | the chain of the proof of Lemma 5.9 with conductances: the Caccioppoli step with `8d/(λ(3ⁿ−1)²)`, the pointwise bound of `ν − μ` and the expectations of its error terms. |
| `exists_envCubeOmegaD_term_le`, `exists_envCubeOmegaD_le_decay`, `exists_envH59` | Lemma 5.9 with conductances: `D_n ≤ C 3^{−n/4} + C Σ_{l ≤ n} 3^{l−n} τ_l` for `n ≥ N`, in the form `h59` of `envCubeMuLimit_eq_envAhom_of_decay`. |
| `tendsto_envNegMuMean` | Proposition 5.2, qualitative part, with conductances: `E[−μ(□_n, q)] → ½ q · ā⁻¹ q` (part F of the conductance setting). |

The reports for the declarations of this section are in the three groups "Conductances in {0} ∪ [λ, 1]: the reverse
Hölder event at every scale, ...", "... the pairings on subcubes, ..." and "... Lemma 5.9 and the limit of the means of
μ, ..." of [`Audit/Axioms.lean`](Audit/Axioms.lean).

## Conductances in {0} ∪ [λ, 1]: Section 6, Lemmas 5.10 and 5.11, Propositions 5.2 and 5.13, and Theorem 1

The modules `UniformNuLowerEnv`, `UniformMomentsEnv`, `UniformMonotoneEnv`, `UniformSubaddEnv`, `UniformBoundsEnv`,
`UniformMatrixEnv`, `AhomInvUnifEnv`, `OmegaBadUnifEnv`, `OmegaBoundUnifEnv`, `OmegaIterationUnifEnv`,
`OmegaDecayUnifEnv`, `ConvergenceRateEnv`, `OmegaSupRateEnv`, `OmegaSupRateTailEnv`, `RhoMeasurableEnv`, `RhoLocalEnv`,
`RhoSubadditiveEnv`, `SIStepTwoEnv`, `SIUpgradeEnv`, `SubaddGoodEnv`, `SubaddTailMainEnv`, `SubaddCubeEnv`, `BoundNEnv`,
`BoundNFromH59Env`, `IsOsEnv`, `ClusterEdgesEnv`, `MuTestEnv`, `LemmaSixTwoEnv`, `TilePatchEnv`, `TilePatchL2Env`,
`TileSumsEnv`, `PropSixOneEnv`, `ErrorChainEnv`, `ErrorChainUnifEnv`, `CubeMinimalScalesEnv`, `HomogenizedBridgeEnv`,
`MesoscopicConvergenceEnv`, `TheoremOneInputsEnv`, `TheoremOneEnv`, `TheoremOneStatement`, `ContinuumTheoremOneEnv`,
`TheoremOneHoldsEnv`, `OmegaRateUnifEnv`, `MuEnergyDefectUnifEnv`, `CubeNuEnergyDefectUnifEnv`, `FiniteVolumeMatrixTwo`,
`ConvergenceRateTwo` and `TauIncrementsTwo` of
[`PercolationClusterHomogenization/Proofs/Conductance/`](PercolationClusterHomogenization/Proofs/Conductance/) prove
Theorem 1 of Armstrong and Dario with conductances in `{0} ∪ [λ, 1]`, with the continuum homogenized solution, for every
`d ≥ 2`, every `𝔭_c(d) < 𝔭 ≤ 1` and every exponent `p' > 2`, with no further hypothesis. Besides these modules,
`CoarseEnergyMomentsEnv`, `FiniteVolumeMatrix`, `FlatnessMuEnv`, `FlatnessMuExpectEnv`, `FlatnessNuExpectEnv`,
`MuEnergyDefect`, `NablaAffineExpectEnv`, `OmegaDecayIteration`, `OmegaRateEnv`, `OmegaStepOne`, `OmegaTermEnv`,
`OneVarEstEnv`, `RHPartitionEnv`, `RHProbEnv`, `RestrictFieldBoundsEnv`, `RestrictMomentsEnv`, `RestrictQuadCoarsenEnv`,
`SubcubeCrossingEnv`, `SwitchLocProbEnv`, `TauDefects`, `TauIncrements`, `WeakConvHoldsEnv` and `WeakConvOriginEnv` of
the same directory now also contain, next to each statement of the previous sections, its uniform form (name ending in
`_unif`); the statement of the previous sections is a corollary with the same text.

Theorem 1 asks for constants that do not depend on the law of the conductances, so every estimate of Section 5 that
enters its proof is restated with constants chosen before the law. This is the reason for the `_unif` forms: they are
the same estimates, with the quantifiers in another order. The results of the section "Lemmas 5.8 and 5.9 in every
dimension, and Section 5 without hypothesis" above and of the previous conductance sections are used at the open edges
`openEdges a` of the environment `a`, as before.

| Lean declaration | Statement |
| --- | --- |
| `exists_envCubeAhom_lower_bound_unif`, `envCubeAhom_bounds_unif`, `exists_envAhom_unif_bounds`, `exists_envCubeAhom_inv_scalar_unif` | the bounds on the homogenized matrix `ā = σ I` of Definition 5.1 with constants depending only on `d`, `λ` and `𝔭`: `c \|ξ\|² ≤ ½ ξ · ā ξ`, `σ_lo ≤ σ ≤ σ_hi` with `σ_lo = 2c` and `σ_hi = 2d`, and `c ≤ σ ≤ c⁻¹` with `0 < c ≤ 1`; the inverse is `ā⁻¹ = t I` with `0 < t ≤ σ_lo⁻¹`. |
| `exists_le_integral_envCubeNu_unif`, `exists_envCubeAhomInvFinite_bounds_unif`, `exists_envCubeAhomInvFinite_mul_envCubeAhomFinite_unif`, `exists_sum_mul_le_envCubeMuMean_add_envCubeNuMean_unif` | the lower bound of (4.31) for `E[ν]`, the duality inequality, and display (5.22) with `c = 1 / (8 d²)`, a constant `C` and a scale `N` chosen before the law, from the duality inequality at the slope `ξ = q / (2 d²)` and `E[ν(□_n, ξ)] ≤ d \|ξ\|₁²` (`envCubeNuMean_le`); for `n ≥ N` the matrices `ā_{□_n}⁻¹` are invertible. |
| any theorem whose name ends in `_unif` | uniformly in the law: for fixed `d ≥ 2`, `λ` and `𝔭` with `𝔭_c(d) < 𝔭 ≤ 1`, the statement is `∃ constants, ∀ P₀ h, openProbability P₀ = 𝔭 → ...` with `h : SourceAssumptions d lam P₀`; the constants and the scales `N` do not depend on `P₀`, and the quantities `envCubeMuMean h`, `envCubeNuMean h`, `envCubeTau h`, `envCubeAhom h` are those of the law. The hypotheses are `2 ≤ d`, `criticalProbability d < 𝔭` and the inputs of the statement without `_unif`. |
| `exists_neg_le_envCubeMuIncrement_unif`, `exists_neg_le_envCubeNuIncrement_unif`, `exists_envCubeMuIncrement_le_unif`, `exists_envCubeNuIncrement_le_unif`, `envCubeTau_sum_le_unif`, `exists_abs_envCubeAhomInvFinite_sub_le_unif`, `exists_abs_envCubeMuMean_sub_le_unif` | the almost monotonicity (4.48) of `E[−μ]` and `E[ν]`, display (5.9), the bound `Σ_{k<K} τ_k ≤ T₀` for every `K`, with `T₀` explicit in the constants above and in `σ_lo⁻¹`, the change of `E[−μ]` between two scales and display (5.24), all with constants before the law. |
| `exists_measure_not_envCubeStatGood_le_unif`, `exists_lintegral_neg_envCubeMu_le_unif`, `exists_envCubeMuStat_localization_unif`, `exists_lintegral_neg_envCubeMu_le_of_scale_le_unif`, `exists_integral_envCubeNu_le_of_scale_le_unif`, `exists_lintegral_sum_envCubeMu_subcubes_sub_le_unif` | the localization, the moments, the almost monotonicity in the scale and the subadditivity error of `μ` and `ν` of the previous sections, with constants before the law. |
| `exists_lintegral_envCubeMuDefect_le_unif`, `exists_lintegral_envCubeNuDefect_le_unif`, `exists_lintegral_envCubeMuDefect_le_tau_unif`, `exists_lintegral_envCubeNuDefect_le_tau_unif`, `exists_lintegral_envCubeMuRestrictError_le_unif`, `exists_lintegral_envCubeNuRestrictError_le_unif`, `exists_lintegral_envCubeMuRestrictFieldError_le_unif`, `exists_lintegral_sum_subcube_cubeSolenoidal_sq_le_env_unif`, `exists_lintegral_sq_sub_envSwitchLoc_le_unif`, `exists_lintegral_envCubeMuGradAvg_origin_le_unif`, `exists_lintegral_envCubeMuGradAvg_sub_le_unif`, `exists_lintegral_envCubeNuFlatness_le_unif`, `exists_lintegral_envCubeMuFlatness_le_unif` | Lemma 5.4, Lemma 5.5, (5.30), (5.31), Lemma 5.7 and Lemma 5.8 with constants before the law; the remaining `_unif` forms of the modules of the previous sections (majorants, localization events, the failure bound of the reverse Hölder event, the restriction and flatness estimates) are listed by the same suffix. |
| `exists_envCubeOmegaD_term_le_unif`, `exists_envCubeOmegaD_le_decay_unif`, `exists_envH59_unif`, `exists_measure_envOmegaBad_le_unif`, `exists_integral_envOmegaBad_le_unif` | Lemma 5.9 uniformly: there are `C₉`, `σ₉`, `ρ₉ ∈ [0, 1)` and `N₉`, depending only on `d`, `λ` and `𝔭`, with `D_n ≤ C₉ σ₉ⁿ + C₉ Σ_{l ≤ n} ρ₉^{n−l} τ_l` for `n ≥ N₉` and every law; the bad event of its proof has probability at most `C 9^{−n}`. |
| `exists_envCubeOmegaD_succ_le_unif`, `exists_neg_le_envCubeOmegaD_unif`, `abs_envCubeOmegaD_le_unif`, `sum_geom_envCubeTau_le_unif`, `exists_le_mul_pow_of_omega_iteration_unif`, `exists_le_mul_pow_of_omega_iteration_of_ge_unif`, `exists_envCubeOmegaD_le_pow_unif`, `exists_envCubeTau_le_pow_unif`, `exists_envCubeOmegaD_le_pow_of_decay_unif`, `exists_envCubeTau_le_pow_of_decay_unif` | Lemma 5.10, Steps 1 to 3, uniformly: `D_{n+1} ≤ D_n − c τ_n + C 3^{−n/4}` and `−C 3^{−n/2} ≤ D_n` for `n ≥ N`; the bounds `\|D_n\| ≤ M₀` for `n ≥ N` and `Σ_{l<N} ρ^{N−l} τ_l ≤ T₀`; the iteration of the proof of Lemma 5.10 for real sequences with `K` and `l` chosen from bounds on the constants before the sequences; and `D_n ≤ K lⁿ` and `τ_n ≤ K lⁿ` for `n ≥ N`, both with no hypothesis (using `exists_envH59_unif`) and given `h59` with `C₉, σ₉, ρ₉, N₉` as inputs. |
| `envCubeAhomInvLimit_eq_of_decay`, `exists_abs_envCubeAhomInvLimit_sub_le_of_decay_unif`, `exists_abs_envCubeMuMean_sub_le_of_decay_unif`, `exists_abs_envCubeNuIncrement_le_of_decay_unif`, `exists_abs_envCubeNuMean_sub_le_of_decay_unif` | the rate of Proposition 5.2 in expectation, given `h59`: `ā_{□_n}⁻¹ → ā⁻¹`, `\|E[−μ(□_n, q)] − ½ q · ā⁻¹ q\| ≤ K \|q\|² lⁿ`, `\|E[ν(□_n, ξ)] − ½ ξ · ā ξ\| ≤ K \|ξ\|² lⁿ` and the geometric bound of the increments of `ν`. |
| `envCubeRho_le_of_resolved`, `exists_sum_integral_envCubeOmega_single_le_of_decay_unif`, `exists_envCubeRho_majorant_of_decay_unif`, `exists_envCubeRho_majorant_of_decay` | Step 4 of Lemma 5.10 and display (5.42), given `h59`: `ρ(V) = sup_q \|q\|⁻² ω₊(V, q)` is controlled by `d Σ_j ω(V, e_j)` and the comparison error on resolved cubes, `Σ_j E[ω(□_n, e_j)] ≤ K lⁿ`, and `ρ(□_n)` has an almost surely integrable majorant with expectation at most `C rⁿ`; the constant of the comparison error carries `λ⁻¹`. |
| `measurable_envCubeRho`, `envCubeRho_le_of_sizeLe`, `envCubeRho_le_avg_add_of_sizeLe`, `envCubeRhoLoc`, `envCubeRhoStat`, `indepFun_envCubeRhoLoc`, `indepFun_comp_envCubeRhoStat_sum` | measurability of `ρ`, its subadditivity (5.56) on the event of small partition cubes with the cap `envCubeRhoCap` (carrying `λ⁻¹`), and the local and stationary versions of `ρ`, which are independent over cubes with disjoint local regions for the product law of the environment ((4.39), (4.40)). |
| `exists_integral_min_envCubeRhoStat_le_of_decay_unif`, `measureReal_sum_min_envCubeRhoStat_gt_le_of_decay_unif`, `measure_not_envPartitionSizeLe_le_unif`, `exists_envCubeRho_tail_of_decay_unif`, `exists_envCubeRho_tail_of_decay` | Lemma 5.11, Steps 1 to 3, given `h59`, uniformly in the law: `E[ρ_stat(□_n) ∧ C₁] ≤ C (1 + C₁) rⁿ`, the Chernoff bound for the average over the subcubes, and the tail of `ρ(□_{n+3+j})` off the event that the partition cubes have scale at most `ℓ`, with `C`, `r`, `a`, `C₂`, `c` chosen before the law. |
| `envCubeSubaddGood`, `envCubeSubaddGood_of_sizeLe`, `exists_envCubeSubaddGood_tail_of_decay_unif`, `exists_envCubeSubaddGood_tail_cube_of_origin_tail_unif`, `exists_envCubeSubaddGood_tail_cube_of_decay_unif` | Proposition 5.2, tail form, given `h59`, uniformly: the event `envCubeSubaddGood h a V K κ` that the partition resolves `V` and `\|μ(V, q) + ½ q · ā⁻¹ q\|`, `\|ν(V, ā⁻¹ q) − ½ q · ā⁻¹ q\|` are at most `K \|q\|² κ^{scale V}` fails with probability at most `K' exp(−c (3ᵐ)ˢ)` for `□_m`, and at most `2 K' exp(−c (3^{scale V})ˢ)` for every triadic cube and for the translated cubes, with `K, κ, s, c, K'` before the law. |
| `exists_envCubeBoundN_general_of_tail_unif`, `exists_envCubeBoundN_general_of_decay_unif`, `EnvH59Unif`, `EnvBoundNUnif`, `envBoundNUnif_of_h59` | Definition 5.12 and Proposition 5.13, uniformly: a random scale `𝒩 ≤ O_{s/L}(θ)`, with `θ` chosen before the law, above which `envCubeSubaddGood` holds on every triadic cube of scale `nf m` contained in `□_m` and on `□_{nf m}` translated by `−z` for `z ∈ □_m`; `EnvH59Unif` is the uniform form of Lemma 5.9, and `envBoundNUnif_of_h59` is the case `L = 8`, `nf m = ⌈m/8⌉` from it. |
| `exists_envCubeBoundN_general_of_decay`, `exists_envCubeBoundN_of_decay` | the same for one law, given `h59`, for a general mesoscopic scale and for `n = ⌈m/4⌉`. |
| `EnvMesoscopicConvergence`, `envMesoscopicConvergence_of_unif`, `EnvMinimalScalesUnif`, `envMinimalScalesUnif_holds` | the mesoscopic convergence of `μ` and `ν` ((6.4) and (6.5), from Proposition 5.13): for `ā = σ I` with `c ≤ σ ≤ c⁻¹` a scale `𝒩 ≤ O_s(C)` such that for `3ᵐ ≥ 𝒩` and every triadic cube `T` of scale `⌈m/8⌉` in `□_m`, `\|μ(T, q) + ½ q · ā⁻¹ q\| ≤ C \|q\|² 3^{−mα}` and `\|ν(T, ξ) − ½ ξ · ā ξ\| ≤ C \|ξ\|² 3^{−mα}`, with `α = −log₃ κ / 8`, proved from `EnvBoundNUnif`; and the minimal scales of the partition for the laws of the environment with occupation probability `𝔭`. |
| `IsOs.const_mul`, `IsOs.max`, `IsOs.mono_exponent`, `IsOs.mono_scale`, `IsOs.max_explicit`, `isOsMaxScale`, `IsOs.exists_max` | the calculus of the bounds `O_s` for the law of the environment (and any probability measure), with the scales of the unit statements; `IsOs.max_explicit` and `isOsMaxScale` give the scale of a maximum explicitly in the data. |
| `EnvCubeMinimalScales`, `envCubeMinimalScales_with_exponent`, `envCubeMinimalScales_holds` | Proposition 2.4, both bounds of (2.13), for the law of the environment: the partition into good cubes depends on `a` only through `openEdges a`, whose law is Bernoulli with parameter `𝔭`, so the unit scales are scales for the environment; no constant depends on `λ`. |
| `envCubeCond`, `condLaplacian_envCubeCond_eq_zero`, `envForm_le_sum_envCubeEnergy`, `restrict_mem_envCubeHarmonic`, `envCubeMu_le_test` | the cluster of a triadic cube as a conductance on the lattice edges, with value `0` or in `[λ, 1]`; a function harmonic on the cluster is harmonic for it at the interior vertices; and the test (6.9) of Step 1 of the proof of Lemma 6.2 for the weighted `μ`, with no constant. |
| `exists_envCube_mu_test`, `envCube_lemmaSixTwo` | Lemma 6.2 with conductances: the energy of the homogenized solution for `σ I` is at most the weighted energy `innerEdgeEnergy (envCubeCond a ⟨m, 0⟩) u` plus the error of the `μ` tests; the constants are those of the unit statement. |
| `envCubeTilePatch`, `envCubeNuMax`, `innerEdgeEnergy_envCubeTilePatch_div_le`, `envCube_lemmaSixThree`, `envCube_sum_tileError_le`, `sum_sq_envCubeTilePatch_sub_le_of_poincare`, `sum_sq_envCubeTilePatch_tiles_le_of_poincare` | Lemma 6.3 with conductances: the patch of the maximizers of the weighted `ν` on the tiles, its energy on the edges inside `□_m`, the sum of the tile errors, and its `L²` distance to the affine approximations, in which the constant `4` of the unit estimate becomes `4 λ⁻¹`. |
| `envCube_sum_sq_sub_comparison_le_of_poincare`, `envCube_sum_sq_sub_uhom_le_of_poincare` | Proposition 6.1 with conductances: `Σ_{C_*(□_m)} (u − u_h)² ≤ 2 P (δ₁ + δ₂) / λ + 2 δ₃`; the only change is the division by `λ`. |
| `envCube_error_chain_of_poincare`, `envCube_error_chain`, `envCube_error_chain_of_poincare_unif`, `envCube_error_chain_unif`, `dirichletSolution_constCond_eq`, `envCube_chain_le` | the error chain of Section 6 with explicit errors, with the two factors `λ⁻¹` of the weights; in the `_unif` forms the constants `K₀`, `C₃`, `C_A` are chosen before the homogenized conductance `σ` (the homogenized solution does not depend on `σ`), and the bound of the chain is the unit bound for the Poincaré constant `λ⁻¹ K₀`. |
| `IsEnvHomogenizedHarmonic`, `integral_homogenized_scalar`, `isEnvHomogenizedHarmonic_iff`, `isEnvHomogenizedHarmonic_iff_of_eq` | the weak equation for `ā = envAhom h` on a weak Sobolev graph, and the bridge to the unit equation: for `A = σ I` the integral is `σ ∫_U Σ_i w_i ∂_i v`, so if `envAhom h = σ I` and the unit matrix is `σ' I` with `σ, σ' ≠ 0` then `IsEnvHomogenizedHarmonic h v` holds if and only if `IsHomogenizedHarmonic` does. |
| `EnvCanonicalCubeHomogenizationError`, `envCanonicalCubeHomogenizationError_of_inputs` | the discrete form of Theorem 1 with conductances (the homogenized solution is the lattice Dirichlet solution for `σ I` with the datum `cubeDatum`), for `ā = σ I` with `c ≤ σ ≤ c⁻¹`, from `EnvMesoscopicConvergence` and `EnvMinimalScalesUnif`; the constants depend on `d`, `λ`, `𝔭`, `p'`, `c` and on the constants of these two hypotheses. |
| `envCubeContinuumHomogenizationError_of_mesoscopic`, `envCubeContinuumHomogenizationError_of_mesoscopic_all` | Theorem 1 with the continuum homogenized solution from the mesoscopic convergence at `c` and the bounds `c ≤ σ ≤ c⁻¹`, and from the mesoscopic convergence at every `c ∈ (0, 1]`: the continuum chain of the unit theorem does not involve the conductances and is used at `openEdges a`. |
| `EnvCubeContinuumHomogenizationError`, `envCubeContinuumHomogenizationError_holds` | **Theorem 1 with conductances** (AD18.tex:428–455): for `d ≥ 2`, `λ ∈ (0, 1]`, `𝔭_c(d) < 𝔭 ≤ 1` and `p' > 2` there are `s, α, C > 0`, depending only on `d`, `λ`, `𝔭` and `p'`, such that for every law `P₀` of conductances in `{0} ∪ [λ, 1]` with `P₀[a(e) ≠ 0] = 𝔭`: `ā = σ I` with `C⁻¹ ≤ σ ≤ C`; there is a random scale `𝒳 ≤ O_s(C)` for the law of the environment, and almost surely, for `3ᵐ ≥ 𝒳`, the partition event and its resolution hold on `□_m` and for every `u` with `−∇·a∇u = 0` on `C_*(□_m)` at the vertices whose lattice neighbours lie in `□_m` there are `u_hom` continuous on the closed cube and a weak Sobolev graph `v` equal to `u_hom` almost everywhere on the open cube `Q`, with `IsEnvHomogenizedHarmonic h v`, `u_hom = u` at the points of `C_*(□_m)` outside the lattice interior of `□_m` (1.13), `3^{−dm} ∫_Q \|∇v\|² ≤ C M²` (1.14) and `3^{−m} (3^{−dm} Σ_{x ∈ C_*(□_m)} (u(x) − u_hom(x))²)^{1/2} ≤ C 3^{−αm} M` (1.15), with `M = cubeGradNorm (openEdges a) m p' u`. |

Departures from Armstrong and Dario:

- **Uniform constants.** AD choose the constants of Theorem 1 as depending only on `d`, `λ`, `𝔭` and `p'`
  (AD18.tex:430) and the quantities of Section 5 for each law. The proofs here need the estimates of
  Sections 4 and 5 with constants independent of the law, because `s, α, C` are chosen before `P₀`; this is
  what the `_unif` forms and `EnvH59Unif` record. In particular the bound `Σ_{k<K} τ_k ≤ T₀` and the
  bounds `c ≤ σ ≤ c⁻¹` of `ā` are proved with explicit constants (`envCubeTau_sum_le_unif`,
  `envCubeAhom_bounds_unif`), which AD do not need.
- **The matrix.** `C⁻¹ I ≤ ā ≤ C I` (AD18.tex:432) is stated as `ā = σ I` with `C⁻¹ ≤ σ ≤ C`, which is
  equivalent since `ā` is invariant under the permutations and reflections of the axes
  (`exists_envCubeAhom_eq_smul_one`).
- **The norm of the gradient.** `M = cubeGradNorm (openEdges a) m p' u` is the norm of `∇u 1_{a ≠ 0}`
  (AD18.tex:447): the gradient is taken on the open edges and does not carry the conductances.
- **The partition event.** `PartitionEvent (openEdges a)` and `PartitionResolved (openEdges a) ⟨m, 0⟩` are
  part of the conclusion and hold above an enlarged scale, as in the unit statement.
- **The discrete form.** The discrete form (the homogenized solution is the lattice Dirichlet solution)
  is `envCubeHomogenizationError_holds` (`DiscreteTheoremOneEnv.lean`), with no hypothesis beyond `d ≥ 2`,
  `λ ∈ (0, 1]`, `𝔭_c(d) < 𝔭` and `p' > 2`. It is derived from the canonical form
  `envCanonicalCubeHomogenizationError_holds`, which applies `envCanonicalCubeHomogenizationError_of_inputs` to the
  proved inputs `envMesoscopicConvergence_of_unif` and `envMinimalScalesUnif_holds` and bounds `σ` uniformly in the
  law (`exists_envAhom_unif_bounds`).
- **Constants of `λ`.** The `λ`-dependence enters through the comparison error `4 d √(3^d λ⁻¹ M / \|U\|)`
  of Lemma 5.3, the cap `envCubeRhoCap` of Lemma 5.11, the Caccioppoli and reverse Hölder constants of
  the previous sections, and the factors `λ⁻¹` of the Poincaré inequality on the cluster in Section 6
  (`4 λ⁻¹` in Lemma 6.3, `1/λ` in Proposition 6.1); the constants of Lemma 6.2, of the minimal scales and of
  the continuum chain do not involve `λ`.

The reports for the declarations of this section are in the three groups "Conductances in {0} ∪ [λ, 1]: the estimates of
Sections 4 and 5 uniformly in the law", "... Lemmas 5.10 and 5.11 and Propositions 5.2 and 5.13" and "... Section 6 and
Theorem 1" of [`Audit/Axioms.lean`](Audit/Axioms.lean).

## Conductances in {0} ∪ [λ, 1]: the statement of Theorem 2, Lemma 7.1 and the first steps of its proof

The modules `RegularityStatementEnv`, `RegularityStatementUnitEnv`, `RegularityHarmonicEnv`, `RegularityLiftsEnv`,
`RegularityGlobalLimitEnv`, `RegularityCorrectedLiftsEnv`, `RegularityApproximationEnv`, `RegularityPolynomialEnv`,
`RegularityInductionEnv`, `RegularityAssemblyEnv`, `DiscreteTheoremOneEnv`, `GradNormBoundEnv`, `CoarseComparisonEnv`,
`CoarseComparisonASEnv`, `CoarseBoundEnv`, `CoarseBoundASEnv`, `HarmonicDistEnv`, `HarmonicDistASEnv`,
`RegularityScalesLamEnv`, `FixedMeyersOnCubesEnv`, `MeyersFixedCellMomentEnv`, `HarmonicApproximationEnv`,
`HarmonicApproximationASEnv`, `HarmonicApproximationHoldsEnv`, `OrderZeroEnv`, `OrderZeroInputEnv`,
`MesoscopicDegreeZeroEnv`, `EnvGeneralMesoscopicInputs`, `ComponentLaplacianLatticeEnv`, `DirichletBoundedEnv`,
`DirichletLipschitzEnv`, `DirichletBoundaryRateEnv`, `DirichletCutoffEnv`, `DirichletReverseHolderEnv`,
`DirichletMeyersEnv`, `LocalDirichletPolynomialLiftEnv`, `ClusterBallDirichletLiftEnv`, `DirichletLiftsASEnv` and
`LocalBallPolynomialLiftsEnv` of [`PercolationClusterHomogenization/Proofs/Conductance/`](PercolationClusterHomogenization/Proofs/Conductance/)
state Theorem 2 of Armstrong and Dario with conductances in `{0} ∪ [λ, 1]` and prove the first steps of its proof.
`envHigherOrderRegularity_of_inputs` derives Theorem 2 with conductances from three inputs, of which the local lifts
of harmonic polynomials are proved here given the density of the cluster, and Lemma 7.1 (the harmonic approximation)
and the order-zero decay are proved here for `𝔭_c(d) < 𝔭 ≤ 1`; Lemma 7.3, the assembly of the three inputs and Theorem 2
itself are in the next section. Each statement is the
one of the unit case at the open edges `openEdges a`, with the weighted objects and the law of the environment; the
constants are chosen before the law of the conductances where the statement of Theorem 2 needs it, and depend on `λ`
where noted.

| Lean declaration | Statement |
| --- | --- |
| `envComponentLaplacian`, `IsEnvHarmonicInBall`, `envHarmonicGrowthSpace`, `EnvComponentPolynomialRegularityAt`, `EnvHigherOrderRegularity` | the statement of Theorem 2 with conductances (AD18.tex:469–500), approved: the operator `∇·a∇` on the open component, `a`-harmonicity on `𝒞_∞ ∩ B_R` with the `a`-interior of AD18.tex:269, the space `𝒜_k(𝒞_∞)` (AD18.tex:462–465), and (i), (ii), (iii) with `s, δ, θ` and `K k` chosen before the law; `Ā_k` is `harmonicPolynomials d k`, since `ā = σ I` (`exists_envAhom_eq_smul_one`). The theorem `envHigherOrderRegularity_holds` is proved in the next section. |
| `envComponentLaplacian_one`, `isEnvHarmonicInBall_one_iff`, `envHarmonicGrowthSpace_one`, `envComponentPolynomialRegularityAt_one_iff` | at `λ = 1` the objects of the statement are those of the unit statement. |
| `envHigherOrderRegularity_of_inputs` | Theorem 2 with conductances from three inputs (the polynomial sampling density, the mesoscopic decay of Lemma 7.3 and the local lifts of harmonic polynomials), as `higherOrderRegularity_of_inputs`: the deterministic part of Section 7 (lifts by induction on the degree, corrected lifts at every radius, the global harmonic limit, the classification of `𝒜_k`). |
| `EnvCubeHomogenizationError`, `envCubeHomogenizationError_holds`, `envCanonicalCubeHomogenizationError_holds` | the discrete form of Theorem 1 with conductances (the homogenized solution is the lattice Dirichlet solution), with no hypothesis, and its canonical form. |
| `cubeGradNorm_le_env`, `coarseComparison_on_cube_env`, `sum_sq_coarse_sub_mean_le_cube_env`, `envCubeCoarseComparisonAS_holds`, `envCubeCoarseBoundAS_holds`, `envCubeHarmonicDistAS_holds` | Steps 1 and 2 of the proof of Lemma 7.1 with conductances: the gradient bound `√(8 d 3^d / λ) / 3^j`, the comparison of an `a`-harmonic function with its coarsening, the bound of the coarsened function, and the distance to the homogenized solution, almost surely above a scale `O_s(θ)` with `s, θ` chosen before the law. |
| `meyers_rh_fixed_cell_moment_env`, `meyers_on_cube_fixed_cell_moment_env`, `exists_fixed_meyers_cube_scale_env`, `cubeRegularityScalesLam_holds` | the Meyers estimate with a fixed moment of the cell sizes, with conductances, and the scales of the reverse Hölder cells. |
| `envCubeHarmonicApproximation_holds`, `envCubeHarmonicApproximation_of_cubeEstimates` | **Lemma 7.1 with conductances** (AD18.tex:5131–5149), in the lattice-ball form of the unit statement `cubeHarmonicApproximation_holds`, for `𝔭_c(d) < 𝔭 ≤ 1`. |
| `exists_envCubeOrderZeroDecay`, `envOrderZeroDecay_of_cubeHarmonicApproximation`, `envMesoscopicDegreeZeroAt_holds`, `exists_envGeneralMesoscopicInputs` | the order-zero decay on cluster balls from Lemma 7.1, and the common scale of the mesoscopic inputs, with conductances. |
| `envComponentLaplacian_eq_sum_lattice`, `exists_envCubeHarmonic_eq_on_boundary_bounded`, `envForm_le_of_lipschitz_datum`, `envCubeBoundaryError_le_of_lipschitz_energy` | the Dirichlet problem on a cluster with conductances: bounded solutions, the energy bound for a Lipschitz datum, and the rate of the boundary variation (one term carries `d λ⁻¹`). |
| `sum_clusterGradSq_le_of_dirichlet_cutoff_env`, `exists_envDirichlet_box_reverse_holder`, `avg_augmented_envDirichlet_energy_le`, `exists_cubeGradNorm_le_of_dirichletMeyersBoxes_env` | the Meyers estimate up to the boundary for a cluster Dirichlet solution with conductances: the cutoff energy bound (with `λ⁻¹`), the reverse Hölder inequality on boxes with a constant depending on `λ`, and the gradient bound with `C = M^{1/(2q)} √(4 d λ⁻¹)`. |
| `exists_envCube_harmonic_lift_of_dirichlet_bounds`, `exists_envCube_harmonic_lifts`, `exists_envLocalBallPolynomialLifts_of_cubeLifts`, `exists_envLocalBallPolynomialLifts`, `IsOs.pow` | the local lifts of harmonic polynomials with conductances: on a crossing cube a homogeneous harmonic polynomial is approximated by an `a`-harmonic function (the cluster Dirichlet solution with the polynomial as datum), above one random scale for every degree, with `J, s, δ, Θ, K` chosen before the law; the input `EnvLocalHomogeneousPolynomialLiftsAt` of `envHigherOrderRegularity_of_inputs`, given the density `κ₀ r^d ≤ \|𝒞_∞ ∩ B_r\|`; the constant carries `d λ⁻¹`. |

The reports for the declarations of this section are in the group "Conductances in {0} ∪ [λ, 1]: the statement of
Theorem 2 and Lemma 7.1" of [`Audit/Axioms.lean`](Audit/Axioms.lean).

## Conductances in {0} ∪ [λ, 1]: Lemma 7.3, the case 𝔭 = 1 and Theorem 2

The modules `CoarseningOrderZeroEnv`, `MesoscopicNewtonEnv`, `MesoscopicContinuumEnv`, `MesoscopicRegularityEnv`,
`DensityUniquenessLeOne`, `HigherRegularityInputsEnv` and `TheoremTwoHoldsEnv` of
[`PercolationClusterHomogenization/Proofs/Conductance/`](PercolationClusterHomogenization/Proofs/Conductance/) prove
Lemma 7.3 of Armstrong and Dario with conductances in `{0} ∪ [λ, 1]`, extend the estimates of the previous section to
`𝔭 = 1`, and prove Theorem 2 with conductances in the approved form `envHigherOrderRegularity_holds`, for every `d ≥ 2`,
every `λ ∈ (0, 1]` and every `𝔭_c(d) < 𝔭 ≤ 1`, with `s, δ, θ` and `K k` chosen before the law of the conductances. The
proof is that of the unit case (AD18.tex:5655–5659): the abstract Lemma 7.2 and the lattice Newton polynomials are
reused as they are. At `𝔭 = 1` the open edges are all open almost surely, and the two inputs that the unit proof uses
only for `𝔭 < 1` (the concentration of the density of the cluster and the uniqueness of the infinite cluster) hold by
determinism.

| Lean declaration | Statement |
| --- | --- |
| `envHigherOrderRegularity_holds` | **Theorem 2 with conductances** (AD18.tex:469–500), approved statement: (i), (ii) and (iii) for every `k`, with one random scale `𝒳 ≤ O_s(θ)` for every degree. |
| `exists_envHigherRegularityInputs` | the three inputs of `envHigherOrderRegularity_of_inputs` above one random scale, with the constants chosen before the law, for `𝔭_c(d) < 𝔭 ≤ 1`. |
| `envMesoscopicContinuumPolynomialDecay_holds`, `exists_envMesoscopicContinuumPolynomialDecay_of_power_inputs`, `exists_envMesoscopicContinuumPolynomialDecay_of_power`, `exists_envMesoscopicLatticeNewtonDecay_of_power`, `envCoarsening_le_of_orderZeroDecay_of_power` | **Lemma 7.3 with conductances** (AD18.tex:5489–5504) in every degree, in the form of the unit `mesoscopicContinuumPolynomialDecay_holds`, with `K k` chosen before the law; its deterministic part from Lemma 7.1 and the excess decay over the lattice Newton polynomials and over the continuum harmonic polynomials. |
| `cluster_density_concentration_le_one`, `supercritical_bond_uniqueness_le_one` | the concentration of the density of the infinite cluster (Dario and Gu, Proposition A.1) and the uniqueness of the infinite cluster for `𝔭_c(d) < 𝔭 ≤ 1`; at `𝔭 = 1` the bond law is the Dirac mass at the configuration with every edge open. |

The reports for the declarations of this section are in the group "Conductances in {0} ∪ [λ, 1]: Lemma 7.3 and Theorem
2" of [`Audit/Axioms.lean`](Audit/Axioms.lean).

## Use of the numbered results of AD18 in the proofs of Theorems 1 and 2

One line for each numbered lemma, proposition, theorem, corollary, definition and claim of the paper, and for each
numbered equation cited outside the statement or proof where it is written (an equation inside a statement is covered by
the line of that statement; an equation used only inside its own proof is covered by the line of the result). Each line
names the Lean declarations that supply the result in the proofs of Theorems 1 and 2, first for unit conductances
(`cubeContinuumHomogenizationError_holds`, `cubeHomogenizationError_holds`, `higherOrderRegularity_unitBond_holds`) and
then for conductances in `{0} ∪ [λ, 1]` (`envCubeContinuumHomogenizationError_holds`,
`envCubeHomogenizationError_holds`, `envHigherOrderRegularity_holds`), or says why the chains do not need it. "Both
settings" means that the proof with conductances uses the unit declaration at the open edges `openEdges a`; a `_unif`
suffix marks the form with the constants chosen before the law. Numbers are those of arXiv v2, line numbers those of the
LaTeX source.

### Section 1

- Theorem 1 (AD18.tex:428-455): `cubeContinuumHomogenizationError_holds`, `cubeHomogenizationError_holds` (unit); `envCubeContinuumHomogenizationError_holds`, `envCubeHomogenizationError_holds` (conductances; the continuum and the lattice homogenized solution).
- Theorem 2 (AD18.tex:469-500): `higherOrderRegularity_unitBond_holds` (unit); `envHigherOrderRegularity_holds` (conductances).
- Remark 1.1 (AD18.tex:529-562): not needed in the chains: its only formalised statement, (1.22), is `GeneralDim.correctorOscSublinear_holds` (unit), which no declaration of the Theorem 2 chains uses (the remark is a complement to Theorem 2 (ii), CORRESPONDENCE row Remark 1.1, (1.22)); (1.20), (1.21) are not formalised; conductances: not needed, not part of `envHigherOrderRegularity_holds`.
- (1.1) (AD18.tex:197): `IsHarmonicInBall` (unit); `IsEnvHarmonicInBall`, `envOperatorAt` (conductances).
- (1.3) (AD18.tex:218): not needed: qualitative homogenization limit stated for motivation; it is a consequence of Theorem 1 and no proof step uses it.
- (1.4) (AD18.tex:305): `gradNormIn`, `cubeGradNorm` (unit); `cubeGradNorm (openEdges a)` (conductances; the norm of the gradient on open edges is conductance-free).
- (1.5) (AD18.tex:328): `cubeHarmonic` (unit); `envCubeHarmonic`, `envHarmonic` (conductances).
- (1.6) (AD18.tex:333): `exists_cubeMu_minimizer`, `cubeMu_mul_latticeVolume_add_cubeForm_sub` (unit); `exists_envCubeMu_minimizer`, `envCubeMu_mul_latticeVolume_eq` (conductances); used for the first variation, Lemma 4.2.
- (1.8) (AD18.tex:362): `osBound_of_triadic_tail` and `OsBound.add` (unit); `isOs_of_integral_le`, `IsOs.max_explicit` (conductances). Note: the averaging form over a measure space is used inline in the `Λ_t` and coarse-energy bounds, not as a named lemma.
- (1.9) (AD18.tex:367): `OsBound.mul` (unit); conductances: `IsOs.pow` and `IsOs.max_explicit` (there is no `IsOs.mul`; products of scales are handled by `IsOs.max_explicit` with `isOsMaxScale`).
- (1.10) (AD18.tex:372): `OsBound.const_mul` and the exponent comparison inside `osBound_of_triadic_tail` (unit; `OsBound.mono_ae` is not consumed); `IsOs.mono_exponent`, `IsOs.exists_max` (conductances).
- (1.7) (AD18.tex:357) is cited nowhere outside its own text, and (1.2), (1.11) likewise; not listed.
- (1.12) (AD18.tex:414): `TriadicCube.parent` (predecessor of a triadic cube), both settings (conductance-free).
- (1.13) (AD18.tex:443), (1.14) (AD18.tex:446), (1.15) (AD18.tex:450): inside Theorem 1; supplied by the conclusion of `cubeContinuumHomogenizationError_holds` (unit) and `envCubeContinuumHomogenizationError_holds` (conductances), with the forms recorded in CORRESPONDENCE (erratum E1 for (1.14), normalisation by `3^{dm}`).
- (1.16) (AD18.tex:473): `higherOrderRegularity_unitBond_holds` (`X` is `O_s(C)`); `envHigherOrderRegularity_holds` (constants `s, δ, θ` chosen before the law).
- (1.18) (AD18.tex:512): `higherOrderRegularity_unitBond_holds` (conclusion (ii) of Theorem 2, the corrected planes); the standalone forms `correctorSublinearL2At_holds`, `GeneralDim.correctorSublinearL2Ae_holds` are not consumed by the chain (not needed); conductances: `envHigherOrderRegularity_holds` (ii).
- (1.19) (AD18.tex:522): `higherOrderRegularity_unitBond_holds` conclusion (iii), cited at AD18.tex:5655 only inside Appendix A; conductances: `envHigherOrderRegularity_holds`.

### Section 2

- Proposition 2.1 (AD18.tex:591-630): `partition_estimates`, `partition_estimates_general` (unit); `partition_estimates_general` at `openEdges a` (conductances; consumed in `rhPartitionLam_holds`, `RegularityScalesLamEnv`).
- (2.1) (AD18.tex:595): both settings, as the hypothesis `hGm` of `partition_estimates_general`; for the reverse Hölder family `measurableSet_not_mem_rhGood_local` (unit, every d), `measurableSet_not_mem_rhGoodLam_local` (conductances).
- Lemma 2.2 (AD18.tex:773-781): `partition_estimates_general` (both settings).
- (2.7) (AD18.tex:762): not needed: prose remark that `Λ_t = O_{s/t}(C)`; every use goes through the minimal scale of Proposition 2.4, (2.12)-(2.13).
- Lemma 2.3 (AD18.tex:813-829): `exceptionalScale_exp_moment` (both settings).
- Proposition 2.4 (AD18.tex:856-869): `exists_minimalScale_with_exponent`, `exists_minimalScale_general_with_exponent`, `cubeMinimalScales_holds`, `cubeMinimalScales_with_exponent` (unit; the variants `exists_minimalScale`, `exists_minimalScale_general` without exponent are not consumed: not needed); `envMinimalScalesUnif_holds`, `EnvMinimalScalesUnif` (conductances, from the unit scales at `openEdges a`); `envCubeMinimalScales_holds`, `envCubeMinimalScales_with_exponent` are not consumed (superseded by the uniform form): not needed.
- (2.12) (AD18.tex:860): `exists_minimalScale_with_exponent`, `exists_minimalScale_general_with_exponent` (unit); `envMinimalScalesUnif_holds` (conductances); cited in Definition 3.7 for `M_t(R)`.
- Definition 2.5 (AD18.tex:1024-1026): `CrossableRegion`, `HasCrossingComponent`, `TriadicCube.crossingCluster` (both settings).
- Definition 2.6 (AD18.tex:1028-1038): `TriadicCube.wellConnectedCubes`, `TriadicCube.goodCubes` (both settings).
- Lemma 2.7 (AD18.tex:1042-1048): `exists_measure_not_mem_goodCubes_le` (both settings; consumed through `partition_estimates`).
- Lemma 2.8 (AD18.tex:1052-1062): `TriadicCube.reachable_of_mem_goodCubes` (both settings).
- Definition 2.9 (AD18.tex:1075-1082): `PartitionEvent`, `partitionCube` (unit); `PartitionEvent (openEdges a)` (conductances).
- (2.17) (AD18.tex:1091): `partition_estimates`, `partition_estimates_general` (the tail of the partition size, unit); `neg_envCubeMu_le`, `exists_lintegral_neg_envCubeMu_le` (conductances, through the partition size moments). Note: (2.17) as a single `O_1` statement is not a named declaration; it is the size tail inside `partition_estimates`.
- Corollary 2.10 (AD18.tex:1115-1121): `reachable_partitionAnchor_of_walk` (both settings; reached from the roots of both chains).
- Not cited outside their own statement or proof, hence not listed: (2.2)-(2.6), (2.8)-(2.11), (2.13)-(2.16), (2.18).

### Section 3

- Definition 3.1 (AD18.tex:1142-1148): `CoarseData.coarsen`, `partitionAnchor` (both settings).
- Lemma 3.2 (AD18.tex:1157-1180): `partition_sum_abs_sub_coarseAnchor_rpow_le` (both settings).
- (3.1) (AD18.tex:1161), (3.2) (AD18.tex:1183): `partition_sum_abs_sub_coarseAnchor_rpow_le` (both settings; cited in Sections 5 and 6).
- Lemma 3.3 (AD18.tex:1214-1222): `partition_sum_gradNormIn_coarseAnchor_rpow_le` (both settings).
- (3.3) (AD18.tex:1218): `partition_sum_gradNormIn_coarseAnchor_rpow_le` (both settings).
- Proposition 3.4 (AD18.tex:1272-1295): `exists_partition_sum_rpow_le_of_sum_eq_zero` (both settings, the mean-zero case) and the coarsening variants; the zero open-boundary case `exists_partition_sum_rpow_le_of_eq_zero_on_open_boundary_cell_size` is not consumed by either chain: not needed (the Dirichlet-type Poincaré inequality is obtained from the mean-zero case).
- (3.4), (3.5) (AD18.tex:1276, 1290): hypothesis and conclusion of the declarations of Proposition 3.4 (both settings); (3.5) is cited in the proof of Lemma 3.6 (AD18.tex:1486). (3.6), (3.7) are used only inside the proof of Proposition 3.4, covered by its line.
- Lemma 3.5 (AD18.tex:1383-1390): `caccioppoli_cluster` (unit); `caccioppoli_env`, `caccioppoli_harm_env` (conductances, constant `8d/(λ r²)`).
- (3.8) (AD18.tex:1387): `caccioppoli_cluster` (unit); `caccioppoli_env` (conductances); cited in the proof of Lemma 3.6.
- (3.10) (AD18.tex:1450): the reverse Hölder inequality defining `RH_s`: `reverse_holder_triadic`, `reverse_holder_of_sobolev`, `rhGood`, `rhCube_of_scales` (unit); `RHCubeLam`, `rhGoodLam`, `reverse_holder_env`, `reverse_holder_env_triadic`, `rhCubeLam_of_scales` (conductances).
- Lemma 3.6 (AD18.tex:1456-1468): `reverse_holder_triadic`, `reverse_holder_of_sobolev`, `rhCube_of_scales`, `rhFailureBound_holds`, `rhFailureBound_holds_with_exponent` (unit); `reverse_holder_env`, `reverse_holder_env_triadic`, `rhCubeLam_of_scales`, `rhFailureBoundEnv_holds`, `rhFailureBoundEnv_holds_with_exponent` (conductances). `reverse_holder_partition_cube`, `reverse_holder_partition`, `reverse_holder_env_partition`, `rhFailureBoundEnv_environmentLaw` exist but are not consumed (superseded by the triadic and moment forms): the deterministic statement of Lemma 3.6 on a partition cube is not needed in this form.
- Definition 3.7 (AD18.tex:1518-1524): `rhPartition_holds` (unit, every `d ≥ 2`); `RHPartitionLam`, `rhPartitionLam_holds` (conductances).
- (3.15) (AD18.tex:1521): `rhPartition_holds` (unit); `rhPartitionLam_holds` (conductances); cited in the proof of Proposition 3.8.
- Proposition 3.8 (AD18.tex:1581-1593): `meyers_rh_uniform`, `meyers_triadic_uniform`, `meyers_triadic_fixed_cell_moment`, `meyers_on_cube` (unit); `meyers_rh_uniform_env`, `meyers_on_cube_env`, `meyers_rh_fixed_cell_moment_env` (conductances). `meyers_cluster`, `meyers_cluster_env`, `partition_meyers_env`, `meyers_cluster_env_uniform`, `partition_meyers_env_uniform` and the planar `planar_meyers_rh_uniform` are not consumed (the chains apply the triadic forms above): not needed in those forms.
- (3.16) (AD18.tex:1585): `meyers_rh_uniform`, `meyers_triadic_uniform` (unit); `meyers_rh_uniform_env` (conductances); cited in Section 7 (AD18.tex:5151).
- Definition 3.9 (AD18.tex:1672-1681): `GeneralDim.meyersGood`, `GeneralDim.meyersPartition_holds` (unit; the family `meyersGood` is consumed by `GeneralMeyersRefinement`, `CenteredMeyersBridge`, `DirichletMeyersBoxes`, the theorem `meyersPartition_holds` itself by no other declaration); conductances: not needed: no `meyersGood` in `Proofs/Conductance`, the Meyers estimate is applied above the partition `R` of Definition 3.7 (`meyers_rh_uniform_env`, `partition_meyers_env_uniform`, CORRESPONDENCE section on Definition 3.9).
- (3.21) (AD18.tex:1677): `meyersPartition_holds` (unit, stretched exponential bound on `M_t(Q)`; cited at AD18.tex:2981 in Lemma 5.5); conductances: not needed, as Definition 3.9 (Lemma 5.5 is proved with `R`, `rhPartitionLam_holds`).
- Not cited outside their own statement or proof, hence not listed: (3.9), (3.11)-(3.14), (3.17)-(3.20).

### Section 4

Reachability flags below come from a name-level dependency graph of the library (`theorem`/`def` bodies, from the six roots above); a "not consumed" statement means no declaration reached from the roots mentions the name.

- (4.1) (AD18.tex:1727): `cubeHarmonic`, `exists_cubeMu_minimizer` (unit); `envCubeHarmonic`, `envHarmonic`, `exists_envCubeMu_minimizer` (conductances).
- Definition 4.1 (AD18.tex:1733-1752): `cubeMu`, `cubeNu` (unit); `envMu`, `envNu`, `envCubeMu`, `envCubeNu` (conductances).
- (4.2) (AD18.tex:1762): not needed as a statement: `μ` and `ν` are defined through energies and are insensitive to the additive constant; the mean-zero normalisation is imposed on the test function where Proposition 3.4 is applied (`exists_partition_sum_rpow_le_of_sum_eq_zero`). UNSURE for the conductance side (no declaration stating the normalisation).
- Lemma 4.2 (AD18.tex:1786-1807): `exists_cubeMu_minimizer`, `exists_cubeNu_maximizer`, `cubeMu_mul_latticeVolume_add_cubeForm_sub`, `cubeFluxPairing_sub_add_cubeForm_sub` (unit); `exists_envCubeMu_minimizer`, `exists_envCubeNu_maximizer`, `envCubeMu_mul_latticeVolume_add_envForm_sub`, `envFlux_sub_add_envForm_sub` (conductances).
- (4.3), (4.4), (4.5), (4.6) (AD18.tex:1790, 1794, 1798, 1803): first and second variations, as Lemma 4.2: `cubeMu_mul_latticeVolume_eq` / `cubeMu_mul_latticeVolume_add_cubeForm_sub` / `cubeNu_mul_latticeVolume_eq` / `cubeFluxPairing_sub_add_cubeForm_sub` (unit); `envCubeMu_mul_latticeVolume_eq` / `envCubeMu_mul_latticeVolume_add_envForm_sub` / `envCubeNu_mul_latticeVolume_eq` / `envFlux_sub_add_envForm_sub` (conductances).
- (4.7), (4.8) (AD18.tex:1836, 1841): `cubeNu_mul_latticeVolume_eq`, `cubeNu_sub_cubeMu_eq` (unit); `envCubeNu_mul_latticeVolume_eq`, `envCubeNu_sub_envCubeMu_eq` (conductances).
- Lemma 4.3 (AD18.tex:1851-1861): `exists_cubeNu_maximizer_affine`, `cubeNu_le_of_affine_boundary` (unit); `exists_envCubeNu_maximizer_affine`, `envCubeNu_le_of_affine_boundary` (conductances). The attainment `exists_cubeNu_eq_of_affine_boundary` / `exists_envCubeNu_eq_of_affine_boundary` (second half, the cell-problem formula with `inf`) is not consumed by either chain: not needed, only the upper bound `ν ≤ affine energy` and the affine boundary of the maximizer are used.
- Lemma 4.4 (AD18.tex:1900-1912): `neg_cubeMu_le`, `cubeNu_le` (unit); `neg_envCubeMu_le`, `envCubeNu_le` (conductances).
- (4.12), (4.13) (AD18.tex:1904, 1909): the same declarations (`neg_cubeMu_le`, `cubeNu_le`; `neg_envCubeMu_le`, `envCubeNu_le`); (4.13) is cited 9 times in Sections 4 to 6.
- (4.14), (4.15) (AD18.tex:1926, 1945): used only to derive (4.20)-(4.23) in the next lines; the library bounds the coarse energies of the minimizers directly: `cubeCoarseEnergy`, `aemeasurable_cubeCoarseEnergy_cubeMuMinimizer` (unit), `aemeasurable_cubeCoarseEnergy_envCubeMuMinimizer` (conductances).
- (4.16) (AD18.tex:1953): `neg_cubeMu_le`, `exists_lintegral_neg_cubeMu_le` (unit); `neg_envCubeMu_le`, `exists_lintegral_neg_envCubeMu_le`, `exists_lintegral_neg_envCubeMu_le_unif` (conductances).
- (4.17) (AD18.tex:1958): `neg_cubeMu_le` with the minimal scale of Proposition 2.4 (unit); `neg_envCubeMu_le`, `envCubeMuBound_le_of_sizeLe` (conductances; the bound on the event of small partition cubes).
- (4.18) (AD18.tex:1963): the `O` reformulation of the average of the partition size above the minimal scale: `exists_minimalScale_with_exponent` (unit); `envMinimalScalesUnif_holds` (conductances).
- (4.20), (4.21) (AD18.tex:1984, 1993): bounds for the gradient energy of `u`, `v`: `neg_cubeMu_le` and `cubeNu_le` through `cubeMu_mul_latticeVolume_eq` (unit); `neg_envCubeMu_le`, `envCubeNu_le` through `envCubeMu_mul_latticeVolume_eq` (conductances).
- (4.22) (AD18.tex:1999): `cubeCoarseEnergy`, `exists_lintegral_neg_cubeMu_le` (unit); `exists_lintegral_neg_envCubeMu_le` (conductances) (the `L^1` coarse gradient).
- (4.24) (AD18.tex:2019): `cubeCoarseEnergy`, `aemeasurable_cubeCoarseEnergy_cubeMuMinimizer`, `aemeasurable_cubeCoarseEnergy_cubeNuSolution` (unit); the same with `env` (conductances), cited 8 times in Sections 4 to 6.
- Lemma 4.5 (AD18.tex:2066-2073): `abs_cubeCoarsePairing_sub_le`, `cubeBoundaryError_le` (both settings, conductance-free).
- (4.26) (AD18.tex:2070): `abs_cubeCoarsePairing_sub_le` (both settings); cited at AD18.tex:3514.
- (4.28) (AD18.tex:2143): `cubeBoundaryError_le` (both settings); cited at AD18.tex:2291.
- Corollary 4.6 (AD18.tex:2152-2163): `exists_abs_cubeNu_sub_cubeMu_sub_le`, `exists_cubeMu_le_cubeNu_sub`, `sum_mul_le_neg_cubeMu_add_cubeNu` (unit); `exists_abs_envCubeNu_sub_envCubeMu_sub_le`, `exists_envCubeMu_le_envCubeNu_sub` (conductances).
- (4.29) (AD18.tex:2156): the same declarations (both lines of the corollary); cited 8 times in Sections 4 to 6.
- Lemma 4.7 (AD18.tex:2172-2184): (4.31) `le_cubeNu_add_of_resolved`, `exists_le_integral_cubeNu` (unit); `le_envCubeNu_add_of_resolved`, `exists_le_integral_envCubeNu` (conductances). (4.30), the bound `μ ≤ -|q|^2/(3^d d) + errors`: `exists_cubeMu_le_neg_sum_sq` (unit) and `exists_envCubeMu_le_neg_sum_sq` (conductances) are not consumed by either chain; not needed: the lower bound of `-μ` that Section 5 uses comes from the duality inequality `sum_mul_le_neg_cubeMu_add_cubeNu_add_mul` (unit), `exists_sum_mul_le_envCubeMuMean_add_envCubeNuMean` (conductances), i.e. from Corollary 4.6 and (4.31).
- (4.30) (AD18.tex:2176): not needed, as above (cited at AD18.tex:3183, where the duality form is used instead).
- (4.31) (AD18.tex:2181): `le_cubeNu_add_of_resolved`, `exists_le_integral_cubeNu` (unit); `le_envCubeNu_add_of_resolved`, `exists_le_integral_envCubeNu`, `exists_le_integral_envCubeNu_unif` (conductances).
- Lemma 4.8 (AD18.tex:2227-2239): `sum_cubeMu_subcubes_le`, `cubeNu_le_sum_subcubes`, `cubeNu_mul_latticeVolume_le_sum_add`, `sum_cubeMu_subcubes_sub_le`, `exists_lintegral_sum_cubeMu_subcubes_sub_le` (unit); `sum_envCubeMu_subcubes_le`, `envCubeNu_le_sum_subcubes`, `envCubeNu_mul_latticeVolume_le_sum_add`, `sum_envCubeMu_subcubes_sub_le`, `exists_lintegral_sum_envCubeMu_subcubes_sub_le_unif` (conductances).
- (4.32) (AD18.tex:2231): `sum_cubeMu_subcubes_sub_le`, `exists_lintegral_sum_cubeMu_subcubes_sub_le` (unit); `sum_envCubeMu_subcubes_sub_le`, `exists_lintegral_sum_envCubeMu_subcubes_sub_le_unif` (conductances).
- (4.33) (AD18.tex:2236): `cubeNu_le_sum_subcubes`, `cubeNu_mul_latticeVolume_le_sum_add` (unit); `envCubeNu_le_sum_subcubes`, `envCubeNu_mul_latticeVolume_le_sum_add` (conductances).
- (4.35), (4.38) (AD18.tex:2249, 2311): the testing errors, inside `sum_cubeMu_subcubes_sub_le` and `cubeNu_mul_latticeVolume_le_sum_add` (unit) and their `env` versions (conductances).
- Proposition 4.9 (AD18.tex:2338-2343): `exists_measure_cubeCappedDiscrepancy_le`, `exists_measure_ne_cappedCube_goodCubes_le` (unit; reached, used with `cubeMuStat`); the same unit declarations at `openEdges a` (conductances: the capped-partition comparison is conductance-free); `exists_measure_planarCappedDiscrepancy_le`: not needed: planar `d = 2` case, no consumer in either chain (recorded in CORRESPONDENCE as the planar variant).
- Proposition 4.10 (AD18.tex:2453-2475): `cubeMuStat`, `exists_cubeMuStat_localization`, `lintegral_cubeMuStat_eq` (unit); `envCubeMuStat`, `exists_envCubeMuStat_localization`, `exists_envCubeMuStat_localization_unif`, `lintegral_envCubeMuStat_eq` (conductances). Not consumed by either chain, so not needed: `exists_cubeMuLoc_localization`, `exists_envCubeMuLoc_localization`, `exists_planarNuLoc_localization`, `exists_planarMuLoc_localization` (the library localizes through the stationary versions), and `exists_osBound_translatedCubeMuEnergyDiscrepancy` (the stochastic (4.44) on all translates, no consumer; no conductance version).
- (4.39), (4.40) (AD18.tex:2405, 2414): `measurable_cubeMuLoc`, `lintegral_cubeMuStat_eq`, `indepFun_cubeSwitchLoc`, `indepFun_comp_cubeRhoStat_sum` (unit); `measurable_envCubeMu_indicator`, `lintegral_envCubeMuStat_eq`, `envCubeMu_envTranslation_of_partition`, `indepFun_envSwitchLoc`, `indepFun_comp_envCubeRhoStat_sum` (conductances). The independence statements `indepFun_cubeMuLoc`, `indepFun_envCubeMuLoc`, `indepFun_envCubeNu`, `indepFun_envCubeRhoLoc` are not consumed by name: not needed as stated.
- (4.41), (4.42) (AD18.tex:2427, 2437): `cubeMuLoc_le` (unit); not needed for conductances: `envCubeMuLoc_le` is not consumed; the bounds on the local quantities are not used since `μ_loc` enters only through `envCubeMuStat_eq_of_good`.
- (4.43) (AD18.tex:2459): `exists_cubeMuStat_localization` (unit); `exists_envCubeMuStat_localization_unif` (conductances).
- (4.44) (AD18.tex:2469): not needed: the stochastic bound on translated cubes (`exists_osBound_translatedCubeMuEnergyDiscrepancy`) has no consumer; Lemma 4.11 and Lemma 5.7 are proved in expectation (CORRESPONDENCE, section on Lemmas 5.5 and 5.7, and "(5.33) in every dimension is proved here in expectation only").
- (4.48) (AD18.tex:2597): `exists_lintegral_neg_cubeMu_le_of_scale_le` (unit); `exists_lintegral_neg_envCubeMu_le_of_scale_le`, `exists_lintegral_neg_envCubeMu_le_of_scale_le_unif` (conductances).
- (4.49) (AD18.tex:2602): `exists_integral_cubeNu_le_of_scale_le` (unit); `exists_integral_envCubeNu_le_of_scale_le`, `exists_integral_envCubeNu_le_of_scale_le_unif` (conductances); rate `3^{-n/2}`.
- Lemma 4.11 (AD18.tex:2606-2616) with (4.50) (AD18.tex:2611): not needed: `exists_osBound_translatedCubeMuGradientDiscrepancy` (unit) has no consumer in the chains and there is no conductance version; Lemma 5.7 is proved in expectation, with `exists_lintegral_cubeMuGradAvg_sub_le` (unit) and `exists_lintegral_envCubeMuGradAvg_sub_le_unif` (conductances).
- Not cited outside their own statement or proof, hence not listed: (4.9)-(4.11), (4.19), (4.23), (4.25), (4.27), (4.34), (4.36), (4.37), (4.45)-(4.47), (4.51).

### Section 5

- Definition 5.1 (AD18.tex:2684-2689): `cubeAhom` (CubeNuLimit; the identification `cubeNuLimit_eq_cubeAhom`) (unit); `existsUnique_envAhom`, `envAhom`, `eq_envAhom_iff`, `tendsto_envNuMean` (conductances).
- (5.1) (AD18.tex:2693, cited 564 and in the proof of Lemma 5.3): `exists_cubeAhom_lower_bound`, `cubeAhom_bounds` (unit); `exists_envCubeAhom_lower_bound`, `envCubeAhom_bounds`, `exists_envAhom_unif_bounds` (conductances).
- Proposition 5.2 (AD18.tex:2702-2716), with (5.2), (5.3): `cubeMuLimit_eq`, `exists_cubeSubaddErr_isOsBond` (and `_of_decay`) (unit); `tendsto_envNegMuMean`, `envCubeMuLimit_eq_envAhom_of_decay`, `exists_envCubeSubaddGood_tail_of_decay_unif`, `exists_abs_envCubeMuMean_sub_le_of_decay_unif` (conductances; (5.2)-(5.3) enter as the event `envCubeSubaddGood` and the tail form, as in CORRESPONDENCE "Lemma 5.7 ... Proposition 5.2").
- Lemma 5.3 (AD18.tex:2740-2748), with (5.6): `cube_minimalset` (unit); `env_cube_minimalset` (conductances).
- Lemma 5.4 (AD18.tex:2879-2888), with (5.10): `exists_lintegral_cubeMuDefect_le_tau`, `exists_lintegral_cubeNuDefect_le_tau` (unit); `exists_lintegral_envCubeMuDefect_le_tau(_unif)`, `exists_lintegral_envCubeNuDefect_le_tau(_unif)` (conductances).
- (5.10) (AD18.tex:2883, cited in the proofs of Lemmas 5.5 and 5.9): the same declarations as Lemma 5.4, both settings (`exists_lintegral_cubeMuDefect_le`, `exists_lintegral_envCubeMuDefect_le`).
- Lemma 5.5 (AD18.tex:2936-2964), with (5.12): `exists_lintegral_cubeMuRestrictError_le`, `exists_lintegral_cubeNuRestrictError_le` (unit); `exists_lintegral_envCubeMuRestrictError_le(_unif)`, `exists_lintegral_envCubeNuRestrictError_le(_unif)`, `exists_lintegral_envCubeMuRestrictFieldError_le` (conductances).
- (5.12) (AD18.tex:2940, cited in the proofs of Lemmas 5.7 and 5.8): the same declarations as Lemma 5.5, both settings.
- Definition 5.6 (AD18.tex:3174-3181), with (5.21): `cubeAhomInvFinite`, `half_sum_mul_cubeAhomInvFinite_eq` (unit); `envCubeAhomInvFinite`, `half_sum_mul_envCubeAhomInvFinite_eq` (conductances).
- (5.22) (AD18.tex:3185, cited in the proofs of Lemmas 5.7, 5.8, 5.10): `exists_cubeAhomInvFinite_bounds` (unit); `exists_envCubeAhomInvFinite_bounds`, `exists_envCubeAhomInvFinite_bounds_unif` (conductances).
- (5.23) (AD18.tex:3194, cited in the proof of Lemma 5.7): `cubeCoarsePairing_cubeMuMinimizer_div` (unit); `integral_cubeCoarsePairing_envCubeMuMinimizer`, `integral_envCubeMuGradAvg_origin` (conductances).
- (5.24) (AD18.tex:3203, cited in the proofs of Lemmas 5.8, 5.10): `exists_abs_cubeAhomInvFinite_sub_le` (unit); `exists_abs_envCubeAhomInvFinite_sub_le(_unif)` (conductances).
- Lemma 5.7 (AD18.tex:3221-3229), with (5.25): `exists_lintegral_cubeMuGradAvg_sub_le` (unit); `exists_lintegral_envCubeMuGradAvg_sub_le(_unif)` (conductances).
- (5.25) (AD18.tex:3225, cited in the proof of Lemma 5.8): the same declarations as Lemma 5.7, both settings.
- Lemma 5.8 (AD18.tex:3402-3418), with (5.32), (5.33): `exists_lintegral_cubeMuFlatness_le`, `exists_lintegral_cubeNuFlatness_le` (unit); `exists_lintegral_envCubeMuFlatness_le(_unif)`, `exists_lintegral_envCubeNuFlatness_le(_unif)` (conductances).
- Lemma 5.9 (AD18.tex:3523-3531), with (5.37): `exists_cubeOmegaD_le_decay` (unit); `exists_envCubeOmegaD_le_decay(_unif)`, `exists_envH59(_unif)` (conductances).
- (5.37) (AD18.tex:3527, cited in the proof of Lemma 5.10): the same declarations as Lemma 5.9, both settings.
- Lemma 5.10 (AD18.tex:3649-3656), with (5.42): `exists_le_mul_pow_of_omega_iteration`, `exists_cubeOmegaD_le_pow`, `exists_abs_cubeAhomInvLimit_sub_le_pow`, `cubeAhomInvLimit_eq` (unit); `exists_le_mul_pow_of_omega_iteration_unif`, `exists_envCubeOmegaD_le_pow_unif`, `exists_abs_envCubeAhomInvLimit_sub_le_of_decay_unif`, `envCubeAhomInvLimit_eq_of_decay` (conductances).
- (5.42) (AD18.tex:3653, cited in the proof of Lemma 5.11): `exists_cubeRho_majorant_of_decay` (unit); `exists_envCubeRho_majorant_of_decay(_unif)` (conductances).
- Lemma 5.11 (AD18.tex:3819-3825): `exists_cubeOmega_isOsBond`, `exists_cubeRho_tail` (unit); `exists_envCubeRho_tail_of_decay(_unif)`, `exists_sum_integral_envCubeOmega_single_le_of_decay_unif` (conductances).
- Definition 5.12 (AD18.tex:3983-3990) and Proposition 5.13 (AD18.tex:3992-3999): `exists_cubeBoundN` (unit; the scale is constructed, not identified with the displayed supremum); `exists_envCubeBoundN_general_of_decay_unif`, `EnvBoundNUnif`, `envBoundNUnif_of_h59` (conductances).

### Section 6

- Proposition 6.1 (AD18.tex:4096-4101): `cube_sum_sq_sub_uhom_le`, `sum_sq_sub_le_of_inner_energy_chain`, assembled in `cubeHomogenizationError_holds`, `cubeContinuumHomogenizationError_holds` (unit; the discrete homogenized solution replaces the continuum one in the proof, the continuum comparison is `exists_sum_sq_discrete_sub_continuum_rate_le`); `envCube_sum_sq_sub_uhom_le_of_poincare`, `envCube_error_chain`, `envCubeHomogenizationError_holds`, `envCubeContinuumHomogenizationError_holds` (conductances).
- Lemma 6.2 (AD18.tex:4111-4116), with (6.1): `cube_lemmaSixTwo`, `innerEdgeEnergy_dirichletSolution_div_le_of_coarse` (unit; energy of the lattice Dirichlet solution for `ā`, not the continuum energy); `envCube_lemmaSixTwo`, `exists_envCube_mu_test` (conductances).
- Lemma 6.3 (AD18.tex:4118-4134): `cube_lemmaSixThree`, `innerEdgeEnergy_patch_div_le_of_coarse`, `exists_sum_sq_patch_sub_div_le_of_coarse` (unit); `envCube_lemmaSixThree`, `envCube_sum_tileError_le` (conductances).
- (6.4) (AD18.tex:4190, cited in the proofs of Lemmas 6.2 and 6.3), and (6.5) (AD18.tex:4194, uncited outside the same text, covered by this line): `cubeMesoscopicConvergence_holds` (unit); `EnvMesoscopicConvergence`, `envMesoscopicConvergence_of_unif` (conductances).
- (6.6) (AD18.tex:4221, the cutoff η, cited in the proof of Lemma 6.3): `cubeCutoff` (Dirichlet/CubeCutoff, the discrete cutoff; its docstring cites it as "(6.12)", a numbering slip in the library) (unit); the same `cubeCutoff`, used in `ErrorChainEnv`, `TileSumsEnv` (conductances, both settings).
- Lemma 6.4 (AD18.tex:4226-4254): (iii) lattice form `cube_sum_abs_grad_boundaryInterpolation_rpow_div_le`, `sum_abs_grad_boundaryInterpolation_rpow_div_le` (unit); the same declarations at `openEdges a` (conductances, both settings). (i), (ii), (iv) for the continuum chain: `mollifiedCubeDatum_pointwise_le`, `exists_normalized_gradient_mollifiedCubeDatum_le_of_partitionMoment`, `exists_mollifiedBoundaryGradient_scale`, `exists_normalized_mollifiedBoundaryDatum_le_of_partitionMoment`, `exists_mollifiedBoundaryDatum_scale` (unit and conductances, both settings, conductance-free; consumed by `ContinuumTheoremOneEnv`). In the discrete chain (i), (ii), (iv) are not needed: the homogenized solution is the lattice Dirichlet solution, recorded in CORRESPONDENCE "The Dirichlet problem and the excess-decay iteration", Departures.
- (6.14) (AD18.tex:4436, cited only in the proof of Proposition A.2 at 5722): not needed in this form: the boundary-sum comparison of Step 2 of Lemma 6.2 is the lattice Stokes form `sq_avg_grad_sub_avg_inner_le` (Dirichlet/CubeStokes, used in `Dirichlet/MuTest` and `CoarseGradientDefect`, which the conductance `MuTestEnv` reuses), and Proposition A.2 is proved by a different route (below). [unsure: the unit/conductance identification of (6.14) itself]
- Proposition 6.5 (AD18.tex:4639-4658; Meyers and H² estimates): `cubeAhom_dirichlet_regularity_of_two_le` (unit, with the corrected strength recorded in CORRESPONDENCE "Proposition 6.5, corrected strength"); the same declaration for conductances through the bridge `isEnvHomogenizedHarmonic_iff` (`ā = σ I`; `ContinuumTheoremOneEnv`), both settings. Not needed in the discrete chain (replaced by interior second differences and the Hardy-weighted layer estimate).
- (6.21), (6.22) (AD18.tex:4661, 4665; cited in the proof of Lemma 6.3): `exists_mollifiedHomogenized_averages_geometricMeyers_scale` (and the boundary-scale form), unit and conductances (both settings).

### Section 7

- Lemma 7.1 (AD18.tex:5131-5149), with (7.1), (7.2): `cubeHarmonicApproximation_holds`, `cubeHarmonicApproximation_of_cubeEstimates` (unit, lattice-ball form); `envCubeHarmonicApproximation_holds`, `envCubeHarmonicApproximation_of_cubeEstimates` (conductances).
- (7.2) (AD18.tex:5140, cited in the text at 5129 and in the proofs of Lemmas 7.2 and 7.3): the predicate `CubeHarmonicApproximationAt` and `CubeHarmonicApproximationAtPower` (unit), `EnvCubeHarmonicApproximationAt`, `EnvCubeHarmonicApproximationAtPower` (conductances), supplied by Lemma 7.1.
- (7.8) (AD18.tex:5250, cited in the proof of Lemma 7.3): `coarseComparison_on_cube`, `cubeCoarseComparisonAS_holds` (unit, in the L² form); `coarseComparison_on_cube_env`, `envCubeCoarseComparisonAS_holds` (conductances).
- Lemma 7.2 (AD18.tex:5322-5340), with (7.9), (7.10): `armstrongDario_lemma_7_2`, `armstrongDario_lemma_7_2_latticeNewtonHarmonic` (unit); the same declarations (conductance-free, used at `openEdges a`; both settings).
- (7.11) (AD18.tex:5348, in the proof of Lemma 7.2, cited in the proof of Lemma 7.3): `excessDecay_of_enlarged_scale`, `exists_clusterNewtonPolynomialComparison`, inside `exists_mesoscopicContinuumPolynomialDecay_of_power` (unit); `exists_envMesoscopicContinuumPolynomialDecay_of_power` (conductances; same comparison). [unsure: the L¹/L² triangle transfer is split between these two lemmas]
- Lemma 7.3 (AD18.tex:5489-5504), with (7.18): `mesoscopicContinuumPolynomialDecay_holds`, `mesoscopicContinuumPolynomialDecay_unitBond_with_dimension_exponent` (unit); `envMesoscopicContinuumPolynomialDecay_holds`, `exists_envMesoscopicContinuumPolynomialDecay_of_power_inputs` (conductances).
- (7.18) (AD18.tex:5497, cited at 5651 in its own proof only): covered by Lemma 7.3.

### Appendix A

- Proposition A.1 (AD18.tex:5694-5703, AKM1 Proposition 6.1): not needed by the three chains: Proposition A.2 is proved directly from the lattice inequality `LatticeHC.exists_sum_sq_sub_vertexMean_le_multiscale` (CORRESPONDENCE "Multiscale Poincaré inequality", Route); the continuum statement is supplied separately as `exists_appendixA_weak_multiscalePoincare` (unit, no conductances), not consumed by the chains.
- Proposition A.2 (AD18.tex:5707-5716), with (A.4): `multiscalePoincare_holds`, `exists_multiscalePoincare_affine` (unit; consumed in `GeneralFlatnessBound` for Lemma 5.8); the same declarations for conductances (conductance-free lattice inequality, reached in the conductance chain through `exists_cubeFlatness_le_multiscale` in `FlatnessNuEnv`, both settings).
