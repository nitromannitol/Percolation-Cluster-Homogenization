import PercolationClusterHomogenization
import PercolationClusterHomogenization.Proofs.Continuum.BoundaryDatumLp
import PercolationClusterHomogenization.Proofs.Continuum.CellMollification
import PercolationClusterHomogenization.Proofs.Continuum.CubeCellCover
import PercolationClusterHomogenization.Proofs.Continuum.DonorTestCube
import PercolationClusterHomogenization.Proofs.Continuum.MollifiedLp
import PercolationClusterHomogenization.Proofs.Continuum.NearTriadicCells
import PercolationClusterHomogenization.Proofs.Continuum.PartitionMomentScale
import PercolationClusterHomogenization.Proofs.Continuum.PathGradient
import PercolationClusterHomogenization.Proofs.Continuum.WeakSobolev
import PercolationClusterHomogenization.Proofs.Continuum.CellKernelWeights
import PercolationClusterHomogenization.Proofs.Continuum.CubeMeasure
import PercolationClusterHomogenization.Proofs.Continuum.DonorBounds
import PercolationClusterHomogenization.Proofs.Continuum.ScalarEnergy
import PercolationClusterHomogenization.Proofs.Continuum.WeakSobolevAlgebra
import PercolationClusterHomogenization.Proofs.Continuum.AnalyticEstimates
import PercolationClusterHomogenization.Proofs.Continuum.DonorAnchorPath
import PercolationClusterHomogenization.Proofs.Continuum.FiniteVolumeSobolev
import PercolationClusterHomogenization.Proofs.Continuum.HomogenizedDirichlet
import PercolationClusterHomogenization.Proofs.Continuum.LemmaSixFourLp
import PercolationClusterHomogenization.Proofs.Continuum.ScalarEnergyIntegral
import PercolationClusterHomogenization.Proofs.Continuum.ForcedEquation
import PercolationClusterHomogenization.Proofs.Continuum.LemmaSixFourLpStochastic
import PercolationClusterHomogenization.Proofs.Continuum.MollifiedGradientStochastic
import PercolationClusterHomogenization.Proofs.Continuum.GeometricMeyersGradient
import PercolationClusterHomogenization.Proofs.Cluster.CenteredThreeQuarter
import PercolationClusterHomogenization.Proofs.Cluster.CenteredTripleGoodTail
import PercolationClusterHomogenization.Proofs.Cluster.CenteredComponentIdentification
import PercolationClusterHomogenization.Proofs.Cluster.FiniteClusterMeyersBridge
import PercolationClusterHomogenization.Proofs.Cluster.CenteredFiniteMeyersTail
import PercolationClusterHomogenization.Proofs.Cluster.CenteredFiniteMeyersMeasurable
import PercolationClusterHomogenization.Proofs.Cluster.CenteredFiniteMeyersCube
import PercolationClusterHomogenization.Proofs.Cluster.CenteredFiniteMeyersPartition
import PercolationClusterHomogenization.Proofs.Cluster.UnshiftedCenteredFiniteMeyersPartition
import PercolationClusterHomogenization.Proofs.Cluster.JointCenteredFiniteMeyersGood
import PercolationClusterHomogenization.Proofs.Cluster.JointCenteredFiniteMeyersTransfer
import PercolationClusterHomogenization.Proofs.Cluster.JointCenteredFiniteMeyersMinimalScales
import PercolationClusterHomogenization.Proofs.Cluster.CenteredFiniteMeyersMinimalScales
import PercolationClusterHomogenization.Proofs.Continuum.CenteredFiniteMeyersGradient
import PercolationClusterHomogenization.Proofs.Continuum.CenteredFiniteMeyersDirichletAverages
import PercolationClusterHomogenization.Proofs.Continuum.MollifiedDirichletBoundaryScale
import PercolationClusterHomogenization.Proofs.Continuum.AppendixAWeakPoincare
import PercolationClusterHomogenization.Proofs.Continuum.LemmaSixFourPointwise
import PercolationClusterHomogenization.Proofs.Continuum.NormalizedEnergy
import PercolationClusterHomogenization.Proofs.Continuum.DatumReduction
import PercolationClusterHomogenization.Proofs.Continuum.HessianEstimate
import PercolationClusterHomogenization.Proofs.Continuum.GradientNorm
import PercolationClusterHomogenization.Proofs.Continuum.MeyersUpgrade
import PercolationClusterHomogenization.Proofs.Continuum.QuantitativeMeyers
import PercolationClusterHomogenization.Proofs.Continuum.Proposition65
import PercolationClusterHomogenization.Proofs.Continuum.HomogenizedProposition65
import PercolationClusterHomogenization.Proofs.Continuum.InteriorHessianEstimate
import PercolationClusterHomogenization.Proofs.Continuum.CubeDivergenceMeyersLowDimension
import PercolationClusterHomogenization.Proofs.Continuum.OneDimensionalMeyersValue
import PercolationClusterHomogenization.Proofs.Continuum.HomogenizedDirichletRegularity
import PercolationClusterHomogenization.Proofs.Continuum.DirichletExistence
import PercolationClusterHomogenization.Proofs.Continuum.HomogenizedSolutionSmooth
import PercolationClusterHomogenization.Proofs.Continuum.ZeroTraceTruncation
import PercolationClusterHomogenization.Proofs.Continuum.WeakComparison
import PercolationClusterHomogenization.Proofs.Continuum.BoundaryContinuity
import PercolationClusterHomogenization.Proofs.Continuum.ScaledRadialKernel
import PercolationClusterHomogenization.Proofs.Continuum.DiscreteLaplacianConsistency
import PercolationClusterHomogenization.Proofs.Continuum.ThinLayerPoincare
import PercolationClusterHomogenization.Proofs.Continuum.SmoothRepresentative
import PercolationClusterHomogenization.Proofs.Continuum.CubeLayerHolder
import PercolationClusterHomogenization.Proofs.Continuum.NarrowCellKernel
import PercolationClusterHomogenization.Proofs.Dirichlet.LatticeLayerPoincare
import PercolationClusterHomogenization.Proofs.Dirichlet.LatticeErrorEnergy
import PercolationClusterHomogenization.Proofs.Dirichlet.ContinuumShellBounds
import PercolationClusterHomogenization.Proofs.Dirichlet.LatticeNearBounds
import PercolationClusterHomogenization.Proofs.Dirichlet.ContinuumNearBounds
import PercolationClusterHomogenization.Proofs.Dirichlet.ContinuumComparison
import PercolationClusterHomogenization.Proofs.Dirichlet.ContinuumRates
import PercolationClusterHomogenization.Proofs.Dirichlet.ContinuumAssembly
import PercolationClusterHomogenization.Proofs.Dirichlet.ContinuumTheoremOne
import PercolationClusterHomogenization.Proofs.Conductance.Occupation
import PercolationClusterHomogenization.Proofs.Conductance.UnitBridge
import PercolationClusterHomogenization.Proofs.Conductance.Duality
import PercolationClusterHomogenization.Proofs.Conductance.Measurability
import PercolationClusterHomogenization.Proofs.Conductance.MuBound
import PercolationClusterHomogenization.Proofs.Conductance.Integrability
import PercolationClusterHomogenization.Proofs.Conductance.Means
import PercolationClusterHomogenization.Proofs.Conductance.CubeVariations
import PercolationClusterHomogenization.Proofs.Conductance.CubeLocal
import PercolationClusterHomogenization.Proofs.Conductance.CubeSubadditive
import PercolationClusterHomogenization.Proofs.Conductance.CubeMuUpperBound
import PercolationClusterHomogenization.Proofs.Conductance.CubeNuDirichlet
import PercolationClusterHomogenization.Proofs.Conductance.CubeNuSubadditiveError
import PercolationClusterHomogenization.Proofs.Conductance.CubeNuMonotone
import PercolationClusterHomogenization.Proofs.Conductance.CubeNuLimit
import PercolationClusterHomogenization.Proofs.Conductance.CubeMuNuComparison
import PercolationClusterHomogenization.Proofs.Conductance.CubeNuLowerBound
import PercolationClusterHomogenization.Proofs.Conductance.CubeNuLowerBoundMean
import PercolationClusterHomogenization.Proofs.Conductance.NuMeans
import PercolationClusterHomogenization.Proofs.Conductance.Ahom
import PercolationClusterHomogenization.Proofs.Conductance.CubeMuMeasurable
import PercolationClusterHomogenization.Proofs.Conductance.CubeMuMoment
import PercolationClusterHomogenization.Proofs.Conductance.CubeMuLocal
import PercolationClusterHomogenization.Proofs.Conductance.CubeMuSubadditiveError
import PercolationClusterHomogenization.Proofs.Conductance.CubeMuSubadditiveMoments
import PercolationClusterHomogenization.Proofs.Conductance.CubeMuStationary
import PercolationClusterHomogenization.Proofs.Conductance.CubeMuConvergence
import PercolationClusterHomogenization.Proofs.Conductance.MuMeans
import PercolationClusterHomogenization.Proofs.Conductance.Independence
import PercolationClusterHomogenization.Proofs.Conductance.CubeMuLoc
import PercolationClusterHomogenization.Proofs.Conductance.CubeMuLocalization
import PercolationClusterHomogenization.Proofs.Conductance.Symmetry
import PercolationClusterHomogenization.Proofs.Conductance.AhomIsotropic
import PercolationClusterHomogenization.Proofs.Conductance.CubeNuEnergyDefect
import PercolationClusterHomogenization.Proofs.Conductance.MuQuadratic
import PercolationClusterHomogenization.Proofs.Conductance.MuEnergyDefect
import PercolationClusterHomogenization.Proofs.Conductance.MuDuality
import PercolationClusterHomogenization.Proofs.Conductance.MinimalSet
import PercolationClusterHomogenization.Proofs.Conductance.MinimalSetBounds
import PercolationClusterHomogenization.Proofs.Conductance.TauIncrements
import PercolationClusterHomogenization.Proofs.Conductance.TauDefects
import PercolationClusterHomogenization.Proofs.Conductance.FiniteVolumeMatrix
import PercolationClusterHomogenization.Proofs.Conductance.FiniteVolumeOmega
import PercolationClusterHomogenization.Proofs.Conductance.OmegaStepOne
import PercolationClusterHomogenization.Proofs.Conductance.OmegaDecayIteration
import PercolationClusterHomogenization.Proofs.Conductance.Identification
import PercolationClusterHomogenization.Proofs.Conductance.FieldPairingEnv
import PercolationClusterHomogenization.Proofs.Conductance.CaccioppoliEnv
import PercolationClusterHomogenization.Proofs.Conductance.ReverseHolderEnv
import PercolationClusterHomogenization.Proofs.Conductance.MeyersClusterEnv
import PercolationClusterHomogenization.Proofs.Conductance.MeyersUniformEnv
import PercolationClusterHomogenization.Proofs.Conductance.RHEventEnv
import PercolationClusterHomogenization.Proofs.Conductance.RHScalesEnv

/-!
# Axiom report

`lake env lean Audit/Axioms.lean` prints the axioms of the results of the library, grouped by the parts of
Armstrong and Dario, *Elliptic regularity and quantitative homogenization on percolation clusters*
(arXiv:1609.09431v2) and of the percolation results they use. `scripts/check_axioms.py` checks that every
report lists only `propext`, `Classical.choice` and `Quot.sound`.
-/

-- The literature statements: well-connected cubes, Theorem 2 (iii) at k = 1 at the origin, and the corrector estimate of Dario and Gu (Proposition 2.12)
#print axioms Rigidity.External.WellConnectedInput
#print axioms Rigidity.External.ArmstrongDarioOrderOneOrigin
#print axioms Rigidity.External.CorrectorQuantitativeInput

-- Slab connectivity above the critical point (Grimmett and Marstrand, d ≥ 3)
#print axioms Rigidity.Percolation.uniformCubeSlabConnectivity_of_criticalProbability_lt

-- Well-connected cubes for d ≥ 3, their reduction to d = 2, and finite clusters for d ≥ 3
#print axioms Rigidity.Percolation.wellConnected_of_three_le
#print axioms Rigidity.Percolation.wellConnectedInput_of_planar
#print axioms Rigidity.Percolation.exists_finite_cluster_radius_le
#print axioms Rigidity.Percolation.exists_finite_cluster_card_le

-- The concentration of the density of the infinite cluster for d = 2 (Dario and Gu, Proposition A.1)
#print axioms Rigidity.Proofs.S2.planar_cluster_density_concentration

-- The concentration of the density of the infinite cluster in every dimension (Dario and Gu, Proposition A.1)
#print axioms Rigidity.Proofs.S2.cluster_density_concentration

-- The continuum multiscale Poincaré inequality of Armstrong and Dario (Proposition A.1)
#print axioms PercolationClusterHomogenization.Continuum.WeakW1.exists_smooth_approximation_physical_cube
#print axioms PercolationClusterHomogenization.Continuum.tendsto_appendixALattice_mean
#print axioms PercolationClusterHomogenization.Continuum.tendsto_appendixALattice_sampled_gradient_integral
#print axioms PercolationClusterHomogenization.Continuum.tendsto_appendixALattice_subcube_gradient_mean_sq_integral
#print axioms PercolationClusterHomogenization.Continuum.exists_appendixA_smooth_multiscalePoincare
#print axioms PercolationClusterHomogenization.Continuum.exists_appendixA_weak_multiscalePoincare

-- The multiscale Poincaré inequality of Armstrong and Dario (Proposition A.2) and its affine form
#print axioms Rigidity.Proofs.Multiscale.multiscalePoincare_holds
#print axioms Rigidity.Proofs.Multiscale.exists_multiscalePoincare_affine

-- The partition into good cubes of Armstrong and Dario (Propositions 2.1 and 2.4, Lemmas 2.7 and 2.8, Corollary 2.10) and the inequalities on the cluster (Lemmas 3.2, 3.3, 3.5 and 3.6, Proposition 3.4, a Gehring lemma on triadic cubes and Proposition 3.8)
#print axioms Rigidity.Percolation.partition_estimates
#print axioms Rigidity.Percolation.partition_estimates_general
#print axioms Rigidity.Percolation.exists_minimalScale
#print axioms Rigidity.Percolation.exists_minimalScale_general
#print axioms Rigidity.Percolation.exists_measure_not_mem_goodCubes_le
#print axioms Rigidity.Percolation.TriadicCube.reachable_of_mem_goodCubes
#print axioms Rigidity.Percolation.reachable_partitionAnchor_of_walk
#print axioms Rigidity.Percolation.partition_sum_abs_sub_coarseAnchor_rpow_le
#print axioms Rigidity.Percolation.partition_sum_gradNormIn_coarseAnchor_rpow_le
#print axioms Rigidity.Percolation.exists_partition_sum_rpow_le_of_latticeSobolevOn
#print axioms Rigidity.Percolation.exists_partition_sum_sq_le_two
#print axioms Rigidity.Proofs.Cluster.caccioppoli_cluster
#print axioms Rigidity.Proofs.Cluster.reverse_holder_partition_cube
#print axioms Rigidity.Proofs.Cluster.gehring_triadic
#print axioms Rigidity.Proofs.Cluster.meyers_cluster

-- The localization and stationarity of the planar subadditive quantities of Armstrong and Dario (Propositions 4.9 and 4.10, (4.40)), the limits of their expectations and the homogenized matrix (Definition 5.1, (5.1)), for d = 2
#print axioms Rigidity.Percolation.exists_measure_planarCappedDiscrepancy_le
#print axioms Rigidity.Percolation.exists_planarNuLoc_localization
#print axioms Rigidity.Percolation.exists_planarMuLoc_localization
#print axioms Rigidity.Percolation.map_planarNuStat_shift
#print axioms Rigidity.Percolation.map_planarMuStat_shift
#print axioms Rigidity.Percolation.exists_tendsto_planarNuMean
#print axioms Rigidity.Percolation.exists_tendsto_planarMuMean
#print axioms Rigidity.Percolation.planarNuLimit_eq_planarAhom
#print axioms Rigidity.Percolation.exists_planarAhom_bounds
#print axioms Rigidity.Percolation.exists_planarMuLimit_two_sided
#print axioms Rigidity.Percolation.sum_mul_le_planarMuLimit_add_planarNuLimit

-- The deterministic steps of the homogenization of the Dirichlet problem of Armstrong and Dario (Lemmas 6.2, 6.3 and 6.4, Proposition 6.1) and the excess-decay iteration (Lemmas 7.2 and 7.3)
#print axioms Rigidity.Dirichlet.innerEdgeEnergy_dirichletSolution_div_le_of_coarse
#print axioms Rigidity.Dirichlet.patch_cubeCutoff_of_not_mem
#print axioms Rigidity.Dirichlet.innerEdgeEnergy_patch_div_le_of_coarse
#print axioms Rigidity.Dirichlet.exists_sum_sq_patch_sub_div_le_of_coarse
#print axioms Rigidity.Dirichlet.sum_abs_grad_boundaryInterpolation_rpow_div_le
#print axioms Rigidity.Dirichlet.sum_sq_sub_le_of_inner_energy_chain
#print axioms Rigidity.Dirichlet.sum_energy_cubeLayer_div_le
#print axioms Rigidity.Proofs.Regularity.armstrongDario_lemma_7_2
#print axioms Rigidity.Proofs.Regularity.armstrongDario_lemma_7_2_zero
#print axioms Rigidity.Proofs.Regularity.armstrongDario_lemma_7_2_one
#print axioms Rigidity.Proofs.Regularity.harmonicRegularity_latticeHarmonicClass
#print axioms Rigidity.Proofs.Regularity.harmonicRegularity_planarHarmonicClass
#print axioms Rigidity.Proofs.Regularity.armstrongDario_lemma_7_2_zero_latticeHarmonic
#print axioms Rigidity.Proofs.Regularity.armstrongDario_lemma_7_2_one_latticeHarmonic
#print axioms Rigidity.Proofs.Regularity.armstrongDario_lemma_7_2_zero_planar
#print axioms Rigidity.Proofs.Regularity.armstrongDario_lemma_7_2_one_planar
#print axioms Rigidity.Proofs.Regularity.armstrongDario_lemma_7_3_zero_planar
#print axioms Rigidity.Proofs.Regularity.armstrongDario_lemma_7_3_one_planar
#print axioms Rigidity.Proofs.Regularity.armstrongDario_orderZero_origin_planar

-- The Sobolev inequality of the lattice and Proposition 3.4 of Armstrong and Dario in every dimension
#print axioms Rigidity.Percolation.IntegerCube.exists_latticeSobolevOn
#print axioms Rigidity.Percolation.exists_sum_rpow_le_of_eq_zero_on_boundary
#print axioms Rigidity.Percolation.exists_partition_sum_rpow_le_of_sum_eq_zero
#print axioms Rigidity.Percolation.exists_partition_sum_rpow_le_of_sum_coarsen_eq_zero
#print axioms Rigidity.Percolation.exists_partition_sum_rpow_le_of_coarsen_eq_zero
#print axioms Rigidity.Percolation.exists_clusterSobolevTwo

-- The energy defects, the finite-volume matrices, the solenoidal field and the identification of the limit from the decay of omega in Section 5 of Armstrong and Dario, for d = 2
#print axioms Rigidity.Percolation.sum_clusterForm_sub_add_sum_planarMu_subcubes_le
#print axioms Rigidity.Percolation.sum_clusterForm_sub_add_planarNu_le_sum_subcubes
#print axioms Rigidity.Percolation.exists_lintegral_planarMuDefect_le
#print axioms Rigidity.Percolation.exists_lintegral_planarNuDefect_le
#print axioms Rigidity.Percolation.exists_planarMuDefect_le_planarMuTau
#print axioms Rigidity.Percolation.exists_planarNuDefect_le_planarNuTau
#print axioms Rigidity.Percolation.summable_planarTau
#print axioms Rigidity.Percolation.exists_planarMuDefect_le_tendsto
#print axioms Rigidity.Percolation.exists_planarNuDefect_le_tendsto
#print axioms Rigidity.Percolation.planarMuLimit_eq_iff_planarOmegaLimit_eq_zero
#print axioms Rigidity.Percolation.forall_planarOmegaLimit_eq_zero_iff
#print axioms Rigidity.Percolation.coarsePairing_planarMuMinimizer
#print axioms Rigidity.Percolation.integral_coarsePairing_planarMuMinimizer
#print axioms Rigidity.Percolation.tendsto_planarAhomInvFinite
#print axioms Rigidity.Percolation.planarMuLimit_eq_planarAhomInvLimit
#print axioms Rigidity.Percolation.exists_planarAhomInvFinite_bounds
#print axioms Rigidity.Percolation.exists_abs_planarAhomInvFinite_sub_le
#print axioms Rigidity.Percolation.sum_solenoidalField_sub_eq_zero
#print axioms Rigidity.Percolation.solenoidalField_eq
#print axioms Rigidity.Percolation.abs_solenoidalField_le
#print axioms Rigidity.Percolation.tsum_sum_grad_mul_solenoidalField
#print axioms Rigidity.Percolation.exists_abs_planarNu_sub_planarMu_sub_le
#print axioms Rigidity.Percolation.exists_planarOmegaD_succ_le
#print axioms Rigidity.Percolation.exists_neg_le_planarOmegaD
#print axioms Rigidity.Percolation.exists_le_mul_pow_of_omega_iteration
#print axioms Rigidity.Percolation.exists_le_mul_pow_of_omega_iteration_of_ge
#print axioms Rigidity.Percolation.exists_planarOmegaD_le_pow_of_decay
#print axioms Rigidity.Percolation.exists_planarTau_le_pow_of_decay
#print axioms Rigidity.Percolation.exists_abs_planarAhomInvLimit_sub_le_of_decay
#print axioms Rigidity.Percolation.planarAhomInvLimit_det_ne_zero
#print axioms Rigidity.Percolation.tendsto_planarAhomFinite
#print axioms Rigidity.Percolation.tendsto_planarOmegaD
#print axioms Rigidity.Percolation.dotProduct_inv_planarAhomInvLimit_le
#print axioms Rigidity.Percolation.planarMuLimit_eq_of_limit_planarOmegaD_nonpos
#print axioms Rigidity.Percolation.planarMuLimit_eq_of_decay

-- The reverse Hölder inequality, the Meyers estimate and the Sobolev inequality on the clusters of integer cubes (Armstrong and Dario, Lemma 3.6, Propositions 3.4 and 3.8)
#print axioms Rigidity.Proofs.Cluster.exists_latticeSobolevOn_two
#print axioms Rigidity.Proofs.Cluster.reverse_holder_partition_cube_of_moment
#print axioms Rigidity.Proofs.Cluster.reverse_holder_partition_of_moment
#print axioms Rigidity.Proofs.Cluster.lowerSobolevTwo_two
#print axioms Rigidity.Proofs.Cluster.mem_clusterVertices_of_adj_mem
#print axioms Rigidity.Proofs.Cluster.planar_reverse_holder_cube_of_moment
#print axioms Rigidity.Proofs.Cluster.reverse_holder_clusterEnergy_local
#print axioms Rigidity.Proofs.Cluster.meyers_cluster_of_local
#print axioms Rigidity.Proofs.Cluster.mem_boxClusterVertices_of_mem_cube
#print axioms Rigidity.Proofs.Cluster.planar_meyers
#print axioms Rigidity.Proofs.Cluster.mem_partitionBoxCluster_of_mem_cube
#print axioms Rigidity.Proofs.Cluster.partition_meyers
#print axioms Rigidity.Percolation.TriadicCube.reachIn_boxWindow_of_reachIn
#print axioms Rigidity.Percolation.TriadicCube.reachIn_planarAnchor_boxPairWindow
#print axioms Rigidity.Percolation.reachIn_planarAnchor_of_boxResolved
#print axioms Rigidity.Percolation.planarBoxCoarseData
#print axioms Rigidity.Percolation.planarBox_sum_abs_sub_coarseAnchor_rpow_le
#print axioms Rigidity.Percolation.planarBox_sum_gradNormIn_coarseAnchor_rpow_le
#print axioms Rigidity.Percolation.exists_planarBox_sum_sq_le
#print axioms Rigidity.Percolation.three_pow_reachScale_le_planarReach_box
#print axioms Rigidity.Percolation.three_pow_pairReachScale_le_planarReach_box
#print axioms Rigidity.Proofs.Cluster.openLaplacian_clusterExtend
#print axioms Rigidity.Proofs.Cluster.openLaplacian_clusterExtend_eq_zero
#print axioms Rigidity.Proofs.Cluster.planar_meyers_clusterHarmonic
#print axioms Rigidity.Percolation.reachable_partitionAnchor_of_reachable_box
#print axioms Rigidity.Percolation.IntegerCube.exists_walk
#print axioms Rigidity.Percolation.partitionBoxCoarseData
#print axioms Rigidity.Percolation.exists_partitionBox_sum_rpow_le_of_latticeSobolevOn
#print axioms Rigidity.Percolation.exists_clusterSobolevTwo_box
#print axioms Rigidity.Percolation.three_pow_reachScale_le_partitionReach_box

-- The coarse energy, the pairings with bounded fields and the restriction defect (Armstrong and Dario, display (4.24), Lemmas 5.5 and 5.7, d = 2)
#print axioms Rigidity.Proofs.Cluster.sum_gradNormIn_coarse_sq_le_clusterForm
#print axioms Rigidity.Proofs.Cluster.edgePairing_clusterExtend_sq_le_clusterForm
#print axioms Rigidity.Proofs.Cluster.sup_planarReach_pow_seven_le
#print axioms Rigidity.Proofs.Cluster.ofReal_coarse_minimizer_le_reachSum
#print axioms Rigidity.Proofs.Cluster.exists_lintegral_coarse_minimizer_le
#print axioms Rigidity.Proofs.Cluster.exists_lintegral_coarse_minimizer_sq_le
#print axioms Rigidity.Proofs.Cluster.sum_rpow_le_of_meyers_cells
#print axioms Rigidity.Proofs.Cluster.sum_mul_le_of_meyers_cells
#print axioms Rigidity.Proofs.Cluster.planarBox_sum_gradNormIn_sq_le_clusterGradSq
#print axioms Rigidity.Proofs.Cluster.planarBox_coarse_energy_le_of_meyers
#print axioms Rigidity.Proofs.Cluster.sum_gradNormIn_coarse_sq_le_sup
#print axioms Rigidity.Proofs.Cluster.three_pow_sup_pairReachScale_le
#print axioms Rigidity.Proofs.Cluster.ofReal_sum_gradNormIn_coarse_sq_le
#print axioms Rigidity.Proofs.Cluster.ofReal_sum_gradNormIn_coarse_planarMuMinimizer_le
#print axioms Rigidity.Percolation.edgePairing
#print axioms Rigidity.Percolation.coarsePairing_eq_edgePairing
#print axioms Rigidity.Percolation.edgeEnergy_le_two_mul_sum_gradNormIn_sq
#print axioms Rigidity.Percolation.edgePairing_sq_le
#print axioms Rigidity.Percolation.card_layer_edges_le
#print axioms Rigidity.Percolation.edgePairing_sq_le_of_subset
#print axioms Rigidity.Proofs.Cluster.exists_lintegral_edgePairing_sub_sum_subcubes_le
#print axioms Rigidity.Proofs.Cluster.TriadicCube.subset_innerSquare
#print axioms Rigidity.Proofs.Cluster.enl_subset_of_mem_innerSquare
#print axioms Rigidity.Proofs.Cluster.card_innerCells_filter_le
#print axioms Rigidity.Proofs.Cluster.edgePairing_innerCells_sq_le
#print axioms Rigidity.Proofs.Cluster.innerSquare
#print axioms Rigidity.Proofs.Cluster.innerSquare_subset
#print axioms Rigidity.Proofs.Cluster.card_sdiff_innerSquare_le
#print axioms Rigidity.Proofs.Cluster.planarBoxResolved_innerSquare
#print axioms Rigidity.Percolation.exists_measure_partitionScale_gt_le
#print axioms Rigidity.Proofs.Cluster.edgePairing_coarse_sq_le_of_meyers
#print axioms Rigidity.Proofs.Cluster.sum_edgePairing_sq_le_planarMuDefect
#print axioms Rigidity.Proofs.Cluster.sum_clusterGradSq_eq_clusterForm
#print axioms Rigidity.Proofs.Cluster.edgePairing_clusterExtend_sq_le_of_meyers
#print axioms Rigidity.Percolation.edgePairing_sub_sum_subcubes_sq_le

-- The subadditive quantities on the clusters of triadic cubes of Z^d (Armstrong and Dario, Section 4 and Definition 5.1, every d >= 2)
#print axioms Rigidity.Percolation.exists_cubeHarmonic_minimizer
#print axioms Rigidity.Percolation.exists_cubeMu_minimizer
#print axioms Rigidity.Percolation.exists_cubeNu_maximizer
#print axioms Rigidity.Percolation.cubeMu
#print axioms Rigidity.Percolation.cubeNu
#print axioms Rigidity.Percolation.cubeMu_nonpos
#print axioms Rigidity.Percolation.cubeNu_nonneg
#print axioms Rigidity.Percolation.cubeNu_le
#print axioms Rigidity.Percolation.cubeMu_mul_latticeVolume_add_cubeForm_sub
#print axioms Rigidity.Percolation.cubeMu_mul_latticeVolume_eq
#print axioms Rigidity.Percolation.cubeFluxPairing_sub_add_cubeForm_sub
#print axioms Rigidity.Percolation.cubeNu_mul_latticeVolume_eq
#print axioms Rigidity.Percolation.cubeNu_sub_cubeMu_eq
#print axioms Rigidity.Percolation.cubeMu_smul_add_smul
#print axioms Rigidity.Percolation.cubeNu_smul_add_smul
#print axioms Rigidity.Percolation.crossingClusterVertices_subset_of_resolved
#print axioms Rigidity.Percolation.cubeRestrictExt_mem_cubeHarmonic
#print axioms Rigidity.Percolation.sum_cubeForm_restrictExt_le
#print axioms Rigidity.Percolation.sum_cubeMu_subcubes_le
#print axioms Rigidity.Percolation.cubeNu_le_sum_subcubes
#print axioms Rigidity.Percolation.sum_cubeForm_sub_add_sum_cubeMu_subcubes_le
#print axioms Rigidity.Percolation.sum_cubeForm_sub_add_cubeNu_le_sum_subcubes
#print axioms Rigidity.Percolation.exists_cubeHarmonic_eq_on_boundary
#print axioms Rigidity.Percolation.exists_cubeNu_maximizer_affine
#print axioms Rigidity.Percolation.cubeNu_le_of_affine_boundary
#print axioms Rigidity.Percolation.exists_cubeNu_eq_of_affine_boundary
#print axioms Rigidity.Percolation.cubeCoarsePairing_eq_faces
#print axioms Rigidity.Percolation.abs_cubeCoarsePairing_sub_le
#print axioms Rigidity.Percolation.cubeBoundaryError_le
#print axioms Rigidity.Percolation.cubeBoundaryWeight_le
#print axioms Rigidity.Percolation.neg_cubeMu_le
#print axioms Rigidity.Percolation.exists_abs_cubeNu_sub_cubeMu_sub_le
#print axioms Rigidity.Percolation.exists_cubeMu_le_cubeNu_sub
#print axioms Rigidity.Percolation.exists_cubeMu_le_neg_sum_sq
#print axioms Rigidity.Percolation.le_cubeNu_add_of_resolved
#print axioms Rigidity.Percolation.exists_le_integral_cubeNu
#print axioms Rigidity.Percolation.exists_cubeAhom_lower_bound
#print axioms Rigidity.Percolation.exists_integral_sum_faces_le
#print axioms Rigidity.Percolation.exists_integral_sum_margin_le
#print axioms Rigidity.Percolation.exists_lintegral_neg_cubeMu_le
#print axioms Rigidity.Percolation.cubeNu_eq_of_equiv
#print axioms Rigidity.Percolation.measurable_cubeNu
#print axioms Rigidity.Percolation.integral_cubeNu_eq_of_scale_eq
#print axioms Rigidity.Percolation.integrable_cubeNu
#print axioms Rigidity.Percolation.flux_error_le
#print axioms Rigidity.Percolation.cubeNu_mul_latticeVolume_le_sum_add
#print axioms Rigidity.Percolation.sum_exp_neg_margin_le
#print axioms Rigidity.Percolation.exists_integral_cubeNu_le_of_scale_le
#print axioms Rigidity.Percolation.cubeNu_eq_sum_polarization
#print axioms Rigidity.Percolation.exists_tendsto_cubeNuMean
#print axioms Rigidity.Percolation.tendsto_cubeNuLimit
#print axioms Rigidity.Percolation.cubeAhom
#print axioms Rigidity.Percolation.cubeNuLimit_eq_cubeAhom
#print axioms Rigidity.Percolation.cubeAhom_symm
#print axioms Rigidity.Percolation.cubeAhom_bounds
#print axioms Rigidity.Percolation.cubeNuDefect_add_le
#print axioms Rigidity.Percolation.exists_lintegral_cubeNuDefect_le

-- The flatness of the coarsened minimizers, the decay of omega and the qualitative part of Proposition 5.2 (Armstrong and Dario, Lemmas 5.8 and 5.9, d = 2)
#print axioms Rigidity.Percolation.PlanarWeakConvergence
#print axioms Rigidity.Percolation.PlanarRestrictQuadCoarsenMu
#print axioms Rigidity.Percolation.PlanarRestrictQuadCoarsenNu
#print axioms Rigidity.Percolation.exists_coarseEnergyMu_majorant
#print axioms Rigidity.Percolation.exists_coarseEnergyNu_majorant
#print axioms Rigidity.Percolation.exists_flatness_le_multiscale
#print axioms Rigidity.Percolation.exists_planarMuFlatness_majorant
#print axioms Rigidity.Percolation.exists_lintegral_planarMuFlatness_le
#print axioms Rigidity.Percolation.exists_planarNuFlatness_majorant
#print axioms Rigidity.Percolation.exists_lintegral_planarNuFlatness_le
#print axioms Rigidity.Percolation.exists_planarMuFlatness_majorant_ae
#print axioms Rigidity.Percolation.exists_planarNuFlatness_majorant_ae
#print axioms Rigidity.Percolation.sum_sq_planarNuGradAvg_sub_le
#print axioms Rigidity.Percolation.exists_lintegral_planarNuGradAvg_sub_le
#print axioms Rigidity.Percolation.caccioppoli_dist
#print axioms Rigidity.Percolation.clusterForm_restrict_le_caccioppoli
#print axioms Rigidity.Percolation.planarNu_sub_planarMu_sub_le
#print axioms Rigidity.Percolation.planarOmega_chain
#print axioms Rigidity.Percolation.planarOmega_real_le
#print axioms Rigidity.Percolation.planarOmega_integral_le
#print axioms Rigidity.Percolation.exists_boundaryMajorant
#print axioms Rigidity.Percolation.exists_lintegral_not_resolved_le
#print axioms Rigidity.Percolation.exists_badMajorant
#print axioms Rigidity.Percolation.exists_lintegral_subMuSum_le
#print axioms Rigidity.Percolation.exists_lintegral_subNuSum_le
#print axioms Rigidity.Percolation.exists_lintegral_nuSubGap_le
#print axioms Rigidity.Percolation.exists_muSubGap_majorant
#print axioms Rigidity.Percolation.exists_subadditivityMajorant
#print axioms Rigidity.Percolation.exists_coarseError_majorant
#print axioms Rigidity.Percolation.planarTau_le_weighted
#print axioms Rigidity.Percolation.exists_planarOmegaD_le_of_inputs
#print axioms Rigidity.Percolation.exists_planarOmegaD_decay
#print axioms Rigidity.Percolation.planarMuLimit_eq_of_inputs

-- Theorem 2(iii) at k = 1 from the mesoscopic regularity of degree two (Armstrong and Dario, Lemma 7.3 and Theorem 2)
#print axioms Rigidity.Proofs.Regularity.ArmstrongDarioMesoscopicDegreeTwo
#print axioms Rigidity.Proofs.Regularity.armstrongDarioOrderOneOrigin_of_mesoscopicDegreeTwo
#print axioms Rigidity.Proofs.Regularity.ballExcess_le_of_clusterBallVolumeL2
#print axioms Rigidity.Proofs.Regularity.weighted_endpoint_step
#print axioms Rigidity.Proofs.Regularity.orderOneEndpoint_step
#print axioms Rigidity.Proofs.Regularity.orderOneEndpoint_iterate
#print axioms Rigidity.Proofs.Regularity.orderOneEndpoint_fit
#print axioms Rigidity.Proofs.Regularity.exists_forall_le_of_orderOneEndpoint
#print axioms Rigidity.Proofs.Regularity.orderOneEndpointData_cluster
#print axioms Rigidity.Proofs.Regularity.clusterLiftMap_mem_harmonicGrowthSpace

-- The partition of Definition 3.7 of Armstrong and Dario from the local family of reverse Hoelder cubes, and Lemmas 5.5 and 5.7 and Proposition 5.2, qualitative part, for p > p_c (d = 2)
#print axioms Rigidity.Proofs.Cluster.measurableSet_not_mem_planarRHGood_local
#print axioms Rigidity.Proofs.Cluster.planar_meyers_rh_uniform
#print axioms Rigidity.Proofs.Cluster.planarRHPartition_of_failureBound
#print axioms Rigidity.Proofs.Cluster.planarRHCube_of_scales
#print axioms Rigidity.Proofs.Cluster.planarRHFailureBound_holds
#print axioms Rigidity.Proofs.Cluster.planarRHPartition_holds
#print axioms Rigidity.Proofs.Cluster.planarRestrictQuadCoarsenMu_holds
#print axioms Rigidity.Proofs.Cluster.planarRestrictQuadCoarsenNu_holds
#print axioms Rigidity.Proofs.Cluster.planarWeakConvergence_holds
#print axioms Rigidity.Proofs.Cluster.planarMuLimit_eq

-- The inputs of Lemmas 5.5 and 5.7 in dimension two from the partition hypothesis PlanarGehringPartition (the earlier form of Lemmas 5.5 and 5.7 and of the qualitative part of Proposition 5.2, d = 2)
#print axioms Rigidity.Proofs.Cluster.PlanarGehringPartition
#print axioms Rigidity.Proofs.Cluster.PlanarReachConcentration
#print axioms Rigidity.Proofs.Cluster.planarReachConcentration_holds
#print axioms Rigidity.Proofs.Cluster.meyers_triadic_uniform
#print axioms Rigidity.Proofs.Cluster.meyers_cluster_of_local_uniform
#print axioms Rigidity.Proofs.Cluster.planar_meyers_uniform
#print axioms Rigidity.Proofs.Cluster.planar_meyers_clusterHarmonic_uniform
#print axioms Rigidity.Proofs.Cluster.partition_meyers_uniform
#print axioms Rigidity.Proofs.Cluster.measure_restrictBad_le
#print axioms Rigidity.Proofs.Cluster.exists_planarMuRestrictError_majorant
#print axioms Rigidity.Proofs.Cluster.exists_planarNuRestrictError_majorant
#print axioms Rigidity.Proofs.Cluster.exists_lintegral_planarMuRestrictFieldError_le
#print axioms Rigidity.Proofs.Cluster.exists_lintegral_sum_subcube_solenoidal_sq_le
#print axioms Rigidity.Proofs.Cluster.exists_lintegral_sq_sub_switchLoc_le
#print axioms Rigidity.Proofs.Cluster.exists_measure_not_planarCapGood_le
#print axioms Rigidity.Proofs.Cluster.exists_variance_planarMuGradAvg_origin_le
#print axioms Rigidity.Proofs.Cluster.planarRestrictQuadCoarsenMu_of_inputs
#print axioms Rigidity.Proofs.Cluster.planarRestrictQuadCoarsenNu_of_inputs
#print axioms Rigidity.Proofs.Cluster.planarRestrictQuadCoarsenMu_of_gehring
#print axioms Rigidity.Proofs.Cluster.planarRestrictQuadCoarsenNu_of_gehring
#print axioms Rigidity.Proofs.Cluster.planarMuLimit_eq_of_gehring
#print axioms Rigidity.Proofs.Cluster.planarWeakConvergence_of_gehring
#print axioms Rigidity.Proofs.Cluster.planarMuLimit_eq_of_gehring_partition
#print axioms Rigidity.Percolation.exists_lintegral_planarMuDefect_le_tau
#print axioms Rigidity.Percolation.exists_lintegral_planarNuDefect_le_tau
#print axioms Rigidity.Percolation.exists_measure_not_mem_planarCoarseGood_le
#print axioms Rigidity.Percolation.planarReach_le_stoppingSize
#print axioms Rigidity.Percolation.measurable_planarMuRestrictError
#print axioms Rigidity.Percolation.measurable_planarNuRestrictError
#print axioms Rigidity.Percolation.measurable_planarMuGen_indicator

-- The rate of Proposition 5.2 and Lemmas 5.3, 5.10 and 5.11 (Step 2) in dimension two
#print axioms Rigidity.Proofs.Cluster.exists_planarOmegaD_decay_holds
#print axioms Rigidity.Proofs.Cluster.exists_planarOmegaD_le_geometric
#print axioms Rigidity.Proofs.Cluster.exists_planarTau_le_geometric
#print axioms Rigidity.Proofs.Cluster.planarAhomInvLimit_eq_inv
#print axioms Rigidity.Proofs.Cluster.exists_abs_planarAhom_inv_sub_planarAhomInvFinite_le
#print axioms Rigidity.Proofs.Cluster.planar_convexp
#print axioms Rigidity.Proofs.Cluster.planar_omegadecayrate
#print axioms Rigidity.Proofs.Cluster.exists_integral_min_planarRhoStat_le
#print axioms Rigidity.Proofs.Cluster.measureReal_sum_ge_le_of_bounded
#print axioms Rigidity.Proofs.Cluster.planar_SIupgrade_step2
#print axioms Rigidity.Proofs.Cluster.abs_quadratic_sub_half_le
#print axioms Rigidity.Proofs.Cluster.planar_minimalset

-- Propositions 5.2 and 5.13, Lemma 5.11 and the minimal scales in dimension two (Armstrong and Dario)
#print axioms Rigidity.Proofs.Cluster.planarMinimalScales_holds
#print axioms Rigidity.Proofs.Cluster.exists_planar_minimalScale
#print axioms Rigidity.Proofs.Cluster.exists_measure_not_planarReachLe_le
#print axioms Rigidity.Proofs.Cluster.reachSum_le_of_planarReach_le
#print axioms Rigidity.Proofs.Cluster.planarRho_le_avg_of_planarReachLe
#print axioms Rigidity.Proofs.Cluster.planarComparisonError_le_of_planarReachLe
#print axioms Rigidity.Proofs.Cluster.sum_subcubesAt_eq_sum_sum
#print axioms Rigidity.Proofs.Cluster.exists_planarRho_tail
#print axioms Rigidity.Proofs.Cluster.planarSubaddGood_of_event
#print axioms Rigidity.Proofs.Cluster.exists_planarSubaddGood_tail
#print axioms Rigidity.Proofs.Cluster.exists_planarSubaddGood_tail_cube
#print axioms Rigidity.Proofs.Cluster.exists_planarBoundN_general
#print axioms Rigidity.Proofs.Cluster.planarBoundN_holds
#print axioms Rigidity.Proofs.Cluster.planarMinimalScales_partition_holds
#print axioms Rigidity.Proofs.Cluster.planarMesoscopicConvergence_holds
#print axioms Rigidity.Proofs.Cluster.planar_subadd_os
#print axioms Rigidity.Proofs.Cluster.osBound_coarse_bound
#print axioms Rigidity.Proofs.Cluster.OsBound.mul
#print axioms Rigidity.Proofs.Cluster.OsBound.add
#print axioms Rigidity.Proofs.Cluster.osBound_indicator
#print axioms Rigidity.Proofs.Cluster.isOsBond_of_osBound
#print axioms Rigidity.Proofs.Cluster.planar_SIupgrade_os
#print axioms Rigidity.Proofs.Cluster.planar_muupbound_os

-- Lemma 7.1, the order-zero regularity and the corrector input in dimension two (Armstrong and Dario)
#print axioms Rigidity.Proofs.Regularity.componentBallL2_le_squareL2
#print axioms Rigidity.Proofs.Regularity.squareL2_le_componentBallL2
#print axioms Rigidity.Proofs.Regularity.ballDist_le_squareHarmonicDist
#print axioms Rigidity.Proofs.Regularity.squareOsc_le_ballExcess
#print axioms Rigidity.Proofs.Regularity.le_sum_squareIterCoeff
#print axioms Rigidity.Proofs.Regularity.harmonicApproximation_of_squares
#print axioms Rigidity.Proofs.Regularity.le_sum_prod_of_step
#print axioms Rigidity.Proofs.Regularity.le_of_geometric_step
#print axioms Rigidity.Proofs.Regularity.exists_planarOrderZeroDecay
#print axioms Rigidity.Proofs.Regularity.card_ball_ge_of_clusterCubeDensity
#print axioms Rigidity.Proofs.Regularity.armstrongDarioOrderZeroTwo_of_planarHarmonicApproximation
#print axioms Rigidity.Proofs.Regularity.planarHarmonicApproximationAt_of_squareEstimates
#print axioms Rigidity.Proofs.Regularity.mem_supp_of_mem_clusterVertices
#print axioms Rigidity.Proofs.Regularity.mem_clusterVertices_succ
#print axioms Rigidity.Proofs.Regularity.planarHarmonicApproximationTwo_of_squareEstimates
#print axioms Rigidity.Proofs.Regularity.eq_zero_of_slopeAsymptotics_zero
#print axioms Rigidity.Proofs.Regularity.clusterRestrictTo_mem_clusterHarmonic
#print axioms Rigidity.Proofs.Regularity.clusterForm_clusterRestrictTo_le

-- Lemma 7.3, (7.18) at k = 2, and Theorem 2(iii) at k = 1 in dimension two (Armstrong and Dario)
#print axioms Rigidity.Proofs.Regularity.armstrongDario_lemma_7_2_two_planar
#print axioms Rigidity.Proofs.Regularity.armstrongDario_lemma_7_3_two_planar
#print axioms Rigidity.Proofs.Regularity.harmonicRegularity_three_latticeHarmonicClass
#print axioms Rigidity.Proofs.Regularity.polynomialComparison_latticeHarmonicCubic
#print axioms Rigidity.Proofs.Regularity.armstrongDario_lemma_7_2_two_latticeHarmonic
#print axioms Rigidity.Proofs.Regularity.armstrongDario_lemma_7_3_two_latticeHarmonic
#print axioms Rigidity.Proofs.Regularity.componentBallL2_le_sum_abs_of_latticeHarmonic
#print axioms Rigidity.Proofs.Regularity.coarse_top_bounds
#print axioms Rigidity.Proofs.Regularity.harmonicApproximation_error_le
#print axioms Rigidity.Proofs.Regularity.mesoscopicDegreeTwo_core
#print axioms Rigidity.Proofs.Regularity.mesoscopicDegreeTwoAt_of_inputs
#print axioms Rigidity.Proofs.Regularity.armstrongDarioMesoscopicDegreeTwoPlanar_of_inputs
#print axioms Rigidity.Proofs.Regularity.armstrongDarioOrderOneOriginTwo_of_inputs
#print axioms Rigidity.Proofs.Regularity.orderOneOrigin_of_mesoscopicDegreeTwoAt
#print axioms Rigidity.Proofs.Regularity.armstrongDarioOrderOneOriginTwo_of_mesoscopicDegreeTwoPlanar
#print axioms Rigidity.Proofs.Regularity.planarCoarseHarmonicApproximationTwo_iff
#print axioms Rigidity.Proofs.Regularity.planarPartCubeMoments_holds
#print axioms Rigidity.Proofs.Regularity.planarPartitionSizeScale_of_partCubeMoments
#print axioms Rigidity.Proofs.Regularity.planarHarmonicApproximationTwo_of_squareEstimates_holds
#print axioms Rigidity.Proofs.Regularity.armstrongDarioMesoscopicDegreeTwoPlanar_of_squareEstimates

-- Theorem 1 of Armstrong and Dario in dimension two (the homogenization error for the Dirichlet problem)
#print axioms Rigidity.Percolation.exists_planarAhom_eq_smul_one
#print axioms Rigidity.Percolation.planarNuLimit_signedPermSlope
#print axioms Rigidity.Percolation.planarPartitionEvent_configurationMap_iff
#print axioms Rigidity.Dirichlet.exists_mu_test_of_subcubes
#print axioms Rigidity.Dirichlet.abs_cubeEdgeSlope_sub_sum_tiles_le
#print axioms Rigidity.Dirichlet.sum_subcube_errors_le
#print axioms Rigidity.Dirichlet.planar_lemmaSixTwo
#print axioms Rigidity.Dirichlet.exists_planar_sum_sq_le_of_eq_zero
#print axioms Rigidity.Dirichlet.planar_sum_abs_grad_boundaryInterpolation_rpow_div_le
#print axioms Rigidity.Dirichlet.sum_three_pow_pairReachScale_rpow_le
#print axioms Rigidity.Dirichlet.planarMu_le_test
#print axioms Rigidity.Dirichlet.planar_lemmaSixThree
#print axioms Rigidity.Dirichlet.planar_sum_sq_sub_uhom_le
#print axioms Rigidity.Dirichlet.planar_error_chain
#print axioms Rigidity.Dirichlet.chain_le
#print axioms Rigidity.Dirichlet.planarHomogenizationError_of_inputs
#print axioms Rigidity.Dirichlet.planarHomogenizationError_holds

-- Lemma 7.1 and the order-zero regularity in dimension two from Theorem 1 (Armstrong and Dario)
#print axioms Rigidity.Proofs.Regularity.planarPartitionSizeScale_of_minimalScales
#print axioms Rigidity.Proofs.Regularity.coarseComparison_on_square
#print axioms Rigidity.Proofs.Regularity.planarCoarseComparisonTwo_of_minimalScales
#print axioms Rigidity.Proofs.Regularity.sum_sq_coarse_sub_mean_le
#print axioms Rigidity.Proofs.Regularity.squareL2_coarse_sub_le
#print axioms Rigidity.Proofs.Regularity.planarCoarseBoundTwo_of_minimalScales
#print axioms Rigidity.Proofs.Regularity.planarHarmonicDistTwo_of_homogenizationError
#print axioms Rigidity.Proofs.Regularity.planarSquareEstimatesTwo_of_parts
#print axioms Rigidity.Proofs.Regularity.planarHarmonicApproximationTwo_of_inputs
#print axioms Rigidity.Proofs.Regularity.armstrongDarioOrderZeroTwo_of_inputs
#print axioms Rigidity.Proofs.Regularity.planarMinimalScalesTwo_holds
#print axioms Rigidity.Proofs.Regularity.planarHomogenizationErrorTwo_holds
#print axioms Rigidity.Proofs.Regularity.planarSquareEstimatesTwo_holds
#print axioms Rigidity.Proofs.Regularity.planarHarmonicApproximationTwo_holds
#print axioms Rigidity.Proofs.Regularity.armstrongDarioOrderZeroTwo_holds

-- Section 3 and the isotropy of the homogenized matrix in every dimension (Armstrong and Dario), and (3.3) and Step 3 of Lemma 3.2 of Dario
#print axioms Rigidity.Proofs.Cluster.GeneralDim.measurableSet_not_mem_rhGood_local
#print axioms Rigidity.Proofs.Cluster.GeneralDim.meyers_rh_uniform
#print axioms Rigidity.Proofs.Cluster.GeneralDim.mem_partitionBoxCluster_of_exit
#print axioms Rigidity.Proofs.Cluster.GeneralDim.rhCube_of_scales
#print axioms Rigidity.Proofs.Cluster.GeneralDim.exists_measure_sum_reach_enl_gt_le
#print axioms Rigidity.Proofs.Cluster.GeneralDim.rhFailureBound_holds
#print axioms Rigidity.Proofs.Cluster.GeneralDim.rhPartition_holds
#print axioms Rigidity.Percolation.reachable_partitionAnchor_of_exit
#print axioms Rigidity.Percolation.partitionReach_le_stoppingSize_coarseGood
#print axioms Rigidity.Percolation.exists_measure_not_mem_coarseGood_le
#print axioms Rigidity.Percolation.cubeNu_signedPerm
#print axioms Rigidity.Percolation.cubeNuLimit_signedPermSlope
#print axioms Rigidity.Percolation.exists_cubeAhom_eq_smul_one

-- The corrected planes, the dimension of the harmonic functions of linear growth and the corrector input in dimension two (Armstrong and Dario, (1.18), Lemma 7.3), with no hypothesis
#print axioms Rigidity.Proofs.Regularity.exists_planar_all_centres_constant_approximation
#print axioms Rigidity.Proofs.Regularity.ae_eventually_scale_le_three
#print axioms Rigidity.Proofs.Regularity.abs_corrector_le_at_scale
#print axioms Rigidity.Proofs.Regularity.componentSlopeAsymptotics_of_scales
#print axioms Rigidity.Proofs.Regularity.planarCorrectedPlaneExistenceTwo_of_sublinearL2
#print axioms Rigidity.Proofs.Regularity.exists_harmonic_of_approximations
#print axioms Rigidity.Proofs.Regularity.planarCorrectorSublinearL2Two_of_affineApproximation
#print axioms Rigidity.Proofs.Regularity.planarCorrectedPlaneExistenceTwo_of_affineApproximation
#print axioms Rigidity.Proofs.Regularity.planarCorrectedPlaneExistenceTwo_of_affineApproximationAe
#print axioms Rigidity.Proofs.Regularity.clusterForm_planarNuSolution_le
#print axioms Rigidity.Proofs.Regularity.sum_sq_extend_sub_coarsen_le
#print axioms Rigidity.Proofs.Regularity.sum_sq_coarsen_combo_le
#print axioms Rigidity.Proofs.Regularity.affineApproximation_at_scale
#print axioms Rigidity.Proofs.Regularity.radicand_le
#print axioms Rigidity.Proofs.Regularity.ae_eventually_planarNuFlatness_le
#print axioms Rigidity.Proofs.Regularity.planarAffineApproximationAeTwo_of_nuFlatness
#print axioms Rigidity.Proofs.Regularity.planarCorrectedPlaneExistenceTwo_of_nuFlatness
#print axioms Rigidity.Proofs.Regularity.planarAffineApproximationAeTwo_of_minimalScales
#print axioms Rigidity.Proofs.Regularity.planarCorrectedPlaneExistenceTwo_of_minimalScales
#print axioms Rigidity.Proofs.Regularity.eq_clusterLiftMap_of_orderOne

-- (1.18) and (1.22) in dimension two with minimal scales of class O_s (Armstrong and Dario, Lemma 5.8, (5.33)), and Lemma 3.2 of Dario with no hypothesis
#print axioms Rigidity.Proofs.Regularity.exists_isOsBond_of_events
#print axioms Rigidity.Proofs.Regularity.exists_restrictBad_os
#print axioms Rigidity.Proofs.Regularity.planarNuDefect_le_of_errors
#print axioms Rigidity.Proofs.Regularity.exists_planarFlatness_le_of_reach
#print axioms Rigidity.Proofs.Regularity.exists_flatnessBound_le
#print axioms Rigidity.Proofs.Regularity.exists_measure_flatnessBad_le
#print axioms Rigidity.Proofs.Regularity.exists_planarNuFlatness_os
#print axioms Rigidity.Proofs.Regularity.planarAffineApproximationTwo_of_subaddOs
#print axioms Rigidity.Proofs.Regularity.planarCorrectorSublinearL2Two_of_subaddOs
#print axioms Rigidity.Proofs.Regularity.exists_isOsBond_scale_le_three
#print axioms Rigidity.Proofs.Regularity.exists_corrector_sup_os
#print axioms Rigidity.Proofs.Regularity.eq_add_of_isCorrectedPlane
#print axioms Rigidity.Proofs.Regularity.planarNuSubaddOsTwo_holds

-- Localization, stationarity and limits of the subadditive quantity mu in every dimension, and the partition of Definition 3.9 (Armstrong and Dario, Section 4, Definition 3.9)
#print axioms Rigidity.Percolation.cubeMu_eq_of_equiv
#print axioms Rigidity.Percolation.cubeMu_eq_of_adj_iff_of_anchor_eq
#print axioms Rigidity.Percolation.cubeMu_shift_translation_of_partition
#print axioms Rigidity.Percolation.cappedCube_goodCubes_eq_of_localBonds
#print axioms Rigidity.Percolation.anchor_cappedCube_goodCubes_eq_of_localBonds
#print axioms Rigidity.Percolation.exists_measure_ne_cappedCube_goodCubes_le
#print axioms Rigidity.Percolation.exists_measure_cubeCappedDiscrepancy_le
#print axioms Rigidity.Percolation.exists_measure_not_cubeLocalGood_le
#print axioms Rigidity.Percolation.neg_cubeMu_le_latticeVolume_sq
#print axioms Rigidity.Percolation.cubeMuLoc_eq_of_good
#print axioms Rigidity.Percolation.measurable_cubeMuLoc_localBondSigma
#print axioms Rigidity.Percolation.indepFun_cubeMuLoc
#print axioms Rigidity.Percolation.exists_cubeMuLoc_localization
#print axioms Rigidity.Percolation.measurable_cubeNu_localBondSigma
#print axioms Rigidity.Percolation.indepFun_cubeNu
#print axioms Rigidity.Percolation.map_cubeMuStat_shift
#print axioms Rigidity.Percolation.indepFun_cubeMuStat
#print axioms Rigidity.Percolation.cubeMuStat_eq_of_good
#print axioms Rigidity.Percolation.exists_cubeMuStat_localization
#print axioms Rigidity.Percolation.exists_lintegral_neg_cubeMu_le_of_scale_eq
#print axioms Rigidity.Percolation.tendsto_lintegral_cubeMuLoc_of_tendsto
#print axioms Rigidity.Percolation.tendsto_lintegral_neg_cubeMu_of_tendsto
#print axioms Rigidity.Percolation.measurable_cubeMu_indicator
#print axioms Rigidity.Percolation.exceptionalMajorant_of_isExceptionalEdge
#print axioms Rigidity.Percolation.exceptionalEdgeCount_le
#print axioms Rigidity.Percolation.sum_cubeMu_subcubes_sub_le
#print axioms Rigidity.Percolation.exists_lintegral_sum_cubeMu_subcubes_sub_le
#print axioms Rigidity.Percolation.exists_lintegral_neg_cubeMu_le_of_scale_le
#print axioms Rigidity.Percolation.exists_tendsto_cubeMuMean
#print axioms Rigidity.Percolation.tendsto_lintegral_neg_cubeMu_of_scale
#print axioms Rigidity.Percolation.tendsto_lintegral_cubeMuLoc_of_scale
#print axioms Rigidity.Percolation.tendsto_lintegral_cubeMuStat_of_scale
#print axioms Rigidity.Proofs.Cluster.GeneralDim.exists_measure_stoppingScale_large_le
#print axioms Rigidity.Proofs.Cluster.GeneralDim.measurableSet_not_mem_meyersGood_local
#print axioms Rigidity.Proofs.Cluster.GeneralDim.exists_meyersFailureBound
#print axioms Rigidity.Proofs.Cluster.GeneralDim.meyersPartition_holds
#print axioms Rigidity.Percolation.cubeMuLimit_smul_add_smul
#print axioms Rigidity.Percolation.exists_cubeMuLimit_bounds
#print axioms Rigidity.Percolation.sum_mul_le_neg_cubeMu_add_cubeNu
#print axioms Rigidity.Percolation.exists_sum_mul_le_cubeMuMean_add_cubeNuMean
#print axioms Rigidity.Percolation.sum_mul_le_cubeMuLimit_add_cubeNuLimit
#print axioms Rigidity.Percolation.cubeMuLimit_ge_of_cubeAhom_eq_smul_one
#print axioms Rigidity.Percolation.exists_cubeMuLimit_two_sided

-- Lemmas 5.3 and 5.4, (5.21)-(5.24) and Step 1(a) of Lemma 5.10 of Armstrong and Dario in every dimension
#print axioms Rigidity.Percolation.abs_slopeQuadratic_sub_half_le
#print axioms Rigidity.Percolation.isSlopeQuadratic_of_eq_dotProduct
#print axioms Rigidity.Percolation.IsSlopeQuadratic.comp_mulVec
#print axioms Rigidity.Percolation.cubeMu_eq_sum_polarization
#print axioms Rigidity.Percolation.sum_mul_le_neg_cubeMu_add_cubeNu_add_mul
#print axioms Rigidity.Percolation.neg_cubeMu_le_cubeMuBound_mul
#print axioms Rigidity.Percolation.cubeOmega_le_cubeRho_mul
#print axioms Rigidity.Percolation.neg_le_cubeOmega
#print axioms Rigidity.Percolation.cube_minimalset
#print axioms Rigidity.Percolation.exceptionalPairing_le
#print axioms Rigidity.Percolation.cubeMuDefect_add_sum_sub_le
#print axioms Rigidity.Percolation.exists_integral_subaddBound_le
#print axioms Rigidity.Percolation.exists_integral_neg_cubeMu_le_of_scale_eq
#print axioms Rigidity.Percolation.exists_lintegral_cubeMuDefect_le
#print axioms Rigidity.Percolation.IsSlopeQuadratic.le_of_nonneg
#print axioms Rigidity.Percolation.isSlopeQuadratic_integral
#print axioms Rigidity.Percolation.isSlopeQuadratic_cubeMuMean
#print axioms Rigidity.Percolation.exists_cubeMuIncrement_le
#print axioms Rigidity.Percolation.exists_cubeNuIncrement_le
#print axioms Rigidity.Percolation.exists_lintegral_cubeMuDefect_le_tau
#print axioms Rigidity.Percolation.exists_lintegral_cubeNuDefect_le_tau
#print axioms Rigidity.Percolation.half_sum_mul_cubeAhomInvFinite_eq
#print axioms Rigidity.Percolation.exists_abs_cubeMuMean_sub_le
#print axioms Rigidity.Percolation.exists_abs_cubeAhomInvFinite_sub_le
#print axioms Rigidity.Percolation.summable_cubeTau
#print axioms Rigidity.Percolation.tendsto_cubeAhomInvFinite
#print axioms Rigidity.Percolation.exists_abs_cubeAhomInvLimit_sub_le
#print axioms Rigidity.Percolation.isSlopeQuadratic_cubeMuLimit
#print axioms Rigidity.Percolation.exists_cubeAhomInvFinite_bounds
#print axioms Rigidity.Percolation.IsSlopeQuadratic.add_sub_sub_eq
#print axioms Rigidity.Percolation.cubeCoarsePairing_cubeMuMinimizer_div
#print axioms Rigidity.Percolation.integral_cubeCoarsePairing_cubeMuMinimizer
#print axioms Rigidity.Percolation.exists_cubeAhomInvFinite_mul_cubeAhomFinite
#print axioms Rigidity.Percolation.cubeMuMean_cubeAhomFinite_sub_le
#print axioms Rigidity.Percolation.cubeOmegaD_succ_le

-- Proposition 5.2, Definition 5.12, Proposition 5.13 and Lemma 5.11 in every dimension from the bound of Lemma 5.9, with the steps of Section 5 in every dimension (Armstrong and Dario)
#print axioms Rigidity.Percolation.IsSlopeQuadratic.sum_single_le_of_nonneg
#print axioms Rigidity.Percolation.sum_sq_mulVec_single_le_of_le
#print axioms Rigidity.Percolation.slopePolar_sq_le
#print axioms Rigidity.Percolation.exists_cubeOmegaD_succ_le
#print axioms Rigidity.Percolation.exists_neg_le_cubeOmegaD
#print axioms Rigidity.Percolation.exists_cubeOmegaD_le_pow_of_decay
#print axioms Rigidity.Percolation.exists_cubeTau_le_pow_of_decay
#print axioms Rigidity.Percolation.isUnit_det_cubeAhomInvLimit
#print axioms Rigidity.Percolation.tendsto_cubeAhomFinite
#print axioms Rigidity.Percolation.tendsto_cubeOmegaD
#print axioms Rigidity.Percolation.sum_mul_inv_cubeAhomInvLimit_mulVec_le
#print axioms Rigidity.Percolation.cubeMuLimit_eq_of_sum_le
#print axioms Rigidity.Percolation.cubeMuLimit_eq_of_decay
#print axioms Rigidity.Percolation.cubeAhomInvLimit_eq_of_decay
#print axioms Rigidity.Percolation.exists_abs_cubeAhomInvLimit_sub_le_of_decay
#print axioms Rigidity.Percolation.exists_abs_cubeMuMean_sub_le_of_decay
#print axioms Rigidity.Percolation.exists_abs_cubeNuIncrement_le_of_decay
#print axioms Rigidity.Percolation.exists_abs_cubeNuMean_sub_le_of_decay
#print axioms Rigidity.Percolation.latticeEdgePairing_sq_le_of_subset
#print axioms Rigidity.Percolation.cubeCoarsePairing_eq_latticeEdgePairing
#print axioms Rigidity.Percolation.partitionBox_coarse_energy_le_of_meyers
#print axioms Rigidity.Percolation.card_sdiff_innerCube_le
#print axioms Rigidity.Percolation.partitionBoxResolved_innerCube
#print axioms Rigidity.Percolation.card_innerCubeCells_filter_le
#print axioms Rigidity.Percolation.innerCubeCells_enl_subset
#print axioms Rigidity.Percolation.sum_clusterGradSq_eq_cubeForm
#print axioms Rigidity.Percolation.sum_gradNormIn_coarse_sq_le_cubeForm
#print axioms Rigidity.Percolation.latticeEdgePairing_cubeExtend_sq_le_cubeForm
#print axioms Rigidity.Percolation.latticeEdgePairing_innerCubeCells_sq_le
#print axioms Rigidity.Percolation.sum_latticeEdgePairing_sq_le_cubeMuDefect
#print axioms Rigidity.Percolation.midCubeCells_isLatticeInterior
#print axioms Rigidity.Percolation.card_midCubeCells_filter_le
#print axioms Rigidity.Percolation.openLaplacian_cubeExtend_eq_zero
#print axioms Rigidity.Percolation.sub_mem_cubeHarmonic_of_mem_subcubesAt
#print axioms Rigidity.Percolation.latticeEdgePairing_coarsen_sub_cubeCoarsePairing
#print axioms Rigidity.Percolation.cubeRestrictError_le_of_good
#print axioms Rigidity.Percolation.cubeMuRestrictError_le_of_good
#print axioms Rigidity.Percolation.cubeNuRestrictError_le_of_good
#print axioms Rigidity.Percolation.cubeMuRestrictError_le_of_not_mem_cubeRestrictBad
#print axioms Rigidity.Percolation.cubeNuRestrictError_le_of_not_mem_cubeRestrictBad
#print axioms Rigidity.Percolation.measure_cubeRestrictBad_le
#print axioms Rigidity.Percolation.exists_measure_cubeRestrictBad_le
#print axioms Rigidity.Percolation.cubeMuRestrictError_le_sizeSum
#print axioms Rigidity.Percolation.cubeNuRestrictError_le_sizeSum
#print axioms Rigidity.Percolation.exists_cubeMuRestrictError_majorant
#print axioms Rigidity.Percolation.exists_cubeNuRestrictError_majorant
#print axioms Rigidity.Percolation.exists_lintegral_cubeMuRestrictError_le
#print axioms Rigidity.Percolation.exists_lintegral_cubeNuRestrictError_le
#print axioms Rigidity.Percolation.exists_cubeFlatness_le_multiscale
#print axioms Rigidity.Percolation.subcubesAt_eq_image_general
#print axioms Rigidity.Percolation.gradSum_eq_latticeEdgePairing
#print axioms Rigidity.Percolation.gradNormSq_eq_gradNormIn_sq_general
#print axioms Rigidity.Percolation.exists_lintegral_coarse_cubeNuSolution_le
#print axioms Rigidity.Percolation.abs_cubeCoarsePairing_single_div_sub_le
#print axioms Rigidity.Percolation.exists_lintegral_cubeNuGradAvg_sub_le
#print axioms Rigidity.Percolation.cubeCoarseEnergy_nonneg
#print axioms Rigidity.Percolation.sum_centers_coarsen_nu_le_general
#print axioms Rigidity.Percolation.exists_cubeNuFlatness_le_pointwise
#print axioms Rigidity.Percolation.sum_sq_le_sq_sum_abs_vec
#print axioms Rigidity.Percolation.aemeasurable_latticeEdgePairing_of_edge
#print axioms Rigidity.Percolation.aemeasurable_sum_gradNormSq_of_edge
#print axioms Rigidity.Percolation.aemeasurable_cubeCoarseEnergy_cubeNuSolution
#print axioms Rigidity.Percolation.aemeasurable_cubeNuRestrictError
#print axioms Rigidity.Percolation.aemeasurable_cubeNuGradAvg
#print axioms Rigidity.Percolation.cubeNuFlatness_arith
#print axioms Rigidity.Percolation.three_pow_mul_rpow_le_of_le
#print axioms Rigidity.Percolation.exists_lintegral_cubeNuFlatness_le
#print axioms Rigidity.Percolation.measurable_cubeNuSolution_edge
#print axioms Rigidity.Percolation.cubeFieldPairing_eq_zero_of_cubeForm
#print axioms Rigidity.Percolation.cubeMuGen_eq_of_variation
#print axioms Rigidity.Percolation.exists_cubeMuGen_variation
#print axioms Rigidity.Percolation.cubeFieldPairing_eq_cubeMuGen
#print axioms Rigidity.Percolation.cubeFluxPairing_comp_symm
#print axioms Rigidity.Percolation.cubeMuGen_eq_of_equiv
#print axioms Rigidity.Percolation.cubeMuGen_eq_of_adj_iff_of_anchor_eq
#print axioms Rigidity.Percolation.measurable_cubeMuGen_indicator
#print axioms Rigidity.Percolation.cubeRho_le_of_forall
#print axioms Rigidity.Percolation.cubeRho_le_of_resolved
#print axioms Rigidity.Percolation.sum_mul_inv_cubeAhom_mulVec_nonneg
#print axioms Rigidity.Percolation.cubeAhom_mulVec_inv_mulVec
#print axioms Rigidity.Percolation.cubeRho_le_zero_of_not
#print axioms Rigidity.Percolation.cubeComparisonError_le
#print axioms Rigidity.Percolation.integrable_cubeOmega
#print axioms Rigidity.Percolation.integral_cubeOmega_le
#print axioms Rigidity.Percolation.exists_sum_integral_cubeOmega_single_le_of_decay
#print axioms Rigidity.Percolation.exists_cubeRho_majorant_of_decay
#print axioms Rigidity.Percolation.cubeRho_eq_of_cubeLocalData_eq
#print axioms Rigidity.Percolation.cubeRhoLoc_eq_of_good
#print axioms Rigidity.Percolation.measurable_cubeRhoLoc_localBondSigma
#print axioms Rigidity.Percolation.cubeRhoStat_eq_of_good
#print axioms Rigidity.Percolation.map_cubeRhoStat_shift
#print axioms Rigidity.Percolation.indepFun_comp_cubeRhoStat_sum
#print axioms Rigidity.Percolation.exists_integral_min_cubeRhoStat_le_of_decay
#print axioms Rigidity.Percolation.disjoint_localRegion_add_smul
#print axioms Rigidity.Percolation.measureReal_sum_min_cubeRhoStat_gt_le_of_decay
#print axioms Rigidity.Percolation.card_filter_exceptionalMajorant_le
#print axioms Rigidity.Percolation.cubeRho_le_of_sizeLe
#print axioms Rigidity.Percolation.cubeRho_le_avg_add_of_sizeLe
#print axioms Rigidity.Percolation.measure_not_partitionSizeLe_le
#print axioms Rigidity.Percolation.sum_subcubesAt_eq_sum_sum_add_smul
#print axioms Rigidity.Percolation.exists_cubeRho_tail_of_decay
#print axioms Rigidity.Percolation.faceSizeSum_le_of_sizeLe
#print axioms Rigidity.Percolation.marginSizeSum_le_of_sizeLe
#print axioms Rigidity.Percolation.cubeComparisonError_le_of_sizeLe
#print axioms Rigidity.Percolation.cubeMuBound_le_of_sizeLe
#print axioms Rigidity.Percolation.cubeSubaddGood_of_sizeLe
#print axioms Rigidity.Percolation.cubeRhoCap_le
#print axioms Rigidity.Percolation.rhoSubaddConst_le
#print axioms Rigidity.Percolation.comparisonCap_le
#print axioms Rigidity.Percolation.pow_mul_exp_neg_mul_le
#print axioms Rigidity.Percolation.minimalset_bound_le
#print axioms Rigidity.Percolation.measure_le_of_lt_six
#print axioms Rigidity.Percolation.threshold_le
#print axioms Rigidity.Percolation.pow_mul_pow_sq_le
#print axioms Rigidity.Percolation.lemma511_terms_le
#print axioms Rigidity.Percolation.exists_cubeSubaddGood_tail_of_decay
#print axioms Rigidity.Percolation.cubeSubaddGood_of_statGood
#print axioms Rigidity.Percolation.exists_cubeSubaddGood_tail_cube_of_decay
#print axioms Rigidity.Percolation.mem_subcubesAt_of_subset_general
#print axioms Rigidity.Percolation.exists_three_pow_mul_exp_rpow_le
#print axioms Rigidity.Percolation.isOsBond_toReal_of_exp_moment_general
#print axioms Rigidity.Percolation.exists_cubeBoundN_general_of_decay
#print axioms Rigidity.Percolation.exists_cubeBoundN_of_decay
#print axioms Rigidity.Percolation.cubeSubaddErr_nonneg
#print axioms Rigidity.Percolation.isSlopeQuadratic_cubeMuErr
#print axioms Rigidity.Percolation.isSlopeQuadratic_cubeNuErr
#print axioms Rigidity.Percolation.abs_cubeMuErr_le
#print axioms Rigidity.Percolation.abs_cubeNuErr_le
#print axioms Rigidity.Percolation.measurable_cubeMuErr
#print axioms Rigidity.Percolation.measurable_cubeNuErr
#print axioms Rigidity.Percolation.measurable_cubeSubaddErr
#print axioms Rigidity.Percolation.sum_abs_single_add_single_le
#print axioms Rigidity.Percolation.sum_abs_single_le
#print axioms Rigidity.Percolation.sum_abs_slopeMatrix_le
#print axioms Rigidity.Percolation.cubeSubaddErr_le_of_good
#print axioms Rigidity.Percolation.TriadicCube.toIntegerCube_vertices_nonempty
#print axioms Rigidity.Percolation.stoppingSize_le_sizeMax
#print axioms Rigidity.Percolation.sizeMax_nonneg
#print axioms Rigidity.Percolation.cubeSubaddErr_le_sizeMax
#print axioms Rigidity.Percolation.exists_poly_le_three_rpow_general
#print axioms Rigidity.Percolation.osBound_sizeMax
#print axioms Rigidity.Percolation.exists_cubeSubaddErr_isOsBond_of_decay
#print axioms Rigidity.Percolation.cubeOmega_eq_sub
#print axioms Rigidity.Percolation.exists_cubeOmega_isOsBond_of_decay
#print axioms Rigidity.Percolation.exists_neg_cubeMu_le_isOsBond_of_decay

-- Lemma 5.7 in every dimension: the solenoidal field, displays (5.28) to (5.31), Lemma 5.5 for a bounded field, (4.24) in expectation, the variance step and (5.25) for every cube (Armstrong and Dario)
#print axioms Rigidity.Percolation.latticeEdgePairing_cubeSolenoidalField_eq_zero
#print axioms Rigidity.Percolation.latticeEdgePairing_cubeSolenoidalField_origin
#print axioms Rigidity.Percolation.exists_lintegral_coarse_cubeMuMinimizer_le
#print axioms Rigidity.Percolation.exists_lintegral_latticeEdgePairing_sub_sum_subcubesAt_le
#print axioms Rigidity.Percolation.exists_lintegral_cubeMuRestrictFieldError_le
#print axioms Rigidity.Percolation.exists_lintegral_sum_subcube_cubeSolenoidal_sq_le
#print axioms Rigidity.Percolation.measurable_cubeMuMinimizer_edge
#print axioms Rigidity.Percolation.indepFun_cubeSwitchLoc
#print axioms Rigidity.Percolation.sq_sub_cubeSwitchLocValue_le
#print axioms Rigidity.Percolation.exists_lintegral_sq_sub_cubeSwitchLoc_le
#print axioms Rigidity.Percolation.exists_variance_cubeMuGradAvg_origin_le
#print axioms Rigidity.Percolation.exists_lintegral_cubeMuGradAvg_origin_le
#print axioms Rigidity.Percolation.cubeMuGradAvg_shift_eq_of_good
#print axioms Rigidity.Percolation.exists_lintegral_cubeMuGradAvg_sub_le
#print axioms Rigidity.Percolation.exists_lintegral_cubeMuFlatness_le
#print axioms Rigidity.Percolation.cubeForm_restrict_le_caccioppoli
#print axioms Rigidity.Percolation.cubeNu_sub_cubeMu_chain
#print axioms Rigidity.Percolation.measurable_cubeFlatnessError_cubeMuMinimizer
#print axioms Rigidity.Percolation.measurable_cubeFlatnessError_cubeNuSolution
#print axioms Rigidity.Percolation.cubeCoarseningError_le_of_sizeLe
#print axioms Rigidity.Percolation.cubeOmega_le_of_sizeLe
#print axioms Rigidity.Percolation.integral_cubeOmegaX_le
#print axioms Rigidity.Percolation.exists_integral_nuDefectMajorant_le
#print axioms Rigidity.Percolation.exists_measure_omegaBad_le
#print axioms Rigidity.Percolation.exists_integral_omegaBad_le
#print axioms Rigidity.Percolation.omegaConst_le
#print axioms Rigidity.Percolation.exists_cubeOmegaD_term_le
#print axioms Rigidity.Percolation.exists_cubeOmegaD_le_decay
#print axioms Rigidity.Percolation.exists_h59
#print axioms Rigidity.Percolation.exists_cubeOmegaD_le_pow
#print axioms Rigidity.Percolation.exists_cubeTau_le_pow
#print axioms Rigidity.Percolation.exists_abs_cubeAhomInvLimit_sub_le_pow
#print axioms Rigidity.Percolation.cubeAhomInvLimit_eq
#print axioms Rigidity.Percolation.cubeMuLimit_eq
#print axioms Rigidity.Percolation.exists_abs_cubeMuMean_sub_le_pow
#print axioms Rigidity.Percolation.exists_abs_cubeNuMean_sub_le_pow
#print axioms Rigidity.Percolation.exists_cubeRho_majorant
#print axioms Rigidity.Percolation.exists_cubeRho_tail
#print axioms Rigidity.Percolation.exists_cubeOmega_isOsBond
#print axioms Rigidity.Percolation.exists_neg_cubeMu_le_isOsBond
#print axioms Rigidity.Percolation.exists_cubeSubaddGood_tail
#print axioms Rigidity.Percolation.exists_cubeSubaddErr_isOsBond
#print axioms Rigidity.Percolation.exists_cubeBoundN
#print axioms Rigidity.Percolation.TriadicCube.isPlanarAnchor_iff_of_meshed
#print axioms Rigidity.Percolation.TriadicCube.planarAnchor_eq_of_adj_iff_vertices
#print axioms Rigidity.Percolation.MeshedFlipBound.good
#print axioms Rigidity.Percolation.MeshedFlipBound.stable
#print axioms Rigidity.Percolation.MeshedFlipBound.stopping
#print axioms Rigidity.Percolation.planarPartCube_eq_of_meshedFlipBound
#print axioms Rigidity.Percolation.side_planarPartCube_le_of_near
#print axioms Rigidity.Percolation.side_planarPartCube_le_of_meshedFlipBound
#print axioms Rigidity.Percolation.lrCrossing_vendorConfig_of_reachIn
#print axioms Rigidity.Percolation.exists_dualWalk_of_not_crossing
#print axioms Rigidity.Percolation.exists_faceWalk_of_not_crossing
#print axioms Rigidity.Percolation.exists_dart_open_of_crossing
#print axioms Rigidity.Percolation.exists_dart_open_of_vcrossing
#print axioms Rigidity.Percolation.exists_levelCrossing
#print axioms Rigidity.Percolation.exists_exit
#print axioms Rigidity.Percolation.false_of_exit_faceSquare
#print axioms Rigidity.Percolation.false_of_flip_crossing
#print axioms Rigidity.Percolation.crossing_iff_of_flip
#print axioms Rigidity.Percolation.vcrossing_iff_of_flip
#print axioms Rigidity.Percolation.planarMesh_iff_of_flip
#print axioms Rigidity.Percolation.meshedFlipBound_of_flip

-- Theorem 1 of Armstrong and Dario in every dimension (Section 6: Lemmas 6.2 to 6.4 and Proposition 6.1)
#print axioms Rigidity.Dirichlet.cubeForm_le_sum_cubeEnergy
#print axioms Rigidity.Dirichlet.cubeMu_le_test
#print axioms Rigidity.Dirichlet.card_sdiff_crossingClusterVertices_le
#print axioms Rigidity.Dirichlet.exists_cube_sum_sq_le_of_eq_zero
#print axioms Rigidity.Dirichlet.cube_sum_abs_grad_boundaryInterpolation_rpow_div_le
#print axioms Rigidity.Dirichlet.sum_three_pow_reachScale_partition_rpow_le
#print axioms Rigidity.Dirichlet.cube_lemmaSixTwo
#print axioms Rigidity.Dirichlet.innerEdgeEnergy_cubeTilePatch_le
#print axioms Rigidity.Dirichlet.sum_sq_cubeTilePatch_sub_le
#print axioms Rigidity.Dirichlet.cube_lemmaSixThree
#print axioms Rigidity.Dirichlet.cube_sum_sq_sub_uhom_le
#print axioms Rigidity.Dirichlet.sum_abs_grad_cubeDatum_rpow_div_le
#print axioms Rigidity.Dirichlet.cube_error_chain
#print axioms Rigidity.Dirichlet.cube_chain_le
#print axioms Rigidity.Dirichlet.cubeMinimalScales_holds
#print axioms Rigidity.Dirichlet.cubeMesoscopicConvergence_holds
#print axioms Rigidity.Dirichlet.cubeHomogenizationError_of_inputs
#print axioms Rigidity.Dirichlet.cubeHomogenizationError_holds

-- Lemma 7.1 and Theorem 2 (iii) at k = 0 in every dimension (the partition into good cubes)
#print axioms Rigidity.Proofs.Regularity.harmonicApproximation_of_cubes
#print axioms Rigidity.Proofs.Regularity.exists_cubeOrderZeroDecay
#print axioms Rigidity.Proofs.Regularity.cubeHarmonicApproximationAt_of_cubeEstimates
#print axioms Rigidity.Proofs.Regularity.mem_supp_of_mem_crossingClusterVertices
#print axioms Rigidity.Proofs.Regularity.mem_crossingClusterVertices_succ
#print axioms Rigidity.Proofs.Regularity.cubeHarmonicApproximation_of_cubeEstimates
#print axioms Rigidity.Proofs.Regularity.armstrongDarioOrderZero_of_cubeHarmonicApproximation
#print axioms Rigidity.Proofs.Cluster.GeneralDim.cubeRegularityScales_holds
#print axioms Rigidity.Proofs.Regularity.cubePartitionSizeScale_holds
#print axioms Rigidity.Proofs.Regularity.coarseComparison_on_cube
#print axioms Rigidity.Proofs.Regularity.cubeCoarseComparisonAS_holds
#print axioms Rigidity.Proofs.Regularity.sum_sq_coarse_sub_mean_le_cube
#print axioms Rigidity.Proofs.Regularity.cubeL2_coarse_sub_le
#print axioms Rigidity.Proofs.Regularity.cubeCoarseBoundAS_holds
#print axioms Rigidity.Proofs.Regularity.abs_grad_le_of_cubeInterior_cube
#print axioms Rigidity.Proofs.Regularity.abs_sub_le_of_grad_le_cube
#print axioms Rigidity.Proofs.Regularity.cubeGradNorm_le
#print axioms Rigidity.Proofs.Regularity.sum_sq_coarse_sub_homogenized_le_cube
#print axioms Rigidity.Proofs.Regularity.cubeHarmonicDist_le_of_theoremOne_cube
#print axioms Rigidity.Proofs.Regularity.cubeHarmonicDistAS_holds
#print axioms Rigidity.Proofs.Regularity.cubeEstimatesAS_holds
#print axioms Rigidity.Proofs.Regularity.cubeHarmonicApproximation_holds
#print axioms Rigidity.Proofs.Regularity.armstrongDarioOrderZero_holds

-- Interior estimates for iterated differences of lattice harmonic functions
#print axioms Rigidity.Proofs.Regularity.iteratedFwd
#print axioms Rigidity.Proofs.Regularity.differenceRadius
#print axioms Rigidity.Proofs.Regularity.add_le_differenceRadius
#print axioms Rigidity.Proofs.Regularity.latticeLaplacian_iteratedFwd_eq_zero
#print axioms Rigidity.Proofs.Regularity.sum_sq_iteratedFwd_le
#print axioms Rigidity.Proofs.Regularity.sq_iteratedFwd_le

-- Centered binomial polynomials and lattice difference identities
#print axioms Rigidity.Proofs.Regularity.centeredBinomial
#print axioms Rigidity.Proofs.Regularity.centeredBinomial_zero
#print axioms Rigidity.Proofs.Regularity.centeredBinomial_one
#print axioms Rigidity.Proofs.Regularity.centeredBinomial_natDegree
#print axioms Rigidity.Proofs.Regularity.centeredBinomial_leadingCoeff
#print axioms Rigidity.Proofs.Regularity.centeredBinomial_degree
#print axioms Rigidity.Proofs.Regularity.normalizedDescPochhammer
#print axioms Rigidity.Proofs.Regularity.normalizedDescPochhammer_fwd
#print axioms Rigidity.Proofs.Regularity.centeredBinomial_eval_eq_normalizedDescPochhammer
#print axioms Rigidity.Proofs.Regularity.centeredBinomial_second_difference
#print axioms Rigidity.Proofs.Regularity.centeredBinomial_second_difference_polynomial
#print axioms Rigidity.Proofs.Regularity.centeredBinomial_eval_int_eq_zero
#print axioms Rigidity.Proofs.Regularity.centeredBinomial_eval_even
#print axioms Rigidity.Proofs.Regularity.centeredBinomial_eval_odd
#print axioms Rigidity.Proofs.Regularity.intFwd
#print axioms Rigidity.Proofs.Regularity.centeredBinomial_eval_fwd
#print axioms Rigidity.Proofs.Regularity.centeredBinomial_eval_zero_fwd
#print axioms Rigidity.Proofs.Regularity.centeredIntDifference
#print axioms Rigidity.Proofs.Regularity.iter_intFwd_centeredBinomial
#print axioms Rigidity.Proofs.Regularity.centeredIntDifference_centeredBinomial
#print axioms Rigidity.Proofs.Regularity.centeredIntDifference_fwd
#print axioms Rigidity.Proofs.Regularity.centeredIntDifference_bwd
#print axioms Rigidity.Proofs.Regularity.centeredIntDifference_fwd_even
#print axioms Rigidity.Proofs.Regularity.centeredIntDifference_fwd_odd
#print axioms Rigidity.Proofs.Regularity.centeredIntDifference_bwd_even
#print axioms Rigidity.Proofs.Regularity.centeredIntDifference_bwd_odd
#print axioms Rigidity.Proofs.Regularity.centeredIntDifference_second

-- Transfer estimates for coarsened functions
#print axioms Rigidity.Proofs.Regularity.componentBallL2_sub_le_of_latticeHarmonic
#print axioms Rigidity.Proofs.Regularity.sum_abs_coarse_sub_le_of_partitionMoments

-- The order-zero excess of Armstrong and Dario (Lemma 7.3)
#print axioms Rigidity.Proofs.Regularity.mesoscopicDegreeZeroAt_holds

-- Centered Newton interpolation and polynomial coefficient bounds
#print axioms Rigidity.Proofs.Regularity.latticeDirections
#print axioms Rigidity.Proofs.Regularity.latticeDirectionList
#print axioms Rigidity.Proofs.Regularity.latticeDirections_eq_sum
#print axioms Rigidity.Proofs.Regularity.latticeDirectionList_length
#print axioms Rigidity.Proofs.Regularity.latticeDirectionList_count
#print axioms Rigidity.Proofs.Regularity.latticeDirectionList_add_single_perm
#print axioms Rigidity.Proofs.Regularity.iteratedFwd_perm
#print axioms Rigidity.Proofs.Regularity.latticeDifferenceCenter
#print axioms Rigidity.Proofs.Regularity.centeredLatticeDifference
#print axioms Rigidity.Proofs.Regularity.centeredLatticeDifference_zero
#print axioms Rigidity.Proofs.Regularity.iteratedFwd_add
#print axioms Rigidity.Proofs.Regularity.iteratedFwd_const_mul
#print axioms Rigidity.Proofs.Regularity.centeredLatticeDifference_add
#print axioms Rigidity.Proofs.Regularity.centeredLatticeDifference_const_mul
#print axioms Rigidity.Proofs.Regularity.latticeDifferenceShift
#print axioms Rigidity.Proofs.Regularity.latticeDifferenceShift_eq_zero_or_one
#print axioms Rigidity.Proofs.Regularity.latticeDifferenceCenter_add_single
#print axioms Rigidity.Proofs.Regularity.latticeDifferenceCenter_add_unit
#print axioms Rigidity.Proofs.Regularity.centeredLatticeDifference_fwd
#print axioms Rigidity.Proofs.Regularity.fwd_prod
#print axioms Rigidity.Proofs.Regularity.iteratedFwd_prod
#print axioms Rigidity.Proofs.Regularity.centeredLatticeDifference_prod
#print axioms Rigidity.Proofs.Regularity.latticeDirectionList_add_two_perm
#print axioms Rigidity.Proofs.Regularity.latticeDifferenceCenter_add_two
#print axioms Rigidity.Proofs.Regularity.latticeDifferenceCenter_sub_unit
#print axioms Rigidity.Proofs.Regularity.centeredLatticeDifference_second
#print axioms Rigidity.Proofs.Regularity.centeredLatticeDifference_binomial_zero
#print axioms Rigidity.Proofs.Regularity.centeredLatticeDifference_binomial_eq_zero_of_degree_lt
#print axioms Rigidity.Proofs.Regularity.latticePolynomialIndices
#print axioms Rigidity.Proofs.Regularity.mem_latticePolynomialIndices
#print axioms Rigidity.Proofs.Regularity.sum_latticePolynomialIndices_sub_single
#print axioms Rigidity.Proofs.Regularity.latticeBinomial
#print axioms Rigidity.Proofs.Regularity.latticeNewtonSum
#print axioms Rigidity.Proofs.Regularity.latticeNewtonInterpolant
#print axioms Rigidity.Proofs.Regularity.centeredLatticeDifference_latticeNewtonInterpolant
#print axioms Rigidity.Proofs.Regularity.centeredLatticeDifference_latticeNewtonSum_eq_zero
#print axioms Rigidity.Proofs.Regularity.centeredLatticeDifference_latticeNewtonInterpolant_eq_zero
#print axioms Rigidity.Proofs.Regularity.iteratedFwd_eq_of_eqOn_stencil
#print axioms Rigidity.Proofs.Regularity.latticeLaplacian_iteratedFwd
#print axioms Rigidity.Proofs.Regularity.latticeBinomial_second
#print axioms Rigidity.Proofs.Regularity.latticeNewtonSum_second
#print axioms Rigidity.Proofs.Regularity.latticeLaplacian_latticeNewtonSum
#print axioms Rigidity.Proofs.Regularity.latticeLaplacian_centeredLatticeDifference
#print axioms Rigidity.Proofs.Regularity.centeredLatticeDifference_eq_zero_of_eq_zero_on_box
#print axioms Rigidity.Proofs.Regularity.sum_centeredLatticeDifference_add_two
#print axioms Rigidity.Proofs.Regularity.latticeLaplacian_latticeNewtonSum_eq_zero_of_le_one
#print axioms Rigidity.Proofs.Regularity.latticeLaplacian_latticeNewtonInterpolant_eq_zero
#print axioms Rigidity.Proofs.Regularity.tensorPolynomialEval
#print axioms Rigidity.Proofs.Regularity.tensorPolynomialGrid
#print axioms Rigidity.Proofs.Regularity.tensorPolynomialGrid_injective
#print axioms Rigidity.Proofs.Regularity.exists_tensorPolynomialGrid_norm_le
#print axioms Rigidity.Proofs.Regularity.abs_centeredLatticeDifference_le_of_zero_at
#print axioms Rigidity.Proofs.Regularity.abs_le_of_centeredLatticeDifference_zero_at
#print axioms Rigidity.Proofs.Regularity.exists_iteratedFwd_le_componentBallL2
#print axioms Rigidity.Proofs.Regularity.differenceRadius_add_two
#print axioms Rigidity.Proofs.Regularity.exists_differenceRadius_le_ball
#print axioms Rigidity.Proofs.Regularity.HarmonicRegularity.polynomialComparison
#print axioms Rigidity.Proofs.Regularity.excessDecay_of_enlarged_scale
#print axioms Rigidity.Proofs.Regularity.tensorSampleMatrix
#print axioms Rigidity.Proofs.Regularity.exists_tensorPolynomialGrid_perturbation
#print axioms Rigidity.Proofs.Regularity.latticeNewtonSum_add
#print axioms Rigidity.Proofs.Regularity.latticeNewtonSum_neg
#print axioms Rigidity.Proofs.Regularity.latticeNewtonSum_sub
#print axioms Rigidity.Proofs.Regularity.latticeNewtonSum_zero
#print axioms Rigidity.Proofs.Regularity.latticeNewtonSum_extend
#print axioms Rigidity.Proofs.Regularity.centeredLatticeDifference_latticeNewtonSum
#print axioms Rigidity.Proofs.Regularity.latticeNewtonHarmonicPoly
#print axioms Rigidity.Proofs.Regularity.latticeNewtonHarmonicPoly_sub_coefficients
#print axioms Rigidity.Proofs.Regularity.latticeNewtonHarmonicPoly_mono
#print axioms Rigidity.Proofs.Regularity.mem_latticeHarmonicClass_of_mem_latticeNewtonHarmonicPoly
#print axioms Rigidity.Proofs.Regularity.latticeNewtonSum_degree_zero
#print axioms Rigidity.Proofs.Regularity.latticeNewtonHarmonicPoly_degree_zero
#print axioms Rigidity.Proofs.Regularity.localCubes
#print axioms Rigidity.Proofs.Regularity.card_localCubes
#print axioms Rigidity.Proofs.Regularity.mem_localCubes_of_dist_lt
#print axioms Rigidity.Proofs.Regularity.infiniteClusterCount_le_card_clusterCubePoints
#print axioms Rigidity.Proofs.Regularity.exists_infiniteClusterCount_lower_bound
#print axioms Rigidity.Proofs.Regularity.exists_clusterCubeDensity_of_concentration

-- The degree-one excess of Armstrong and Dario (Lemma 7.3)
#print axioms Rigidity.Proofs.Regularity.clusterAffine_le_clusterHarmonicQuadratic
#print axioms Rigidity.Proofs.Regularity.clusterHarmonicQuadratic_le_clusterQuadratic
#print axioms Rigidity.Proofs.Regularity.polynomialComparison_clusterHarmonicQuadratic
#print axioms Rigidity.Proofs.Regularity.iInf_clusterBallVolumeL2_eq
#print axioms Rigidity.Proofs.Regularity.clusterBall_card_lower_of_cubeDensity
#print axioms Rigidity.Proofs.Regularity.clusterBall_volumeFraction_le_of_cubeDensity
#print axioms Rigidity.Proofs.Regularity.clusterBallVolumeL2_excess_le_of_ballExcess
#print axioms Rigidity.Proofs.Regularity.sum_geometric_radii_le
#print axioms Rigidity.Proofs.Regularity.sum_geometric_radii_neg_rpow_le
#print axioms Rigidity.Proofs.Regularity.sum_geometric_excess_le
#print axioms Rigidity.Proofs.Regularity.sq_mul_rpow_neg_add_one
#print axioms Rigidity.Proofs.Regularity.div_sq_le_of_cubic_excess
#print axioms Rigidity.Proofs.Regularity.exists_dyadic_top
#print axioms Rigidity.Proofs.Regularity.div_sq_le_of_top_radius
#print axioms Rigidity.Proofs.Regularity.ballExcess_top_div_sq_le
#print axioms Rigidity.Proofs.Regularity.ballExcess_le_of_geometric_quadratic
#print axioms Rigidity.Proofs.Regularity.ballExcess_le_of_geometric_cubic
#print axioms Rigidity.Proofs.Regularity.geometric_cubic_descent_algebra
#print axioms Rigidity.Proofs.Regularity.ballExcess_le_of_cubic_decay
#print axioms Rigidity.Proofs.Regularity.MesoscopicDegreeOneAt
#print axioms Rigidity.Proofs.Regularity.mesoscopicDegreeOneAt_holds

-- Lemma 7.3 at k = 2 in every dimension, and Theorem 2 (iii) at k = 1 from the sublinearity (1.18)
#print axioms Rigidity.Proofs.Regularity.fwd_fwd_fwd_tensorCubicPart
#print axioms Rigidity.Proofs.Regularity.latticeLaplacian_tensorCubicPart
#print axioms Rigidity.Proofs.Regularity.mem_latticeHarmonicCubicPoly_latticeHarmonicTaylorThree
#print axioms Rigidity.Proofs.Regularity.abs_sub_latticeHarmonicTaylorThree_le
#print axioms Rigidity.Proofs.Regularity.harmonicRegularity_cubicPoly_latticeHarmonicClass
#print axioms Rigidity.Proofs.Regularity.le_componentBallL2_of_fwd3
#print axioms Rigidity.Proofs.Regularity.polynomialComparison_latticeHarmonicCubicPoly
#print axioms Rigidity.Proofs.Regularity.armstrongDario_lemma_7_2_two_latticeHarmonicD
#print axioms Rigidity.Proofs.Regularity.armstrongDario_lemma_7_3_two_latticeHarmonicD
#print axioms Rigidity.Proofs.Regularity.abs_le_sum_abs_of_latticeHarmonicD
#print axioms Rigidity.Proofs.Regularity.componentBallL2_le_sum_abs_of_latticeHarmonicD
#print axioms Rigidity.Proofs.Regularity.componentBallL2_coarse_sub_const_leD
#print axioms Rigidity.Proofs.Regularity.sum_abs_coarse_sub_leD
#print axioms Rigidity.Proofs.Regularity.abs_latticeQuadFunD_sub_le
#print axioms Rigidity.Proofs.Regularity.quadSlopeD_le_of_clusterCubeDensity
#print axioms Rigidity.Proofs.Regularity.clusterExcess_two_leD
#print axioms Rigidity.Proofs.Regularity.componentBallL2_coarse_sub_quad_leD
#print axioms Rigidity.Proofs.Regularity.harmonicApproximation_error_leD
#print axioms Rigidity.Proofs.Regularity.coarse_top_boundsD
#print axioms Rigidity.Proofs.Regularity.mesoscopicDegreeTwo_coreD
#print axioms Rigidity.Proofs.Regularity.cube_boundsD
#print axioms Rigidity.Proofs.Regularity.mesoscopicDegreeTwoAt_holds
#print axioms Rigidity.Proofs.Regularity.armstrongDarioMesoscopicDegreeTwo_holds
#print axioms Rigidity.Proofs.Regularity.orderOneEndpointData_clusterL2
#print axioms Rigidity.Proofs.Regularity.orderOneOrigin_of_mesoscopicDegreeTwoAt_of_sublinear
#print axioms Rigidity.Proofs.Regularity.armstrongDarioOrderOneOrigin_of_correctorSublinear

-- Theorem 2 (ii) at k = 1 in every dimension: (1.18) from the approximation of affine functions and the corrected planes from (1.18)
#print axioms Rigidity.Proofs.Regularity.GeneralDim.correctorSublinearL2Ae_of_affineApproximationAe
#print axioms Rigidity.Proofs.Regularity.GeneralDim.exists_corrector_of_scales
#print axioms Rigidity.Proofs.Regularity.GeneralDim.exists_all_centres_constant_approximation
#print axioms Rigidity.Proofs.Regularity.GeneralDim.abs_le_of_coarseData
#print axioms Rigidity.Proofs.Regularity.GeneralDim.ae_eventually_scale_le_three
#print axioms Rigidity.Proofs.Regularity.GeneralDim.componentSlopeAsymptotics_of_scale_bound
#print axioms Rigidity.Proofs.Regularity.GeneralDim.abs_corrector_le_at_scale
#print axioms Rigidity.Proofs.Regularity.GeneralDim.corrector_scale_arith
#print axioms Rigidity.Proofs.Regularity.GeneralDim.correctedPlaneExistence_of_sublinearL2Ae

-- The sublinearity (1.18) of the corrected planes with a minimal scale, and Theorem 2 (iii) at k = 1 from their existence, in every dimension
#print axioms Rigidity.Proofs.Regularity.excess_two_le_of_slopeAsymptotics
#print axioms Rigidity.Proofs.Regularity.quadSlopeD_mul_le_clusterBallVolumeL2
#print axioms Rigidity.Proofs.Regularity.exists_const_sublinear_of_excess
#print axioms Rigidity.Proofs.Regularity.correctorSublinearL2At_of_correctedPlanes
#print axioms Rigidity.Proofs.Regularity.armstrongDarioOrderOneOrigin_of_supercriticalBondCorrectorInput

-- Theorem 2 (i), (ii) and (iii) at k = 1 in every dimension: the approximation of affine functions, the corrected planes, dim A_1 <= d + 1, the qualitative corrector input and the regularity of order one
#print axioms Rigidity.Proofs.Regularity.GeneralDim.ae_eventually_cubeNuFlatness_le
#print axioms Rigidity.Proofs.Regularity.GeneralDim.harmonicOnBall_of_cubeHarmonic
#print axioms Rigidity.Proofs.Regularity.GeneralDim.sum_sq_extend_sub_anchor_le
#print axioms Rigidity.Proofs.Regularity.GeneralDim.sum_sq_coarsen_combo_le
#print axioms Rigidity.Proofs.Regularity.GeneralDim.affineApproximation_at_scale
#print axioms Rigidity.Proofs.Regularity.GeneralDim.cubeAffineApproximationAe_holds
#print axioms Rigidity.Proofs.Regularity.GeneralDim.correctorSublinearL2Ae_holds
#print axioms Rigidity.Proofs.Regularity.GeneralDim.correctedPlaneExistence_holds
#print axioms Rigidity.Proofs.Regularity.GeneralDim.eq_zero_of_slopeAsymptotics_zero
#print axioms Rigidity.Proofs.Regularity.GeneralDim.orderOneDimension_le
#print axioms Rigidity.Proofs.Regularity.GeneralDim.supercriticalBondCorrectorInput_holds
#print axioms Rigidity.Proofs.Regularity.armstrongDarioOrderOneOrigin_holds
#print axioms Rigidity.Proofs.Regularity.correctorSublinearL2At_holds

-- (1.22) of Armstrong and Dario in every dimension
#print axioms Rigidity.Proofs.Regularity.GeneralDim.exists_isOsBond_scale_le_three_os
#print axioms Rigidity.Proofs.Regularity.GeneralDim.exists_corrector_sup_os
#print axioms Rigidity.Proofs.Regularity.GeneralDim.correctorOscSublinear_holds
#print axioms Rigidity.Proofs.Regularity.GeneralDim.abs_corrector_le_of_scales

-- The all-degree lattice iteration and polynomial coefficient estimates
#print axioms Rigidity.Proofs.Regularity.exists_componentEuclideanBall_sample_of_cubeDensity
#print axioms Rigidity.Proofs.Regularity.exists_tensorPolynomialEval_le_componentBallL2
#print axioms Rigidity.Proofs.Regularity.coarsening_le_of_orderZeroDecay
#print axioms Rigidity.Proofs.Regularity.multiIndexFactorial
#print axioms Rigidity.Proofs.Regularity.multiIndexFactorial_pos
#print axioms Rigidity.Proofs.Regularity.multiIndexFactorial_add_single_two
#print axioms Rigidity.Proofs.Regularity.polynomialLaplacian
#print axioms Rigidity.Proofs.Regularity.factorial_mul_coeff_polynomialLaplacian
#print axioms Rigidity.Proofs.Regularity.polynomialOfFactorialCoefficients
#print axioms Rigidity.Proofs.Regularity.coeff_polynomialOfFactorialCoefficients
#print axioms Rigidity.Proofs.Regularity.polynomialLaplacian_polynomialOfFactorialCoefficients_eq_zero_iff
#print axioms Rigidity.Proofs.Regularity.polynomialFactorialCoefficients
#print axioms Rigidity.Proofs.Regularity.polynomialFactorialCoefficients_apply
#print axioms Rigidity.Proofs.Regularity.polynomialOfFactorialCoefficients_polynomialFactorialCoefficients
#print axioms Rigidity.Proofs.Regularity.polynomialFactorialCoefficients_polynomialOfFactorialCoefficients
#print axioms Rigidity.Proofs.Regularity.support_polynomialOfFactorialCoefficients
#print axioms Rigidity.Proofs.Regularity.eval_polynomialOfFactorialCoefficients
#print axioms Rigidity.Proofs.Regularity.exists_latticeNewtonInterpolant_abs_sub_le
#print axioms Rigidity.Proofs.Regularity.exists_harmonicRegularity_latticeNewtonHarmonicPoly
#print axioms Rigidity.Proofs.Regularity.latticeLaplacian_latticeNewtonSum_eq_zero_iff
#print axioms Rigidity.Proofs.Regularity.latticeNewtonTopCoefficients
#print axioms Rigidity.Proofs.Regularity.latticeNewtonSum_split_top
#print axioms Rigidity.Proofs.Regularity.latticeLaplacian_latticeNewtonSum_lower_eq_zero
#print axioms Rigidity.Proofs.Regularity.latticeLaplacian_latticeNewtonSum_top_eq_zero
#print axioms Rigidity.Proofs.Regularity.armstrongDario_lemma_7_2_latticeNewtonHarmonic
#print axioms Rigidity.Proofs.Regularity.scaledBinomialBasis
#print axioms Rigidity.Proofs.Regularity.scaledBinomialBasis_zero
#print axioms Rigidity.Proofs.Regularity.scaledBinomialBasis_inv
#print axioms Rigidity.Proofs.Regularity.scaledBinomialBasis_inv_leadingCoeff
#print axioms Rigidity.Proofs.Regularity.abs_scaledBinomialBasis_le
#print axioms Rigidity.Proofs.Regularity.exists_scaledBinomialBasis_lipschitz
#print axioms Rigidity.Proofs.Regularity.tensorIndexExponent
#print axioms Rigidity.Proofs.Regularity.tensorIndexExponent_apply
#print axioms Rigidity.Proofs.Regularity.tensorIndexExponent_injective
#print axioms Rigidity.Proofs.Regularity.tensorPolynomialEval_rescaled_coeff

-- Mesoscopic excess decay in every degree above one minimal scale
#print axioms Rigidity.Proofs.Regularity.clusterLatticeNewtonHarmonicPoly
#print axioms Rigidity.Proofs.Regularity.mem_clusterLatticeNewtonHarmonicPoly_iff
#print axioms Rigidity.Proofs.Regularity.clusterExcess_latticeNewton_le
#print axioms Rigidity.Proofs.Regularity.clusterExcess_le_of_polynomial_comparison
#print axioms Rigidity.Proofs.Regularity.latticeNewtonExcess_le_of_coarsening
#print axioms Rigidity.Proofs.Regularity.scale_mul_top_coarsening_error
#print axioms Rigidity.Proofs.Regularity.clusterExcess_le_of_coarsened_decay
#print axioms Rigidity.Proofs.Regularity.excessDecay_le_of_basis_change
#print axioms Rigidity.Proofs.Regularity.polynomialOfLatticeNewtonCoefficients
#print axioms Rigidity.Proofs.Regularity.coeff_polynomialOfLatticeNewtonCoefficients
#print axioms Rigidity.Proofs.Regularity.totalDegree_polynomialOfLatticeNewtonCoefficients_le
#print axioms Rigidity.Proofs.Regularity.polynomialLaplacian_polynomialOfLatticeNewtonCoefficients_eq_zero_iff
#print axioms Rigidity.Proofs.Regularity.polynomialOfLatticeNewtonCoefficients_polynomialFactorialCoefficients
#print axioms Rigidity.Proofs.Regularity.eval_polynomialOfLatticeNewtonCoefficients
#print axioms Rigidity.Proofs.Regularity.polynomialLaplacian_add
#print axioms Rigidity.Proofs.Regularity.polynomialLaplacian_neg
#print axioms Rigidity.Proofs.Regularity.polynomialLaplacian_C
#print axioms Rigidity.Proofs.Regularity.clusterContinuumHarmonicPoly
#print axioms Rigidity.Proofs.Regularity.clusterConstants_le_clusterContinuumHarmonicPoly
#print axioms Rigidity.Proofs.Regularity.latticeNewtonSum_const_coeff
#print axioms Rigidity.Proofs.Regularity.clusterConstants_le_clusterLatticeNewtonHarmonicPoly
#print axioms Rigidity.Proofs.Regularity.scaledNewtonExpansion
#print axioms Rigidity.Proofs.Regularity.scaledNewtonExpansion_zero
#print axioms Rigidity.Proofs.Regularity.scaledNewtonExpansion_inv
#print axioms Rigidity.Proofs.Regularity.exists_scaledNewtonExpansion_lipschitz
#print axioms Rigidity.Proofs.Regularity.exists_clusterNewtonPolynomialComparison
#print axioms Rigidity.Proofs.Regularity.exists_mesoscopicLatticeNewtonDecay
#print axioms Rigidity.Proofs.Regularity.exists_mesoscopicContinuumPolynomialDecay
#print axioms Rigidity.Proofs.Regularity.clusterCubeDensity_of_quadratic_locality
#print axioms Rigidity.Proofs.Regularity.exists_generalMesoscopicInputs
#print axioms Rigidity.Proofs.Regularity.mesoscopicContinuumPolynomialDecay_holds
#print axioms Rigidity.Proofs.Regularity.polynomialEval
#print axioms Rigidity.Proofs.Regularity.contDiff_polynomialEval
#print axioms Rigidity.Proofs.Regularity.differentiable_polynomialEval
#print axioms Rigidity.Proofs.Regularity.fderiv_polynomialEval_basis
#print axioms Rigidity.Proofs.Regularity.fderiv_twice_polynomialEval_basis
#print axioms Rigidity.Proofs.Regularity.laplacian_polynomialEval
#print axioms Rigidity.Proofs.Regularity.polynomialLaplacian_eq_zero_iff

-- Theorem 2 (i) at degree one: quantitative affine approximation
#print axioms Rigidity.Proofs.Regularity.orderOneGlobalApproximation_holds

-- Dirichlet approximation of continuum polynomials
#print axioms Rigidity.Proofs.Cluster.mem_partitionBoxCluster_of_near_cube
#print axioms Rigidity.Proofs.Cluster.card_le_mul_card_partitionBoxCluster_sdiff_of_scale_le
#print axioms Rigidity.Proofs.Cluster.card_filter_partitionCube_scale_le
#print axioms Rigidity.Proofs.Cluster.exterior_fraction_partitionBoxCluster
#print axioms Rigidity.Proofs.Cluster.sum_partition_side_le_of_reach_moment
#print axioms Rigidity.Proofs.Cluster.exists_dirichlet_box_cutoff
#print axioms Rigidity.Proofs.Cluster.GeneralDim.DirichletMeyersBoxes
#print axioms Rigidity.Proofs.Cluster.GeneralDim.measurable_partitionReach_at
#print axioms Rigidity.Proofs.Cluster.GeneralDim.exists_dirichletMeyersBoxes_minimalScale
#print axioms Rigidity.Proofs.Cluster.sum_sq_le_of_clusterSobolevTwo_of_zero_fraction
#print axioms Rigidity.Proofs.Cluster.weighted_sobolev_sum_rpow_le_avg
#print axioms Rigidity.Proofs.Cluster.le_avg_rpow_inv_of_le
#print axioms Rigidity.Proofs.Cluster.reverse_holder_of_cutoff_energy
#print axioms Rigidity.Proofs.Cluster.exists_dirichlet_box_reverse_holder
#print axioms Rigidity.Proofs.Cluster.meyers_triadic_uniform_moment_rate
#print axioms Rigidity.Proofs.Cluster.zeroTraceDifference
#print axioms Rigidity.Proofs.Cluster.zeroTraceDifference_sub_eq_zero_of_adj
#print axioms Rigidity.Proofs.Cluster.clusterGradSq_zeroTraceDifference_le
#print axioms Rigidity.Proofs.Cluster.sum_clusterGradSq_le_of_dirichlet_cutoff
#print axioms Rigidity.Percolation.exists_cubeHarmonic_eq_on_boundary_bounded
#print axioms Rigidity.Percolation.cubeForm_self_le_of_eq_on_boundary
#print axioms Rigidity.Dirichlet.cubeForm_le_of_lipschitz_datum
#print axioms Rigidity.Dirichlet.avg_augmented_dirichlet_energy_le
#print axioms Rigidity.Dirichlet.cubeGradNorm_le_of_augmented_energy
#print axioms Rigidity.Dirichlet.exists_cubeGradNorm_le_of_dirichletMeyersBoxes
#print axioms Rigidity.Proofs.S2.IsOsBond.pow
#print axioms Rigidity.Dirichlet.mesoscopic_loss_mul_decay_le
#print axioms Rigidity.Dirichlet.exists_triadic_scale_mul_between
#print axioms Rigidity.Dirichlet.canonicalCubeHomogenizationError_holds
#print axioms Rigidity.Dirichlet.CanonicalCubeHomogenizationError
#print axioms Rigidity.Dirichlet.canonicalCubeHomogenizationError_of_inputs
#print axioms Rigidity.Dirichlet.CanonicalCubeHomogenizationError.toCubeHomogenizationError
#print axioms Rigidity.Dirichlet.le_of_unit_condLaplacian_nonpos
#print axioms Rigidity.Dirichlet.condLaplacian_sq_nonpos_of_eq_zero
#print axioms Rigidity.Dirichlet.sq_le_dirichletSolution_sq
#print axioms Rigidity.Dirichlet.dirichletSolution_nonneg
#print axioms Rigidity.Dirichlet.sum_mul_condLaplacian_swap
#print axioms Rigidity.Dirichlet.cubeFaceParabola
#print axioms Rigidity.Dirichlet.cubeFaceParabola_nonneg
#print axioms Rigidity.Dirichlet.condLaplacian_cubeFaceParabola
#print axioms Rigidity.Dirichlet.cubeFaceBarrier
#print axioms Rigidity.Dirichlet.two_le_condLaplacian_cubeFaceBarrier
#print axioms Rigidity.Dirichlet.cubeInteriorRestriction
#print axioms Rigidity.Dirichlet.two_mul_sum_le_cubeFaceBarrier_laplacian
#print axioms Rigidity.Dirichlet.condLaplacian_cubeInteriorRestriction
#print axioms Rigidity.Dirichlet.cubeFaceBarrier_le_size_of_near_face
#print axioms Rigidity.Dirichlet.sum_cubeInterior_boundaryNeighbor_le
#print axioms Rigidity.Dirichlet.sum_cubeFaceBarrier_boundaryNeighbor_le
#print axioms Rigidity.Dirichlet.sum_cubeInterior_le_of_harmonic_on_faces
#print axioms Rigidity.Dirichlet.exists_face_of_mem_boundary
#print axioms Rigidity.Dirichlet.cubeFaceSquareData
#print axioms Rigidity.Dirichlet.cubeFaceSquareData_mem_faces
#print axioms Rigidity.Dirichlet.sum_cubeFaceSquareData
#print axioms Rigidity.Dirichlet.cubeFaceSquareSolution
#print axioms Rigidity.Dirichlet.cubeFaceSquareSolution_nonneg
#print axioms Rigidity.Dirichlet.cubeFaceSquareSolution_harmonic
#print axioms Rigidity.Dirichlet.sum_cubeFaceSquareSolution_le
#print axioms Rigidity.Dirichlet.unit_condLaplacian_sum
#print axioms Rigidity.Dirichlet.sq_le_sum_cubeFaceSquareSolution
#print axioms Rigidity.Dirichlet.sum_sq_cube_le_boundary
#print axioms Rigidity.Dirichlet.mem_cubeInterior_of_isLatticeInterior
#print axioms Rigidity.Dirichlet.not_mem_cubeInterior_of_mem_face
#print axioms Rigidity.Percolation.abs_cubeCoarsen_sub_le_of_lipschitz
#print axioms Rigidity.Dirichlet.abs_cubeDatum_sub_le_of_lipschitz
#print axioms Rigidity.Dirichlet.sum_boundary_le_sum_faces
#print axioms Rigidity.Dirichlet.abs_cubeDatum_le_of_abs_le
#print axioms Rigidity.Dirichlet.sum_abs_cubeDatum_sub_le_boundaryError
#print axioms Rigidity.Dirichlet.sum_sq_cubeDatum_sub_le_boundaryError
#print axioms Rigidity.Dirichlet.sum_sq_dirichletSolution_sub_le_boundaryError
#print axioms Rigidity.Percolation.cubeBoundaryError_le_of_lipschitz_energy
#print axioms Rigidity.Proofs.Regularity.componentBall_mem_crossingCluster_and_interior
#print axioms Rigidity.Proofs.Regularity.cubeExtend_isHarmonicInBall
#print axioms Rigidity.Proofs.Regularity.componentBallL2_le_clusterCubeL2_of_subset
#print axioms Rigidity.Proofs.Regularity.componentBallL2_cubeExtend_sub_le
#print axioms Rigidity.Proofs.Regularity.clusterCubeL2_le_of_sum_sq_le
#print axioms Rigidity.Proofs.Regularity.clusterCubeL2_le_of_abs_le
#print axioms Rigidity.Proofs.Regularity.clusterCubeL2_sub_le_of_dirichlet_errors
#print axioms Rigidity.Proofs.Regularity.exists_cube_harmonic_lifts
#print axioms Rigidity.Proofs.Regularity.condLaplacian_latticeNewtonSum_eq_zero
#print axioms Rigidity.Proofs.Regularity.exists_latticeNewtonSum_polynomial_data
#print axioms Rigidity.Proofs.Regularity.exists_localBallPolynomialLifts_of_cubeLifts
#print axioms Rigidity.Proofs.Regularity.exists_cube_harmonic_lift_of_dirichlet_bounds

-- Norms, growth, and decay of corrected polynomials
#print axioms Rigidity.Proofs.Regularity.clusterBallVolumeSeminorm
#print axioms Rigidity.Proofs.Regularity.clusterBallVolumeSeminorm_apply
#print axioms Rigidity.Proofs.Regularity.radiusMonotone_clusterBallVolumeSeminorm
#print axioms Rigidity.Proofs.Regularity.restrictContinuumPolynomial
#print axioms Rigidity.Proofs.Regularity.exists_clusterBallVolumeL2_restrictContinuumPolynomial_le
#print axioms Rigidity.Proofs.Regularity.exists_continuumBallSeminorm_polynomial_le_clusterBallVolumeL2
#print axioms Rigidity.Proofs.Regularity.componentGlobalHarmonic
#print axioms Rigidity.Proofs.Regularity.IsHarmonicInBall.sub_of_componentGlobalHarmonic
#print axioms Rigidity.Proofs.Regularity.IsHarmonicInBall.of_componentGlobalHarmonic
#print axioms Rigidity.Proofs.Regularity.HomogeneousPolynomialLiftErrors
#print axioms Rigidity.Proofs.Regularity.exists_componentPolynomialLift_preliminary
#print axioms Rigidity.Proofs.Regularity.exists_componentPolynomialLift_drop_top_le
#print axioms Rigidity.Proofs.Regularity.exists_componentLocalApproximation_of_lifts
#print axioms Rigidity.Proofs.Regularity.componentPolynomialLift
#print axioms Rigidity.Proofs.Regularity.componentPolynomialLift_mem_globalHarmonic
#print axioms Rigidity.Proofs.Regularity.exists_componentPolynomialLift_error_le
#print axioms Rigidity.Proofs.Regularity.exists_componentPolynomialLift_norm_growth
#print axioms Rigidity.Proofs.Regularity.radiusMonotone_componentBallSeminorm_of_card_pow
#print axioms Rigidity.Proofs.Regularity.exists_componentSharpApproximation
#print axioms Rigidity.Proofs.Regularity.continuumPolynomial
#print axioms Rigidity.Proofs.Regularity.continuumPolynomial_apply
#print axioms Rigidity.Proofs.Regularity.continuumScaledCoefficients
#print axioms Rigidity.Proofs.Regularity.continuumBallSeminorm_polynomial_le
#print axioms Rigidity.Proofs.Regularity.exists_continuumScaledCoefficients_le
#print axioms Rigidity.Proofs.Regularity.continuumScaledCoefficients_growth
#print axioms Rigidity.Proofs.Regularity.exists_continuumBallSeminorm_polynomial_growth
#print axioms Rigidity.Proofs.Regularity.seminorm_corrected_approximations_le
#print axioms Rigidity.Proofs.Regularity.correctedLiftRadius
#print axioms Rigidity.Proofs.Regularity.exists_globalHarmonic_of_corrected_approximations
#print axioms Rigidity.Proofs.Regularity.exists_correctedPolynomialLift
#print axioms Rigidity.Proofs.Regularity.componentBallL2_le_of_correctedLiftRadius
#print axioms Rigidity.Proofs.Regularity.exists_correctedPolynomialLift_all_radii
#print axioms Rigidity.Proofs.Regularity.ballExcess_le_of_one_step
#print axioms Rigidity.Proofs.Regularity.mem_submodule_of_componentBallL2_approximation
#print axioms Rigidity.Proofs.Regularity.componentL2Subpolynomial_of_eventually_le_pow
#print axioms Rigidity.Proofs.Regularity.eq_harmonicGrowthSpace_of_localApproximation
#print axioms Rigidity.Proofs.Regularity.exists_globalHarmonic_of_ball_bounds
#print axioms Rigidity.Proofs.Regularity.ballExcess_le_of_relative_approximation
#print axioms Rigidity.Proofs.Regularity.exists_ballExcess_one_step_of_lifts
#print axioms Rigidity.Proofs.Regularity.harmonicPolynomials
#print axioms Rigidity.Proofs.Regularity.mem_harmonicPolynomials
#print axioms Rigidity.Proofs.Regularity.harmonicHomogeneousComponent
#print axioms Rigidity.Proofs.Regularity.harmonicHomogeneousComponent_val
#print axioms Rigidity.Proofs.Regularity.sub_homogeneousComponent_mem_harmonicPolynomials
#print axioms Rigidity.Proofs.Regularity.harmonicPolynomialLift
#print axioms Rigidity.Proofs.Regularity.harmonicPolynomialLift_sub_drop_top
#print axioms Rigidity.Proofs.Regularity.map_eq_sum_harmonicHomogeneousComponent
#print axioms Rigidity.Proofs.Regularity.polynomialLaplacianLinear
#print axioms Rigidity.Proofs.Regularity.polynomialLaplacianLinear_apply
#print axioms Rigidity.Proofs.Regularity.polynomialLaplacian_homogeneousComponent_eq_zero
#print axioms Rigidity.Proofs.Regularity.homogeneousHarmonicPolynomials
#print axioms Rigidity.Proofs.Regularity.mem_homogeneousHarmonicPolynomials
#print axioms Rigidity.Proofs.Regularity.homogeneousComponent_mem_homogeneousHarmonicPolynomials
#print axioms Rigidity.Proofs.Regularity.norm_continuumScaledCoefficients_mono
#print axioms Rigidity.Proofs.Regularity.harmonicPolynomialLift_error_le
#print axioms Rigidity.Proofs.Regularity.rpow_sub_mul_norm_unitCoefficients
#print axioms Rigidity.Proofs.Regularity.constantHarmonicPolynomialLift
#print axioms Rigidity.Proofs.Regularity.constantHarmonicPolynomialLift_apply
#print axioms Rigidity.Proofs.Regularity.replaceHomogeneousPolynomialLift
#print axioms Rigidity.Proofs.Regularity.replaceHomogeneousPolynomialLift_same
#print axioms Rigidity.Proofs.Regularity.replaceHomogeneousPolynomialLift_of_ne
#print axioms Rigidity.Proofs.Regularity.harmonicPolynomialLift_congr
#print axioms Rigidity.Proofs.Regularity.continuumScaledCoefficients_eq_smul_of_isHomogeneous
#print axioms Rigidity.Proofs.Regularity.norm_continuumScaledCoefficients_homogeneousComponent_le
#print axioms Rigidity.Proofs.Regularity.exists_continuumBallSeminorm_homogeneousComponent_le
#print axioms Rigidity.Proofs.Regularity.exists_lift_norm_comparison
#print axioms Rigidity.Proofs.Regularity.lift_norm_growth
#print axioms Rigidity.Proofs.Regularity.norm_continuumScaledCoefficients_eq_ratio_pow
#print axioms Rigidity.Proofs.Regularity.harmonicPolynomialLift_drop_top_le
#print axioms Rigidity.Proofs.Regularity.exists_linearHomogeneousClusterLift
#print axioms Rigidity.Proofs.Regularity.addGroupSeminorm_sum_le
#print axioms Rigidity.Proofs.Regularity.exists_linear_lift_le_of_basis
#print axioms Rigidity.Proofs.Regularity.exists_local_approximation_of_relative_lifts
#print axioms Rigidity.Proofs.Regularity.exists_mem_forall_le_of_higher_degree_approximation
#print axioms Rigidity.Proofs.Regularity.restrictContinuumPolynomialLinear
#print axioms Rigidity.Proofs.Regularity.continuumUnitCoefficients
#print axioms Rigidity.Proofs.Regularity.continuumUnitCoefficients_injective
#print axioms Rigidity.Proofs.Regularity.clusterBallVolumeSeminorm_smul
#print axioms Rigidity.Proofs.Regularity.exists_mem_forall_le_of_enlarged_scale
#print axioms Rigidity.Proofs.Regularity.seminorm_le_pow_of_enlarged_scale
#print axioms Rigidity.Proofs.Regularity.singlePolynomialRpowConst
#print axioms Rigidity.Proofs.Regularity.exists_mem_forall_le_of_ballExcess_rpow_le

-- Higher-order regularity on the infinite component
#print axioms Rigidity.Proofs.Regularity.ComponentPolynomialRegularityAt
#print axioms Rigidity.Proofs.Regularity.exists_componentPolynomialRegularityAt_of_lifts
#print axioms Rigidity.Proofs.Regularity.higherOrderRegularity_holds
#print axioms Rigidity.Proofs.Regularity.exists_higherRegularityInputs
#print axioms Rigidity.Proofs.Regularity.PolynomialSamplingDensity
#print axioms Rigidity.Proofs.Regularity.MesoscopicContinuumPolynomialDecayAt
#print axioms Rigidity.Proofs.Regularity.LocalHomogeneousPolynomialLiftsAt
#print axioms Rigidity.Proofs.Regularity.exists_nextHomogeneousPolynomialLift
#print axioms Rigidity.Proofs.Regularity.exists_homogeneousPolynomialLiftErrors

-- Fully open endpoint of unit-bond regularity
#print axioms Rigidity.Proofs.Regularity.exists_fullyOpenHigherRegularityInputs
#print axioms Rigidity.Proofs.Regularity.uniqueInfiniteComponent_allOpen_eq_latticeComponent
#print axioms Rigidity.Proofs.Regularity.componentLaplacian_latticeComponent_eq_latticeLaplacian
#print axioms Rigidity.Proofs.Regularity.IsHarmonicInBall.mem_latticeHarmonicClass
#print axioms Rigidity.Proofs.Regularity.latticeComponent_clusterCubePoints_card_ge
#print axioms Rigidity.Proofs.Regularity.latticeComponent_ball_card_ge
#print axioms Rigidity.Proofs.Regularity.mesoscopicContinuumPolynomialDecay_one_of_lattice
#print axioms Rigidity.Proofs.Regularity.higherOrderRegularity_of_inputs
#print axioms Rigidity.Proofs.Regularity.higherOrderRegularity_unitBond_holds
#print axioms Rigidity.Proofs.Regularity.exists_mesoscopicLatticeContinuumPolynomialDecay
#print axioms Rigidity.Proofs.Regularity.exists_fullyOpenMesoscopicInputs
#print axioms Rigidity.Proofs.Regularity.clusterLatticeNewtonHarmonicPoly_latticeComponent
#print axioms Rigidity.Proofs.Regularity.exists_latticeNewtonVolumeExcessDecay
#print axioms Rigidity.Proofs.Regularity.mesoscopicContinuumPolynomialDecay_unitBond_holds

-- Sobolev inequality with zero open-boundary trace
#print axioms Rigidity.Percolation.exists_crossingCluster_anchor_adj_of_boundary
#print axioms Rigidity.Percolation.openBoundaryPartitionAnchor
#print axioms Rigidity.Percolation.openBoundaryPartitionCoarseData
#print axioms Rigidity.Percolation.openBoundaryPartitionCoarseData_reachScale
#print axioms Rigidity.Percolation.openBoundaryPartitionCoarseData_pairReachScale
#print axioms Rigidity.Percolation.openBoundaryPartitionCoarseData_zero_trace
#print axioms Rigidity.Percolation.CoarseData.sum_rpow_le_of_latticeSobolevZeroOn_reach
#print axioms Rigidity.Percolation.exists_partition_sum_rpow_le_of_eq_zero_on_open_boundary
#print axioms Rigidity.Percolation.exists_partition_sum_rpow_le_of_coarsen_eq_zero_on_open_boundary

-- Dimension-dependent scale exponent in Armstrong and Dario, Lemma 7.3
#print axioms Rigidity.Dirichlet.exists_smoothed_datum_mu_bounds
#print axioms Rigidity.Dirichlet.exists_smoothed_dirichlet_approximation
#print axioms Rigidity.Proofs.Regularity.fixedMismatch_interpolation_exponent
#print axioms Rigidity.Proofs.Regularity.smoothing_mismatch_le_cutoff_rate
#print axioms Rigidity.Proofs.Regularity.exists_smoothing_input_rates_of_parent_norms
#print axioms Rigidity.Proofs.Regularity.smoothingInputExponent_pos
#print axioms Rigidity.Proofs.Regularity.exists_smoothing_stochastic_inputs
#print axioms Rigidity.Proofs.Regularity.exists_cubeHarmonicDist_le_of_smoothed_comparison
#print axioms Rigidity.Proofs.Regularity.exists_cubeHarmonicApproximation_half_power_of_smoothed_comparison
#print axioms Rigidity.Proofs.Regularity.mesoscopicContinuumPolynomialDecay_unitBond_of_halfPower_fixedExponent
#print axioms Rigidity.Proofs.Regularity.mesoscopicContinuumPolynomialDecay_unitBond_with_dimension_exponent

-- Translated-cube localization in Armstrong and Dario, (4.44) and Lemma 4.11
#print axioms Rigidity.Percolation.partitionClosureHarmonic
#print axioms Rigidity.Percolation.partitionClosureMuMinimizer
#print axioms Rigidity.Percolation.boxLocalHarmonic
#print axioms Rigidity.Percolation.translatedCubeLocalMuMinimizer
#print axioms Rigidity.Percolation.translatedCubeMuEnergyDiscrepancy
#print axioms Rigidity.Percolation.translatedCubeMuGradientDiscrepancy
#print axioms Rigidity.Percolation.exists_measure_translatedCubeLocalizationAgreement_compl_le
#print axioms Rigidity.Percolation.translatedCubeMuEnergyDiscrepancy_le_of_agreement
#print axioms Rigidity.Percolation.translatedCubeMuGradientDiscrepancy_le_of_agreement
#print axioms Rigidity.Percolation.translatedCubeMuEnergyDiscrepancy_le_partitionSizeSum
#print axioms Rigidity.Percolation.translatedCubeMuGradientDiscrepancy_le_partitionSizeSum
#print axioms Rigidity.Percolation.exists_osBound_cubeMuLocalEnergyDiscrepancy
#print axioms Rigidity.Percolation.exists_osBound_cubeMuLocalGradientDiscrepancy
#print axioms Rigidity.Percolation.exists_osBound_translatedCubeMuEnergyDiscrepancy
#print axioms Rigidity.Percolation.exists_osBound_translatedCubeMuGradientDiscrepancy

-- Cell-size weight for a zero open-boundary trace in Proposition 3.4
#print axioms Rigidity.Percolation.openBoundaryLocalPartitionCoarseData
#print axioms Rigidity.Percolation.openBoundaryLocalPartitionCoarseData_regionOverlap
#print axioms Rigidity.Percolation.exists_partition_sum_rpow_le_of_eq_zero_on_open_boundary_cell_size

-- The continuum mollified datum in Armstrong and Dario, Lemma 6.4
#print axioms Rigidity.Continuum.sum_abs_boundaryInterpolation_rpow_le
#print axioms Rigidity.Continuum.sum_abs_boundaryInterpolation_rpow_div_le_of_partitionMoment
#print axioms Rigidity.Continuum.exists_normalized_boundaryInterpolation_rpow_le_of_partitionMoment
#print axioms Rigidity.Continuum.unitCell
#print axioms Rigidity.Continuum.closedCube
#print axioms Rigidity.Continuum.cellExtension
#print axioms Rigidity.Continuum.cellMollification
#print axioms Rigidity.Continuum.measurableSet_unitCell
#print axioms Rigidity.Continuum.volume_unitCell
#print axioms Rigidity.Continuum.integrable_cellExtension
#print axioms Rigidity.Continuum.contDiff_cellMollification
#print axioms Rigidity.Continuum.halfUnitBox
#print axioms Rigidity.Continuum.measurableSet_halfUnitBox
#print axioms Rigidity.Continuum.volume_halfUnitBox
#print axioms Rigidity.Continuum.CellKernel
#print axioms Rigidity.Continuum.unitCell_eq_of_mem
#print axioms Rigidity.Continuum.cellExtension_eq_of_mem
#print axioms Rigidity.Continuum.hasFDerivAt_cellMollification
#print axioms Rigidity.Continuum.cellCentre_near
#print axioms Rigidity.Continuum.abs_cellExtension_sub_le_of_donors
#print axioms Rigidity.Continuum.abs_cellMollification_sub_le_of_donors
#print axioms Rigidity.Continuum.CellKernel.fderiv_eq_zero_of_eq_zero
#print axioms Rigidity.Continuum.CellKernel.integral_fderiv_eq_zero
#print axioms Rigidity.Continuum.CellKernel.integrable_fderiv
#print axioms Rigidity.Continuum.CellKernel.bddAbove_fderiv_norm
#print axioms Rigidity.Continuum.CellKernel.gradientSup
#print axioms Rigidity.Continuum.CellKernel.fderiv_norm_le_gradientSup
#print axioms Rigidity.Continuum.CellKernel.gradientSup_nonneg
#print axioms Rigidity.Continuum.CellKernel.integral_fderiv_norm_le
#print axioms Rigidity.Continuum.norm_fderiv_cellMollification_le_of_donors
#print axioms Rigidity.Continuum.CellKernel.toFun
#print axioms Rigidity.Continuum.CellKernel.smooth
#print axioms Rigidity.Continuum.CellKernel.compactSupport
#print axioms Rigidity.Continuum.CellKernel.nonneg
#print axioms Rigidity.Continuum.CellKernel.tsupport_subset
#print axioms Rigidity.Continuum.CellKernel.integral_one
#print axioms Rigidity.Continuum.exists_latticeCell_of_mem_enlargedCube
#print axioms Rigidity.Continuum.exists_latticeCell_of_sub_mem_halfUnitBox
#print axioms Rigidity.Percolation.TriadicCube.exists_narrow_testCube_near
#print axioms Rigidity.Percolation.TriadicCube.IsWellConnectedRoot.exists_narrow_testCube_reachable_or
#print axioms Rigidity.Continuum.abs_sum_mul_rpow_le
#print axioms Rigidity.Continuum.integrable_abs_sum_mul_rpow_and_integral_le
#print axioms Rigidity.Continuum.normalized_integral_abs_sum_mul_rpow_le
#print axioms Rigidity.Continuum.normalized_sum_abs_add_rpow_le
#print axioms Rigidity.Continuum.normalized_integral_le_of_discrete_decomposition
#print axioms Rigidity.Percolation.TriadicCube.near_of_abs_sub_le_pow
#print axioms Rigidity.Continuum.exists_partitionMomentScale
#print axioms Rigidity.Percolation.abs_sub_le_sum_gradNormIn_of_walk_support
#print axioms Rigidity.Continuum.cellKernelWeight
#print axioms Rigidity.Continuum.DonorCellCover
#print axioms Rigidity.Continuum.donorCellCover_of_exists
#print axioms Rigidity.Continuum.cellKernelWeight_nonneg
#print axioms Rigidity.Continuum.cellKernelWeight_eq_convolution
#print axioms Rigidity.Continuum.integrable_cellKernelWeight
#print axioms Rigidity.Continuum.integrableOn_cellKernelWeight
#print axioms Rigidity.Continuum.integral_cellKernelWeight
#print axioms Rigidity.Continuum.setIntegral_cellKernelWeight_le_one
#print axioms Rigidity.Continuum.cellMollification_eq_sum_cellKernelWeight
#print axioms Rigidity.Continuum.sum_cellKernelWeight_eq_one
#print axioms Rigidity.Continuum.cellKernelWeight_le_one
#print axioms Rigidity.Continuum.donorUnitVertices
#print axioms Rigidity.Continuum.donorNearCellVertices
#print axioms Rigidity.Continuum.donorBoundaryGradientSum
#print axioms Rigidity.Continuum.DonorAnchorSupport
#print axioms Rigidity.Continuum.abs_sub_anchor_le_donorBoundaryGradientSum
#print axioms Rigidity.Continuum.exists_walk_donorUnitVertices
#print axioms Rigidity.Continuum.abs_sub_le_donorUnitGradientSum
#print axioms Rigidity.Continuum.mem_cubeLayer_two_of_near_boundaryDonor
#print axioms Rigidity.Continuum.boundaryInterpolation_le_donorSums_of_support
#print axioms Rigidity.Continuum.donorAnchorSupport_of_near
#print axioms Rigidity.Continuum.measurableSet_closedCube
#print axioms Rigidity.Continuum.donorCellCover_closedCube
#print axioms Rigidity.Continuum.normalized_cellMollification_rpow_le
#print axioms Rigidity.Continuum.exists_normalized_mollifiedBoundaryDatum_le_of_partitionMoment
#print axioms Rigidity.Continuum.exists_mollifiedBoundaryDatum_scale
#print axioms Rigidity.Continuum.exists_normalized_gradient_mollifiedCubeDatum_le_of_partitionMoment
#print axioms Rigidity.Continuum.exists_mollifiedBoundaryGradient_scale
#print axioms Rigidity.Proofs.Cluster.enlSquare_eq_origin_shift
#print axioms Rigidity.Proofs.Cluster.centeredTripleGood_congr
#print axioms Rigidity.Proofs.Cluster.measurableSet_centeredTripleGood_local
#print axioms Rigidity.Proofs.Cluster.measurableSet_centeredTripleGood
#print axioms Rigidity.Proofs.Cluster.exists_measure_not_centeredTripleGood_le
#print axioms Rigidity.Proofs.Cluster.centeredTripleGood_iff_mem_goodCubes
#print axioms Rigidity.Proofs.Cluster.roundedCenteredThreeQuarter_eq
#print axioms Rigidity.Proofs.Cluster.centeredTripleGood_iff_roundedCentered
#print axioms Rigidity.Proofs.Cluster.lower_corner_testCube_disagrees
#print axioms Rigidity.Proofs.Cluster.lower_corner_triple_disagrees
#print axioms Rigidity.Proofs.Cluster.centeredTripleComponent_closed
#print axioms Rigidity.Proofs.Cluster.CenteredTripleGood.base_crossingClusterVertices_nonempty
#print axioms Rigidity.Proofs.Cluster.centeredTripleComponent_eq_reachable_of_mem_base_crossingCluster
#print axioms Rigidity.Proofs.Cluster.meyers_root_le_iff_power_le
#print axioms Rigidity.Proofs.Cluster.finiteClusterHarmonicOn_openInterior_iff
#print axioms Rigidity.Proofs.Cluster.meyersCube_base_crossingCluster_finite
#print axioms Rigidity.Proofs.Cluster.centeredFiniteMeyers
#print axioms Rigidity.Proofs.Cluster.centeredFiniteMeyers_of_good_of_meyersCube
#print axioms Rigidity.Proofs.Cluster.exists_measure_not_centeredFiniteMeyers_le
#print axioms Rigidity.Proofs.Cluster.centeredTripleComponent_eq_of_roots
#print axioms Rigidity.Proofs.Cluster.finiteClusterHarmonicOn_openInterior_iff_of_adj_iff
#print axioms Rigidity.Proofs.Cluster.centeredFiniteMeyers_congr
#print axioms Rigidity.Proofs.Cluster.measurableSet_centeredFiniteMeyers_local
#print axioms Rigidity.Proofs.Cluster.measurableSet_centeredFiniteMeyers
#print axioms Rigidity.Proofs.Cluster.base_cube_eq_center_child
#print axioms Rigidity.Proofs.Cluster.translated_centeredTriple_eq
#print axioms Rigidity.Proofs.Cluster.mem_goodCubes_of_centeredFiniteMeyers
#print axioms Rigidity.Proofs.Cluster.measurableSet_centeredFiniteMeyers_cube_local
#print axioms Rigidity.Proofs.Cluster.exists_measure_not_centeredFiniteMeyers_cube_le
#print axioms Rigidity.Proofs.Cluster.centeredFiniteMeyersGood
#print axioms Rigidity.Proofs.Cluster.measurableSet_centeredFiniteMeyersGood_local
#print axioms Rigidity.Proofs.Cluster.centeredFiniteMeyersGood_subset_goodCubes
#print axioms Rigidity.Proofs.Cluster.exists_centeredFiniteMeyersGood_failure_bound
#print axioms Rigidity.Proofs.Cluster.exists_centeredFiniteMeyersGood_partition
#print axioms Rigidity.Proofs.Cluster.unshiftedCenteredFiniteMeyersGood
#print axioms Rigidity.Proofs.Cluster.measurableSet_unshiftedCenteredFiniteMeyersGood_local
#print axioms Rigidity.Proofs.Cluster.measurableSet_unshiftedCenteredFiniteMeyersGood
#print axioms Rigidity.Proofs.Cluster.centralChild_mem_unshiftedCenteredFiniteMeyersGood_iff
#print axioms Rigidity.Proofs.Cluster.exists_unshiftedCenteredFiniteMeyersGood_failure_bound
#print axioms Rigidity.Proofs.Cluster.exists_unshiftedCenteredFiniteMeyersGood_partition
#print axioms Rigidity.Proofs.Cluster.jointCenteredFiniteMeyersGood
#print axioms Rigidity.Proofs.Cluster.translated_centeredTriple_subset_of_vertices_subset
#print axioms Rigidity.Proofs.Cluster.measurableSet_jointCenteredFiniteMeyersGood_local
#print axioms Rigidity.Proofs.Cluster.measurableSet_jointCenteredFiniteMeyersGood
#print axioms Rigidity.Proofs.Cluster.jointCenteredFiniteMeyersGood_failure_bound
#print axioms Rigidity.Proofs.Cluster.exists_jointCenteredFiniteMeyersGood_failure_bound
#print axioms Rigidity.Proofs.Cluster.influenceStep_parent_parent
#print axioms Rigidity.Proofs.Cluster.parent_mem_influence_parent
#print axioms Rigidity.Proofs.Cluster.grandchild_mem_stableGood_unshifted
#print axioms Rigidity.Proofs.Cluster.child_mem_stableGood_centered
#print axioms Rigidity.Proofs.Cluster.stopping_sides_le_of_mem_stableGood_joint
#print axioms Rigidity.Proofs.Cluster.exists_maximalStopping_sides_le_of_mem_stableGood_joint
#print axioms Rigidity.Proofs.Cluster.GeneralDim.exists_jointCenteredFiniteMeyersMinimalScales
#print axioms Rigidity.Proofs.Cluster.GeneralDim.exists_centeredFiniteMeyersMinimalScales
#print axioms Rigidity.Continuum.partitionResolved_and_moment_of_cell_containment
#print axioms Rigidity.Continuum.exists_mollifiedBoundaryGradient_centeredFiniteMeyers_scale
#print axioms Rigidity.Continuum.exists_mollifiedHomogenized_averages_centeredFiniteMeyers_scale
#print axioms Rigidity.Continuum.exists_mollifiedHomogenized_averages_centeredFiniteMeyers_seven_eighths
#print axioms Rigidity.Proofs.Cluster.GeneralDim.geometricMeyersGood
#print axioms Rigidity.Proofs.Cluster.GeneralDim.partitionCube_subset_geometricMeyers
#print axioms Rigidity.Proofs.Cluster.GeneralDim.measurableSet_not_mem_geometricMeyersGood_local
#print axioms Rigidity.Proofs.Cluster.GeneralDim.measure_not_mem_geometricMeyersGood_le
#print axioms Rigidity.Proofs.Cluster.GeneralDim.exists_geometricMeyersFailureBound
#print axioms Rigidity.Proofs.Cluster.GeneralDim.exists_geometricMeyersPartition
#print axioms Rigidity.Proofs.Cluster.GeneralDim.exists_geometricMeyersMinimalScales
#print axioms Rigidity.Continuum.partitionCube_scale_le_geometricMeyers
#print axioms Rigidity.Continuum.partitionResolved_and_moment_of_geometricMeyers
#print axioms Rigidity.Continuum.exists_mollifiedBoundaryGradient_geometricMeyers_scale
#print axioms PercolationClusterHomogenization.Continuum.restrict_openCube_eq_closed
#print axioms PercolationClusterHomogenization.Continuum.volumeAveragePower_le_normalizedPower
#print axioms PercolationClusterHomogenization.Continuum.triadic_inner_hessian_bound
#print axioms Rigidity.Continuum.exists_mollifiedHomogenized_averages_geometricMeyers_scale
#print axioms Rigidity.Continuum.seven_eighths_ceil_bounds
#print axioms Rigidity.Continuum.exists_mollifiedHomogenized_averages_seven_eighths
#print axioms Rigidity.Continuum.mollifiedCubeDatum_pointwise_le

-- Scalar continuum Dirichlet estimates in Armstrong and Dario, Proposition 6.5
#print axioms PercolationClusterHomogenization.Continuum.Point
#print axioms PercolationClusterHomogenization.Continuum.TestFunction
#print axioms PercolationClusterHomogenization.Continuum.partialDeriv
#print axioms PercolationClusterHomogenization.Continuum.IsWeakPartial
#print axioms PercolationClusterHomogenization.Continuum.WeakW1
#print axioms PercolationClusterHomogenization.Continuum.H1Product
#print axioms PercolationClusterHomogenization.Continuum.test_memLp
#print axioms PercolationClusterHomogenization.Continuum.test_partial_memLp
#print axioms PercolationClusterHomogenization.Continuum.testGraph
#print axioms PercolationClusterHomogenization.Continuum.graph
#print axioms PercolationClusterHomogenization.Continuum.HasZeroTrace
#print axioms PercolationClusterHomogenization.Continuum.WeakH2
#print axioms PercolationClusterHomogenization.Continuum.gradMagnitude
#print axioms PercolationClusterHomogenization.Continuum.hessMagnitude
#print axioms PercolationClusterHomogenization.Continuum.triadicOpenCube
#print axioms PercolationClusterHomogenization.Continuum.cubeNormalization
#print axioms PercolationClusterHomogenization.Continuum.normalizedPower
#print axioms PercolationClusterHomogenization.Continuum.norm_le_of_inner_sub_eq_zero
#print axioms PercolationClusterHomogenization.Continuum.TestFunction.val
#print axioms PercolationClusterHomogenization.Continuum.TestFunction.smooth
#print axioms PercolationClusterHomogenization.Continuum.TestFunction.compact
#print axioms PercolationClusterHomogenization.Continuum.TestFunction.supported
#print axioms PercolationClusterHomogenization.Continuum.WeakW1.value
#print axioms PercolationClusterHomogenization.Continuum.WeakW1.grad
#print axioms PercolationClusterHomogenization.Continuum.WeakW1.value_memLp
#print axioms PercolationClusterHomogenization.Continuum.WeakW1.grad_memLp
#print axioms PercolationClusterHomogenization.Continuum.WeakW1.weak_grad
#print axioms PercolationClusterHomogenization.Continuum.WeakH2.hess
#print axioms PercolationClusterHomogenization.Continuum.WeakH2.hess_memLp
#print axioms PercolationClusterHomogenization.Continuum.WeakH2.weak_hess
#print axioms PercolationClusterHomogenization.Continuum.centered_triadicOpenCube
#print axioms PercolationClusterHomogenization.Continuum.isOpen_triadicOpenCube
#print axioms PercolationClusterHomogenization.Continuum.closure_centered_triadicOpenCube
#print axioms PercolationClusterHomogenization.Continuum.frontier_centered_triadicOpenCube
#print axioms PercolationClusterHomogenization.Continuum.volume_triadicOpenCube
#print axioms PercolationClusterHomogenization.Continuum.volume_triadicOpenCube_le_normalization
#print axioms PercolationClusterHomogenization.Continuum.cubeMeasure
#print axioms PercolationClusterHomogenization.Continuum.cubeMeasure_univ
#print axioms PercolationClusterHomogenization.Continuum.cubeMeasure_univ_le_one
#print axioms PercolationClusterHomogenization.Continuum.cube_eLpNorm_mono
#print axioms PercolationClusterHomogenization.Continuum.normalizedPower_eq_eLpNorm
#print axioms PercolationClusterHomogenization.Continuum.normalizedPower_mono
#print axioms PercolationClusterHomogenization.Continuum.GradientL2
#print axioms PercolationClusterHomogenization.Continuum.graphGradient
#print axioms PercolationClusterHomogenization.Continuum.SameTrace
#print axioms PercolationClusterHomogenization.Continuum.IsScalarHarmonic
#print axioms PercolationClusterHomogenization.Continuum.graphGradient_sub
#print axioms PercolationClusterHomogenization.Continuum.scalar_energy_estimate
#print axioms PercolationClusterHomogenization.Continuum.l2_norm_sq
#print axioms PercolationClusterHomogenization.Continuum.gradient_norm_sq_eq_integrals
#print axioms PercolationClusterHomogenization.Continuum.WeakW1.sub
#print axioms PercolationClusterHomogenization.Continuum.graph_sub
#print axioms PercolationClusterHomogenization.Continuum.forcingGraph
#print axioms PercolationClusterHomogenization.Continuum.IsScalarForced
#print axioms PercolationClusterHomogenization.Continuum.CubeDivergenceMeyers
#print axioms PercolationClusterHomogenization.Continuum.openCube
#print axioms PercolationClusterHomogenization.Continuum.cubeBoundaryDistance
#print axioms PercolationClusterHomogenization.Continuum.CubeInteriorHessianEstimate
#print axioms PercolationClusterHomogenization.Continuum.isFiniteMeasure_triadicOpenCube
#print axioms PercolationClusterHomogenization.Continuum.weakW1_mono_exponent
#print axioms PercolationClusterHomogenization.Continuum.graph_gradient_product_integrable
#print axioms PercolationClusterHomogenization.Continuum.graph_gradient_inner_eq_integrals
#print axioms PercolationClusterHomogenization.Continuum.IsHomogenizedHarmonic
#print axioms PercolationClusterHomogenization.Continuum.homogenized_integrand_integrable
#print axioms PercolationClusterHomogenization.Continuum.isScalarHarmonic_of_isHomogenizedHarmonic
#print axioms PercolationClusterHomogenization.Continuum.scalar_energy_integrals
#print axioms PercolationClusterHomogenization.Continuum.scalar_energy_normalized_integrals
#print axioms PercolationClusterHomogenization.Continuum.gradient_norm_sq_eq_integral
#print axioms PercolationClusterHomogenization.Continuum.scalar_energy_integral
#print axioms PercolationClusterHomogenization.Continuum.scalar_forced_of_graph_sub
#print axioms PercolationClusterHomogenization.Continuum.integrable_gradMagnitude_sq
#print axioms PercolationClusterHomogenization.Continuum.normalizedEnergy_le
#print axioms PercolationClusterHomogenization.Continuum.datumForce
#print axioms PercolationClusterHomogenization.Continuum.datumForce_memLp
#print axioms PercolationClusterHomogenization.Continuum.forcingGraph_datumForce
#print axioms PercolationClusterHomogenization.Continuum.hasZeroTrace_sub
#print axioms PercolationClusterHomogenization.Continuum.scalar_forced_sub
#print axioms PercolationClusterHomogenization.Continuum.aestronglyMeasurable_gradMagnitude
#print axioms PercolationClusterHomogenization.Continuum.datum_hessian_bound
#print axioms PercolationClusterHomogenization.Continuum.vectorAt
#print axioms PercolationClusterHomogenization.Continuum.gradMagnitude_eq_norm
#print axioms PercolationClusterHomogenization.Continuum.gradMagnitude_add_le
#print axioms PercolationClusterHomogenization.Continuum.normalizedPower_grad_add_le
#print axioms PercolationClusterHomogenization.Continuum.gradMagnitude_smul
#print axioms PercolationClusterHomogenization.Continuum.normalizedPower_grad_smul
#print axioms PercolationClusterHomogenization.Continuum.solution_weakW1_of_cubeMeyers
#print axioms PercolationClusterHomogenization.Continuum.solution_gradient_of_cubeMeyers
#print axioms PercolationClusterHomogenization.Continuum.scalarHarmonic_one_of_pos
#print axioms PercolationClusterHomogenization.Continuum.scalar_cube_dirichlet_regularity
#print axioms PercolationClusterHomogenization.Continuum.cubeAhom_dirichlet_regularity

-- The cube Meyers estimate and continuum Dirichlet regularity
#print axioms PDE.Gehring.gehring_global
#print axioms PercolationClusterHomogenization.Continuum.exists_cube_boundary_energy_gehring
#print axioms PercolationClusterHomogenization.Continuum.exists_cube_interior_energy_gehring
#print axioms PercolationClusterHomogenization.Continuum.exists_axisCube_raw_reverse_holder
#print axioms PercolationClusterHomogenization.Continuum.exists_gehringRH_of_raw_axisCube_bound
#print axioms PercolationClusterHomogenization.Continuum.WeakW1.memLp_value_triadicOpenCube
#print axioms PercolationClusterHomogenization.Continuum.cube_gradient_upgrade_of_gehringRH
#print axioms PercolationClusterHomogenization.Continuum.cubeDivergenceMeyers_of_gehringRH
#print axioms PercolationClusterHomogenization.Continuum.cubeDivergenceMeyers_zero
#print axioms PercolationClusterHomogenization.Continuum.oneDimensional_cubeDivergenceMeyers
#print axioms PercolationClusterHomogenization.Continuum.cubeDivergenceMeyers_of_two_le
#print axioms PercolationClusterHomogenization.Continuum.cubeAhom_dirichlet_regularity_of_two_le

-- Existence and uniqueness of the weak Dirichlet solution, and the zero-trace Poincaré inequality
#print axioms PercolationClusterHomogenization.Continuum.TestFunction.zero
#print axioms PercolationClusterHomogenization.Continuum.TestFunction.add
#print axioms PercolationClusterHomogenization.Continuum.testGraph_zero
#print axioms PercolationClusterHomogenization.Continuum.testGraph_add
#print axioms PercolationClusterHomogenization.Continuum.testGraph_mulSmooth_const
#print axioms PercolationClusterHomogenization.Continuum.zeroTraceSubmodule
#print axioms PercolationClusterHomogenization.Continuum.mem_zeroTraceSubmodule
#print axioms PercolationClusterHomogenization.Continuum.isClosed_zeroTraceSubmodule
#print axioms PercolationClusterHomogenization.Continuum.setIntegral_test_mul_partialDeriv
#print axioms PercolationClusterHomogenization.Continuum.isWeakPartial_of_mem_zeroTraceSubmodule
#print axioms PercolationClusterHomogenization.Continuum.norm_test_le_of_abs_coord_le
#print axioms PercolationClusterHomogenization.Continuum.norm_le_of_mem_zeroTraceSubmodule
#print axioms PercolationClusterHomogenization.Continuum.graphGradientL
#print axioms PercolationClusterHomogenization.Continuum.graphGradientL_apply
#print axioms PercolationClusterHomogenization.Continuum.norm_sq_eq_value_add_graphGradient
#print axioms PercolationClusterHomogenization.Continuum.norm_le_graphGradient_of_mem_zeroTraceSubmodule
#print axioms PercolationClusterHomogenization.Continuum.zeroTraceGradient
#print axioms PercolationClusterHomogenization.Continuum.zeroTraceGradient_apply
#print axioms PercolationClusterHomogenization.Continuum.IsWeakPartial.sub
#print axioms PercolationClusterHomogenization.Continuum.WeakW1.subZeroTrace
#print axioms PercolationClusterHomogenization.Continuum.graph_subZeroTrace
#print axioms PercolationClusterHomogenization.Continuum.exists_sameTrace_isScalarHarmonic
#print axioms PercolationClusterHomogenization.Continuum.graph_eq_of_sameTrace_isScalarHarmonic
#print axioms PercolationClusterHomogenization.Continuum.ae_eq_of_sameTrace_isScalarHarmonic
#print axioms PercolationClusterHomogenization.Continuum.exists_sameTrace_isHomogenizedHarmonic
#print axioms PercolationClusterHomogenization.Continuum.ae_eq_of_sameTrace_isHomogenizedHarmonic

-- The radial mean value property, Weyl's lemma and the smooth homogenized solution
#print axioms PercolationClusterHomogenization.Continuum.coordSqNorm
#print axioms PercolationClusterHomogenization.Continuum.coordSqNorm_nonneg
#print axioms PercolationClusterHomogenization.Continuum.coordSqNorm_smul
#print axioms PercolationClusterHomogenization.Continuum.contDiff_coordSqNorm
#print axioms PercolationClusterHomogenization.Continuum.continuous_coordSqNorm
#print axioms PercolationClusterHomogenization.Continuum.partialDeriv_coordSqNorm
#print axioms PercolationClusterHomogenization.Continuum.partialDeriv_comp_coordSqNorm
#print axioms PercolationClusterHomogenization.Continuum.fderiv_apply_eq_sum_partialDeriv
#print axioms PercolationClusterHomogenization.Continuum.isCompact_coordSqNorm_le
#print axioms PercolationClusterHomogenization.Continuum.hasDerivAt_integral_comp_smul
#print axioms PercolationClusterHomogenization.Continuum.integral_partialDeriv_comp_mul_partialDeriv
#print axioms PercolationClusterHomogenization.Continuum.integral_mul_deriv_coordSqNorm
#print axioms PercolationClusterHomogenization.Continuum.radialProfile
#print axioms PercolationClusterHomogenization.Continuum.contDiff_radialProfile
#print axioms PercolationClusterHomogenization.Continuum.radialProfile_eq_zero
#print axioms PercolationClusterHomogenization.Continuum.radialKernel
#print axioms PercolationClusterHomogenization.Continuum.radialKernel_eq
#print axioms PercolationClusterHomogenization.Continuum.continuous_radialKernel
#print axioms PercolationClusterHomogenization.Continuum.radialKernel_eq_zero
#print axioms PercolationClusterHomogenization.Continuum.hasCompactSupport_radialKernel
#print axioms PercolationClusterHomogenization.Continuum.integral_radialKernel_neg
#print axioms PercolationClusterHomogenization.Continuum.normalizedRadialProfile
#print axioms PercolationClusterHomogenization.Continuum.radialMollifier
#print axioms PercolationClusterHomogenization.Continuum.contDiff_normalizedRadialProfile
#print axioms PercolationClusterHomogenization.Continuum.normalizedRadialProfile_eq_zero
#print axioms PercolationClusterHomogenization.Continuum.radialMollifier_eq
#print axioms PercolationClusterHomogenization.Continuum.contDiff_radialMollifier
#print axioms PercolationClusterHomogenization.Continuum.integral_radialMollifier
#print axioms PercolationClusterHomogenization.Continuum.tsupport_radialMollifier_subset
#print axioms PercolationClusterHomogenization.Continuum.hasCompactSupport_radialMollifier
#print axioms PercolationClusterHomogenization.Continuum.convolution_mul_apply
#print axioms PercolationClusterHomogenization.Continuum.convolution_mul_swap_kernels
#print axioms PercolationClusterHomogenization.Continuum.tendsto_interiorMollification_shrinkingBump
#print axioms PercolationClusterHomogenization.Continuum.exists_contDiffOn_ae_eq_of_isScalarHarmonic
#print axioms PercolationClusterHomogenization.Continuum.volume_triadicOpenCube_ne_top
#print axioms PercolationClusterHomogenization.Continuum.exists_sameTrace_isHomogenizedHarmonic_smooth

-- Truncation in the zero-trace closure, the weak comparison principle and the continuity up to the boundary of the Dirichlet solution with a smooth datum
#print axioms PercolationClusterHomogenization.Continuum.memLp_two_of_continuous_triadicOpenCube
#print axioms PercolationClusterHomogenization.Continuum.exists_cutoff_triadicOpenCube
#print axioms PercolationClusterHomogenization.Continuum.exists_truncation_mem_zeroTraceSubmodule
#print axioms PercolationClusterHomogenization.Continuum.sum_integral_mul_partialDeriv_eq
#print axioms PercolationClusterHomogenization.Continuum.ae_le_of_sum_integral_nonpos
#print axioms PercolationClusterHomogenization.Continuum.partialDeriv_comp_apply
#print axioms PercolationClusterHomogenization.Continuum.sum_partialDeriv_partialDeriv_comp_apply
#print axioms PercolationClusterHomogenization.Continuum.cubeSmoothGraph
#print axioms PercolationClusterHomogenization.Continuum.ae_abs_sub_le_barrier
#print axioms PercolationClusterHomogenization.Continuum.exists_continuousOn_closure_of_sameTrace

-- Scaled radial kernels and the local mean value property, the lattice Laplacian of harmonic functions, the thin-layer Poincaré inequality, the smooth representative, Hölder's inequality on layers and the narrow cell kernel
#print axioms PercolationClusterHomogenization.Continuum.contDiff_partialDeriv_of_contDiff
#print axioms PercolationClusterHomogenization.Continuum.hasCompactSupport_partialDeriv
#print axioms PercolationClusterHomogenization.Continuum.partialDeriv_const_mul_comp_smul
#print axioms PercolationClusterHomogenization.Continuum.scaledKernel
#print axioms PercolationClusterHomogenization.Continuum.scaledProfile
#print axioms PercolationClusterHomogenization.Continuum.contDiff_scaledKernel
#print axioms PercolationClusterHomogenization.Continuum.contDiff_scaledProfile
#print axioms PercolationClusterHomogenization.Continuum.scaledProfile_eq_zero
#print axioms PercolationClusterHomogenization.Continuum.scaledKernel_eq_deriv
#print axioms PercolationClusterHomogenization.Continuum.integral_scaledKernel
#print axioms PercolationClusterHomogenization.Continuum.scaledKernel_eq_zero_of_lt_norm
#print axioms PercolationClusterHomogenization.Continuum.tsupport_scaledKernel_subset
#print axioms PercolationClusterHomogenization.Continuum.hasCompactSupport_scaledKernel
#print axioms PercolationClusterHomogenization.Continuum.partialDeriv_partialDeriv_scaledKernel
#print axioms PercolationClusterHomogenization.Continuum.exists_bound_partialDeriv_partialDeriv_radialMollifier
#print axioms PercolationClusterHomogenization.Continuum.convolution_mul_swap
#print axioms PercolationClusterHomogenization.Continuum.partialDeriv_convolution_right
#print axioms PercolationClusterHomogenization.Continuum.partialDeriv_convolution_left
#print axioms PercolationClusterHomogenization.Continuum.partialDeriv_three_convolution
#print axioms PercolationClusterHomogenization.Continuum.contDiff_bump_mul
#print axioms PercolationClusterHomogenization.Continuum.hasCompactSupport_bump_mul
#print axioms PercolationClusterHomogenization.Continuum.partialDeriv_partialDeriv_congr
#print axioms PercolationClusterHomogenization.Continuum.integral_mul_scaledKernel_eq
#print axioms PercolationClusterHomogenization.Continuum.abs_secondDifference_sub_le
#print axioms PercolationClusterHomogenization.Continuum.hasDerivAt_comp_line
#print axioms PercolationClusterHomogenization.Continuum.deriv_comp_line_eq
#print axioms PercolationClusterHomogenization.Continuum.norm_smul_single_le
#print axioms PercolationClusterHomogenization.Continuum.abs_integral_mul_le_of_support
#print axioms PercolationClusterHomogenization.Continuum.setIntegral_closedBall_sub_eq
#print axioms PercolationClusterHomogenization.Continuum.partialDeriv_partialDeriv_scaledKernel_eq_zero
#print axioms PercolationClusterHomogenization.Continuum.exists_abs_latticeLaplacian_le
#print axioms PercolationClusterHomogenization.Continuum.deriv_expNegInvGlue_nonneg
#print axioms PercolationClusterHomogenization.Continuum.setIntegral_layer_sq_le
#print axioms PercolationClusterHomogenization.Continuum.continuous_mul_of_tsupport_subset
#print axioms PercolationClusterHomogenization.Continuum.integral_mul_partialDeriv_test
#print axioms PercolationClusterHomogenization.Continuum.ae_eq_partialDeriv_of_ae_eq
#print axioms PercolationClusterHomogenization.Continuum.scaledKernel_nonneg
#print axioms PercolationClusterHomogenization.Continuum.sq_sub_le_integral_of_harmonic
#print axioms PercolationClusterHomogenization.Continuum.setIntegral_sq_le_of_lintegral_rpow
#print axioms PercolationClusterHomogenization.Continuum.lintegral_rpow_le_of_normalizedPower_le
#print axioms PercolationClusterHomogenization.Continuum.volume_triadicOpenCube_inter_slab_le
#print axioms Rigidity.Continuum.narrowBump
#print axioms Rigidity.Continuum.norm_le_of_mem_tsupport_narrowBump
#print axioms Rigidity.Continuum.narrowCellKernel
#print axioms Rigidity.Continuum.cellMollification_narrow_eq
#print axioms Rigidity.Continuum.cellMollification_narrow_comp_eq

-- The comparison of the discrete and the continuum Dirichlet solutions on the origin cube, and Theorem 1 of Armstrong and Dario with the continuum homogenized solution
#print axioms Rigidity.Dirichlet.sum_comp_add_le_of_nonneg
#print axioms Rigidity.Dirichlet.mem_vertices_of_mem_cubeInterior
#print axioms Rigidity.Dirichlet.mem_vertices_of_add_unit_mem_cubeInterior
#print axioms Rigidity.Dirichlet.sq_grad_eq_zero_of_not_mem
#print axioms Rigidity.Dirichlet.sum_sq_lowerSlab_le
#print axioms Rigidity.Dirichlet.sum_sq_upperSlab_le
#print axioms Rigidity.Dirichlet.sum_sq_cubeLayer_le
#print axioms Rigidity.Dirichlet.cubeLayer_mono
#print axioms Rigidity.Dirichlet.cubeLayer_size_eq_vertices
#print axioms Rigidity.Dirichlet.coversEdges_cubeInterior
#print axioms Rigidity.Dirichlet.add_unit_mem_vertices_of_mem_cubeInterior
#print axioms Rigidity.Dirichlet.sub_unit_mem_vertices_of_mem_cubeInterior
#print axioms Rigidity.Dirichlet.interiorDifference
#print axioms Rigidity.Dirichlet.latticeSecondDifference
#print axioms Rigidity.Dirichlet.interiorDifference_eq_zero
#print axioms Rigidity.Dirichlet.interiorDifference_eq_of_mem
#print axioms Rigidity.Dirichlet.sum_grad_sq_interiorDifference_eq
#print axioms Rigidity.Dirichlet.abs_mul_le_young
#print axioms Rigidity.Dirichlet.nearInterior
#print axioms Rigidity.Dirichlet.interiorShell
#print axioms Rigidity.Dirichlet.sum_sq_sub_le_of_shell_bounds
#print axioms Rigidity.Dirichlet.cast_add_unit
#print axioms Rigidity.Dirichlet.cast_sub_unit
#print axioms Rigidity.Dirichlet.originCube_size
#print axioms Rigidity.Dirichlet.originCube_corner_cast
#print axioms Rigidity.Dirichlet.closedBall_subset_triadicOpenCube
#print axioms Rigidity.Dirichlet.not_mem_triadicOpenCube_of_not_mem_cubeInterior
#print axioms Rigidity.Dirichlet.sq_setIntegral_abs_le
#print axioms Rigidity.Dirichlet.card_filter_dist_le
#print axioms Rigidity.Dirichlet.sum_setIntegral_closedBall_le
#print axioms Rigidity.Dirichlet.exists_sum_sq_latticeSecondDifference_shell_le
#print axioms Rigidity.Dirichlet.add_unit_mem_cubeLayer_of_mem_nearInterior
#print axioms Rigidity.Dirichlet.sub_unit_mem_cubeLayer_of_mem_nearInterior
#print axioms Rigidity.Dirichlet.mem_cubeLayer_of_mem_nearInterior
#print axioms Rigidity.Dirichlet.sum_sq_latticeSecondDifference_near_le
#print axioms Rigidity.Dirichlet.not_mem_cubeLayer_one_of_mem_cubeInterior
#print axioms Rigidity.Dirichlet.exists_scaledKernel_le
#print axioms Rigidity.Dirichlet.closedBall_subset_of_corner
#print axioms Rigidity.Dirichlet.not_mem_triadicOpenCube_of_corner
#print axioms Rigidity.Dirichlet.exists_sum_sq_sample_sub_layer_le
#print axioms Rigidity.Dirichlet.exists_sum_sq_discrete_sub_continuum_le
#print axioms Rigidity.Dirichlet.setIntegral_sq_le_of_normalizedPower_le
#print axioms Rigidity.Dirichlet.setIntegral_sq_le_of_volume_le
#print axioms Rigidity.Dirichlet.cube_factor_eq
#print axioms Rigidity.Dirichlet.layer_factor_le
#print axioms Rigidity.Dirichlet.sum_edge_sq_le_card_rpow
#print axioms Rigidity.Dirichlet.rate_layer_le
#print axioms Rigidity.Dirichlet.rate_shell_le
#print axioms Rigidity.Dirichlet.toReal_volume_origin_slab_le
#print axioms Rigidity.Dirichlet.continuum_slab_integral_le
#print axioms Rigidity.Dirichlet.lattice_edge_layer_le
#print axioms Rigidity.Dirichlet.comparison_algebra
#print axioms Rigidity.Dirichlet.CubeContinuumHomogenizationError
#print axioms Rigidity.Dirichlet.narrowDatum
#print axioms Rigidity.Dirichlet.contDiff_narrowDatum
#print axioms Rigidity.Dirichlet.hasCompactSupport_narrowDatum
#print axioms Rigidity.Dirichlet.gradMagnitude_sq
#print axioms Rigidity.Dirichlet.sq_le_gradMagnitude_sq
#print axioms Rigidity.Dirichlet.aestronglyMeasurable_gradMagnitude
#print axioms Rigidity.Dirichlet.error_form_le
#print axioms Rigidity.Dirichlet.sq_sum_le_of_error_form
#print axioms Rigidity.Dirichlet.toReal_volume_triadicOpenCube_le
#print axioms Rigidity.Dirichlet.setIntegral_sum_sq_grad_le
#print axioms Rigidity.Dirichlet.exists_layer_scale
#print axioms Rigidity.Dirichlet.sum_slab_integrals_le
#print axioms Rigidity.Dirichlet.mul_rpow_two_div
#print axioms Rigidity.Dirichlet.exists_sum_sq_discrete_sub_continuum_rate_le
#print axioms Rigidity.Dirichlet.error_combine
#print axioms Rigidity.Dirichlet.cubeContinuumHomogenizationError_holds

-- The scalar interior Hessian estimate for Proposition 6.5 and its analytic lemmas
#print axioms PercolationClusterHomogenization.Continuum.isOpen_openCube
#print axioms PercolationClusterHomogenization.Continuum.closure_openCube
#print axioms PercolationClusterHomogenization.Continuum.update_mem_frontier_openCube
#print axioms PercolationClusterHomogenization.Continuum.cubeBoundaryDistance_le_dist_face
#print axioms PercolationClusterHomogenization.Continuum.cubeBoundaryDistance_pos_of_closure_subset
#print axioms PercolationClusterHomogenization.Continuum.cubeBoundaryDistance_le_face_margins
#print axioms PercolationClusterHomogenization.Continuum.openCube_subset_expanded
#print axioms PercolationClusterHomogenization.Continuum.mem_openCube_of_mem_expanded_of_norm_sub_le
#print axioms PercolationClusterHomogenization.Continuum.eventually_shrinkingBump_fits_openCube
#print axioms PercolationClusterHomogenization.Continuum.partialDeriv_partialDeriv_comm
#print axioms PercolationClusterHomogenization.Continuum.IsScalarHarmonic.test_weak_derivative
#print axioms PercolationClusterHomogenization.Continuum.exists_bounded_gradient_test_pairing
#print axioms PercolationClusterHomogenization.Continuum.exists_interior_weakH2_with_coordinate_bounds
#print axioms PercolationClusterHomogenization.Continuum.integrable_hessMagnitude_sq
#print axioms PercolationClusterHomogenization.Continuum.integral_hessMagnitude_sq
#print axioms PercolationClusterHomogenization.Continuum.integral_hessMagnitude_sq_le
#print axioms PercolationClusterHomogenization.Continuum.cube_interior_hessian_estimate_one
#print axioms PercolationClusterHomogenization.Continuum.normalizedPower_two_sq
#print axioms PercolationClusterHomogenization.Continuum.normalizedPower_two_le_of_integral_sq_le
#print axioms PercolationClusterHomogenization.Continuum.IsScalarHarmonic.test_weak_derivative_on_subset
#print axioms PercolationClusterHomogenization.Continuum.translatedKernelTest
#print axioms PercolationClusterHomogenization.Continuum.partialDeriv_translatedKernelTest
#print axioms PercolationClusterHomogenization.Continuum.IsWeakPartial.test_translated_kernel
#print axioms PercolationClusterHomogenization.Continuum.IsScalarHarmonic.test_translated_kernel
#print axioms PercolationClusterHomogenization.Continuum.interiorMollification
#print axioms PercolationClusterHomogenization.Continuum.integrable_indicator_of_memLp
#print axioms PercolationClusterHomogenization.Continuum.contDiff_interiorMollification
#print axioms PercolationClusterHomogenization.Continuum.partialDeriv_interiorMollification
#print axioms PercolationClusterHomogenization.Continuum.WeakW1.partialDeriv_interiorMollification
#print axioms PercolationClusterHomogenization.Continuum.IsScalarHarmonic.div_interiorMollification
#print axioms PercolationClusterHomogenization.Continuum.IsScalarHarmonic.laplacian_interiorMollification
#print axioms PercolationClusterHomogenization.Continuum.ae_tendsto_interiorMollification
#print axioms PercolationClusterHomogenization.Continuum.shrinkingBump
#print axioms PercolationClusterHomogenization.Continuum.tendsto_shrinkingBump_rOut
#print axioms PercolationClusterHomogenization.Continuum.shrinkingBump_rOut_eq
#print axioms PercolationClusterHomogenization.Continuum.lintegral_shrinkingBump_normed
#print axioms PercolationClusterHomogenization.Continuum.tsupport_shrinkingBump_normed
#print axioms PercolationClusterHomogenization.Continuum.ae_integrable_translated_sq_withDensity
#print axioms PercolationClusterHomogenization.Continuum.eLpNorm_interiorMollification_le_of_measurable
#print axioms PercolationClusterHomogenization.Continuum.eLpNorm_interiorMollification_le
#print axioms PercolationClusterHomogenization.Continuum.lintegral_interiorMollification_weighted_sq
#print axioms PercolationClusterHomogenization.Continuum.tendsto_eLpNorm_interiorMollification_sub_one
#print axioms PercolationClusterHomogenization.Continuum.tendsto_integral_interiorMollification_mul
#print axioms PercolationClusterHomogenization.Continuum.WeakW1.tendsto_integral_mollified_grad_mul_test_partial
#print axioms PercolationClusterHomogenization.Continuum.partialDeriv_laplacian_eq_zero
#print axioms PercolationClusterHomogenization.Continuum.IsScalarHarmonic.laplacian_mollified_gradient
#print axioms PercolationClusterHomogenization.Continuum.smooth_test_of_laplacian_eq_zero
#print axioms PercolationClusterHomogenization.Continuum.IsScalarHarmonic.test_mollified_gradient
#print axioms PercolationClusterHomogenization.Continuum.cutoff_coordinate_energy_le
#print axioms PercolationClusterHomogenization.Continuum.exists_eventually_mollified_gradient_shell
#print axioms PercolationClusterHomogenization.Continuum.exists_eventually_mollified_gradient_energy
#print axioms PercolationClusterHomogenization.Continuum.TestFunction.mono
#print axioms PercolationClusterHomogenization.Continuum.TestFunction.deriv
#print axioms PercolationClusterHomogenization.Continuum.IsWeakPartial.mono
#print axioms PercolationClusterHomogenization.Continuum.WeakW1.restrict
#print axioms PercolationClusterHomogenization.Continuum.IsScalarHarmonic.test
#print axioms PercolationClusterHomogenization.Continuum.IsScalarHarmonic.test_on_subset
#print axioms PercolationClusterHomogenization.Continuum.IsScalarHarmonic.test_deriv
#print axioms PercolationClusterHomogenization.Continuum.sq_integral_mul_le_integral_mul_sq
#print axioms PercolationClusterHomogenization.Continuum.IsScalarHarmonic.mollified_gradient_caccioppoli
#print axioms PercolationClusterHomogenization.Continuum.normalizedPower_eq_mul_eLpNorm
#print axioms PercolationClusterHomogenization.Continuum.normalizedPower_two_le_of_eLpNorm_le
#print axioms PercolationClusterHomogenization.Continuum.smoothCubeCutoff
#print axioms PercolationClusterHomogenization.Continuum.smoothCubeCutoff_smooth
#print axioms PercolationClusterHomogenization.Continuum.smoothCubeCutoff_mem_Icc
#print axioms PercolationClusterHomogenization.Continuum.smoothCubeCutoff_eq_one
#print axioms PercolationClusterHomogenization.Continuum.tsupport_smoothCubeCutoff_subset
#print axioms PercolationClusterHomogenization.Continuum.exists_smoothTransition_deriv_bound
#print axioms PercolationClusterHomogenization.Continuum.smoothCubeTest
#print axioms PercolationClusterHomogenization.Continuum.exists_smoothCubeCutoff_partialDeriv_bound
#print axioms PercolationClusterHomogenization.Continuum.exists_smoothCubeTest
#print axioms PercolationClusterHomogenization.Continuum.cutoffSqTest
#print axioms PercolationClusterHomogenization.Continuum.partialDeriv_cutoffSqTest
#print axioms PercolationClusterHomogenization.Continuum.cutoffSqTest_young
#print axioms PercolationClusterHomogenization.Continuum.cutoffSqTest_caccioppoli
#print axioms PercolationClusterHomogenization.Continuum.smooth_caccioppoli
#print axioms PercolationClusterHomogenization.Continuum.exists_inner_eq_of_bound
#print axioms PercolationClusterHomogenization.Continuum.testSpace
#print axioms PercolationClusterHomogenization.Continuum.testSpace.toTestFunction
#print axioms PercolationClusterHomogenization.Continuum.testSpace.toLp
#print axioms PercolationClusterHomogenization.Continuum.testSpace.partialLp
#print axioms PercolationClusterHomogenization.Continuum.exists_weakPartial_of_bound

-- Conductances in {0} ∪ [λ, 1]: the bound O_s under an arbitrary law, the probability of an occupied edge and the Bernoulli law of the occupied edges under the product law (Armstrong and Dario, Section 1.2)
#print axioms Rigidity.Conductance.IsOs
#print axioms Rigidity.Conductance.isOs_latticeBondLaw_iff
#print axioms Rigidity.Conductance.isOs_iff_of_nonneg
#print axioms Rigidity.Conductance.IsOs.of_map
#print axioms Rigidity.Conductance.conductanceValues
#print axioms Rigidity.Conductance.openProbability
#print axioms Rigidity.Conductance.measurable_occupied
#print axioms Rigidity.Conductance.measurable_occupation
#print axioms Rigidity.Conductance.measure_pos_eq_measure_ne_zero
#print axioms Rigidity.Conductance.map_occupied_eq_bernoulliMeasure
#print axioms Rigidity.Conductance.infinitePi_map_occupation
#print axioms Rigidity.Conductance.IsOsBond.comp_occupation
#print axioms Rigidity.Conductance.ae_comp_occupation
#print axioms Rigidity.Conductance.ae_forall_mem_conductanceValues

-- Conductances in {0} ∪ [λ, 1]: environments and their law, the weighted Dirichlet form, operator and flux, the quantities of Definition 4.1 on the partition closure, the cube formulas on resolved cubes and the unit conductances (Armstrong and Dario, Sections 1.2, 2.2, 3.1 and 4)
#print axioms Rigidity.Conductance.Environment
#print axioms Rigidity.Conductance.Environment.toReal
#print axioms Rigidity.Conductance.openEdges
#print axioms Rigidity.Conductance.measurableSet_conductanceValues
#print axioms Rigidity.Conductance.isProbabilityMeasure_comap_val
#print axioms Rigidity.Conductance.conductanceLaw
#print axioms Rigidity.Conductance.map_val_conductanceLaw
#print axioms Rigidity.Conductance.environmentLaw
#print axioms Rigidity.Conductance.isProbabilityMeasure_environmentLaw
#print axioms Rigidity.Conductance.measurable_toReal
#print axioms Rigidity.Conductance.environmentLaw_map_toReal
#print axioms Rigidity.Conductance.measurable_openEdges
#print axioms Rigidity.Conductance.environmentLaw_map_openEdges
#print axioms Rigidity.Conductance.IsOsBond.comp_openEdges
#print axioms Rigidity.Conductance.ae_openEdges
#print axioms Rigidity.Conductance.SourceAssumptions
#print axioms Rigidity.Conductance.eq_zero_of_mem_conductanceValues_of_not_pos
#print axioms Rigidity.Conductance.mem_Icc_of_mem_conductanceValues_of_pos
#print axioms Rigidity.Conductance.mem_Icc_of_mem_conductanceValues
#print axioms Rigidity.Conductance.edgeConductance
#print axioms Rigidity.Conductance.edgeConductance_symm
#print axioms Rigidity.Conductance.edgeConductance_eq_ite_openGraph
#print axioms Rigidity.Conductance.lam_le_edgeConductance
#print axioms Rigidity.Conductance.edgeConductance_mem_Icc
#print axioms Rigidity.Conductance.edgeConductance_eq_zero_of_not_adj
#print axioms Rigidity.Conductance.finiteClusterEval_coe
#print axioms Rigidity.Conductance.envForm
#print axioms Rigidity.Conductance.envForm_apply
#print axioms Rigidity.Conductance.envForm_symm
#print axioms Rigidity.Conductance.envForm_self_nonneg
#print axioms Rigidity.Conductance.envOperatorAt
#print axioms Rigidity.Conductance.envOperatorAt_apply
#print axioms Rigidity.Conductance.envFlux
#print axioms Rigidity.Conductance.envFlux_apply
#print axioms Rigidity.Conductance.latticeBoundary
#print axioms Rigidity.Conductance.envClosure
#print axioms Rigidity.Conductance.envCluster
#print axioms Rigidity.Conductance.IsSourceCluster
#print axioms Rigidity.Conductance.reachable_openIn_of_joinedWithin
#print axioms Rigidity.Conductance.envCluster_isSourceCluster
#print axioms Rigidity.Conductance.eq_envCluster_of_isSourceCluster
#print axioms Rigidity.Conductance.envHarmonic
#print axioms Rigidity.Conductance.envMuObjective
#print axioms Rigidity.Conductance.envNuObjective
#print axioms Rigidity.Conductance.envMu
#print axioms Rigidity.Conductance.envNu
#print axioms Rigidity.Conductance.eq_of_envForm_self_eq_zero
#print axioms Rigidity.Conductance.envFlux_eq_zero_of_envForm
#print axioms Rigidity.Conductance.exists_envForm_minimizer
#print axioms Rigidity.Conductance.partitionCube_subset_partitionClosure_of_mem
#print axioms Rigidity.Conductance.partitionClosureMuPairing_eq_zero_of_envForm
#print axioms Rigidity.Conductance.exists_envMu_min
#print axioms Rigidity.Conductance.exists_envNu_max
#print axioms Rigidity.Conductance.isLeast_envMu
#print axioms Rigidity.Conductance.isGreatest_envNu
#print axioms Rigidity.Conductance.exists_envMu_minimizer
#print axioms Rigidity.Conductance.exists_envNu_maximizer
#print axioms Rigidity.Conductance.envMu_nonpos
#print axioms Rigidity.Conductance.envNu_nonneg
#print axioms Rigidity.Conductance.card_filter_lattice_adj_le
#print axioms Rigidity.Conductance.neg_envForm_add_envFlux_le
#print axioms Rigidity.Conductance.envNu_le
#print axioms Rigidity.Conductance.envCubeHarmonic
#print axioms Rigidity.Conductance.envCubeMu
#print axioms Rigidity.Conductance.envCubeNu
#print axioms Rigidity.Conductance.iInf_envObjective_congr
#print axioms Rigidity.Conductance.iSup_envObjective_congr
#print axioms Rigidity.Conductance.envCluster_eq_crossingClusterVertices
#print axioms Rigidity.Conductance.partitionClosure_toIntegerCube_vertices_eq
#print axioms Rigidity.Conductance.not_mem_latticeBoundary_iff_isLatticeInterior
#print axioms Rigidity.Conductance.envMu_eq_envCubeMu
#print axioms Rigidity.Conductance.envNu_eq_envCubeNu
#print axioms Rigidity.Conductance.unitLaw
#print axioms Rigidity.Conductance.unitLaw_carried
#print axioms Rigidity.Conductance.openProbability_unitLaw
#print axioms Rigidity.Conductance.environmentLaw_unitLaw_map_openEdges
#print axioms Rigidity.Conductance.edgeConductance_one
#print axioms Rigidity.Conductance.envForm_one
#print axioms Rigidity.Conductance.envOperatorAt_one
#print axioms Rigidity.Conductance.envHarmonic_one
#print axioms Rigidity.Conductance.envCubeHarmonic_one
#print axioms Rigidity.Conductance.envFlux_crossingClusterVertices_one
#print axioms Rigidity.Conductance.envCubeMu_one
#print axioms Rigidity.Conductance.envCubeNu_one
#print axioms Rigidity.Conductance.unitEnvironmentEquiv
#print axioms Rigidity.Conductance.unitEnvironmentEquiv_apply
#print axioms Rigidity.Conductance.sourceAssumptions_unitLaw

-- Conductances in {0} ∪ [λ, 1]: the dual formula, the measurability and integrability of μ and ν of Definition 4.1 and their means (Armstrong and Dario, Sections 3 and 4)
#print axioms Rigidity.Conductance.constraintMap
#print axioms Rigidity.Conductance.ker_constraintMap
#print axioms Rigidity.Conductance.sum_ite_mul_envOperatorAt_le
#print axioms Rigidity.Conductance.dualObjectiveReal
#print axioms Rigidity.Conductance.dualObjective
#print axioms Rigidity.Conductance.dualObjectiveReal_of_mem
#print axioms Rigidity.Conductance.continuous_dualObjectiveReal
#print axioms Rigidity.Conductance.exists_dual_bound
#print axioms Rigidity.Conductance.exists_isGreatest_eq_iInf_iSup
#print axioms Rigidity.Conductance.iInf_iSup_dualObjective_congr
#print axioms Rigidity.Conductance.measurable_edgeConductance
#print axioms Rigidity.Conductance.measurable_envFlux_apply
#print axioms Rigidity.Conductance.measurable_dualObjective
#print axioms Rigidity.Conductance.measurable_of_measurable_on_fibres
#print axioms Rigidity.Conductance.measurableSet_partitionClosure_eq
#print axioms Rigidity.Conductance.measurableSet_partitionClosure_cluster_eq
#print axioms Rigidity.Conductance.envNu_eq_iInf_iSup
#print axioms Rigidity.Conductance.partitionClosureMuPairing_eq_zero_of_envForm_of_partitionEvent
#print axioms Rigidity.Conductance.envMu_eq_neg_iInf_iSup
#print axioms Rigidity.Conductance.measurable_envNu_indicator_finset
#print axioms Rigidity.Conductance.muPairingOfAnchors
#print axioms Rigidity.Conductance.measurable_envMu_indicator_finset
#print axioms Rigidity.Conductance.measurable_envNu_indicator
#print axioms Rigidity.Conductance.measurable_envMu_indicator
#print axioms Rigidity.Conductance.lam_mul_finiteClusterForm_le_envForm
#print axioms Rigidity.Conductance.envForm_le_of_eq_muPairing
#print axioms Rigidity.Conductance.envForm_envMu_minimizer_le
#print axioms Rigidity.Conductance.card_le_card_envClosure
#print axioms Rigidity.Conductance.abs_envMu_mul_card_le
#print axioms Rigidity.Conductance.abs_envMu_le
#print axioms Rigidity.Conductance.exists_integrable_majorant_envMu
#print axioms Rigidity.Conductance.integrable_envMu_of_aestronglyMeasurable
#print axioms Rigidity.Conductance.ae_partitionEvent_environmentLaw
#print axioms Rigidity.Conductance.integrable_envNu
#print axioms Rigidity.Conductance.integrable_envMu
#print axioms Rigidity.Conductance.envNuMean
#print axioms Rigidity.Conductance.envNegMuMean
#print axioms Rigidity.Conductance.envNuMean_nonneg
#print axioms Rigidity.Conductance.envNuMean_le
#print axioms Rigidity.Conductance.envNegMuMean_nonneg

-- Conductances in {0} ∪ [λ, 1]: the cube formulas of Section 4 (variations, locality and stationarity, subadditivity, the Dirichlet principle, the upper bound of −μ, the approximate monotonicity and the convergence of the expectations of ν) (Armstrong and Dario, Lemmas 4.2, 4.3, 4.4 and 4.8, (4.49), Section 5)
#print axioms Rigidity.Conductance.envCubeExtend_eq_of_envForm_self_eq_zero
#print axioms Rigidity.Conductance.cubeCoarsePairing_eq_zero_of_envForm
#print axioms Rigidity.Conductance.exists_envCubeHarmonic_minimizer
#print axioms Rigidity.Conductance.exists_envCubeMu_minimizer
#print axioms Rigidity.Conductance.exists_envCubeNu_maximizer
#print axioms Rigidity.Conductance.envCubeMu_le
#print axioms Rigidity.Conductance.le_envCubeNu
#print axioms Rigidity.Conductance.zero_mem_envCubeHarmonic
#print axioms Rigidity.Conductance.envCubeMu_nonpos
#print axioms Rigidity.Conductance.envForm_sub_sub
#print axioms Rigidity.Conductance.envCubeMu_mul_latticeVolume_add_envForm_sub
#print axioms Rigidity.Conductance.envCubeMu_mul_latticeVolume_eq
#print axioms Rigidity.Conductance.envCubeMu_eq_of_forall_envForm_eq
#print axioms Rigidity.Conductance.envFlux_sub_add_envForm_sub
#print axioms Rigidity.Conductance.envCubeNu_mul_latticeVolume_eq
#print axioms Rigidity.Conductance.envCubeNu_eq_of_forall_envForm_eq
#print axioms Rigidity.Conductance.envCubeNu_sub_envCubeMu_eq
#print axioms Rigidity.Conductance.envFlux_smul_add_smul
#print axioms Rigidity.Conductance.envCubeMu_smul_add_smul
#print axioms Rigidity.Conductance.envCubeNu_smul_add_smul
#print axioms Rigidity.Conductance.envCubeNuObjective
#print axioms Rigidity.Conductance.envCubeNu_eq_iSup
#print axioms Rigidity.Conductance.envCubeNuObjective_le
#print axioms Rigidity.Conductance.bddAbove_envCubeNuObjective
#print axioms Rigidity.Conductance.envCubeNuObjective_le_envCubeNu
#print axioms Rigidity.Conductance.envCubeNu_nonneg
#print axioms Rigidity.Conductance.envCubeNu_le
#print axioms Rigidity.Conductance.envCubeNu_le_of_equiv
#print axioms Rigidity.Conductance.envCubeNu_eq_of_equiv
#print axioms Rigidity.Conductance.openGraph_openEdges_adj_iff_pos
#print axioms Rigidity.Conductance.envCubeNu_eq_of_edgeConductance_eq
#print axioms Rigidity.Conductance.envCubeNu_eq_of_bond_eq
#print axioms Rigidity.Conductance.measurableSet_of_constant_on_fibres
#print axioms Rigidity.Conductance.measurableSet_crossingClusterVertices_eq
#print axioms Rigidity.Conductance.envCubeNu_eq_iInf_iSup
#print axioms Rigidity.Conductance.measurable_envCubeNu
#print axioms Rigidity.Conductance.envTranslation
#print axioms Rigidity.Conductance.envTranslation_apply_translated
#print axioms Rigidity.Conductance.openEdges_envTranslation
#print axioms Rigidity.Conductance.edgeConductance_envTranslation_add
#print axioms Rigidity.Conductance.envTranslationMeasurableEquiv
#print axioms Rigidity.Conductance.envTranslationMeasurableEquiv_eq_piCongrLeft
#print axioms Rigidity.Conductance.environmentLaw_map_envTranslation
#print axioms Rigidity.Conductance.measurePreserving_envTranslation
#print axioms Rigidity.Conductance.envCubeNu_envTranslation
#print axioms Rigidity.Conductance.integral_envCubeNu_shift
#print axioms Rigidity.Conductance.integral_envCubeNu_eq_of_scale_eq
#print axioms Rigidity.Conductance.integrable_envCubeNu
#print axioms Rigidity.Conductance.mem_envCubeHarmonic
#print axioms Rigidity.Conductance.cubeRestrictExt_mem_envCubeHarmonic
#print axioms Rigidity.Conductance.envForm_self_eq_sum
#print axioms Rigidity.Conductance.sum_envForm_restrictExt_le
#print axioms Rigidity.Conductance.sum_envCubeMu_subcubes_le
#print axioms Rigidity.Conductance.envFlux_eq_sum
#print axioms Rigidity.Conductance.envFluxTerm
#print axioms Rigidity.Conductance.envFlux_restrictExt
#print axioms Rigidity.Conductance.sum_envFlux_restrictExt
#print axioms Rigidity.Conductance.envCubeNu_le_sum_subcubes
#print axioms Rigidity.Conductance.lam_mul_cubeForm_le_envForm
#print axioms Rigidity.Conductance.lam_mul_sum_gradNormIn_sq_le_envForm
#print axioms Rigidity.Conductance.sq_cubeCoarsePairing_le_envForm
#print axioms Rigidity.Conductance.neg_envCubeMu_le
#print axioms Rigidity.Conductance.envForm_envCubeMu_minimizer_le
#print axioms Rigidity.Conductance.envForm_eq_sum
#print axioms Rigidity.Conductance.envForm_eq_sum_envOperatorAt
#print axioms Rigidity.Conductance.edgeConductance_mul_sub_eq_zero_of_envForm
#print axioms Rigidity.Conductance.envForm_eq_zero_of_self
#print axioms Rigidity.Conductance.envForm_const_left
#print axioms Rigidity.Conductance.envCubeZeroBoundary
#print axioms Rigidity.Conductance.envForm_eq_zero_of_mem_envCubeZeroBoundary
#print axioms Rigidity.Conductance.mem_envCubeHarmonic_of_orthogonal
#print axioms Rigidity.Conductance.exists_envCubeHarmonic_eq_on_boundary
#print axioms Rigidity.Conductance.envFlux_eq_envForm_cubeClusterAffine
#print axioms Rigidity.Conductance.exists_affine_boundary_of_envCubeNu_variation
#print axioms Rigidity.Conductance.exists_envCubeNu_maximizer_affine
#print axioms Rigidity.Conductance.envForm_le_of_envCubeNu_variation
#print axioms Rigidity.Conductance.envCubeNu_le_of_affine_boundary
#print axioms Rigidity.Conductance.exists_envCubeNu_eq_of_affine_boundary
#print axioms Rigidity.Conductance.envFlux_error_le
#print axioms Rigidity.Conductance.envCubeNu_mul_latticeVolume_le_sum_add
#print axioms Rigidity.Conductance.environmentLaw_exceptionalMajorant
#print axioms Rigidity.Conductance.integral_envCubeNu_le_of_scale_le_aux
#print axioms Rigidity.Conductance.exists_integral_envCubeNu_le_of_scale_le
#print axioms Rigidity.Conductance.envFlux_eq_sum_single
#print axioms Rigidity.Conductance.envCubeNu_eq_sum_polarization
#print axioms Rigidity.Conductance.envCubeNuMean
#print axioms Rigidity.Conductance.envCubeNuMean_eq_sum_polarization
#print axioms Rigidity.Conductance.exists_tendsto_envCubeNuMean
#print axioms Rigidity.Conductance.envCubeNuLimit
#print axioms Rigidity.Conductance.tendsto_envCubeNuLimit
#print axioms Rigidity.Conductance.envCubeAhom
#print axioms Rigidity.Conductance.envCubeAhom_symm
#print axioms Rigidity.Conductance.envCubeNuLimit_eq_envCubeAhom
#print axioms Rigidity.Conductance.envCubeAhom_bounds

-- Conductances in {0} ∪ [λ, 1]: the comparison of μ and ν, the lower bound of ν and the positivity of the limit of the cube means (Armstrong and Dario, Corollary 4.6, Lemma 4.7 and (5.1))
#print axioms Rigidity.Conductance.exists_abs_envCubeNu_sub_envCubeMu_sub_le
#print axioms Rigidity.Conductance.exists_envCubeMu_le_envCubeNu_sub
#print axioms Rigidity.Conductance.exists_envCubeMu_le_neg_sum_sq
#print axioms Rigidity.Conductance.le_envCubeNu_add_of_resolved
#print axioms Rigidity.Conductance.le_envCubeNu_add_indicator
#print axioms Rigidity.Conductance.integrable_comp_openEdges
#print axioms Rigidity.Conductance.integral_comp_openEdges
#print axioms Rigidity.Conductance.exists_le_integral_envCubeNu
#print axioms Rigidity.Conductance.exists_envCubeAhom_lower_bound

-- Conductances in {0} ∪ [λ, 1]: the homogenized matrix of Definition 5.1, the limits of the closure means of ν and the unit conductances (Armstrong and Dario, Definition 5.1)
#print axioms Rigidity.Conductance.exists_abs_envNuMean_sub_envCubeNuMean_le
#print axioms Rigidity.Conductance.tendsto_envNuMean_envCubeNuLimit
#print axioms Rigidity.Conductance.tendsto_envNuMean_envCubeAhom
#print axioms Rigidity.Conductance.dotProduct_mulVec_eq_sum
#print axioms Rigidity.Conductance.eq_of_dotProduct_mulVec_eq
#print axioms Rigidity.Conductance.posDef_of_lower_bound
#print axioms Rigidity.Conductance.existsUnique_envAhom_of_lower_bound
#print axioms Rigidity.Conductance.envCubeAhom_unitLaw
#print axioms Rigidity.Conductance.existsUnique_envAhom
#print axioms Rigidity.Conductance.envAhom
#print axioms Rigidity.Conductance.eq_envAhom_iff
#print axioms Rigidity.Conductance.tendsto_envNuMean
#print axioms Rigidity.Conductance.envAhom_unitLaw

-- Conductances in {0} ∪ [λ, 1]: measurability, moments, locality, subadditivity, stationarity and convergence of the means of μ on triadic cubes and on the closure (Armstrong and Dario, Lemma 4.8, (4.32), Section 5 after Definition 5.1)
#print axioms Rigidity.Conductance.measurableSet_envPartitionEvent_resolved
#print axioms Rigidity.Conductance.measurable_envCubeMu_indicator
#print axioms Rigidity.Conductance.exists_lintegral_neg_envCubeMu_le
#print axioms Rigidity.Conductance.envForm_comp_symm
#print axioms Rigidity.Conductance.comp_symm_mem_envCubeHarmonic_iff
#print axioms Rigidity.Conductance.envCubeMu_eq_of_equiv
#print axioms Rigidity.Conductance.envCubeMu_eq_of_edgeConductance_eq_of_anchor_eq
#print axioms Rigidity.Conductance.envCubeMu_eq_of_bond_eq_of_anchor_eq
#print axioms Rigidity.Conductance.cubeCoarsePairing_comp_symm_translation
#print axioms Rigidity.Conductance.envCubeMu_envTranslation
#print axioms Rigidity.Conductance.envCubeMu_envTranslation_of_partition
#print axioms Rigidity.Conductance.envMuSubaddConst
#print axioms Rigidity.Conductance.envMuSubaddConst_nonneg
#print axioms Rigidity.Conductance.sum_vertexVariation_sq_le_envForm
#print axioms Rigidity.Conductance.sum_exceptionalEdgeCount_sq_le
#print axioms Rigidity.Conductance.mul_le_envMuSubaddConst_mul_of_young_bound
#print axioms Rigidity.Conductance.sum_envCubeMu_subcubes_sub_le
#print axioms Rigidity.Conductance.exists_lintegral_sum_envCubeMu_subcubes_sub_le
#print axioms Rigidity.Conductance.neg_envCubeMu_le_latticeVolume_sq
#print axioms Rigidity.Conductance.envCubeMu_indicator_le
#print axioms Rigidity.Conductance.envTranslation_envTranslation_neg
#print axioms Rigidity.Conductance.envCubeMu_indicator_shift_eq_of_good
#print axioms Rigidity.Conductance.envCubeMuStat
#print axioms Rigidity.Conductance.measurable_envCubeMuStat
#print axioms Rigidity.Conductance.lintegral_envCubeMuStat_eq
#print axioms Rigidity.Conductance.envCubeMuStat_eq_of_good
#print axioms Rigidity.Conductance.exists_measure_not_envCubeStatGood_le
#print axioms Rigidity.Conductance.exists_envCubeMuStat_localization
#print axioms Rigidity.Conductance.exists_lintegral_neg_envCubeMu_le_of_scale_eq
#print axioms Rigidity.Conductance.exists_lintegral_neg_envCubeMu_le_of_scale_le
#print axioms Rigidity.Conductance.envCubeMuMean
#print axioms Rigidity.Conductance.exists_tendsto_envCubeMuMean
#print axioms Rigidity.Conductance.envCubeMuLimit
#print axioms Rigidity.Conductance.tendsto_envCubeMuLimit
#print axioms Rigidity.Conductance.exists_abs_envNegMuMean_sub_le
#print axioms Rigidity.Conductance.envCubeMuMean_eq_integral
#print axioms Rigidity.Conductance.exists_abs_envNegMuMean_sub_envCubeMuMean_le
#print axioms Rigidity.Conductance.tendsto_envNegMuMean_envCubeMuLimit

-- Conductances in {0} ∪ [λ, 1]: independence of the conductances on disjoint bonds and the local versions of μ and ν (Armstrong and Dario, Section 5)
#print axioms Rigidity.Conductance.envBondSigma
#print axioms Rigidity.Conductance.envLocalBondSigma
#print axioms Rigidity.Conductance.envBondSigma_mono
#print axioms Rigidity.Conductance.envLocalBondSigma_mono
#print axioms Rigidity.Conductance.envBondSigma_le
#print axioms Rigidity.Conductance.measurable_apply_envBondSigma
#print axioms Rigidity.Conductance.iIndepFun_envCoord
#print axioms Rigidity.Conductance.indep_envBondSigma_of_disjoint
#print axioms Rigidity.Conductance.indep_envLocalBondSigma
#print axioms Rigidity.Conductance.comap_openEdges_localBondSigma_le
#print axioms Rigidity.Conductance.measurable_openEdges_envLocalBondSigma
#print axioms Rigidity.Conductance.measurable_comp_openEdges_envLocalBondSigma
#print axioms Rigidity.Conductance.indep_comap_openEdges
#print axioms Rigidity.Conductance.measurable_envBondSigma_of_eq
#print axioms Rigidity.Conductance.adj_iff_of_cubeLocalData_eq
#print axioms Rigidity.Conductance.eq_of_adj_iff_of_bond_inside
#print axioms Rigidity.Conductance.measurable_of_measurable_on_countable_fibres
#print axioms Rigidity.Conductance.EnvLocalRealised
#print axioms Rigidity.Conductance.envLocalWitness
#print axioms Rigidity.Conductance.envLocalExtend
#print axioms Rigidity.Conductance.envLocalWitness_spec
#print axioms Rigidity.Conductance.envLocalExtend_of_inside
#print axioms Rigidity.Conductance.openEdges_envLocalExtend
#print axioms Rigidity.Conductance.cubeLocalGood_envLocalExtend
#print axioms Rigidity.Conductance.measurable_envLocalExtend
#print axioms Rigidity.Conductance.envCubeMuLocOf
#print axioms Rigidity.Conductance.envCubeMuLoc
#print axioms Rigidity.Conductance.envCubeMuLoc_eq_of_good
#print axioms Rigidity.Conductance.envCubeMuLoc_le
#print axioms Rigidity.Conductance.measurable_envCubeMuLoc
#print axioms Rigidity.Conductance.envCubeMuLoc_eq_of_bond_eq
#print axioms Rigidity.Conductance.measurable_envCubeMuLoc_envLocalBondSigma
#print axioms Rigidity.Conductance.indepFun_envCubeMuLoc
#print axioms Rigidity.Conductance.exists_measure_not_envCubeLocalGood_le
#print axioms Rigidity.Conductance.exists_envCubeMuLoc_localization
#print axioms Rigidity.Conductance.measurable_envCubeNu_envLocalBondSigma
#print axioms Rigidity.Conductance.indepFun_envCubeNu

-- Conductances in {0} ∪ [λ, 1]: the signed permutations of the coordinates and the isotropy of the homogenized matrix (Armstrong and Dario, Section 5)
#print axioms Rigidity.Conductance.envMap
#print axioms Rigidity.Conductance.envMap_apply_bondMap
#print axioms Rigidity.Conductance.openEdges_envMap
#print axioms Rigidity.Conductance.edgeConductance_envMap
#print axioms Rigidity.Conductance.environmentLaw_map_envMap
#print axioms Rigidity.Conductance.measurePreserving_envMap
#print axioms Rigidity.Conductance.envCubeNu_le_of_equiv_slope
#print axioms Rigidity.Conductance.envCubeNu_eq_of_equiv_slope
#print axioms Rigidity.Conductance.envCubeNu_signedPerm
#print axioms Rigidity.Conductance.integral_envCubeNu_signedPermSlope
#print axioms Rigidity.Conductance.envCubeNuLimit_signedPermSlope
#print axioms Rigidity.Conductance.exists_envCubeAhom_eq_smul_one
#print axioms Rigidity.Conductance.envAhom_eq_envCubeAhom
#print axioms Rigidity.Conductance.exists_envAhom_eq_smul_one

-- Conductances in {0} ∪ [λ, 1]: the energy defects, the duality of μ and ν, the minimal set, the increments τ, the finite-volume matrices and the identification of the limit of the means of μ given Lemma 5.9 (Armstrong and Dario, Lemmas 5.3, 5.4 and 5.10, Proposition 5.2)
#print axioms Rigidity.Conductance.sum_envForm_sub_add_sum_envCubeMu_subcubes_le
#print axioms Rigidity.Conductance.envFlux_eq_sum_restrictExt_add
#print axioms Rigidity.Conductance.sum_envForm_sub_add_envCubeNu_le_sum_subcubes
#print axioms Rigidity.Conductance.envCubeNuMaximizer
#print axioms Rigidity.Conductance.envCubeNuMaximizer_spec
#print axioms Rigidity.Conductance.envCubeNuDefect
#print axioms Rigidity.Conductance.envCubeNuDefect_nonneg
#print axioms Rigidity.Conductance.envCubeNuDefect_add_le
#print axioms Rigidity.Conductance.exists_lintegral_envCubeNuDefect_le
#print axioms Rigidity.Conductance.neg_envCubeMu_indicator_eq_toReal
#print axioms Rigidity.Conductance.measurable_neg_envCubeMu_indicator_real
#print axioms Rigidity.Conductance.integrable_neg_envCubeMu_indicator
#print axioms Rigidity.Conductance.integral_neg_envCubeMu_indicator_eq_toReal
#print axioms Rigidity.Conductance.envCubeMuMean_smul_add_smul
#print axioms Rigidity.Conductance.envCubeMuLimit_smul_add_smul
#print axioms Rigidity.Conductance.exists_envCubeMuLimit_bounds
#print axioms Rigidity.Conductance.envExceptionalPairing_le
#print axioms Rigidity.Conductance.envCubeMuMinimizer
#print axioms Rigidity.Conductance.envCubeMuMinimizer_spec
#print axioms Rigidity.Conductance.envCubeMuDefect
#print axioms Rigidity.Conductance.envCubeMuDefect_nonneg
#print axioms Rigidity.Conductance.envCubeMuDefect_add_sum_sub_le
#print axioms Rigidity.Conductance.exists_integral_envSubaddBound_le
#print axioms Rigidity.Conductance.exists_integral_neg_envCubeMu_le_of_scale_eq
#print axioms Rigidity.Conductance.envSubaddBound_eq
#print axioms Rigidity.Conductance.exists_lintegral_envCubeMuDefect_le
#print axioms Rigidity.Conductance.sum_mul_le_neg_envCubeMu_add_envCubeNu
#print axioms Rigidity.Conductance.sum_mul_le_envIndicator
#print axioms Rigidity.Conductance.exists_sum_mul_le_envCubeMuMean_add_envCubeNuMean
#print axioms Rigidity.Conductance.sum_mul_le_envCubeMuLimit_add_envCubeNuLimit
#print axioms Rigidity.Conductance.envCubeMuLimit_ge_of_envCubeAhom_eq_smul_one
#print axioms Rigidity.Conductance.exists_envCubeMuLimit_two_sided
#print axioms Rigidity.Conductance.envCubeMu_eq_sum_polarization
#print axioms Rigidity.Conductance.isSlopeQuadratic_envCubeMu
#print axioms Rigidity.Conductance.isSlopeQuadratic_envCubeNu
#print axioms Rigidity.Conductance.envCubeComparisonError
#print axioms Rigidity.Conductance.envCubeComparisonError_nonneg
#print axioms Rigidity.Conductance.sum_mul_le_neg_envCubeMu_add_envCubeNu_add_mul
#print axioms Rigidity.Conductance.envCubeMuBound
#print axioms Rigidity.Conductance.envCubeMuBound_nonneg
#print axioms Rigidity.Conductance.neg_envCubeMu_le_envCubeMuBound_mul
#print axioms Rigidity.Conductance.envCubeOmega
#print axioms Rigidity.Conductance.envCubeRho
#print axioms Rigidity.Conductance.isSlopeQuadratic_envCubeOmega
#print axioms Rigidity.Conductance.bddAbove_envCubeOmega_ratio
#print axioms Rigidity.Conductance.envCubeRho_nonneg
#print axioms Rigidity.Conductance.envCubeOmega_le_envCubeRho_mul
#print axioms Rigidity.Conductance.neg_le_envCubeOmega
#print axioms Rigidity.Conductance.env_cube_minimalset
#print axioms Rigidity.Conductance.isSlopeQuadratic_envCubeMuMean
#print axioms Rigidity.Conductance.isSlopeQuadratic_envCubeNuMean
#print axioms Rigidity.Conductance.envCubeMuIncrement
#print axioms Rigidity.Conductance.envCubeNuIncrement
#print axioms Rigidity.Conductance.envCubeMuTau
#print axioms Rigidity.Conductance.envCubeNuTau
#print axioms Rigidity.Conductance.envCubeTau
#print axioms Rigidity.Conductance.envCubeMuTau_nonneg
#print axioms Rigidity.Conductance.envCubeNuTau_nonneg
#print axioms Rigidity.Conductance.envCubeTau_nonneg
#print axioms Rigidity.Conductance.exists_neg_le_envCubeMuIncrement
#print axioms Rigidity.Conductance.exists_neg_le_envCubeNuIncrement
#print axioms Rigidity.Conductance.exists_envCubeMuIncrement_le
#print axioms Rigidity.Conductance.exists_envCubeNuIncrement_le
#print axioms Rigidity.Conductance.envCubeMuMean_sub_eq_sum
#print axioms Rigidity.Conductance.envCubeNuMean_sub_eq_sum
#print axioms Rigidity.Conductance.exists_lintegral_envCubeMuDefect_le_tau
#print axioms Rigidity.Conductance.exists_lintegral_envCubeNuDefect_le_tau
#print axioms Rigidity.Conductance.envCubeAhomInvFinite
#print axioms Rigidity.Conductance.envCubeAhomInvFinite_symm
#print axioms Rigidity.Conductance.half_sum_mul_envCubeAhomInvFinite_eq
#print axioms Rigidity.Conductance.exists_abs_envCubeMuMean_sub_le
#print axioms Rigidity.Conductance.exists_abs_envCubeAhomInvFinite_sub_le
#print axioms Rigidity.Conductance.summable_envCubeTau
#print axioms Rigidity.Conductance.envCubeAhomInvLimit
#print axioms Rigidity.Conductance.tendsto_envCubeAhomInvFinite
#print axioms Rigidity.Conductance.exists_abs_envCubeAhomInvLimit_sub_le
#print axioms Rigidity.Conductance.isSlopeQuadratic_envCubeMuLimit
#print axioms Rigidity.Conductance.exists_envCubeAhomInvFinite_bounds
#print axioms Rigidity.Conductance.cubeCoarsePairing_envCubeMuMinimizer_div
#print axioms Rigidity.Conductance.integral_cubeCoarsePairing_envCubeMuMinimizer
#print axioms Rigidity.Conductance.envCubeAhomFinite
#print axioms Rigidity.Conductance.exists_envCubeAhomInvFinite_mul_envCubeAhomFinite
#print axioms Rigidity.Conductance.envCubeMuMean_envCubeAhomFinite_sub_le
#print axioms Rigidity.Conductance.envCubeOmegaD
#print axioms Rigidity.Conductance.envCubeOmegaD_succ_le
#print axioms Rigidity.Conductance.exists_envCubeOmegaD_succ_le
#print axioms Rigidity.Conductance.exists_neg_le_envCubeOmegaD
#print axioms Rigidity.Conductance.exists_envCubeOmegaD_le_pow_of_decay
#print axioms Rigidity.Conductance.exists_envCubeTau_le_pow_of_decay
#print axioms Rigidity.Conductance.half_sum_mul_envCubeAhomInvLimit_eq
#print axioms Rigidity.Conductance.isUnit_det_envCubeAhomInvLimit
#print axioms Rigidity.Conductance.tendsto_envCubeAhomFinite
#print axioms Rigidity.Conductance.envCubeMuMean_envCubeAhomFinite
#print axioms Rigidity.Conductance.tendsto_envCubeOmegaD
#print axioms Rigidity.Conductance.sum_mul_inv_envCubeAhomInvLimit_mulVec_le
#print axioms Rigidity.Conductance.envCubeMuLimit_eq_of_sum_le
#print axioms Rigidity.Conductance.envCubeMuLimit_eq_of_decay
#print axioms Rigidity.Conductance.envCubeMuLimit_eq_envAhom_of_decay
#print axioms Rigidity.Conductance.envFlux_zero_slope
#print axioms Rigidity.Conductance.cubeFieldPairing_eq_zero_of_envForm
#print axioms Rigidity.Conductance.envCubeMuGen
#print axioms Rigidity.Conductance.envCubeMuGen_eq_of_variation
#print axioms Rigidity.Conductance.exists_envCubeMuGen_variation
#print axioms Rigidity.Conductance.cubeFieldPairing_eq_envCubeMuGen

-- Conductances in {0} ∪ [λ, 1]: the Caccioppoli, reverse Hölder and Meyers inequalities on clusters and the reverse Hölder event (Armstrong and Dario, Section 3)
#print axioms Rigidity.Conductance.envLaplacian
#print axioms Rigidity.Conductance.envLaplacian_eq_netLaplacian
#print axioms Rigidity.Conductance.envLaplacian_sub_const
#print axioms Rigidity.Conductance.envLaplacian_one
#print axioms Rigidity.Conductance.clusterCond
#print axioms Rigidity.Conductance.isCond_clusterCond
#print axioms Rigidity.Conductance.caccioppoli_env
#print axioms Rigidity.Conductance.reverse_holder_env
#print axioms Rigidity.Conductance.reverse_holder_env_triadic
#print axioms Rigidity.Conductance.reverse_holder_env_partition
#print axioms Rigidity.Conductance.reverse_holder_env_partition_cube
#print axioms Rigidity.Conductance.reverse_holder_clusterEnergy_env
#print axioms Rigidity.Conductance.meyers_cluster_env
#print axioms Rigidity.Conductance.partition_meyers_env
#print axioms Rigidity.Conductance.meyers_cluster_env_uniform
#print axioms Rigidity.Conductance.partition_meyers_env_uniform
#print axioms Rigidity.Conductance.RHCubeEnv
#print axioms Rigidity.Conductance.RHCubeLam
#print axioms Rigidity.Conductance.rhGoodLam
#print axioms Rigidity.Conductance.RHCubeLam.env
#print axioms Rigidity.Conductance.rhGoodLam_env
#print axioms Rigidity.Conductance.canonConductance
#print axioms Rigidity.Conductance.exists_env_glue
#print axioms Rigidity.Conductance.envLaplacian_eq_of_agree
#print axioms Rigidity.Conductance.rhCubeEnv_of_agree
#print axioms Rigidity.Conductance.rhCubeLam_of_adj_iff
#print axioms Rigidity.Conductance.rhCubeLam_iff_of_adj_iff
#print axioms Rigidity.Conductance.mem_rhGoodLam_iff_of_adj_iff
#print axioms Rigidity.Conductance.measurableSet_not_mem_rhGoodLam_local
#print axioms Rigidity.Conductance.measurableSet_mem_rhGoodLam
#print axioms Rigidity.Conductance.clusterGradSq_eq_zero_of_closed_env
#print axioms Rigidity.Conductance.rhConstEnv
#print axioms Rigidity.Conductance.rhConstEnv_eq
#print axioms Rigidity.Conductance.rhCubeEnv_of_scales
#print axioms Rigidity.Conductance.rhCubeLam_of_scales
