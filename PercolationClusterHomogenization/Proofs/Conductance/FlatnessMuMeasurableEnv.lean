import PercolationClusterHomogenization.Proofs.Conductance.FlatnessMuEnv
import PercolationClusterHomogenization.Proofs.Conductance.FieldPairingLocalEnv
import PercolationClusterHomogenization.Proofs.Conductance.OneVarEstEnv
import PercolationClusterHomogenization.Proofs.Cluster.GeneralFlatnessNuExpect

/-!
# Measurability of the coarsened minimizers of `mu` with conductances

The weighted version of the measurability block of `Proofs/Cluster/GeneralFlatnessMu.lean`. The
difference of the coarsened minimizer `[u(·, V, q)]_𝒫` of the weighted `μ` across an edge is
measurable (`measurable_envCubeMuMinimizer_edge`, `OneVarEstEnv.lean`). The energy and the quantity
of Lemma 5.5 are finite combinations of these differences, for every measure on the environments.
The unit helpers `aemeasurable_latticeEdgePairing_of_edge`, `aemeasurable_sum_gradNormSq_of_edge`
are used as they are.
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
  Rigidity.Proofs.Cluster
open scoped BigOperators Classical ENNReal

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

section Expectation

variable {μ : Measure (Environment d lam)}

/-- The coarse energy of the minimizer of the weighted `μ` is a.e.-measurable, for every measure on
the environments. -/
theorem aemeasurable_cubeCoarseEnergy_envCubeMuMinimizer (hd : 0 < d) (V : TriadicCube d)
    (q : Fin d → ℝ) :
    AEMeasurable (fun a => cubeCoarseEnergy (openEdges a) V (envCubeMuMinimizer a V q)) μ := by
  unfold cubeCoarseEnergy
  exact (aemeasurable_sum_gradNormSq_of_edge
    (F := fun a x => cubeExtend (openEdges a) V (envCubeMuMinimizer a V q)
      (partitionAnchor (openEdges a) x)) _
    fun x hx i hxi => (measurable_envCubeMuMinimizer_edge hd V q hx hxi).aemeasurable).const_mul _

/-- The restriction error of Lemma 5.5 for the minimizers of the weighted `μ` is a.e.-measurable,
for every measure on the environments. -/
theorem aemeasurable_envCubeMuRestrictError (hd : 0 < d) {U : TriadicCube d} {k : ℕ}
    (hk : k ≤ U.scale) (q : Fin d → ℝ) :
    AEMeasurable (fun a => envCubeMuRestrictError a U k q) μ := by
  unfold envCubeMuRestrictError cubeRestrictError
  refine (Finset.aemeasurable_fun_sum _ fun V hV =>
    Finset.aemeasurable_fun_sum _ fun i _ => ?_).const_mul _
  have hVU := TriadicCube.subset_of_mem_subcubesAt hk hV
  have hsub : ∀ x ∈ V.toIntegerCube.vertices, x ∈ U.toIntegerCube.vertices := fun x hx =>
    (TriadicCube.mem_toIntegerCube_vertices U x).2
      (hVU ((TriadicCube.mem_toIntegerCube_vertices V x).1 hx))
  have h1 := aemeasurable_latticeEdgePairing_of_edge (μ := μ)
    (F := fun a x => cubeExtend (openEdges a) U (envCubeMuMinimizer a U q)
      (partitionAnchor (openEdges a) x))
    V.toIntegerCube.vertices (fun _ => Pi.single i 1)
    fun x hx j hxj =>
      (measurable_envCubeMuMinimizer_edge hd U q (hsub x hx) (hsub _ hxj)).aemeasurable
  have h2 : AEMeasurable (fun a => latticeEdgePairing V.toIntegerCube.vertices
      (fun _ => Pi.single i 1) (fun x => cubeExtend (openEdges a) V (envCubeMuMinimizer a V q)
        (partitionAnchor (openEdges a) x))) μ :=
    aemeasurable_latticeEdgePairing_of_edge (μ := μ)
      (F := fun a x => cubeExtend (openEdges a) V (envCubeMuMinimizer a V q)
        (partitionAnchor (openEdges a) x)) _ _
      fun x hx j hxj => (measurable_envCubeMuMinimizer_edge hd V q hx hxj).aemeasurable
  simp only [cubeCoarsePairing_eq_latticeEdgePairing]
  exact ((h1.sub h2).div_const _).pow_const 2

end Expectation

end Rigidity.Conductance
