import PercolationClusterHomogenization.Proofs.Conductance.OneVarEstEnv
import PercolationClusterHomogenization.Proofs.Conductance.FlatnessNuMeasurableEnv
import PercolationClusterHomogenization.Proofs.Cluster.GeneralOmegaMeasurable

/-!
# Measurability of the flatness errors with conductances

The weighted version of `Proofs/Cluster/GeneralOmegaMeasurable.lean`. The reduction of the
measurability of a flatness error to that of the differences of the function across the lattice
edges of the cube (`measurable_cubeFlatnessError_of_edges`, by walking along lattice paths and the
invariance of the flatness error under adding a constant) does not involve the conductances and is
reused for the random function `a ↦ [u(a)]_𝒫` on `Environment d lam`. The edge differences of the
coarsened minimizers of `μ` and of the coarsened maximizers of `ν` with conductances are measurable
by `measurable_envCubeMuMinimizer_edge` and `measurable_envCubeNuSolution_edge`, whence the
measurability of the flatness terms of display (5.41) in the proof of Lemma 5.9 of Armstrong and
Dario (`measurable_cubeFlatnessError_envCubeMuMinimizer`,
`measurable_cubeFlatnessError_envCubeNuSolution`).
-/

open LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
  Rigidity.Proofs.Cluster
open scoped BigOperators Classical

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- The flatness error of the coarsened minimizer of `μ` with conductances is measurable. -/
theorem measurable_cubeFlatnessError_envCubeMuMinimizer (hd : 0 < d) (U : TriadicCube d)
    (q ξ : Fin d → ℝ) :
    Measurable fun a : Environment d lam => cubeFlatnessError U
      (fun x => cubeExtend (openEdges a) U (envCubeMuMinimizer a U q)
        (partitionAnchor (openEdges a) x)) ξ :=
  measurable_cubeFlatnessError_of_edges U
    (F := fun a x => cubeExtend (openEdges a) U (envCubeMuMinimizer a U q)
      (partitionAnchor (openEdges a) x))
    (fun _ hz _ hzi => measurable_envCubeMuMinimizer_edge hd U q hz hzi) ξ

/-- The flatness error of the coarsened maximizer of `ν` with conductances is measurable. -/
theorem measurable_cubeFlatnessError_envCubeNuSolution (hd : 0 < d) (U : TriadicCube d)
    (p ξ : Fin d → ℝ) :
    Measurable fun a : Environment d lam => cubeFlatnessError U
      (fun x => cubeExtend (openEdges a) U (envCubeNuSolution a U p)
        (partitionAnchor (openEdges a) x)) ξ :=
  measurable_cubeFlatnessError_of_edges U
    (F := fun a x => cubeExtend (openEdges a) U (envCubeNuSolution a U p)
      (partitionAnchor (openEdges a) x))
    (fun _ hz _ hzi => measurable_envCubeNuSolution_edge hd U p hz hzi) ξ

end Rigidity.Conductance
