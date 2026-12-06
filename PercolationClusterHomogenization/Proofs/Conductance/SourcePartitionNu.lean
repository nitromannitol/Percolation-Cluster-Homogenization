import PercolationClusterHomogenization.Proofs.Conductance.Means
import PercolationClusterHomogenization.Proofs.Partition.SourcePartition

/-!
# `ν` and the homogenized matrix for the partition of Armstrong and Dario

The quantities of Definitions 4.1 and 5.1 of Armstrong and Dario built on the paper's partition
`sourcePartitionCube` (good cubes from side `3`) instead of the library's `partitionCube`:

* `sourceHarmonic a U`: the space `A_*(U)` (AD18.tex:1721–1724);
* `sourceNu a U p`: `ν(U, p)` (AD18.tex:1743–1751), with the pairing of erratum E2 (each edge once,
  `envFlux`) and the Dirichlet form `envForm`;
* `sourceNuMean h n p`: `E[ν(□_n, p)]` (AD18.tex:2674–2687);
* `IsSourceAhom h A`: `A` is the homogenized matrix of Definition 5.1 (AD18.tex:2684–2689), the
  positive definite matrix with `½ p·Ap = lim_n E[ν(□_n, p)]` for every `p`.
-/

open MeasureTheory Filter Topology Matrix LatticeProb LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- AD18.tex:1721–1724: `A_*(U) = {u : C_*(U) → ℝ : −∇·a∇u(x) = 0 for x ∈ C_*(U) \ ∂cl_𝒫(U)}`,
for the partition of Armstrong and Dario. -/
noncomputable def sourceHarmonic (a : Environment d lam) (U : Finset (Vertex d)) :
    Submodule ℝ (FiniteClusterFun (sourceClusterVertices (openEdges a) U)) :=
  ⨅ (x : ↥(sourceClusterVertices (openEdges a) U))
      (_ : x.1 ∉ latticeBoundary (sourcePartitionClosure (openEdges a) U)),
    LinearMap.ker (envOperatorAt a (sourceClusterVertices (openEdges a) U) x)

/-- AD18.tex:1743–1751, Definition 4.1, for the partition of Armstrong and Dario:
`ν(U, p) = sup_{v ∈ A_*(U)} |cl_𝒫(U)|⁻¹ (−½ ⟨∇v, a∇v⟩_{C_*(U)} + ⟨p, a∇v⟩_{C_*(U)})`, with the
pairing `⟨p, a∇v⟩` counting each edge once (erratum E2). -/
noncomputable def sourceNu (a : Environment d lam) (U : Finset (Vertex d)) (p : Fin d → ℝ) : ℝ :=
  ⨆ v : sourceHarmonic a U,
    (-(envForm a (sourceClusterVertices (openEdges a) U) v v / 2) +
        envFlux a (sourceClusterVertices (openEdges a) U) p v) /
      ((sourcePartitionClosure (openEdges a) U).card : ℝ)

/-- AD18.tex:2674–2687: `E[ν(□_n, p)]` for the partition of Armstrong and Dario. -/
noncomputable def sourceNuMean [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (n : ℕ) (p : Fin d → ℝ) : ℝ :=
  ∫ a, sourceNu a (⟨n, 0⟩ : TriadicCube d).toIntegerCube.vertices p
    ∂(environmentLaw d lam P₀ h.carried)

/-- AD18.tex:2684–2689, Definition 5.1, for the partition of Armstrong and Dario: `A` is a
positive definite matrix with `½ p·Ap = lim_n E[ν(□_n, p)]` for every `p`. -/
def IsSourceAhom [NeZero d] {P₀ : ProbabilityMeasure ℝ} (h : SourceAssumptions d lam P₀)
    (A : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  A.PosDef ∧ ∀ p : Fin d → ℝ,
    Tendsto (fun n => sourceNuMean h n p) atTop (𝓝 (1 / 2 * (p ⬝ᵥ (A *ᵥ p))))

end Rigidity.Conductance
