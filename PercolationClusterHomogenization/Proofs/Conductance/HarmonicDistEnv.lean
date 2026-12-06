import PercolationClusterHomogenization.Proofs.Conductance.CaccioppoliEnv
import PercolationClusterHomogenization.Proofs.Conductance.CubeSubadditive
import PercolationClusterHomogenization.Proofs.Regularity.GeneralHarmonicDist

/-!
# The harmonic approximation (7.7) of the coarsened function on one triadic cube, with conductances

The weighted version of `Proofs/Regularity/GeneralHarmonicDist.lean` (Armstrong and Dario, proof of
Lemma 7.1, Steps 1 and 2) for conductances in `{0} ∪ [λ, 1]`.

The approximation `[u]_𝒫 ≈ w` of the unit file is a statement about the coarsened function `[u]_𝒫`
and a function `w` harmonic for the lattice Laplacian: it does not involve the conductances, and
`cubeL2_coarse_sub_homogenized_sq_le` is used as it is at `ω = openEdges a`, with the energy and
error bounds of the weighted Theorem 1 (`envCubeHomogenizationError_holds`) as its hypotheses
`hE` and `hL`. The only declaration that involves the conductances is the membership of the
restriction of an `a`-harmonic function to `C_*(U)` in the space `A_*(U)`
(`envCubeHarmonic a U`) of functions harmonic for the weighted operator at the lattice-interior
vertices of `C_*(U)`: `extend_mem_envCubeHarmonic`, the weighted version of
`extend_mem_cubeHarmonic`.
-/

namespace Rigidity.Conductance

open Finset LatticeProb.Percolation Rigidity.External Rigidity.Percolation
open Rigidity.Proofs.S2 Rigidity.Proofs.Cluster Rigidity.Proofs.Cluster.GeneralDim
open Rigidity.Proofs.Regularity Rigidity.Dirichlet
open scoped Classical

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- The restriction to `C_*(U)` of a function harmonic for the weighted operator on the cluster at
the lattice-interior vertices of `C_*(U)` lies in `A_*(U)` (the weighted version of
`extend_mem_cubeHarmonic`, with the harmonicity in the form `envLaplacian a (extend C u) x = 0`). -/
theorem extend_mem_envCubeHarmonic {a : Environment d lam} {U : TriadicCube d}
    (C : OpenComponent (openEdges a)) {u : C → ℝ}
    (hharm : ∀ x ∈ crossingClusterVertices (openEdges a) U, U.IsLatticeInterior x →
      envLaplacian a (Rigidity.Section3.extend C u) x = 0) :
    (fun x : ↥(crossingClusterVertices (openEdges a) U) => Rigidity.Section3.extend C u x) ∈
      envCubeHarmonic a U := by
  rw [mem_envCubeHarmonic]
  intro x hint
  have h0 := hharm x.1 x.2 hint
  rw [envOperatorAt_apply]
  have e1 : ∑ y : ↥(crossingClusterVertices (openEdges a) U),
      edgeConductance a x.1 y.1 *
        (Rigidity.Section3.extend C u x - Rigidity.Section3.extend C u y) =
      -∑ y ∈ crossingClusterVertices (openEdges a) U,
        (if (openGraph (openEdges a)).Adj x.1 y then
          edgeConductance a x.1 y *
            (Rigidity.Section3.extend C u y - Rigidity.Section3.extend C u x.1) else 0) := by
    rw [← Finset.sum_coe_sort (crossingClusterVertices (openEdges a) U), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : (openGraph (openEdges a)).Adj x.1 y.1
    · rw [if_pos hy]; ring
    · rw [if_neg hy, edgeConductance_eq_ite_openGraph a x.1 y.1, if_neg hy]; ring
  rw [e1, ← Finset.sum_filter]
  have hset : (crossingClusterVertices (openEdges a) U).filter
      (fun y => (openGraph (openEdges a)).Adj x.1 y) =
      (openGraph (openEdges a)).neighborFinset x.1 := by
    ext y
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨-, hy⟩
      exact hy
    · intro hy
      exact ⟨mem_crossingClusterVertices_of_adj x.2 (hint y (openGraph_le _ hy)) hy, hy⟩
  rw [hset]
  have : envLaplacian a (Rigidity.Section3.extend C u) x.1 =
      ∑ y ∈ (openGraph (openEdges a)).neighborFinset x.1,
        edgeConductance a x.1 y *
          (Rigidity.Section3.extend C u y - Rigidity.Section3.extend C u x.1) := rfl
  rw [← this, h0, neg_zero]

end Rigidity.Conductance
