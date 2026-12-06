import PercolationClusterHomogenization.Proofs.Conductance.RegularityStatementEnv
import PercolationClusterHomogenization.Proofs.Lattice.ConfigurationExtension

/-!
# The weighted Laplacian on a cluster as a sum over the lattice neighbours

The weighted version of `componentLaplacian_eq_sum_lattice`: at a vertex of the component, the
operator `envComponentLaplacian` is the sum, over the lattice neighbours, of the conductance times
the increment of the extension by zero, restricted to the open edges.
-/

namespace Rigidity.Conductance

open LatticeProb LatticeProb.Percolation Classical

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- The weighted Laplacian on a cluster as a sum over the lattice neighbours. -/
theorem envComponentLaplacian_eq_sum_lattice (a : Environment d lam)
    (C : OpenComponent (openEdges a)) (u : C → ℝ) (x : Vertex d) (hx : x ∈ C.supp) :
    envComponentLaplacian a C u ⟨x, hx⟩ = ∑ z ∈ (lattice d).neighborFinset x,
      if (openGraph (openEdges a)).Adj x z then
        edgeConductance a x z * (Rigidity.Section3.extend C u z - Rigidity.Section3.extend C u x)
      else 0 := by
  rw [← Finset.sum_filter]
  have hset : ((lattice d).neighborFinset x).filter (fun z => (openGraph (openEdges a)).Adj x z) =
      ((componentGraph C).neighborFinset ⟨x, hx⟩).map (Function.Embedding.subtype _) := by
    ext z
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_map,
      Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨-, hz⟩
      exact ⟨⟨z, C.mem_supp_of_adj_mem_supp hx hz⟩, hz, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨openGraph_le (openEdges a) hy, hy⟩
  rw [hset, Finset.sum_map, envComponentLaplacian]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [Rigidity.Section3.extend, hx]

end Rigidity.Conductance
