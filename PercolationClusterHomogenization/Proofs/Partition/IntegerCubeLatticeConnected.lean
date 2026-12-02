import PercolationClusterHomogenization.Proofs.Partition.SetCluster
import PercolationClusterHomogenization.Proofs.Cluster.PartitionCoarseData
import PercolationClusterHomogenization.Percolation.SlabRectangularConnectivity

/-!
# Lattice connectivity of integer cubes

The vertices of a half-open integer cube are connected by nearest-neighbor
walks contained in the cube.
-/

namespace Rigidity.Percolation

open LatticeProb.Percolation Rigidity.External

/-- Every integer cube is lattice-connected, including empty cubes. -/
theorem IntegerCube.latticeConnected {d : ℕ} (B : IntegerCube d) :
    LatticeConnected (↑B.vertices : Set (Vertex d)) := by
  have hrect : (↑B.vertices : Set (Vertex d)) =
      latticeRectangle B.corner (fun i => B.corner i + (B.size : ℤ)) := by
    ext z
    change z ∈ B.vertices ↔ ∀ i, B.corner i ≤ z i ∧ z i < B.corner i + (B.size : ℤ)
    exact B.mem_vertices z
  rw [hrect]
  intro x hx y hy
  obtain ⟨W⟩ := reachable_allOpen_latticeRectangle B.corner
    (fun i => B.corner i + (B.size : ℤ)) hx hy
  have hle : openIn (allOpen d) (latticeRectangle B.corner
      (fun i => B.corner i + (B.size : ℤ))) ≤ nearestNeighborGraph d := by
    intro u v huv
    simpa only [openGraph_allOpen] using huv.1
  refine ⟨W.mapLe hle, ?_⟩
  intro z hz
  rw [SimpleGraph.Walk.support_mapLe_eq_support] at hz
  exact mem_of_mem_support_openIn_walk W hx z hz

end Rigidity.Percolation
