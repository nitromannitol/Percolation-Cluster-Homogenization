import PercolationClusterHomogenization.Proofs.Cluster.PartitionCoarseData
import PercolationClusterHomogenization.Proofs.Percolation.GeneralDim.CubeEnergy

/-!
# Open boundary anchors in resolved cubes

A partition cell meeting the lattice boundary of a resolved cube contains a crossing-cluster
vertex with an open edge leaving the cube, joined to the cell's anchor inside the cell.
-/

namespace Rigidity.Percolation

open LatticeProb.Percolation Rigidity.External

variable {d : ℕ} {ω : Configuration d}

/-- A lattice edge leaving a resolved cube identifies an open boundary vertex in the crossing
clusters of both the inside partition cell and the resolved cube. The vertex is reachable from the
cell anchor within that cell, and the outside endpoint lies in the adjacent partition cell. -/
theorem exists_crossingCluster_anchor_adj_of_boundary (hd : 0 < d) (hP : PartitionEvent ω)
    {U : TriadicCube d} (hU : PartitionResolved ω U) {x y : Vertex d}
    (hx : x ∈ U.vertices) (hy : y ∉ U.vertices) (hxy : (nearestNeighborGraph d).Adj x y) :
    ∃ a ∈ (partitionCube ω x).crossingCluster ω,
      a ∈ U.crossingCluster ω ∧
      (openIn ω (partitionCube ω x).vertices).Reachable (partitionAnchor ω x) a ∧
        ∃ b ∈ (partitionCube ω y).vertices, b ∉ U.vertices ∧ (openGraph ω).Adj a b := by
  let A := partitionCube ω x
  let B := partitionCube ω y
  have hA : A.vertices ⊆ U.vertices :=
    TriadicCube.vertices_subset_of_mem_of_scale_le (mem_partitionCube hP x) hx (hU x hx)
  have hB (z : Vertex d) (hz : z ∈ B.vertices) : z ∉ U.vertices := by
    intro hzU
    have hle := hU z hzU
    rw [partitionCube_eq_of_mem hP hz] at hle
    have hBU : B.vertices ⊆ U.vertices :=
      TriadicCube.vertices_subset_of_mem_of_scale_le hz hzU hle
    exact hy (hBU (mem_partitionCube hP y))
  have hReach := reachable_partitionAnchor_of_adj hd hP hxy
  obtain ⟨a, ha, he⟩ := exists_reachable_inter_of_reachable_openIn
    (B := A.vertices ∪ B.vertices) (S := A.vertices) hReach (partitionAnchor_mem hP x)
  have haA : (openIn ω A.vertices).Reachable (partitionAnchor ω x) a :=
    reachable_openIn_mono Set.inter_subset_right ha
  have haC : a ∈ A.crossingCluster ω := by
    obtain ⟨root, hroot, hlink⟩ := partitionAnchor_mem_crossingCluster hP x
    exact ⟨root, hroot, hlink.trans haA⟩
  have haU : a ∈ U.crossingCluster ω :=
    crossingCluster_partitionCube_subset hd hP hx (hU x hx) haC
  refine ⟨a, haC, haU, haA, ?_⟩
  rcases he with rfl | ⟨b, hb, hab⟩
  · exact False.elim (hB _ (partitionAnchor_mem hP y) (hA (A.crossingCluster_subset ω haC)))
  · have hbB : b ∈ B.vertices := hab.2.2.resolve_left hb
    exact ⟨b, hbB, hB b hbB, hab.1⟩

end Rigidity.Percolation
