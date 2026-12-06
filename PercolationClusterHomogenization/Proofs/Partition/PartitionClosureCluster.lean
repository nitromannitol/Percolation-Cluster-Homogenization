import PercolationClusterHomogenization.Proofs.Partition.SetCluster
import PercolationClusterHomogenization.Proofs.Cluster.PartitionCoarseData

/-!
# The finite cluster of a partition closure

The cluster of a finite set is represented by a finite carrier inside its
partition closure, containing the anchors of all cells in the closure.
-/

namespace Rigidity.Percolation

open LatticeProb.Percolation Rigidity.External
open scoped Classical

variable {d : ℕ} {ω : Configuration d}

/-- The finite carrier of the cluster `C_*(U)` (AD18.tex:1140) in the partition closure `cl_𝒫(U)`
of `U`: `setCluster` filtered to the finite set `partitionClosure`. It is a total extension, with
the remarks of `setCluster`; on `PartitionEvent` and for a resolved cube `U` it is the crossing
cluster of `U` (`Rigidity.Conductance.envCluster_eq_crossingClusterVertices`,
`Rigidity.Conductance.envCluster_unique_of_resolved`). -/
noncomputable def partitionClosureClusterVertices (ω : Configuration d)
    (U : Finset (Vertex d)) : Finset (Vertex d) :=
  (partitionClosure ω U).filter (· ∈ setCluster ω U)

/-- On the partition event, the finite carrier is exactly the cluster. -/
theorem mem_partitionClosureClusterVertices (hP : PartitionEvent ω)
    {U : Finset (Vertex d)} {x : Vertex d} :
    x ∈ partitionClosureClusterVertices ω U ↔ x ∈ setCluster ω U := by
  rw [partitionClosureClusterVertices, Finset.mem_filter]
  refine ⟨And.right, fun hx => ⟨?_, hx⟩⟩
  rcases setCluster_subset ω U hx with hcl | ⟨z, hz, rfl⟩
  · exact hcl
  · exact mem_partitionClosure.2 ⟨z, hz, partitionAnchor_mem hP z⟩

/-- The anchor of every partition cell meeting `U` belongs to the finite cluster. -/
theorem partitionAnchor_mem_partitionClosureClusterVertices (hP : PartitionEvent ω)
    {U : Finset (Vertex d)} {x : Vertex d} (hx : x ∈ partitionClosure ω U) :
    partitionAnchor ω x ∈ partitionClosureClusterVertices ω U := by
  obtain ⟨z, hz, hxz⟩ := mem_partitionClosure.1 hx
  rw [mem_partitionClosureClusterVertices hP, partitionAnchor_eq_of_mem hP hxz]
  exact ⟨z, hz, SimpleGraph.Reachable.refl _⟩

/-- An open path inside the closure and `B` starting in the cluster stays in
the cluster and `B`. -/
theorem reachable_partitionClosureClusterVertices (hP : PartitionEvent ω)
    {U : Finset (Vertex d)} {B : Set (Vertex d)} {a b : Vertex d}
    (ha : a ∈ partitionClosureClusterVertices ω U)
    (h : (openIn ω (↑(partitionClosure ω U) ∩ B)).Reachable a b) :
    (openIn ω (↑(partitionClosureClusterVertices ω U) ∩ B)).Reachable a b := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy w ih =>
    have hy : y ∈ partitionClosureClusterVertices ω U :=
      (mem_partitionClosureClusterVertices hP).2
        (mem_setCluster_of_adj ((mem_partitionClosureClusterVertices hP).1 ha)
          ⟨hxy.1, hxy.2.1.1, hxy.2.2.1⟩)
    exact (SimpleGraph.Adj.reachable
      (G := openIn ω (↑(partitionClosureClusterVertices ω U) ∩ B))
      ⟨hxy.1, ⟨ha, hxy.2.1.2⟩, ⟨hy, hxy.2.2.2⟩⟩).trans (ih hy)

/-- The finite cluster of a lattice-connected finite set is open-connected. -/
theorem joinedWithin_partitionClosureClusterVertices (hd : 0 < d) (hP : PartitionEvent ω)
    {U : Finset (Vertex d)} (hU : LatticeConnected (↑U : Set (Vertex d)))
    {a b : Vertex d} (ha : a ∈ partitionClosureClusterVertices ω U)
    (hb : b ∈ partitionClosureClusterVertices ω U) :
    JoinedWithin ω ↑(partitionClosureClusterVertices ω U) a b := by
  have h := reachable_of_mem_setCluster hd hP hU
    ((mem_partitionClosureClusterVertices hP).1 ha)
    ((mem_partitionClosureClusterVertices hP).1 hb)
  have h' : (openIn ω (↑(partitionClosure ω U) ∩ Set.univ)).Reachable a b := by
    simpa only [Set.inter_univ] using h
  have hr := reachable_partitionClosureClusterVertices hP ha h'
  have hr' : (openIn ω ↑(partitionClosureClusterVertices ω U)).Reachable a b := by
    simpa only [Set.inter_univ] using hr
  exact joinedWithin_of_reachable_openIn hr' ha

end Rigidity.Percolation
