import PercolationClusterHomogenization.Proofs.Partition.PartitionClosureCluster

/-!
# Coarse-graining data on a partition closure

The cluster of a finite lattice-connected set and the partition cells in its
closure provide coarse-graining data without a resolution assumption.
-/

namespace Rigidity.Percolation

open LatticeProb.Percolation Rigidity.External
open scoped Classical

variable {d : ℕ} {ω : Configuration d}

/-- Coarse-graining data on the partition closure of a finite connected set. -/
noncomputable def partitionClosureCoarseData (hd : 0 < d) (hP : PartitionEvent ω)
    (U : Finset (Vertex d)) (hU : LatticeConnected (↑U : Set (Vertex d))) : CoarseData d ω := by
  have hpart {x : Vertex d} (hx : x ∈ partitionClosure ω U) :
      (partitionCube ω x).vertices ⊆ ↑(partitionClosure ω U) := by
    obtain ⟨z, hz, hxz⟩ := mem_partitionClosure.1 hx
    intro y hy
    apply Finset.mem_coe.2
    apply mem_partitionClosure.2
    refine ⟨z, hz, ?_⟩
    rwa [partitionCube_eq_of_mem hP hxz] at hy
  refine
    { domain := partitionClosure ω U
      cluster := partitionClosureClusterVertices ω U
      cluster_subset := Finset.filter_subset _ _
      part := partitionCube ω
      mem_part := fun x _ => mem_partitionCube hP x
      part_subset := fun _ hx => hpart hx
      part_eq_of_mem := fun _ _ _ hy => partitionCube_eq_of_mem hP hy
      anchor := partitionAnchor ω
      anchor_congr := fun x y h => by unfold partitionAnchor; rw [h]
      anchor_mem := fun _ hx => partitionAnchor_mem_partitionClosureClusterVertices hP hx
      anchor_mem_part := fun x _ => partitionAnchor_mem hP x
      region := fun _ => partitionClosureClusterVertices ω U
      joinedWithin_region := ?_
      pairRegion := fun x y => (partitionClosure ω U).filter fun z =>
        z ∈ (partitionCube ω x).vertices ∪ (partitionCube ω y).vertices
      joinedWithin_pairRegion := ?_ }
  · intro x hx
    have hx' : x ∈ partitionClosure ω U := Finset.filter_subset _ _ hx
    simpa only [Finset.inter_self] using
      joinedWithin_partitionClosureClusterVertices hd hP hU hx
        (partitionAnchor_mem_partitionClosureClusterVertices hP hx')
  · intro x hx y hy hadj _
    let B : Set (Vertex d) := (partitionCube ω x).vertices ∪ (partitionCube ω y).vertices
    have hsub : B ⊆ ↑(partitionClosure ω U) ∩ B := by
      rintro z (hz | hz)
      · exact ⟨hpart hx hz, Or.inl hz⟩
      · exact ⟨hpart hy hz, Or.inr hz⟩
    have hA := partitionAnchor_mem_partitionClosureClusterVertices hP hx
    have h := reachable_openIn_mono hsub (reachable_partitionAnchor_of_adj hd hP hadj)
    have h' := reachable_partitionClosureClusterVertices hP hA h
    have hAS : partitionAnchor ω x ∈ ↑(partitionClosureClusterVertices ω U) ∩ B :=
      ⟨hA, Or.inl (partitionAnchor_mem hP x)⟩
    refine (joinedWithin_of_reachable_openIn h' hAS).mono ?_
    rintro z ⟨hzC, hzB⟩
    exact Finset.mem_coe.2 (Finset.mem_inter.2
      ⟨Finset.mem_filter.2 ⟨Finset.filter_subset _ _ hzC, hzB⟩, hzC⟩)

end Rigidity.Percolation
