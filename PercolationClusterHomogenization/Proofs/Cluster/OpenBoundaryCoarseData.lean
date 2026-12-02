import PercolationClusterHomogenization.Proofs.Cluster.OpenBoundaryAnchor
import PercolationClusterHomogenization.Proofs.Cluster.SobolevCoarseZero
import PercolationClusterHomogenization.Proofs.Partition.Local
import PercolationClusterHomogenization.Proofs.Percolation.GeneralDim.CubeEnergy

/-!
# Coarse-graining with open boundary anchors

Selecting an open boundary vertex when one is available preserves the regions used in the
partition coarse-graining. A function vanishing on the open boundary then has a coarsening
which vanishes on the lattice boundary.
-/

namespace Rigidity.Percolation

open Finset LatticeProb.Percolation Rigidity.External
open scoped Classical

variable {d : ℕ} {ω : Configuration d}

/-- An anchor selected on the open boundary of the larger cube whenever the cell has such an
anchor in its crossing cluster. -/
noncomputable def openBoundaryPartitionAnchor (ω : Configuration d) (U Q : TriadicCube d) : Vertex d :=
  if h : ∃ a ∈ Q.crossingCluster ω, ∃ b ∉ U.vertices, (openGraph ω).Adj a b
  then Classical.choose h
  else Q.anchor ω

private theorem openBoundaryPartitionAnchor_mem_crossingCluster (hP : PartitionEvent ω)
    (U : TriadicCube d) (x : Vertex d) :
    openBoundaryPartitionAnchor ω U (partitionCube ω x) ∈ (partitionCube ω x).crossingCluster ω := by
  by_cases h : ∃ a ∈ (partitionCube ω x).crossingCluster ω,
      ∃ b ∉ U.vertices, (openGraph ω).Adj a b
  · rw [openBoundaryPartitionAnchor, dif_pos h]
    exact (Classical.choose_spec h).1
  · rw [openBoundaryPartitionAnchor, dif_neg h]
    exact partitionAnchor_mem_crossingCluster hP x

private theorem joinedWithin_append {S : Set (Vertex d)} {x y z : Vertex d}
    (hx : JoinedWithin ω S x y) (hy : JoinedWithin ω S y z) :
    JoinedWithin ω S x z := by
  obtain ⟨v, hv⟩ := hx
  obtain ⟨w, hw⟩ := hy
  refine ⟨v.append w, fun a ha => ?_⟩
  exact ((SimpleGraph.Walk.mem_support_append_iff v w).1 ha).elim (hv a) (hw a)

private theorem old_joinedWithin_openBoundaryAnchor (hd : 0 < d) (hP : PartitionEvent ω)
    {U : TriadicCube d} (hU : PartitionResolved ω U) (x : Vertex d) (hx : x ∈ U.vertices)
    (S : Finset (Vertex d)) (hS : ∀ z ∈ (partitionCube ω x).vertices, z ∈ S) :
    JoinedWithin ω ↑(S ∩ crossingClusterVertices ω U)
      (partitionAnchor ω x) (openBoundaryPartitionAnchor ω U (partitionCube ω x)) := by
  let Q := partitionCube ω x
  have hQ : PartitionResolved ω Q := fun y hy =>
    (congrArg TriadicCube.scale (partitionCube_eq_of_mem hP hy)).le
  have hPath := joinedWithin_crossingClusterVertices hd hP hQ
    (partitionAnchor_mem_crossingCluster hP x)
    (openBoundaryPartitionAnchor_mem_crossingCluster hP U x)
  apply hPath.mono
  intro z hz
  have hzQ := mem_crossingClusterVertices.1 (Finset.mem_coe.1 hz)
  exact Finset.mem_coe.2 (Finset.mem_inter.2
    ⟨hS z (Q.crossingCluster_subset ω hzQ),
      mem_crossingClusterVertices.2
        (crossingCluster_partitionCube_subset hd hP hx (hU x hx) hzQ)⟩)

/-- The partition coarse-graining with anchors selected on the open boundary. The paths have the
same regions as the original coarse-graining. -/
noncomputable def openBoundaryPartitionCoarseData (hd : 0 < d) (hP : PartitionEvent ω)
    (U : TriadicCube d) (hU : PartitionResolved ω U) : CoarseData d ω :=
  let P := partitionCoarseData hd hP U hU
  { P with
    anchor := fun x => openBoundaryPartitionAnchor ω U (partitionCube ω x)
    anchor_congr := fun _ _ he => congrArg (openBoundaryPartitionAnchor ω U) he
    anchor_mem := fun x hx =>
      let hxU := (U.mem_toIntegerCube_vertices x).1 hx
      mem_crossingClusterVertices.2 (crossingCluster_partitionCube_subset hd hP
        hxU (hU x hxU) (openBoundaryPartitionAnchor_mem_crossingCluster hP U x))
    anchor_mem_part := fun x _ => (partitionCube ω x).crossingCluster_subset ω
      (openBoundaryPartitionAnchor_mem_crossingCluster hP U x)
    joinedWithin_region := by
      intro x hx
      have hxU := (U.mem_toIntegerCube_vertices x).1 (P.cluster_subset hx)
      apply joinedWithin_append (P.joinedWithin_region x hx)
      apply old_joinedWithin_openBoundaryAnchor hd hP hU x hxU (partitionRegion ω U x)
      intro z hz
      exact Finset.mem_filter.2 ⟨Finset.mem_coe.1 (P.part_subset x (P.cluster_subset hx) hz),
        Or.inl ((partitionCube ω x).vertices_subset_parent hz)⟩
    joinedWithin_pairRegion := by
      intro x hx y hy hxy hCells
      have hxU := (U.mem_toIntegerCube_vertices x).1 hx
      have hyU := (U.mem_toIntegerCube_vertices y).1 hy
      have hOld := P.joinedWithin_pairRegion x hx y hy hxy hCells
      let S := partitionPairRegion ω U x y
      have hLeft := old_joinedWithin_openBoundaryAnchor hd hP hU x hxU S
        (fun z hz => Finset.mem_filter.2 ⟨Finset.mem_coe.1 (P.part_subset x hx hz), Or.inl hz⟩)
      have hRight := old_joinedWithin_openBoundaryAnchor hd hP hU y hyU S
        (fun z hz => Finset.mem_filter.2 ⟨Finset.mem_coe.1 (P.part_subset y hy hz), Or.inr hz⟩)
      exact joinedWithin_append hLeft.symm (joinedWithin_append hOld hRight) }

/-- Changing the anchors leaves the reach scale unchanged. -/
theorem openBoundaryPartitionCoarseData_reachScale (hd : 0 < d) (hP : PartitionEvent ω)
    (U : TriadicCube d) (hU : PartitionResolved ω U) (z : Vertex d) :
    (openBoundaryPartitionCoarseData hd hP U hU).reachScale z =
      (partitionCoarseData hd hP U hU).reachScale z := rfl

/-- Changing the anchors leaves the pair reach scale unchanged. -/
theorem openBoundaryPartitionCoarseData_pairReachScale (hd : 0 < d) (hP : PartitionEvent ω)
    (U : TriadicCube d) (hU : PartitionResolved ω U) (z : Vertex d) :
    (openBoundaryPartitionCoarseData hd hP U hU).pairReachScale z =
      (partitionCoarseData hd hP U hU).pairReachScale z := rfl

/-- Vanishing on the open boundary gives zero trace of this coarsening on the lattice boundary. -/
theorem openBoundaryPartitionCoarseData_zero_trace (hd : 0 < d) (hP : PartitionEvent ω)
    {U : TriadicCube d} (hU : PartitionResolved ω U) (w : Vertex d → ℝ)
    (hw : ∀ a ∈ crossingClusterVertices ω U, ∀ b ∉ U.vertices, (openGraph ω).Adj a b → w a = 0) :
    ∀ x ∈ U.toIntegerCube.vertices, ∀ y, (nearestNeighborGraph d).Adj x y →
      y ∉ U.toIntegerCube.vertices → (openBoundaryPartitionCoarseData hd hP U hU).coarsen w x = 0 := by
  intro x hx y hxy hy
  have hxU := (U.mem_toIntegerCube_vertices x).1 hx
  have hyU := fun h => hy ((U.mem_toIntegerCube_vertices y).2 h)
  obtain ⟨a, ha, _, _, b, _, hb, hab⟩ := exists_crossingCluster_anchor_adj_of_boundary hd hP hU hxU hyU hxy
  have h : ∃ a ∈ (partitionCube ω x).crossingCluster ω, ∃ b ∉ U.vertices, (openGraph ω).Adj a b :=
    ⟨a, ha, b, hb, hab⟩
  change w (openBoundaryPartitionAnchor ω U (partitionCube ω x)) = 0
  rw [openBoundaryPartitionAnchor, dif_pos h]
  obtain ⟨hC, b', hb', hab'⟩ := Classical.choose_spec h
  exact hw _ (mem_crossingClusterVertices.2
    (crossingCluster_partitionCube_subset hd hP hxU (hU x hxU) hC)) b' hb' hab'

/-- The boundary-adapted anchors with one-point paths in a narrow
thickening of their partition cells. The two-point regions stay unchanged. -/
noncomputable def openBoundaryLocalPartitionCoarseData (hd : 0 < d) (hP : PartitionEvent ω)
    (U : TriadicCube d) (hU : PartitionResolved ω U) : CoarseData d ω :=
  let P := openBoundaryPartitionCoarseData hd hP U hU
  { P with
    region := fun x => U.toIntegerCube.vertices.filter fun y =>
      y ∈ (partitionCube ω x).thickening (((partitionCube ω x).side + 9) / 10)
    joinedWithin_region := by
      intro x hx
      let Q := partitionCube ω x
      let r : ℤ := (Q.side + 9) / 10
      let S := U.toIntegerCube.vertices.filter fun y => y ∈ Q.thickening r
      have hxC := mem_crossingClusterVertices.1 hx
      have hxU := U.crossingCluster_subset ω hxC
      have hr : 0 ≤ r := by
        have := Q.side_pos
        dsimp only [r]
        omega
      have hReach := reachable_partitionAnchor_of_mem_crossingCluster_local hd hP hxU (hU x hxU) hxC
      have hStart : x ∈ U.crossingCluster ω ∩ Q.thickening r :=
        ⟨hxC, Q.vertices_subset_thickening hr (mem_partitionCube hP x)⟩
      have hOld : JoinedWithin ω ↑(S ∩ crossingClusterVertices ω U) x (partitionAnchor ω x) := by
        apply (joinedWithin_of_reachable_openIn hReach hStart).mono
        intro y hy
        have hyC := mem_crossingClusterVertices.2 hy.1
        exact Finset.mem_coe.2 (Finset.mem_inter.2
          ⟨Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hyC).1, hy.2⟩, hyC⟩)
      refine joinedWithin_append hOld (old_joinedWithin_openBoundaryAnchor hd hP hU x hxU S ?_)
      intro y hy
      exact Finset.mem_filter.2
        ⟨Finset.mem_coe.1 (P.part_subset x (P.cluster_subset hx) hy), Q.vertices_subset_thickening hr hy⟩ }

/-- The one-point regions have bounded overlap with neighbouring cells
of comparable scales. -/
theorem openBoundaryLocalPartitionCoarseData_regionOverlap (hd : 0 < d) (hP : PartitionEvent ω)
    (U : TriadicCube d) (hU : PartitionResolved ω U) :
    (openBoundaryLocalPartitionCoarseData hd hP U hU).RegionOverlap (7 ^ d) (21 ^ d) 1 := by
  apply CoarseData.regionOverlap_of_near
  · intro x _ z hz
    have ht : z ∈ (partitionCube ω x).thickening (((partitionCube ω x).side + 9) / 10) :=
      (Finset.mem_filter.1 (Finset.mem_inter.1 hz).1).2
    have hNear : (partitionCube ω z).Near (partitionCube ω x) :=
      (partitionCube_near_of_mem_thickening_local hP ht).2.2
    exact hNear.symm
  · intro _ _ _ _ hn
    obtain ⟨a, ha, b, hb, hab⟩ := hn
    have h := partitionCube_scales_close hP hab
    rw [partitionCube_eq_of_mem hP ha, partitionCube_eq_of_mem hP hb] at h
    exact h.1

end Rigidity.Percolation
