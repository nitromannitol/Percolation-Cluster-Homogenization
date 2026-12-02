import PercolationClusterHomogenization.Proofs.Continuum.DonorBounds
import PercolationClusterHomogenization.Proofs.Continuum.DonorTestCube
import PercolationClusterHomogenization.Proofs.Continuum.NearTriadicCells

/-!
# One-hop paths to donor anchors

Anchor paths of neighboring donors remain in the one-hop partition-cell neighborhood.
-/

namespace Rigidity.Continuum

open LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.Dirichlet Rigidity.External
open scoped Classical

variable {d : ℕ} {ω : Configuration d} {m : ℕ}

/-- A cluster donor within one lattice step of a base point has an anchor path
contained in the cluster vertices of cells near the base cell. -/
theorem donorAnchorSupport_of_near (hd : 0 < d) (hP : PartitionEvent ω)
    (hU : PartitionResolved ω (⟨m, 0⟩ : TriadicCube d)) {x z : Vertex d}
    (hz : z ∈ crossingClusterVertices ω ⟨m, 0⟩) (hnear : ∀ i, |z i - x i| ≤ 1) :
    DonorAnchorSupport ω m x z := by
  let U : TriadicCube d := ⟨m, 0⟩
  let Q := partitionCube ω z
  have hzC : z ∈ U.crossingCluster ω := mem_crossingClusterVertices.1 hz
  have hzU : z ∈ U.vertices := U.crossingCluster_subset ω hzC
  have hscale : Q.scale ≤ U.scale := hU z hzU
  have hzQ : z ∈ Q.vertices := mem_partitionCube hP z
  have hQU : Q.vertices ⊆ U.vertices :=
    TriadicCube.vertices_subset_of_mem_of_scale_le hzQ hzU hscale
  have hUg := mem_goodCubes_of_partitionCube_le hP hzU hscale
  obtain ⟨rU, hrU⟩ := (U.wellConnectedIn_threeQuarter_iff ω).1 hUg.2.1.2
  have hanchorU := crossingCluster_partitionCube_subset hd hP hzU hscale
    (partitionAnchor_mem_crossingCluster hP z)
  have hza : (openIn ω U.vertices).Reachable z (partitionAnchor ω z) :=
    hrU.reachable_of_mem_crossingCluster hd hUg.2.1.1 hzC hanchorU
  have hQg := partitionCube_mem_goodCubes hP z
  have h3 : 3 ≤ Q.scale := three_le_scale_partitionCube hP z
  obtain ⟨rQ, hrQ⟩ := (Q.wellConnectedIn_threeQuarter_iff ω).1 hQg.2.1.2
  have hside := Q.side_pos
  have hsr := Q.side_eq_two_mul_radius_add_one
  have hρ : 1 ≤ (Q.side + 9) / 10 := by omega
  have hlowU : ∀ j, U.center j - U.radius ≤ Q.center j - Q.radius := fun j =>
    ((U.mem_vertices_iff_coord _).1 (hQU ((Q.mem_vertices_iff_coord
      (fun j => Q.center j - Q.radius)).2 fun j =>
        ⟨le_rfl, show Q.center j - Q.radius ≤ Q.center j + Q.radius by omega⟩)) j).1
  have hupU : ∀ j, Q.center j + Q.radius ≤ U.center j + U.radius := fun j =>
    ((U.mem_vertices_iff_coord _).1 (hQU ((Q.mem_vertices_iff_coord
      (fun j => Q.center j + Q.radius)).2 fun j =>
        ⟨show Q.center j - Q.radius ≤ Q.center j + Q.radius by omega, le_rfl⟩)) j).2
  obtain ⟨R, hR, hsize, hRsub, hRdist, hpath⟩ :=
    hrQ.exists_narrow_testCube_reachable_or h3 hzQ
      (fun i => U.center i - U.radius) (fun i => U.center i + U.radius)
      hlowU hupU hzU (fun y hy => (U.mem_vertices_iff_coord y).1 hy) hza
  have hRU : (↑R.vertices : Set (Vertex d)) ⊆ U.vertices := fun y hy =>
    (U.mem_vertices_iff_coord y).2 (hRsub y hy).1
  have hreg : (↑R.vertices : Set (Vertex d)) ∪ Q.vertices ⊆ U.vertices :=
    Set.union_subset hRU hQU
  have hpath' : (openIn ω (U.vertices ∩ ((↑R.vertices : Set (Vertex d)) ∪ Q.vertices))).Reachable
      z (partitionAnchor ω z) := by
    have hsub : (↑R.vertices : Set (Vertex d)) ∪ Q.vertices ⊆
        U.vertices ∩ ((↑R.vertices : Set (Vertex d)) ∪ Q.vertices) := fun y hy => ⟨hreg hy, hy⟩
    rcases hpath with hpath | hpath
    · exact reachable_openIn_mono hsub hpath
    · have hra : (openIn ω Q.vertices).Reachable rQ (partitionAnchor ω z) := by
        have h' := partitionAnchor_mem_crossingCluster hP z
        rw [hrQ.crossingCluster_eq hd (by omega)] at h'
        exact h'
      exact (reachable_openIn_mono hsub hpath).trans
        (reachable_openIn_mono (Set.subset_union_right.trans hsub) hra)
  have hcluster := TriadicCube.reachable_crossingCluster_inter hzC hpath'
  have hxthick : x ∈ Q.thickening ((Q.side + 9) / 10) := by
    intro i
    have hzcoord := (Q.mem_vertices_iff_coord z).1 hzQ i
    have hdist := abs_le.mp (hnear i)
    constructor <;> omega
  have hxs : Q.scale - 1 ≤ (partitionCube ω x).scale := by
    have h := (partitionCube_near_of_mem_thickening_local hP hxthick).1
    change Q.scale ≤ (partitionCube ω x).scale + 1 at h
    omega
  have hzx : Q.Near (partitionCube ω x) :=
    ⟨z, hzQ, x, mem_partitionCube hP x, hnear⟩
  have hregion : U.crossingCluster ω ∩ ((↑R.vertices : Set (Vertex d)) ∪ Q.vertices) ⊆
      ↑(donorNearCellVertices ω m x) := by
    intro y hy
    apply Finset.mem_coe.2
    apply Finset.mem_filter.2
    refine ⟨mem_crossingClusterVertices.2 hy.1, ?_⟩
    rcases hy.2 with hyR | hyQ
    · have hys : Q.scale - 1 ≤ (partitionCube ω y).scale := by
        have h := (partitionCube_near_of_mem_thickening_local hP (hRsub y hyR).2).1
        change Q.scale ≤ (partitionCube ω y).scale + 1 at h
        omega
      apply TriadicCube.near_of_abs_sub_le_pow hys hxs (mem_partitionCube hP y)
        (mem_partitionCube hP x)
      intro i
      have hyz := abs_lt.mp (hRdist y hyR i)
      have hzx' := abs_le.mp (hnear i)
      rw [abs_le]
      omega
    · rw [partitionCube_eq_of_mem hP hyQ]
      exact hzx
  have hzS : z ∈ donorNearCellVertices ω m x :=
    Finset.mem_filter.2 ⟨hz, hzx⟩
  exact joinedWithin_of_reachable_openIn (reachable_openIn_mono hregion hcluster) hzS

end Rigidity.Continuum
