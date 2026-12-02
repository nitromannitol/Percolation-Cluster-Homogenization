import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuCollarGeometry
import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuLocalCells
import PercolationClusterHomogenization.Proofs.Cluster.GeneralInnerCells
import PercolationClusterHomogenization.Proofs.Partition.IntegerCubeLatticeConnected
import PercolationClusterHomogenization.Proofs.Percolation.GeneralDim.CubeEnergy

/-!
# The localized crossing cluster

The cluster is grown within the original cube from the crossings of
local capped cells meeting the trimmed interior. On the strict cap
event with agreement of the two partitions throughout the interior,
it is exactly the global crossing cluster.
-/

namespace Rigidity.Percolation

open LatticeProb LatticeProb.Percolation Rigidity.External

variable {d : ℕ} {ω : Configuration d} {U : TriadicCube d} {n : ℕ}

/-- The set of crossings from which the local component is grown. -/
def localCappedInteriorCrossing (ω : Configuration d) (U : TriadicCube d) (n : ℕ) :
    Set (Vertex d) :=
  {a | ∃ x ∈ (innerCube U n).vertices,
    a ∈ (localCappedPartitionCube ω U.vertices n x).crossingCluster ω}

/-- Vertices of the cube reachable from an interior crossing on the strict
local cap event. If the event fails, the local cluster is empty. -/
noncomputable def localCrossingClusterVertices (ω : Configuration d) (U : TriadicCube d)
    (n : ℕ) : Finset (Vertex d) := by
  classical
  exact U.toIntegerCube.vertices.filter fun z =>
    ω ∈ localCappedStrictEvent U n ∧
      ∃ a ∈ localCappedInteriorCrossing ω U n, (openIn ω U.vertices).Reachable a z

/-- When global cells are strictly below the cap and coincide with the
local cells in the trim, growing from the local crossings gives the
global crossing cluster. -/
theorem localCrossingClusterVertices_eq_crossingClusterVertices
    (hd : 0 < d) (hP : PartitionEvent ω) (hn : n < U.scale)
    (hsmall : ∀ x ∈ U.vertices, (partitionCube ω x).scale < n)
    (hagree : ∀ x ∈ U.boundaryInterior n,
      localCappedPartitionCube ω U.vertices n x = partitionCube ω x) :
    localCrossingClusterVertices ω U n = crossingClusterVertices ω U := by
  classical
  have hA := mem_localCappedStrictEvent_of_partitionCube_scale_lt hP U n hsmall
  have hres : PartitionResolved ω U := fun x hx =>
    (hsmall x hx).le.trans hn.le
  have hrootGeom : U.center ∈ U.boundaryInterior n := by
    rw [U.boundaryInterior_eq_interiorVertices]
    refine ⟨U.center_mem, ?_⟩
    intro i
    simp only [sub_self, abs_zero, mul_zero, zero_add]
    have h : 2 * (3 : ℕ) ^ n ≤ 3 ^ U.scale := Rigidity.Proofs.Cluster.two_mul_three_pow_le hn
    change 2 * (3 : ℤ) ^ n ≤ (3 : ℤ) ^ U.scale
    exact_mod_cast h
  have haCell : partitionAnchor ω U.center ∈ localCappedInteriorCrossing ω U n := by
    refine ⟨U.center, (mem_innerCube_vertices_iff_mem_boundaryInterior hn _).2 hrootGeom, ?_⟩
    rw [hagree _ hrootGeom]
    exact partitionAnchor_mem_crossingCluster hP _
  have haU : partitionAnchor ω U.center ∈ U.crossingCluster ω :=
    partitionAnchor_mem_crossingCluster_of_resolved hd hP hres U.center_mem
  have hgood := mem_goodCubes_of_partitionCube_le hP U.center_mem (hres _ U.center_mem)
  obtain ⟨root, hroot⟩ := (U.wellConnectedIn_threeQuarter_iff ω).1 hgood.2.1.2
  ext z
  rw [localCrossingClusterVertices, Finset.mem_filter, mem_crossingClusterVertices]
  constructor
  · rintro ⟨_, _, a, ⟨x, hx, ha⟩, haz⟩
    have hxI := (mem_innerCube_vertices_iff_mem_boundaryInterior hn x).1 hx
    rw [hagree x hxI] at ha
    obtain ⟨r, hr, hra⟩ := crossingCluster_partitionCube_subset hd hP hxI.1 (hres _ hxI.1) ha
    exact ⟨r, hr, hra.trans haz⟩
  · intro hz
    refine ⟨(U.mem_toIntegerCube_vertices z).2 (U.crossingCluster_subset ω hz), hA,
      partitionAnchor ω U.center, haCell, ?_⟩
    exact hroot.reachable_of_mem_crossingCluster hd hgood.2.1.1 haU hz

/-- A capped cell meeting the trim lies entirely in the trim, since the
trim is tiled by cubes at the cap scale. -/
theorem localCappedPartitionCube_vertices_subset_innerCube
    (hn : n < U.scale) {x : Vertex d} (hx : x ∈ (innerCube U n).vertices) :
    (localCappedPartitionCube ω U.vertices n x).vertices ⊆
      (↑(innerCube U n).vertices : Set (Vertex d)) := by
  obtain ⟨T, ⟨hT, hxT⟩, -⟩ := TriadicCube.existsUnique_mem d n x
  refine (TriadicCube.vertices_subset_of_mem_of_scale_le
    (mem_localCappedPartitionCube ω U.vertices n x) hxT ?_).trans
      (TriadicCube.subset_innerCube hn hT hxT hx)
  rw [hT]
  exact localCappedPartitionCube_scale_le ω U.vertices n x

/-- On the strict cap event all crossings used to grow the local
cluster are connected by paths inside the trimmed cube. -/
theorem reachable_localCappedInteriorCrossing (hd : 0 < d) (hn : n < U.scale)
    (hA : ω ∈ localCappedStrictEvent U n) {a b : Vertex d}
    (ha : a ∈ localCappedInteriorCrossing ω U n) (hb : b ∈ localCappedInteriorCrossing ω U n) :
    (openIn ω (↑(innerCube U n).vertices : Set (Vertex d))).Reachable a b := by
  let D := innerCube U n
  let Q := localCappedPartitionCube ω U.vertices n
  let anchor (x : Vertex d) := (Q x).anchor ω
  have hI (x : Vertex d) (hx : x ∈ D.vertices) : x ∈ U.boundaryInterior n :=
    (mem_innerCube_vertices_iff_mem_boundaryInterior hn x).1 hx
  have hscale (x : Vertex d) (hx : x ∈ D.vertices) : (Q x).scale < n :=
    hA x (hI x hx).1
  have hgood (x : Vertex d) (hx : x ∈ D.vertices) : Q x ∈ TriadicCube.goodCubes ω :=
    localCappedPartitionCube_mem_goodCubes_of_mem_boundaryInterior (hI x hx) (hscale x hx)
  have hQ (x : Vertex d) (hx : x ∈ D.vertices) :
      (Q x).vertices ⊆ (↑D.vertices : Set (Vertex d)) :=
    localCappedPartitionCube_vertices_subset_innerCube hn hx
  have hanchor (x : Vertex d) (hx : x ∈ D.vertices) : anchor x ∈ (Q x).crossingCluster ω :=
    TriadicCube.anchor_mem_crossingCluster (hgood x hx).2.1
  have hstep {x y : Vertex d} (hx : x ∈ D.vertices) (hy : y ∈ D.vertices)
      (hxy : (nearestNeighborGraph d).Adj x y) :
      (openIn ω (↑D.vertices : Set (Vertex d))).Reachable (anchor x) (anchor y) :=
    reachable_openIn_mono (Set.union_subset (hQ x hx) (hQ y hy))
      (reachable_localCappedCrossings_of_adj hd (hI x hx) (hI y hy) hxy
        (hscale x hx) (hscale y hy) (hanchor x hx) (hanchor y hy))
  have hwalk {x y : Vertex d} (W : (nearestNeighborGraph d).Walk x y) :
      (∀ w ∈ W.support, w ∈ D.vertices) →
      (openIn ω (↑D.vertices : Set (Vertex d))).Reachable (anchor x) (anchor y) := by
    induction W with
    | nil => exact fun _ => SimpleGraph.Reachable.refl _
    | @cons x y z h W ih =>
      intro hsupport
      rw [SimpleGraph.Walk.support_cons] at hsupport
      have hx := hsupport x (List.mem_cons_self ..)
      have hrest : ∀ w ∈ W.support, w ∈ D.vertices :=
        fun w hw => hsupport w (List.mem_cons_of_mem _ hw)
      have hy := hrest y W.start_mem_support
      exact (hstep hx hy h).trans (ih hrest)
  have hdecode (x : Vertex d) (hx : x ∈ D.vertices) {z : Vertex d}
      (hz : z ∈ (Q x).crossingCluster ω) :
      (openIn ω (↑D.vertices : Set (Vertex d))).Reachable (anchor x) z := by
    have hg := hgood x hx
    obtain ⟨root, hroot⟩ := ((Q x).wellConnectedIn_threeQuarter_iff ω).1 hg.2.1.2
    exact reachable_openIn_mono (hQ x hx)
      (hroot.reachable_of_mem_crossingCluster hd hg.2.1.1 (hanchor x hx) hz)
  obtain ⟨x, hx, hax⟩ := ha
  obtain ⟨y, hy, hby⟩ := hb
  obtain ⟨W, hW⟩ := D.latticeConnected x hx y hy
  exact (hdecode x hx hax).symm.trans ((hwalk W hW).trans (hdecode y hy hby))

/-- The local cluster contains each crossing used to grow it. -/
theorem mem_localCrossingClusterVertices_of_mem_localCappedInteriorCrossing
    (hn : n < U.scale) (hA : ω ∈ localCappedStrictEvent U n) {a : Vertex d}
    (ha : a ∈ localCappedInteriorCrossing ω U n) :
    a ∈ localCrossingClusterVertices ω U n := by
  classical
  obtain ⟨x, hx, haQ⟩ := ha
  have haD : a ∈ (innerCube U n).vertices :=
    localCappedPartitionCube_vertices_subset_innerCube hn hx
      (TriadicCube.crossingCluster_subset _ _ haQ)
  rw [localCrossingClusterVertices, Finset.mem_filter]
  exact ⟨innerCube_subset hn haD, hA, a, ⟨x, hx, haQ⟩, SimpleGraph.Reachable.refl _⟩

/-- Paths started in the local cluster and staying inside the cube stay in
the local cluster. An additional path restriction is preserved. -/
theorem reachable_localCrossingClusterVertices_inter {D : Set (Vertex d)} {a b : Vertex d}
    (ha : a ∈ localCrossingClusterVertices ω U n)
    (hab : (openIn ω (U.vertices ∩ D)).Reachable a b) :
    (openIn ω ((↑(localCrossingClusterVertices ω U n) : Set (Vertex d)) ∩ D)).Reachable a b := by
  classical
  obtain ⟨W⟩ := hab
  induction W with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z h W ih =>
    have hy : y ∈ localCrossingClusterVertices ω U n := by
      rw [localCrossingClusterVertices, Finset.mem_filter] at ha ⊢
      obtain ⟨_, hA, r, hr, hrx⟩ := ha
      have hxy : (openIn ω U.vertices).Adj x y := ⟨h.1, h.2.1.1, h.2.2.1⟩
      exact ⟨(U.mem_toIntegerCube_vertices _).2 h.2.2.1, hA, r, hr,
        hrx.trans hxy.reachable⟩
    exact (SimpleGraph.Adj.reachable
      (G := openIn ω ((↑(localCrossingClusterVertices ω U n) : Set (Vertex d)) ∩ D))
      ⟨h.1, ⟨ha, h.2.1.2⟩, ⟨hy, h.2.2.2⟩⟩).trans (ih hy)

end Rigidity.Percolation
