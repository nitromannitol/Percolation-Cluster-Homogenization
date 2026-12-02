import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuBoxLocalCluster

/-!
# Paths between local crossings of a trimmed box

The anchors meeting the trim are connected within it. The component
grown inside the full box contains each such anchor and all paths in
the box starting in that component.
-/

namespace Rigidity.Percolation

open LatticeProb.Percolation Rigidity.External
open scoped Classical

variable {d : ℕ} {ω : Configuration d} {B : IntegerCube d} {m n : ℕ}

/-- Anchor of the local capped cell at a vertex. -/
noncomputable def boxLocalCappedAnchor (ω : Configuration d) (B : IntegerCube d) (n : ℕ)
    (x : Vertex d) : Vertex d :=
  (localCappedPartitionCube ω ↑B.vertices n x).anchor ω

theorem boxLocalCappedPartitionCube_vertices_subset_triadicTrim (hn : n < m)
    {z : Vertex d} (hz : ∀ i, (3 : ℤ) ^ n ∣ z i)
    {x : Vertex d} (hx : x ∈ ((translatedCube m z).triadicTrim n).vertices) :
    (localCappedPartitionCube ω ↑(translatedCube m z).vertices n x).vertices ⊆
      ↑((translatedCube m z).triadicTrim n).vertices :=
  TriadicCube.vertices_subset_triadicTrim_shift hn hz
    (localCappedPartitionCube_scale_le _ _ _ _)
    (mem_localCappedPartitionCube _ _ _ _) hx

/-- The local anchor in the trim belongs to a crossing used to grow the
local component. -/
theorem boxLocalCappedAnchor_mem_localCappedInteriorCrossing
    (hsize : 2 * 3 ^ n ≤ B.size) (hA : ω ∈ boxLocalCappedStrictEvent B n)
    {x : Vertex d} (hx : x ∈ (B.triadicTrim n).vertices) :
    boxLocalCappedAnchor ω B n x ∈ boxLocalCappedInteriorCrossing ω B n :=
  ⟨x, hx, TriadicCube.anchor_mem_crossingCluster
    (boxLocalCappedPartitionCube_mem_goodCubes hsize hA hx).2.1⟩

/-- The crossings of the local cells in the trim are connected through
the trim whenever those cells are contained in it. -/
theorem reachable_boxLocalCappedInteriorCrossing (hd : 0 < d) (hsize : 2 * 3 ^ n ≤ B.size)
    (hA : ω ∈ boxLocalCappedStrictEvent B n)
    (hcell : ∀ x ∈ (B.triadicTrim n).vertices,
      (localCappedPartitionCube ω ↑B.vertices n x).vertices ⊆ ↑(B.triadicTrim n).vertices)
    {a b : Vertex d} (ha : a ∈ boxLocalCappedInteriorCrossing ω B n)
    (hb : b ∈ boxLocalCappedInteriorCrossing ω B n) :
    (openIn ω (↑(B.triadicTrim n).vertices : Set (Vertex d))).Reachable a b := by
  let D := B.triadicTrim n
  let Q := localCappedPartitionCube ω ↑B.vertices n
  let anchor := boxLocalCappedAnchor ω B n
  have hgood (x : Vertex d) (hx : x ∈ D.vertices) : Q x ∈ TriadicCube.goodCubes ω :=
    boxLocalCappedPartitionCube_mem_goodCubes hsize hA hx
  have hanchor (x : Vertex d) (hx : x ∈ D.vertices) : anchor x ∈ (Q x).crossingCluster ω :=
    TriadicCube.anchor_mem_crossingCluster (hgood x hx).2.1
  have hstep {x y : Vertex d} (hx : x ∈ D.vertices) (hy : y ∈ D.vertices)
      (hxy : (nearestNeighborGraph d).Adj x y) :
      (openIn ω (↑D.vertices : Set (Vertex d))).Reachable (anchor x) (anchor y) :=
    reachable_openIn_mono (Set.union_subset (hcell x hx) (hcell y hy))
      (reachable_boxLocalCrossings_of_adj hd hsize hA hx hy hxy (hanchor x hx) (hanchor y hy))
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
      exact (hstep hx (hrest y W.start_mem_support) h).trans (ih hrest)
  have hpath (x : Vertex d) (hx : x ∈ D.vertices) {y : Vertex d}
      (hy : y ∈ (Q x).crossingCluster ω) :
      (openIn ω (↑D.vertices : Set (Vertex d))).Reachable (anchor x) y := by
    have hg := hgood x hx
    obtain ⟨root, hroot⟩ := ((Q x).wellConnectedIn_threeQuarter_iff ω).1 hg.2.1.2
    exact reachable_openIn_mono (hcell x hx)
      (hroot.reachable_of_mem_crossingCluster hd hg.2.1.1 (hanchor x hx) hy)
  obtain ⟨x, hx, hax⟩ := ha
  obtain ⟨y, hy, hby⟩ := hb
  obtain ⟨W, hW⟩ := D.latticeConnected x hx y hy
  exact (hpath x hx hax).symm.trans ((hwalk W hW).trans (hpath y hy hby))

/-- Each crossing for the local component lies in that component. -/
theorem mem_boxLocalCrossingClusterVertices_of_mem_crossing (hsize : 2 * 3 ^ n ≤ B.size)
    (hA : ω ∈ boxLocalCappedStrictEvent B n)
    (hcell : ∀ x ∈ (B.triadicTrim n).vertices,
      (localCappedPartitionCube ω ↑B.vertices n x).vertices ⊆ ↑(B.triadicTrim n).vertices)
    {a : Vertex d} (ha : a ∈ boxLocalCappedInteriorCrossing ω B n) :
    a ∈ boxLocalCrossingClusterVertices ω B n := by
  obtain ⟨x, hx, haQ⟩ := ha
  have haD : a ∈ (B.triadicTrim n).vertices :=
    hcell x hx (TriadicCube.crossingCluster_subset _ _ haQ)
  rw [boxLocalCrossingClusterVertices, Finset.mem_filter]
  exact ⟨B.triadicTrim_vertices_subset n hsize haD, hA, a, ⟨x, hx, haQ⟩, SimpleGraph.Reachable.refl _⟩

/-- Paths in the box started in the local component stay in the component
and preserve an additional restriction to `D`. -/
theorem reachable_boxLocalCrossingClusterVertices_inter {D : Set (Vertex d)} {a b : Vertex d}
    (ha : a ∈ boxLocalCrossingClusterVertices ω B n)
    (hab : (openIn ω ((↑B.vertices : Set (Vertex d)) ∩ D)).Reachable a b) :
    (openIn ω ((↑(boxLocalCrossingClusterVertices ω B n) : Set (Vertex d)) ∩ D)).Reachable a b := by
  obtain ⟨W⟩ := hab
  induction W with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z h W ih =>
    have hy : y ∈ boxLocalCrossingClusterVertices ω B n := by
      rw [boxLocalCrossingClusterVertices, Finset.mem_filter] at ha ⊢
      obtain ⟨_, hA, r, hr, hrx⟩ := ha
      have hxy : (openIn ω (↑B.vertices : Set (Vertex d))).Adj x y := ⟨h.1, h.2.1.1, h.2.2.1⟩
      exact ⟨h.2.2.1, hA, r, hr, hrx.trans hxy.reachable⟩
    exact (SimpleGraph.Adj.reachable
      (G := openIn ω ((↑(boxLocalCrossingClusterVertices ω B n) : Set (Vertex d)) ∩ D))
      ⟨h.1, ⟨ha, h.2.1.2⟩, ⟨hy, h.2.2.2⟩⟩).trans (ih hy)

end Rigidity.Percolation
