import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuBoxLocalPaths
import PercolationClusterHomogenization.Proofs.Cluster.PartitionCoarseData

/-!
# Coarsening on a trimmed integer box

The crossings of the local cells generate a component inside the trim.
Its local anchors and paths provide coarse-graining data on the trim.
-/

namespace Rigidity.Percolation

open LatticeProb LatticeProb.Percolation Rigidity.External
open scoped Classical

variable {d : ℕ} {ω : Configuration d} {B : IntegerCube d} {n : ℕ}

/-- The component in the trim grown from the crossings of its local cells. -/
noncomputable def boxTrimmedLocalCluster (ω : Configuration d) (B : IntegerCube d) (n : ℕ) :
    Finset (Vertex d) :=
  (B.triadicTrim n).vertices.filter fun z =>
    ∃ a ∈ boxLocalCappedInteriorCrossing ω B n,
      (openIn ω (↑(B.triadicTrim n).vertices : Set (Vertex d))).Reachable a z

/-- The component grown in the trim lies in the component grown in the box. -/
theorem boxTrimmedLocalCluster_subset_boxLocalCrossingClusterVertices
    (hsize : 2 * 3 ^ n ≤ B.size) (hA : ω ∈ boxLocalCappedStrictEvent B n) :
    boxTrimmedLocalCluster ω B n ⊆ boxLocalCrossingClusterVertices ω B n := by
  intro x hx
  obtain ⟨hxD, a, ha, hax⟩ := Finset.mem_filter.1 hx
  rw [boxLocalCrossingClusterVertices, Finset.mem_filter]
  exact ⟨B.triadicTrim_vertices_subset n hsize hxD, hA, a, ha,
    reachable_openIn_mono (fun _ hz => B.triadicTrim_vertices_subset n hsize hz) hax⟩

private theorem boxLocalCappedAnchor_mem_boxTrimmedLocalCluster
    (hsize : 2 * 3 ^ n ≤ B.size) (hA : ω ∈ boxLocalCappedStrictEvent B n)
    (hcell : ∀ x ∈ (B.triadicTrim n).vertices,
      (localCappedPartitionCube ω ↑B.vertices n x).vertices ⊆ ↑(B.triadicTrim n).vertices)
    {x : Vertex d} (hx : x ∈ (B.triadicTrim n).vertices) :
    boxLocalCappedAnchor ω B n x ∈ boxTrimmedLocalCluster ω B n := by
  have ha := boxLocalCappedAnchor_mem_localCappedInteriorCrossing hsize hA hx
  have hgood := boxLocalCappedPartitionCube_mem_goodCubes hsize hA hx
  have haD := hcell x hx
    (TriadicCube.crossingCluster_subset _ _ (TriadicCube.anchor_mem_crossingCluster hgood.2.1))
  exact Finset.mem_filter.2 ⟨haD, _, ha, SimpleGraph.Reachable.refl _⟩

private theorem reachable_boxTrimmedLocalCluster_inter {D : Set (Vertex d)} {x y : Vertex d}
    (hx : x ∈ boxTrimmedLocalCluster ω B n)
    (hxy : (openIn ω ((↑(B.triadicTrim n).vertices : Set (Vertex d)) ∩ D)).Reachable x y) :
    (openIn ω ((↑(boxTrimmedLocalCluster ω B n) : Set (Vertex d)) ∩ D)).Reachable x y := by
  obtain ⟨W⟩ := hxy
  induction W with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hab W ih =>
    obtain ⟨_, r, hr, hra⟩ := Finset.mem_filter.1 hx
    have habD : (openIn ω (↑(B.triadicTrim n).vertices : Set (Vertex d))).Adj a b :=
      ⟨hab.1, hab.2.1.1, hab.2.2.1⟩
    have hb : b ∈ boxTrimmedLocalCluster ω B n :=
      Finset.mem_filter.2 ⟨hab.2.2.1, r, hr, hra.trans habD.reachable⟩
    exact (SimpleGraph.Adj.reachable
      (G := openIn ω ((↑(boxTrimmedLocalCluster ω B n) : Set (Vertex d)) ∩ D))
      ⟨hab.1, ⟨hx, hab.2.1.2⟩, ⟨hb, hab.2.2.2⟩⟩).trans (ih hb)

private theorem boxLocalCappedPartitionCube_eq_of_mem {x y : Vertex d}
    (hy : y ∈ (localCappedPartitionCube ω ↑B.vertices n x).vertices) :
    localCappedPartitionCube ω ↑B.vertices n y = localCappedPartitionCube ω ↑B.vertices n x :=
  TriadicCube.cappedCube_eq hy (TriadicCube.cappedCube_spec _ n x).2

/-- Coarse-graining data on the trim, with neighboring anchors joined in
the union of their local cells. -/
noncomputable def boxTrimmedLocalCoarseData (hd : 0 < d) (hsize : 2 * 3 ^ n ≤ B.size)
    (hA : ω ∈ boxLocalCappedStrictEvent B n)
    (hcell : ∀ x ∈ (B.triadicTrim n).vertices,
      (localCappedPartitionCube ω ↑B.vertices n x).vertices ⊆ ↑(B.triadicTrim n).vertices) :
    CoarseData d ω where
  domain := (B.triadicTrim n).vertices
  cluster := boxTrimmedLocalCluster ω B n
  cluster_subset := Finset.filter_subset _ _
  part := localCappedPartitionCube ω ↑B.vertices n
  mem_part x _ := mem_localCappedPartitionCube ω ↑B.vertices n x
  part_subset _ hx := hcell _ hx
  part_eq_of_mem _ _ _ hy := boxLocalCappedPartitionCube_eq_of_mem hy
  anchor := boxLocalCappedAnchor ω B n
  anchor_congr x y h := by simp only [boxLocalCappedAnchor, h]
  anchor_mem _ hx := boxLocalCappedAnchor_mem_boxTrimmedLocalCluster hsize hA hcell hx
  anchor_mem_part x hx := by
    have hgood := boxLocalCappedPartitionCube_mem_goodCubes hsize hA hx
    exact TriadicCube.crossingCluster_subset _ _
      (TriadicCube.anchor_mem_crossingCluster hgood.2.1)
  region := fun _ => boxTrimmedLocalCluster ω B n
  joinedWithin_region x hx := by
    obtain ⟨hxD, a, ha, hax⟩ := Finset.mem_filter.1 hx
    have hanchor := boxLocalCappedAnchor_mem_localCappedInteriorCrossing hsize hA hxD
    have hpath := hax.symm.trans
      (reachable_boxLocalCappedInteriorCrossing hd hsize hA hcell ha hanchor)
    have hpath' :
        (openIn ω ((↑(boxTrimmedLocalCluster ω B n) : Set (Vertex d)) ∩ Set.univ)).Reachable
          x (boxLocalCappedAnchor ω B n x) :=
      reachable_boxTrimmedLocalCluster_inter hx (by simpa only [Set.inter_univ] using hpath)
    rw [Finset.inter_self]
    exact joinedWithin_of_reachable_openIn (by simpa only [Set.inter_univ] using hpath') hx
  pairRegion x y := (B.triadicTrim n).vertices.filter fun z =>
    z ∈ (localCappedPartitionCube ω ↑B.vertices n x).vertices ∪
      (localCappedPartitionCube ω ↑B.vertices n y).vertices
  joinedWithin_pairRegion x hx y hy hxy _ := by
    let Q := localCappedPartitionCube ω ↑B.vertices n x
    let R := localCappedPartitionCube ω ↑B.vertices n y
    let D := (B.triadicTrim n).vertices
    have hQ := boxLocalCappedPartitionCube_mem_goodCubes hsize hA hx
    have hR := boxLocalCappedPartitionCube_mem_goodCubes hsize hA hy
    have haQ := TriadicCube.anchor_mem_crossingCluster hQ.2.1
    have haR := TriadicCube.anchor_mem_crossingCluster hR.2.1
    have hpath := reachable_boxLocalCrossings_of_adj hd hsize hA hx hy hxy haQ haR
    have hsub : Q.vertices ∪ R.vertices ⊆ (↑D : Set (Vertex d)) :=
      Set.union_subset (hcell x hx) (hcell y hy)
    have hpath' := reachable_openIn_mono (C := (↑D : Set (Vertex d)) ∩ (Q.vertices ∪ R.vertices))
      (fun _ hz => ⟨hsub hz, hz⟩) hpath
    have ha := boxLocalCappedAnchor_mem_boxTrimmedLocalCluster hsize hA hcell hx
    have hqa : Q.anchor ω ∈ Q.vertices := TriadicCube.crossingCluster_subset _ _ haQ
    have hjoin := joinedWithin_of_reachable_openIn (reachable_boxTrimmedLocalCluster_inter ha hpath')
      ⟨ha, Or.inl hqa⟩
    refine hjoin.mono ?_
    rintro z ⟨hzS, hzPair⟩
    exact Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨hsub hzPair, hzPair⟩, hzS⟩

end Rigidity.Percolation
