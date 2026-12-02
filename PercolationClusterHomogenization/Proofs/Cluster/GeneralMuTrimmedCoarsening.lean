import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuTrimmedOptimizer
import PercolationClusterHomogenization.Proofs.Percolation.GeneralDim.CubeMuUpperBound

/-!
# Coarsening on the trimmed local cluster

The crossings used to grow the local cluster also generate a component
within the trim. The coarsened gradients use only paths in this smaller
component, for which the usual overlap bound holds.
-/

namespace Rigidity.Percolation

open LatticeProb LatticeProb.Percolation Rigidity.External
open scoped Classical

variable {d : ℕ} {ω : Configuration d} {U : TriadicCube d} {n : ℕ}

/-- The component in the trim grown from the crossings of its cells. -/
noncomputable def trimmedLocalCluster (ω : Configuration d) (U : TriadicCube d) (n : ℕ) :
    Finset (Vertex d) :=
  (innerCube U n).vertices.filter fun z =>
    ∃ a ∈ localCappedInteriorCrossing ω U n,
      (openIn ω (↑(innerCube U n).vertices : Set (Vertex d))).Reachable a z

private theorem innerCube_vertices_subset_triadic (hn : n < U.scale) :
    (↑(innerCube U n).vertices : Set (Vertex d)) ⊆ U.vertices :=
  fun x hx => (U.mem_toIntegerCube_vertices x).1 (innerCube_subset hn hx)

/-- Every point in the component grown in the trim is in the component
grown in the full cube. -/
theorem trimmedLocalCluster_subset_localCrossingClusterVertices (hn : n < U.scale)
    (hA : ω ∈ localCappedStrictEvent U n) :
    trimmedLocalCluster ω U n ⊆ localCrossingClusterVertices ω U n := by
  intro x hx
  obtain ⟨hxD, a, ha, hax⟩ := Finset.mem_filter.1 hx
  rw [localCrossingClusterVertices, Finset.mem_filter]
  exact ⟨innerCube_subset hn hxD, hA, a, ha,
    reachable_openIn_mono (innerCube_vertices_subset_triadic hn) hax⟩

private theorem localAnchor_mem_trimmedLocalCluster (hn : n < U.scale)
    (hA : ω ∈ localCappedStrictEvent U n) {x : Vertex d}
    (hx : x ∈ (innerCube U n).vertices) :
    localCappedAnchor ω U n x ∈ trimmedLocalCluster ω U n := by
  have ha := localCappedAnchor_mem_localCappedInteriorCrossing hn hA hx
  have hxI := (mem_innerCube_vertices_iff_mem_boundaryInterior hn x).1 hx
  have hgood := localCappedPartitionCube_mem_goodCubes_of_mem_boundaryInterior hxI (hA x hxI.1)
  have haD := localCappedPartitionCube_vertices_subset_innerCube hn hx
    (TriadicCube.crossingCluster_subset _ _ (TriadicCube.anchor_mem_crossingCluster hgood.2.1))
  exact Finset.mem_filter.2 ⟨haD, _, ha, SimpleGraph.Reachable.refl _⟩

private theorem reachable_trimmedLocalCluster_inter {B : Set (Vertex d)} {x y : Vertex d}
    (hx : x ∈ trimmedLocalCluster ω U n)
    (hxy : (openIn ω ((↑(innerCube U n).vertices : Set (Vertex d)) ∩ B)).Reachable x y) :
    (openIn ω ((↑(trimmedLocalCluster ω U n) : Set (Vertex d)) ∩ B)).Reachable x y := by
  obtain ⟨W⟩ := hxy
  induction W with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hab W ih =>
    obtain ⟨_, r, hr, hra⟩ := Finset.mem_filter.1 hx
    have habD : (openIn ω (↑(innerCube U n).vertices : Set (Vertex d))).Adj a b :=
      ⟨hab.1, hab.2.1.1, hab.2.2.1⟩
    have hb : b ∈ trimmedLocalCluster ω U n :=
      Finset.mem_filter.2 ⟨hab.2.2.1, r, hr, hra.trans habD.reachable⟩
    exact (SimpleGraph.Adj.reachable
      (G := openIn ω ((↑(trimmedLocalCluster ω U n) : Set (Vertex d)) ∩ B))
      ⟨hab.1, ⟨hx, hab.2.1.2⟩, ⟨hb, hab.2.2.2⟩⟩).trans (ih hb)

private theorem localCappedPartitionCube_eq_of_mem {x y : Vertex d}
    (hy : y ∈ (localCappedPartitionCube ω U.vertices n x).vertices) :
    localCappedPartitionCube ω U.vertices n y = localCappedPartitionCube ω U.vertices n x :=
  TriadicCube.cappedCube_eq hy (TriadicCube.cappedCube_spec _ n x).2

private theorem localCappedPartitionCube_scales_close {x y : Vertex d}
    (hxy : ∀ i, |x i - y i| ≤ 1) :
    (localCappedPartitionCube ω U.vertices n x).scale ≤
      (localCappedPartitionCube ω U.vertices n y).scale + 1 ∧
    (localCappedPartitionCube ω U.vertices n y).scale ≤
      (localCappedPartitionCube ω U.vertices n x).scale + 1 :=
  let hX := TriadicCube.cappedCube_spec
    (TriadicCube.localGoodCentered (TriadicCube.goodCubes ω) U.vertices) n x
  let hY := TriadicCube.cappedCube_spec
    (TriadicCube.localGoodCentered (TriadicCube.goodCubes ω) U.vertices) n y
  hX.2.1.scales_close_of_near hY.2.1 hX.1 hY.1 hxy

/-- Coarsening data on the trim with the paths between the local anchors
inside the union of their two cells. -/
noncomputable def trimmedLocalCoarseData (hd : 0 < d) (hn : n < U.scale)
    (hA : ω ∈ localCappedStrictEvent U n) : CoarseData d ω where
  domain := (innerCube U n).vertices
  cluster := trimmedLocalCluster ω U n
  cluster_subset := Finset.filter_subset _ _
  part := localCappedPartitionCube ω U.vertices n
  mem_part x _ := mem_localCappedPartitionCube ω U.vertices n x
  part_subset _ hx := localCappedPartitionCube_vertices_subset_innerCube hn hx
  part_eq_of_mem _ _ _ hy := localCappedPartitionCube_eq_of_mem hy
  anchor := localCappedAnchor ω U n
  anchor_congr x y h := by simp only [localCappedAnchor, h]
  anchor_mem _ hx := localAnchor_mem_trimmedLocalCluster hn hA hx
  anchor_mem_part x hx := by
    have hxI := (mem_innerCube_vertices_iff_mem_boundaryInterior hn x).1 hx
    have hgood := localCappedPartitionCube_mem_goodCubes_of_mem_boundaryInterior hxI (hA x hxI.1)
    exact TriadicCube.crossingCluster_subset _ _
      (TriadicCube.anchor_mem_crossingCluster hgood.2.1)
  region := fun _ => trimmedLocalCluster ω U n
  joinedWithin_region x hx := by
    obtain ⟨hxD, a, ha, hax⟩ := Finset.mem_filter.1 hx
    have hanchor := localCappedAnchor_mem_localCappedInteriorCrossing hn hA hxD
    have hpath := hax.symm.trans (reachable_localCappedInteriorCrossing hd hn hA ha hanchor)
    have hpath' :
        (openIn ω ((↑(trimmedLocalCluster ω U n) : Set (Vertex d)) ∩ Set.univ)).Reachable
          x (localCappedAnchor ω U n x) :=
      reachable_trimmedLocalCluster_inter hx (by simpa only [Set.inter_univ] using hpath)
    rw [Finset.inter_self]
    exact joinedWithin_of_reachable_openIn (by simpa only [Set.inter_univ] using hpath') hx
  pairRegion x y := (innerCube U n).vertices.filter fun z =>
    z ∈ (localCappedPartitionCube ω U.vertices n x).vertices ∪
      (localCappedPartitionCube ω U.vertices n y).vertices
  joinedWithin_pairRegion x hx y hy hxy _ := by
    let Q := localCappedPartitionCube ω U.vertices n x
    let R := localCappedPartitionCube ω U.vertices n y
    let D := (innerCube U n).vertices
    have hxI := (mem_innerCube_vertices_iff_mem_boundaryInterior hn x).1 hx
    have hyI := (mem_innerCube_vertices_iff_mem_boundaryInterior hn y).1 hy
    have hQ := localCappedPartitionCube_mem_goodCubes_of_mem_boundaryInterior hxI (hA x hxI.1)
    have hR := localCappedPartitionCube_mem_goodCubes_of_mem_boundaryInterior hyI (hA y hyI.1)
    have haQ := TriadicCube.anchor_mem_crossingCluster hQ.2.1
    have haR := TriadicCube.anchor_mem_crossingCluster hR.2.1
    have hpath := reachable_localCappedCrossings_of_adj hd hxI hyI hxy
      (hA x hxI.1) (hA y hyI.1) haQ haR
    have hsub : Q.vertices ∪ R.vertices ⊆ (↑D : Set (Vertex d)) := Set.union_subset
      (localCappedPartitionCube_vertices_subset_innerCube hn hx)
      (localCappedPartitionCube_vertices_subset_innerCube hn hy)
    have hpath' := reachable_openIn_mono (C := (↑D : Set (Vertex d)) ∩ (Q.vertices ∪ R.vertices))
      (fun _ hz => ⟨hsub hz, hz⟩) hpath
    have ha := localAnchor_mem_trimmedLocalCluster hn hA hx
    have hqa : Q.anchor ω ∈ Q.vertices := TriadicCube.crossingCluster_subset _ _ haQ
    have hjoin := joinedWithin_of_reachable_openIn (reachable_trimmedLocalCluster_inter ha hpath')
      ⟨ha, Or.inl hqa⟩
    refine hjoin.mono ?_
    rintro z ⟨hzS, hzPair⟩
    exact Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨hsub hzPair, hzPair⟩, hzS⟩

theorem trimmedLocalCoarseData_pairOverlap (hd : 0 < d) (hn : n < U.scale)
    (hA : ω ∈ localCappedStrictEvent U n) :
    (trimmedLocalCoarseData hd hn hA).PairOverlap (1 + 3 ^ d) (21 ^ d) 1 :=
  (trimmedLocalCoarseData hd hn hA).pairOverlap_of_mem
    (fun _ _ _ hz => (Finset.mem_filter.1 (Finset.mem_inter.1 hz).1).2)
    (fun x _ y _ hnear => by
      obtain ⟨a, ha, b, hb, hab⟩ := hnear
      have h := localCappedPartitionCube_scales_close (ω := ω) (U := U) (n := n) hab
      rw [localCappedPartitionCube_eq_of_mem ha, localCappedPartitionCube_eq_of_mem hb] at h
      exact h.1)

/-- The weighted coarsening estimate on the trim uses the sizes of the
local cells. -/
theorem sum_gradNormIn_localCappedAnchor_rpow_le (hd : 0 < d) (hn : n < U.scale)
    (hA : ω ∈ localCappedStrictEvent U n) (w : Vertex d → ℝ) {s : ℝ} (hs : 1 ≤ s) :
    ∑ x ∈ (innerCube U n).vertices, gradNormIn (nearestNeighborGraph d) (innerCube U n).vertices
        (fun x => w (localCappedAnchor ω U n x)) x ^ s ≤
      coarseGradConstant d ^ s * ∑ z ∈ trimmedLocalCluster ω U n,
        ((3 : ℝ) ^ (localCappedPartitionCube ω U.vertices n z).scale) ^ (s * d - 1) *
          gradNormIn (openGraph ω) (trimmedLocalCluster ω U n) w z ^ s :=
  (trimmedLocalCoarseData hd hn hA).sum_gradNormIn_coarsen_rpow_le
    (trimmedLocalCoarseData_pairOverlap hd hn hA) (Nat.le_add_right 1 _)
    (Nat.one_le_pow _ _ (by norm_num)) (by omega) w hs

end Rigidity.Percolation
