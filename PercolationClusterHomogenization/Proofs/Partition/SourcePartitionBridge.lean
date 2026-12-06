import PercolationClusterHomogenization.Proofs.Cluster.PartitionCoarseData
import PercolationClusterHomogenization.Proofs.Partition.SourcePartition

/-!
# The partition of Armstrong and Dario on resolved cubes

The good cubes of the library (`TriadicCube.goodCubes`) are good cubes of the paper
(`TriadicCube.sourceGoodCubes`), so, on the library's partition event, the cube `□_𝒫(x)` of the
paper's partition exists at every point (AD18.tex:661) and is contained in the library's partition
cube. On a triadic cube `U` of scale at least `2` containing the cube of the paper's partition of
each of its points, `cl_𝒫(U) = U`, the crossing cluster of `U` is unique, and the cluster `C_*(U)`
of AD18.tex:1140 is the crossing cluster of `U` (AD18.tex:1050, 1094–1099).
-/

namespace Rigidity.Percolation

open LatticeProb.Percolation Rigidity.External

variable {d : ℕ} {ω : Configuration d}

/-- Every good cube of the library is a good cube of the paper: the library adds that the cube and
its successors have scale at least `2`. -/
theorem TriadicCube.goodCubes_subset_sourceGoodCubes (ω : Configuration d) :
    TriadicCube.goodCubes ω ⊆ TriadicCube.sourceGoodCubes ω :=
  fun _ hQ => ⟨hQ.1, hQ.2.1.2, fun digits => (hQ.2.2 digits).2⟩

/-- On the library's partition event the cube `□_𝒫(x)` of the paper's partition exists at every
point (AD18.tex:661) and is contained in the library's partition cube. -/
theorem isSourceCellAt_sourcePartitionCube (hP : PartitionEvent ω) (x : Vertex d) :
    IsSourceCellAt ω x (sourcePartitionCube ω x) ∧
      (sourcePartitionCube ω x).scale ≤ (partitionCube ω x).scale := by
  classical
  have hmono : TriadicCube.stableGood (TriadicCube.goodCubes ω) ⊆
      TriadicCube.stableGood (TriadicCube.sourceGoodCubes ω) :=
    fun Q hQ R hR => TriadicCube.goodCubes_subset_sourceGoodCubes ω (hQ hR)
  obtain ⟨hxL, hLmax⟩ := partitionCube_spec hP x
  obtain ⟨Q, hxQ, hQ, hlargest⟩ := TriadicCube.exists_largest_stopping_of_mem_stableGood
    (hmono hLmax.1.1) hxL
  have hQscale : Q.scale ≠ 0 := by
    have h := (TriadicCube.stableGood_subset _ hQ.1).1
    omega
  have hQstop : IsSourceStoppingAt ω x Q := by
    refine ⟨hxQ, hQ.1, ?_⟩
    rcases hQ.2 with h | h
    · exact absurd h hQscale
    · exact h
  have hex : ∃ Q : TriadicCube d, IsSourceCellAt ω x Q :=
    ⟨Q, hQstop, fun R hR => hlargest R hR.1 ⟨hR.2.1, Or.inr hR.2.2⟩⟩
  have hcell : IsSourceCellAt ω x (sourcePartitionCube ω x) := by
    unfold sourcePartitionCube
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  refine ⟨hcell, ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  set S := sourcePartitionCube ω x with hS
  have hxS : x ∈ S.vertices := hcell.1.1
  have hLS : (partitionCube ω x).vertices ⊆ S.vertices :=
    TriadicCube.vertices_subset_of_mem_of_scale_le hxL hxS hlt.le
  have hSstable : S ∈ TriadicCube.stableGood (TriadicCube.goodCubes ω) := by
    rw [TriadicCube.eq_ancestor_of_mem hxL hxS hlt.le]
    exact TriadicCube.ancestor_mem_stableGood (partitionCube_mem_stableGood hP x) _
  obtain ⟨digits, hdigits⟩ := hcell.1.2.2
  have hSstop : S.IsStopping (TriadicCube.goodCubes ω) :=
    ⟨hSstable, Or.inr ⟨digits, fun h => hdigits (hmono h)⟩⟩
  exact absurd (hLmax.2 S hSstop hLS) (not_le.2 hlt)

/-- Open reachability inside a triadic cube from a point of its crossing cluster stays in the
crossing cluster. -/
theorem TriadicCube.mem_crossingCluster_of_reachable {Q : TriadicCube d} {x y : Vertex d}
    (hx : x ∈ Q.crossingCluster ω) (h : (openIn ω Q.vertices).Reachable x y) :
    y ∈ Q.crossingCluster ω := by
  obtain ⟨r, hr, hrx⟩ := hx
  exact ⟨r, hr, hrx.trans h⟩

/-- Open paths inside a triadic cube started in its crossing cluster are paths inside the crossing
cluster. -/
theorem TriadicCube.reachable_openIn_crossingCluster {Q : TriadicCube d} {x y : Vertex d}
    (hx : x ∈ Q.crossingCluster ω) (h : (openIn ω Q.vertices).Reachable x y) :
    (openIn ω (Q.crossingCluster ω)).Reachable x y := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hab w ih =>
    have hb : b ∈ Q.crossingCluster ω :=
      Q.mem_crossingCluster_of_reachable hx (SimpleGraph.Adj.reachable hab)
    exact (SimpleGraph.Adj.reachable (G := openIn ω (Q.crossingCluster ω))
      ⟨hab.1, hx, hb⟩).trans (ih hb)

/-- In dimension zero the crossing cluster of a cube is the cube. -/
theorem TriadicCube.crossingCluster_eq_vertices_of_eq_zero (hd : d = 0) (Q : TriadicCube d) :
    Q.crossingCluster ω = Q.vertices := by
  subst hd
  refine Set.Subset.antisymm (Q.crossingCluster_subset ω) fun y hy => ?_
  exact ⟨y, ⟨hy, fun i => i.elim0⟩, SimpleGraph.Reachable.refl _⟩

/-- **Resolved cubes.** Let `U` be a triadic cube of scale at least `2` containing the cube of the
paper's partition of each of its points. Then `cl_𝒫(U) = U`, the crossing cluster of `U` is unique
(nonempty, and any two of its points are joined by open edges inside it), and the paper's `C_*(U)`
is the crossing cluster of `U`. -/
theorem sourcePartition_resolved {U : TriadicCube d} (hU : 2 ≤ U.scale)
    (hcell : ∀ z ∈ U.vertices, IsSourceCellAt ω z (sourcePartitionCube ω z))
    (hres : ∀ z ∈ U.vertices, (sourcePartitionCube ω z).scale ≤ U.scale) :
    sourcePartitionClosure ω U.toIntegerCube.vertices = U.toIntegerCube.vertices ∧
      ((U.crossingCluster ω).Nonempty ∧ ∀ x ∈ U.crossingCluster ω, ∀ y ∈ U.crossingCluster ω,
        (openIn ω (U.crossingCluster ω)).Reachable x y) ∧
      sourceClusterVertices ω U.toIntegerCube.vertices = crossingClusterVertices ω U := by
  classical
  have hVU : ((U.toIntegerCube.vertices : Finset (Vertex d)) : Set (Vertex d)) = U.vertices := by
    ext y
    rw [Finset.mem_coe, U.mem_toIntegerCube_vertices]
  have hmemz : ∀ z ∈ U.vertices, z ∈ (sourcePartitionCube ω z).vertices :=
    fun z hz => (hcell z hz).1.1
  -- the closure is the cube
  have hclosure : sourcePartitionClosure ω U.toIntegerCube.vertices = U.toIntegerCube.vertices := by
    ext y
    unfold sourcePartitionClosure
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨z, hz, hy⟩
      rw [U.mem_toIntegerCube_vertices] at hz ⊢
      rw [(sourcePartitionCube ω z).mem_toIntegerCube_vertices] at hy
      exact TriadicCube.vertices_subset_of_mem_of_scale_le (hmemz z hz) hz (hres z hz) hy
    · intro hy
      refine ⟨y, hy, ?_⟩
      rw [(sourcePartitionCube ω y).mem_toIntegerCube_vertices]
      exact hmemz y ((U.mem_toIntegerCube_vertices y).1 hy)
  -- every cell is well-connected, so has a nonempty crossing cluster
  have hcellroot : ∀ z ∈ U.vertices, ((sourcePartitionCube ω z).crossingCluster ω).Nonempty := by
    intro z hz
    have hG := (TriadicCube.stableGood_subset _ (hcell z hz).1.2.1).2.1
    obtain ⟨root, hroot⟩ := ((sourcePartitionCube ω z).wellConnectedIn_threeQuarter_iff ω).1 hG
    exact ⟨root, hroot.mem_crossingCluster⟩
  obtain ⟨z0, hz0⟩ : ∃ z, z ∈ U.vertices := ⟨_, U.center_mem⟩
  -- the cube is well-connected, being an ancestor of a cell
  have hUG : U ∈ TriadicCube.stableGood (TriadicCube.sourceGoodCubes ω) := by
    rw [TriadicCube.eq_ancestor_of_mem (hmemz z0 hz0) hz0 (hres z0 hz0)]
    exact TriadicCube.ancestor_mem_stableGood (hcell z0 hz0).1.2.1 _
  obtain ⟨root, hroot⟩ := (U.wellConnectedIn_threeQuarter_iff ω).1
    (TriadicCube.stableGood_subset _ hUG).2.1
  -- the crossing cluster of a cell lies in that of the cube
  have hsub : ∀ z ∈ U.vertices,
      (sourcePartitionCube ω z).crossingCluster ω ⊆ U.crossingCluster ω := by
    intro z hz
    rcases Nat.eq_zero_or_pos d with hd | hd
    · rw [TriadicCube.crossingCluster_eq_vertices_of_eq_zero hd,
        TriadicCube.crossingCluster_eq_vertices_of_eq_zero hd]
      exact TriadicCube.vertices_subset_of_mem_of_scale_le (hmemz z hz) hz (hres z hz)
    · set c := sourcePartitionCube ω z with hc
      have hcG : c ∈ TriadicCube.stableGood (TriadicCube.sourceGoodCubes ω) :=
        (hcell z hz).1.2.1
      have hcpos : 0 < c.scale := (TriadicCube.stableGood_subset _ hcG).1
      have hclaim : ∀ m : ℕ, c.scale + m ≤ U.scale →
          c.crossingCluster ω ⊆ (c.ancestor m).crossingCluster ω := by
        intro m
        induction m with
        | zero => exact fun _ => subset_rfl
        | succ m ih =>
          intro hm
          refine (ih (by omega)).trans ?_
          have hA := TriadicCube.stableGood_subset _
            (TriadicCube.ancestor_mem_stableGood hcG (m + 1))
          rw [TriadicCube.ancestor_succ] at hA ⊢
          obtain ⟨r, hr⟩ := ((c.ancestor m).parent.wellConnectedIn_threeQuarter_iff ω).1 hA.2.1
          have hs : 2 ≤ (c.ancestor m).parent.scale := by
            have h1 : (c.ancestor m).parent.scale = (c.ancestor m).scale + 1 := rfl
            rw [h1, TriadicCube.scale_ancestor]
            omega
          have h := hr.crossingCluster_child_subset_crossingCluster hd hs
            (c.ancestor m).digit
          rwa [TriadicCube.parent_child] at h
      have h := hclaim (U.scale - c.scale) (by have h2 : c.scale ≤ U.scale := hres z hz; omega)
      rwa [← TriadicCube.eq_ancestor_of_mem (hmemz z hz) hz (hres z hz)] at h
  -- two points of the crossing cluster of the cube are joined inside the cube
  have hreach : ∀ x ∈ U.crossingCluster ω, ∀ y ∈ U.crossingCluster ω,
      (openIn ω U.vertices).Reachable x y := by
    intro x hx y hy
    rcases Nat.eq_zero_or_pos d with hd | hd
    · have hxy : x = y := by
        subst hd
        exact funext fun i => i.elim0
      subst hxy
      exact SimpleGraph.Reachable.refl _
    · exact hroot.reachable_of_mem_crossingCluster hd hU hx hy
  refine ⟨hclosure, ⟨⟨root, hroot.mem_crossingCluster⟩, fun x hx y hy =>
    U.reachable_openIn_crossingCluster hx (hreach x hx y hy)⟩, ?_⟩
  -- the carrier
  ext y
  rw [mem_crossingClusterVertices]
  unfold sourceClusterVertices
  rw [Finset.mem_filter, hclosure, hVU]
  constructor
  · rintro ⟨-, z, hz, x, hx, hxy⟩
    exact U.mem_crossingCluster_of_reachable (hsub z ((U.mem_toIntegerCube_vertices z).1 hz) hx) hxy
  · intro hy
    have hyU := U.crossingCluster_subset ω hy
    obtain ⟨x, hx⟩ := hcellroot y hyU
    exact ⟨(U.mem_toIntegerCube_vertices y).2 hyU, y, (U.mem_toIntegerCube_vertices y).2 hyU, x, hx,
      hreach x (hsub y hyU hx) y hy⟩

end Rigidity.Percolation
