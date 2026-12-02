import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuBoxLocalCells
import PercolationClusterHomogenization.Proofs.Partition.IntegerCubeLatticeConnected
import PercolationClusterHomogenization.Proofs.Partition.PartitionClosureCluster

/-!
# The local cluster of a translated cube

The local cluster is grown inside the original box from the crossings
of local cells meeting its trim. Under partition agreement the
global closure is the original box, and the two clusters coincide.
-/

namespace Rigidity.Percolation

open LatticeProb LatticeProb.Percolation Rigidity.External
open scoped Classical

variable {d : ℕ} {ω : Configuration d} {m n : ℕ}

/-- The literal integer-cube translate of the centered triadic cube. -/
abbrev translatedCube (m : ℕ) (z : Vertex d) : IntegerCube d :=
  (originCube d m).toIntegerCube.shift z

/-- Each face can be trimmed by the cap width while retaining vertices. -/
theorem two_mul_three_pow_lt_translatedCube_size (hn : n < m) (z : Vertex d) :
    2 * 3 ^ n < (translatedCube m z).size := by
  change 2 * (3 : ℕ) ^ n < 3 ^ m
  have h : (3 : ℕ) ^ (n + 1) ≤ 3 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ] at h
  have hpos : 0 < (3 : ℕ) ^ n := by positivity
  omega

/-- Crossings of local capped cells meeting the trim. -/
def boxLocalCappedInteriorCrossing (ω : Configuration d) (B : IntegerCube d) (n : ℕ) :
    Set (Vertex d) :=
  {a | ∃ x ∈ (B.triadicTrim n).vertices,
    a ∈ (localCappedPartitionCube ω ↑B.vertices n x).crossingCluster ω}

/-- The component grown within the box from the interior crossings on
the strict cap event, with the empty convention off that event. -/
noncomputable def boxLocalCrossingClusterVertices (ω : Configuration d)
    (B : IntegerCube d) (n : ℕ) : Finset (Vertex d) :=
  B.vertices.filter fun z =>
    ω ∈ boxLocalCappedStrictEvent B n ∧
      ∃ a ∈ boxLocalCappedInteriorCrossing ω B n,
        (openIn ω (↑B.vertices : Set (Vertex d))).Reachable a z

/-- The closure equals the original box when all its cells have scale
at most the scale of alignment of the translation. -/
theorem partitionClosure_translatedCube_eq_of_cell_scale_le (hP : PartitionEvent ω)
    (hn : n ≤ m) {z : Vertex d} (hz : ∀ i, (3 : ℤ) ^ n ∣ z i)
    (hsmall : ∀ x ∈ (translatedCube m z).vertices, (partitionCube ω x).scale ≤ n) :
    partitionClosure ω (translatedCube m z).vertices = (translatedCube m z).vertices := by
  apply Finset.Subset.antisymm
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := mem_partitionClosure.1 hy
    exact TriadicCube.vertices_subset_integerCube_shift hn hz
      (hsmall x hx) (mem_partitionCube hP x) hx hxy
  · intro x hx
    exact mem_partitionClosure.2 ⟨x, hx, mem_partitionCube hP x⟩

/-- Agreement of the local and global cells at interior vertices and
a strict global cap identify the local cluster with the global cluster
of the translated box. -/
theorem boxLocalCrossingClusterVertices_eq_partitionClosureClusterVertices
    (hd : 0 < d) (hP : PartitionEvent ω) (hn : n < m)
    {z : Vertex d} (hz : ∀ i, (3 : ℤ) ^ n ∣ z i)
    (hsmall : ∀ x ∈ (translatedCube m z).vertices, (partitionCube ω x).scale < n)
    (hagree : ∀ x ∈ ((translatedCube m z).triadicTrim n).vertices,
      localCappedPartitionCube ω ↑(translatedCube m z).vertices n x = partitionCube ω x) :
    boxLocalCrossingClusterVertices ω (translatedCube m z) n =
      partitionClosureClusterVertices ω (translatedCube m z).vertices := by
  let B := translatedCube m z
  have hsize : 2 * 3 ^ n < B.size := two_mul_three_pow_lt_translatedCube_size hn z
  have hA : ω ∈ boxLocalCappedStrictEvent B n :=
    mem_boxLocalCappedStrictEvent_of_partitionCube_scale_lt hd hP hsmall
  have hcl : partitionClosure ω B.vertices = B.vertices :=
    partitionClosure_translatedCube_eq_of_cell_scale_le hP hn.le hz (fun x hx => (hsmall x hx).le)
  have hseed {a : Vertex d} (ha : a ∈ boxLocalCappedInteriorCrossing ω B n) :
      a ∈ setCluster ω B.vertices := by
    obtain ⟨x, hx, ha⟩ := ha
    rw [hagree x hx] at ha
    exact crossingCluster_partitionCube_subset_setCluster hd hP
      (B.triadicTrim_vertices_subset n hsize.le hx) ha
  obtain ⟨w, hw⟩ := B.triadicTrim_vertices_nonempty n hsize
  let Q := localCappedPartitionCube ω ↑B.vertices n w
  let a := Q.anchor ω
  have hQg : Q ∈ TriadicCube.goodCubes ω := boxLocalCappedPartitionCube_mem_goodCubes hsize.le hA hw
  have ha : a ∈ boxLocalCappedInteriorCrossing ω B n :=
    ⟨w, hw, TriadicCube.anchor_mem_crossingCluster hQg.2.1⟩
  change boxLocalCrossingClusterVertices ω B n = partitionClosureClusterVertices ω B.vertices
  ext x
  rw [boxLocalCrossingClusterVertices, Finset.mem_filter, mem_partitionClosureClusterVertices hP]
  constructor
  · rintro ⟨_, _, r, hr, hrx⟩
    obtain ⟨y, hy, hyr⟩ := hseed hr
    have hrx' : (openIn ω ↑(partitionClosure ω B.vertices)).Reachable r x := by
      rw [hcl]
      exact hrx
    exact ⟨y, hy, hyr.trans hrx'⟩
  · intro hx
    have hxC := (mem_partitionClosureClusterVertices hP).2 hx
    have hxB : x ∈ B.vertices := by
      rw [← hcl]
      exact Finset.filter_subset _ _ hxC
    have hreach := reachable_of_mem_setCluster hd hP B.latticeConnected (hseed ha) hx
    rw [hcl] at hreach
    exact ⟨hxB, hA, a, ha, hreach⟩

end Rigidity.Percolation
