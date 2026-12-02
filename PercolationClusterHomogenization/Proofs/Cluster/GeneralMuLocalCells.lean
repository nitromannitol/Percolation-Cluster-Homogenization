import PercolationClusterHomogenization.Proofs.Partition.LocalCappedPartition
import PercolationClusterHomogenization.Proofs.Partition.Adjacent

/-!
# Crossing clusters of localized capped cells

A cell of scale less than the cap that meets the trimmed interior is
a good cube in the original configuration. The crossings of cells
at neighboring interior vertices are connected inside the two cells.
-/

namespace Rigidity.Percolation

open LatticeProb LatticeProb.Percolation Rigidity.External

variable {d : ℕ} {ω : Configuration d} {U : TriadicCube d} {n : ℕ}

/-- The centered support of a cube below scale `n` that meets the
trimmed interior stays inside the localization cube. -/
theorem TriadicCube.centeredTriple_subset_of_mem_boundaryInterior
    {Q : TriadicCube d} {x : Vertex d} (hx : x ∈ U.boundaryInterior n)
    (hxQ : x ∈ Q.vertices) (hQ : Q.scale < n) :
    Q.centeredTriple ⊆ U.vertices := by
  have hxU := U.boundaryInterior_subset_interiorVertices n hx
  have hside : 3 * Q.side ≤ (3 : ℤ) ^ n := by
    calc
      3 * Q.side = (3 : ℤ) ^ (Q.scale + 1) := by
        change 3 * (3 : ℤ) ^ Q.scale = (3 : ℤ) ^ (Q.scale + 1)
        rw [pow_succ, mul_comm]
      _ ≤ (3 : ℤ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
  have hQpos := Q.side_pos
  intro z hz i
  have h1 : |2 * (z i - Q.center i)| < 3 * Q.side := hz i
  have h2 : |2 * (Q.center i - x i)| < Q.side := by
    rw [show 2 * (Q.center i - x i) = -(2 * (x i - Q.center i)) by ring, abs_neg]
    exact hxQ i
  have h3 : |2 * (x i - U.center i)| + 2 * (3 : ℤ) ^ n ≤ U.side := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]
    exact hxU.2 i
  have htriangle :
      |2 * (z i - U.center i)| ≤
        |2 * (z i - Q.center i)| + |2 * (Q.center i - x i)| + |2 * (x i - U.center i)| := by
    let a : ℤ := 2 * (z i - Q.center i)
    let b : ℤ := 2 * (Q.center i - x i)
    let c : ℤ := 2 * (x i - U.center i)
    have heq : 2 * (z i - U.center i) = a + b + c := by dsimp only [a, b, c]; ring
    change |2 * (z i - U.center i)| ≤ |a| + |b| + |c|
    rw [heq]
    exact (abs_add_le (a + b) c).trans (add_le_add_left (abs_add_le a b) |c|)
  change |2 * (z i - U.center i)| < U.side
  linarith only [h1, h2, h3, htriangle, hside, hQpos]

/-- At an interior vertex, a local capped cell of scale below the cap
belongs to the original good-cube family. -/
theorem localCappedPartitionCube_mem_goodCubes_of_mem_boundaryInterior
    {x : Vertex d} (hx : x ∈ U.boundaryInterior n)
    (hscale : (localCappedPartitionCube ω U.vertices n x).scale < n) :
    localCappedPartitionCube ω U.vertices n x ∈ TriadicCube.goodCubes ω := by
  have hgood : localCappedPartitionCube ω U.vertices n x ∈
      TriadicCube.capped (TriadicCube.localGoodCentered (TriadicCube.goodCubes ω) U.vertices) n :=
    TriadicCube.stableGood_subset _ (TriadicCube.cappedCube_spec _ n x).2.1.1
  rcases hgood with hlocal | hcap
  · exact TriadicCube.mem_of_mem_localGoodCentered
      (TriadicCube.centeredTriple_subset_of_mem_boundaryInterior hx
        (mem_localCappedPartitionCube ω U.vertices n x) hscale) hlocal
  · exact (not_le_of_gt hscale hcap).elim

/-- The crossing clusters of local capped cells below the cap at adjacent
interior vertices are joined by an open path inside the two cells. -/
theorem reachable_localCappedCrossings_of_adj (hd : 0 < d)
    {x y a b : Vertex d} (hx : x ∈ U.boundaryInterior n) (hy : y ∈ U.boundaryInterior n)
    (hxy : (nearestNeighborGraph d).Adj x y)
    (hxs : (localCappedPartitionCube ω U.vertices n x).scale < n)
    (hys : (localCappedPartitionCube ω U.vertices n y).scale < n)
    (ha : a ∈ (localCappedPartitionCube ω U.vertices n x).crossingCluster ω)
    (hb : b ∈ (localCappedPartitionCube ω U.vertices n y).crossingCluster ω) :
    (openIn ω ((localCappedPartitionCube ω U.vertices n x).vertices ∪
      (localCappedPartitionCube ω U.vertices n y).vertices)).Reachable a b := by
  let G := TriadicCube.localGoodCentered (TriadicCube.goodCubes ω) U.vertices
  let Q := localCappedPartitionCube ω U.vertices n x
  let R := localCappedPartitionCube ω U.vertices n y
  have hQ := TriadicCube.cappedCube_spec G n x
  have hR := TriadicCube.cappedCube_spec G n y
  have hclose : Q.scale ≤ R.scale + 1 ∧ R.scale ≤ Q.scale + 1 :=
    hQ.2.1.scales_close_of_near hR.2.1 hQ.1 hR.1 (abs_sub_le_one_of_adj_lattice hxy)
  have hQg := localCappedPartitionCube_mem_goodCubes_of_mem_boundaryInterior hx hxs
  have hRg := localCappedPartitionCube_mem_goodCubes_of_mem_boundaryInterior hy hys
  change (openIn ω (Q.vertices ∪ R.vertices)).Reachable a b
  rcases le_total Q.scale R.scale with h | h
  · exact TriadicCube.reachable_of_mem_goodCubes hd hQg hRg h hclose.2 hQ.1 hR.1 hxy ha hb
  · rw [Set.union_comm]
    exact (TriadicCube.reachable_of_mem_goodCubes hd hRg hQg h hclose.1 hR.1 hQ.1
      hxy.symm hb ha).symm

end Rigidity.Percolation
