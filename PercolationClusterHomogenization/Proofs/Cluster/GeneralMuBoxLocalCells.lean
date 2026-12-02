import PercolationClusterHomogenization.Proofs.Cluster.IntegerCubeTrimTranslation
import PercolationClusterHomogenization.Proofs.Partition.LocalCappedPartition
import PercolationClusterHomogenization.Proofs.Partition.Adjacent

/-!
# Local cells of a trimmed integer cube

The strict cap event uses only the edges of the original integer cube.
Its cells meeting the trim are good in the original configuration,
and crossings of adjacent interior cells are joined inside those cells.
-/

namespace Rigidity.Percolation

open LatticeProb LatticeProb.Percolation MeasureTheory Rigidity.External
open scoped Classical

variable {d : ℕ} {ω : Configuration d} {B : IntegerCube d} {n : ℕ}

/-- The local capped cells meeting the integer cube are strictly below
the cap. -/
def boxLocalCappedStrictEvent (B : IntegerCube d) (n : ℕ) : Set (Configuration d) :=
  {ω | ∀ x ∈ B.vertices, (localCappedPartitionCube ω ↑B.vertices n x).scale < n}

theorem measurableSet_boxLocalCappedStrictEvent (B : IntegerCube d) (n : ℕ) :
    MeasurableSet[localEdgeSigma ↑B.vertices] (boxLocalCappedStrictEvent B n) := by
  letI : MeasurableSpace (Configuration d) := localEdgeSigma (↑B.vertices : Set (Vertex d))
  have heq : boxLocalCappedStrictEvent B n =
      ⋂ x ∈ B.vertices, ⋃ Q : TriadicCube d,
        {ω | localCappedPartitionCube ω ↑B.vertices n x = Q ∧ Q.scale < n} := by
    ext ω
    simp only [boxLocalCappedStrictEvent, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · intro h x hx
      exact ⟨_, rfl, h x hx⟩
    · intro h x hx
      obtain ⟨Q, hQ, hs⟩ := h x hx
      rwa [hQ]
  rw [heq]
  refine Finset.measurableSet_biInter _ fun x _ => MeasurableSet.iUnion fun Q => ?_
  exact (measurableSet_localCappedPartitionCube_eq ↑B.vertices n x Q).inter (MeasurableSet.const _)

theorem localCappedPartitionCube_scale_le_partitionCube (hd : 0 < d)
    (hP : PartitionEvent ω) (U : Set (Vertex d)) (n : ℕ) (x : Vertex d) :
    (localCappedPartitionCube ω U n x).scale ≤ (partitionCube ω x).scale := by
  let R := localCappedPartitionCube ω U n x
  let Q := partitionCube ω x
  have hsub : R.toIntegerCube.vertices ⊆ Q.toIntegerCube.vertices := fun y hy =>
    (Q.mem_toIntegerCube_vertices y).2
      (localCappedPartitionCube_vertices_subset_partitionCube hP U n x
        ((R.mem_toIntegerCube_vertices y).1 hy))
  have hcard := Finset.card_le_card hsub
  rw [IntegerCube.card_vertices_eq, IntegerCube.card_vertices_eq] at hcard
  change (3 ^ R.scale : ℕ) ^ d ≤ (3 ^ Q.scale : ℕ) ^ d at hcard
  by_contra! hlt
  have hpow : (3 : ℕ) ^ Q.scale < 3 ^ R.scale := pow_lt_pow_right₀ (by norm_num) hlt
  exact (pow_lt_pow_left₀ hpow (Nat.zero_le _) (Nat.ne_of_gt hd)).not_ge hcard

/-- Strictly small global cells force the strict local cap event. -/
theorem mem_boxLocalCappedStrictEvent_of_partitionCube_scale_lt (hd : 0 < d)
    (hP : PartitionEvent ω) (hsmall : ∀ x ∈ B.vertices, (partitionCube ω x).scale < n) :
    ω ∈ boxLocalCappedStrictEvent B n :=
  fun x hx => (localCappedPartitionCube_scale_le_partitionCube hd hP ↑B.vertices n x).trans_lt (hsmall x hx)

/-- On the strict cap event, a local cell meeting the trim is genuinely good. -/
theorem boxLocalCappedPartitionCube_mem_goodCubes (hsize : 2 * 3 ^ n ≤ B.size)
    (hA : ω ∈ boxLocalCappedStrictEvent B n) {x : Vertex d}
    (hx : x ∈ (B.triadicTrim n).vertices) :
    localCappedPartitionCube ω ↑B.vertices n x ∈ TriadicCube.goodCubes ω := by
  let Q := localCappedPartitionCube ω ↑B.vertices n x
  have hQ : Q.scale < n := hA x (B.triadicTrim_vertices_subset n hsize hx)
  have hTriple : Q.centeredTriple ⊆ ↑B.vertices :=
    TriadicCube.centeredTriple_subset_of_coord_margin
      (mem_localCappedPartitionCube ω ↑B.vertices n x) hQ
      (fun _ hy => B.exists_coord_distance_le_of_mem_triadicTrim n hsize hx hy)
  have hgood : Q ∈ TriadicCube.capped (TriadicCube.localGoodCentered (TriadicCube.goodCubes ω) ↑B.vertices) n :=
    TriadicCube.stableGood_subset _ (TriadicCube.cappedCube_spec _ n x).2.1.1
  rcases hgood with hlocal | hcap
  · exact TriadicCube.mem_of_mem_localGoodCentered hTriple hlocal
  · exact (not_le_of_gt hQ hcap).elim

/-- Adjacent cells of the trim have crossings joined by open paths in
the union of those two cells. -/
theorem reachable_boxLocalCrossings_of_adj (hd : 0 < d) (hsize : 2 * 3 ^ n ≤ B.size)
    (hA : ω ∈ boxLocalCappedStrictEvent B n) {x y a b : Vertex d}
    (hx : x ∈ (B.triadicTrim n).vertices) (hy : y ∈ (B.triadicTrim n).vertices)
    (hxy : (nearestNeighborGraph d).Adj x y)
    (ha : a ∈ (localCappedPartitionCube ω ↑B.vertices n x).crossingCluster ω)
    (hb : b ∈ (localCappedPartitionCube ω ↑B.vertices n y).crossingCluster ω) :
    (openIn ω ((localCappedPartitionCube ω ↑B.vertices n x).vertices ∪
      (localCappedPartitionCube ω ↑B.vertices n y).vertices)).Reachable a b := by
  let G := TriadicCube.localGoodCentered (TriadicCube.goodCubes ω) ↑B.vertices
  let Q := localCappedPartitionCube ω ↑B.vertices n x
  let R := localCappedPartitionCube ω ↑B.vertices n y
  have hQ := TriadicCube.cappedCube_spec G n x
  have hR := TriadicCube.cappedCube_spec G n y
  have hclose : Q.scale ≤ R.scale + 1 ∧ R.scale ≤ Q.scale + 1 :=
    hQ.2.1.scales_close_of_near hR.2.1 hQ.1 hR.1 (abs_sub_le_one_of_adj_lattice hxy)
  have hQg := boxLocalCappedPartitionCube_mem_goodCubes hsize hA hx
  have hRg := boxLocalCappedPartitionCube_mem_goodCubes hsize hA hy
  change (openIn ω (Q.vertices ∪ R.vertices)).Reachable a b
  rcases le_total Q.scale R.scale with h | h
  · exact TriadicCube.reachable_of_mem_goodCubes hd hQg hRg h hclose.2 hQ.1 hR.1 hxy ha hb
  · rw [Set.union_comm]
    exact (TriadicCube.reachable_of_mem_goodCubes hd hRg hQg h hclose.1 hR.1 hQ.1 hxy.symm hb ha).symm

end Rigidity.Percolation
