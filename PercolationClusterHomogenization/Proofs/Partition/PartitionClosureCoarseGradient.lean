import PercolationClusterHomogenization.Proofs.Partition.PartitionClosureCoarseData
import PercolationClusterHomogenization.Proofs.Percolation.GeneralDim.CubeMuUpperBound

/-!
# Coarsened gradients on a partition closure

The neighboring-cell regions have bounded overlap, yielding a weighted
gradient estimate on the full closure of a finite connected set.
-/

namespace Rigidity.Percolation

open LatticeProb.Percolation Rigidity.External
open scoped Classical

variable {d : ℕ} {ω : Configuration d}

/-- The pair regions on a partition closure have bounded overlap. -/
theorem partitionClosureCoarseData_pairOverlap (hd : 0 < d) (hP : PartitionEvent ω)
    (U : Finset (Vertex d)) (hU : LatticeConnected (↑U : Set (Vertex d))) :
    (partitionClosureCoarseData hd hP U hU).PairOverlap (1 + 3 ^ d) (21 ^ d) 1 :=
  (partitionClosureCoarseData hd hP U hU).pairOverlap_of_mem
    (fun _ _ _ hz => (Finset.mem_filter.1 (Finset.mem_inter.1 hz).1).2)
    (fun _ _ _ _ hn => by
      obtain ⟨a, ha, b, hb, hab⟩ := hn
      have h := partitionCube_scales_close hP hab
      rw [partitionCube_eq_of_mem hP ha, partitionCube_eq_of_mem hP hb] at h
      exact h.1)

/-- The coarsened gradient on the closure is controlled by the weighted open
gradient on its cluster. -/
theorem partitionClosure_sum_gradNormIn_coarseAnchor_rpow_le (hd : 0 < d)
    (hP : PartitionEvent ω) (U : Finset (Vertex d))
    (hU : LatticeConnected (↑U : Set (Vertex d))) (w : Vertex d → ℝ) {s : ℝ} (hs : 1 ≤ s) :
    ∑ x ∈ partitionClosure ω U, gradNormIn (nearestNeighborGraph d) (partitionClosure ω U)
        (fun x => w (partitionAnchor ω x)) x ^ s ≤
      coarseGradConstant d ^ s *
        ∑ z ∈ partitionClosureClusterVertices ω U,
          ((3 : ℝ) ^ (partitionCube ω z).scale) ^ (s * d - 1) *
            gradNormIn (openGraph ω) (partitionClosureClusterVertices ω U) w z ^ s :=
  (partitionClosureCoarseData hd hP U hU).sum_gradNormIn_coarsen_rpow_le
    (partitionClosureCoarseData_pairOverlap hd hP U hU) (Nat.le_add_right 1 _)
    (Nat.one_le_pow _ _ (by norm_num)) (by omega) w hs

end Rigidity.Percolation
