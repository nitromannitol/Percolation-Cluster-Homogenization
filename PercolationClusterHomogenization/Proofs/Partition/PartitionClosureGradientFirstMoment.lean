import PercolationClusterHomogenization.Proofs.Partition.PartitionClosureCoarseGradient
import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuSubadditiveMoments

/-!
# First coarsened-gradient moment on a partition closure

The squared sum of coarsened gradient magnitudes is controlled by a
partition-size moment and the squared open gradients on the cluster.
-/

namespace Rigidity.Percolation

open LatticeProb LatticeProb.Percolation Rigidity.External
open scoped Classical

variable {d : ℕ} {ω : Configuration d}

/-- The first coarsened-gradient moment on the closure is bounded by a
partition-size moment and the open-gradient energy on its cluster. -/
theorem partitionClosure_sq_sum_coarseGradient_le (hd : 0 < d) (hP : PartitionEvent ω)
    (U : Finset (Vertex d)) (hU : LatticeConnected (↑U : Set (Vertex d))) (f : Vertex d → ℝ) :
    (∑ x ∈ partitionClosure ω U,
      gradNormIn (nearestNeighborGraph d) (partitionClosure ω U)
        (fun x => f (partitionAnchor ω x)) x) ^ 2 ≤
      coarseGradConstant d ^ 2 *
        partitionSizeSum ω (partitionClosureClusterVertices ω U) (2 * (d - 1)) *
        ∑ z ∈ partitionClosureClusterVertices ω U,
          gradNormIn (openGraph ω) (partitionClosureClusterVertices ω U) f z ^ 2 := by
  let S := partitionClosureClusterVertices ω U
  let g := gradNormIn (openGraph ω) S f
  let a (z : Vertex d) := ((3 : ℝ) ^ (partitionCube ω z).scale) ^ (d - 1)
  let G := gradNormIn (nearestNeighborGraph d) (partitionClosure ω U)
    (fun x => f (partitionAnchor ω x))
  have hL := partitionClosure_sum_gradNormIn_coarseAnchor_rpow_le hd hP U hU f
    (le_refl (1 : ℝ))
  have hexp : (1 : ℝ) * d - 1 = ((d - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ d)]
    norm_num
  simp only [Real.rpow_one, hexp, Real.rpow_natCast] at hL
  have hsum : (∑ x ∈ partitionClosure ω U, G x) ≤
      coarseGradConstant d * ∑ z ∈ S, a z * g z := hL
  have hG : 0 ≤ ∑ x ∈ partitionClosure ω U, G x :=
    Finset.sum_nonneg fun x _ => gradNormIn_nonneg _ _ _ _
  have hsq := (sq_le_sq₀ hG (hG.trans hsum)).2 hsum
  have hsize : (∑ z ∈ S, a z ^ 2) = partitionSizeSum ω S (2 * (d - 1)) := by
    have ha2 (z : Vertex d) : a z ^ 2 =
        ((3 : ℝ) ^ (partitionCube ω z).scale) ^ (2 * (d - 1)) := by
      dsimp only [a]
      rw [← pow_mul, mul_comm (d - 1) 2]
    simp only [ha2, partitionSizeSum, stoppingSize_goodCubes_eq hP]
  refine hsq.trans ?_
  rw [mul_pow, mul_assoc]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S a g
  rw [hsize] at hcs
  exact mul_le_mul_of_nonneg_left hcs (sq_nonneg _)

end Rigidity.Percolation
