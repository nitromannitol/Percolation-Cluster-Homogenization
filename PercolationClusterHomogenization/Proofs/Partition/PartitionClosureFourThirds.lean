import PercolationClusterHomogenization.Proofs.Partition.PartitionClosureCoarseGradient
import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuSubadditiveMoments
import PercolationClusterHomogenization.Proofs.Dirichlet.Averages

/-!
# Four-thirds coarsened gradient on a partition closure

A partition-size moment and the quadratic open gradient on the cluster
control the four-thirds moment of the coarsened gradient on the closure.
-/

namespace Rigidity.Percolation

open LatticeProb LatticeProb.Percolation Rigidity.Dirichlet

variable {d : ℕ} {ω : Configuration d}

/-- The normalized four-thirds coarsened gradient on the closure is bounded
by the partition-size moment and the squared open gradient on the cluster. -/
theorem partitionClosure_sum_coarseGradient_four_thirds_div_le (hd : 0 < d)
    (hP : PartitionEvent ω) (U : Finset (Vertex d))
    (hU : LatticeConnected (↑U : Set (Vertex d))) (f : Vertex d → ℝ) (V : ℝ) (hV : 0 < V) :
    (∑ x ∈ partitionClosure ω U,
      gradNormIn (nearestNeighborGraph d) (partitionClosure ω U)
        (fun x => f (partitionAnchor ω x)) x ^ (4 / 3 : ℝ)) / V ≤
      coarseGradConstant d ^ (4 / 3 : ℝ) *
        (partitionSizeSum ω (partitionClosureClusterVertices ω U) (4 * d - 3) / V) ^ (1 / 3 : ℝ) *
        ((∑ z ∈ partitionClosureClusterVertices ω U,
          gradNormIn (openGraph ω) (partitionClosureClusterVertices ω U) f z ^ 2) / V) ^
            (2 / 3 : ℝ) := by
  classical
  let S := partitionClosureClusterVertices ω U
  let r : ℝ := 4 / 3
  let Z (z : Vertex d) : ℝ := 3 ^ (partitionCube ω z).scale
  let W (z : Vertex d) := Z z ^ (r * d - 1)
  let F (z : Vertex d) := gradNormIn (openGraph ω) S f z
  have hZ (z : Vertex d) : 0 ≤ Z z := by dsimp only [Z]; positivity
  have hW (z : Vertex d) : 0 ≤ W z := Real.rpow_nonneg (hZ z) _
  have hF (z : Vertex d) : 0 ≤ F z := gradNormIn_nonneg _ _ _ _
  have hE := partitionClosure_sum_gradNormIn_coarseAnchor_rpow_le hd hP U hU f
    (s := r) (by norm_num [r])
  change (∑ x ∈ partitionClosure ω U,
    gradNormIn (nearestNeighborGraph d) (partitionClosure ω U)
      (fun x => f (partitionAnchor ω x)) x ^ r) ≤
    coarseGradConstant d ^ r * ∑ z ∈ S, W z * F z ^ r at hE
  have hH := sum_mul_rpow_div_le S W F (fun z _ => hW z)
    (p := 2) (p' := r) (by norm_num [r]) (by norm_num [r]) hV
  have hpower (z : Vertex d) : W z ^ ((2 : ℝ) / (2 - r)) = Z z ^ (4 * d - 3 : ℕ) := by
    rw [show (2 : ℝ) / (2 - r) = 3 by norm_num [r]]
    dsimp only [W]
    rw [← Real.rpow_mul (hZ z), ← Real.rpow_natCast (Z z) (4 * d - 3)]
    congr 1
    rw [Nat.cast_sub (by omega : 3 ≤ 4 * d), Nat.cast_mul]
    dsimp only [r]
    push_cast
    ring
  have hAbs (z : Vertex d) : |F z| = F z := abs_of_nonneg (hF z)
  rw [show 1 - r / 2 = (1 / 3 : ℝ) by norm_num [r],
    show r / 2 = (2 / 3 : ℝ) by norm_num [r]] at hH
  simp only [hAbs, hpower, Real.rpow_two] at hH
  have hSize : (∑ z ∈ S, Z z ^ (4 * d - 3 : ℕ)) =
      partitionSizeSum ω S (4 * d - 3) := by
    simp only [partitionSizeSum, stoppingSize_goodCubes_eq hP, Z]
  rw [hSize] at hH
  refine (div_le_div_of_nonneg_right hE hV.le).trans ?_
  rw [mul_div_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left hH (Real.rpow_nonneg (coarseGradConstant_nonneg d) _)

end Rigidity.Percolation
