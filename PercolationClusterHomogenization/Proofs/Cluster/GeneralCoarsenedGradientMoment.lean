import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuSubadditiveMoments
import PercolationClusterHomogenization.Proofs.Dirichlet.Averages

/-!
# A subquadratic moment of the coarsened gradient

A partition moment and the quadratic cluster energy control the normalized
four-thirds moment of the coarsened gradient. This estimate can be restricted
to the collar in the localization of the variational pairing.
-/

namespace Rigidity.Percolation

open LatticeProb LatticeProb.Percolation Rigidity.Dirichlet

variable {d : ℕ} {ω : Configuration d} {U : TriadicCube d}

/-- The lattice coarsened gradient in (L^{4/3}) is controlled by the partition
moment of order `4 * d - 3` and by the quadratic energy on the cluster. -/
theorem sum_gradNormIn_cubeCoarsen_four_thirds_div_le (hd : 0 < d)
    (hP : PartitionEvent ω) (hU : PartitionResolved ω U) (u : CubeFun ω U) :
    (∑ x ∈ U.toIntegerCube.vertices,
      gradNormIn (nearestNeighborGraph d) U.toIntegerCube.vertices (cubeCoarsen ω U u) x ^
        (4 / 3 : ℝ)) / U.latticeVolume ≤
      coarseGradConstant d ^ (4 / 3 : ℝ) *
        (partitionSizeSum ω U.toIntegerCube.vertices (4 * d - 3) / U.latticeVolume) ^ (1 / 3 : ℝ) *
        (cubeForm ω U u u / U.latticeVolume) ^ (2 / 3 : ℝ) := by
  classical
  let C := crossingClusterVertices ω U
  let V := U.latticeVolume
  let r : ℝ := 4 / 3
  let S (z : Vertex d) : ℝ := 3 ^ (partitionCube ω z).scale
  let W (z : Vertex d) := S z ^ (r * d - 1)
  let F (z : Vertex d) := gradNormIn (openGraph ω) C (cubeExtend ω U u) z
  have hV : 0 < V := U.latticeVolume_pos
  have hS (z : Vertex d) : 0 ≤ S z := by dsimp only [S]; positivity
  have hW (z : Vertex d) : 0 ≤ W z := Real.rpow_nonneg (hS z) _
  have hF (z : Vertex d) : 0 ≤ F z := gradNormIn_nonneg _ _ _ _
  have hE := partition_sum_gradNormIn_coarseAnchor_rpow_le hd hP hU
    (cubeExtend ω U u) (s := r) (by norm_num [r])
  change (∑ x ∈ U.toIntegerCube.vertices,
    gradNormIn (nearestNeighborGraph d) U.toIntegerCube.vertices (cubeCoarsen ω U u) x ^ r) ≤
    coarseGradConstant d ^ r * ∑ z ∈ C, W z * F z ^ r at hE
  have hH := sum_mul_rpow_div_le C W F (fun z _ => hW z)
    (p := 2) (p' := r) (by norm_num [r]) (by norm_num [r]) hV
  have hpower (z : Vertex d) : W z ^ ((2 : ℝ) / (2 - r)) = S z ^ (4 * d - 3 : ℕ) := by
    rw [show (2 : ℝ) / (2 - r) = 3 by norm_num [r]]
    dsimp only [W]
    rw [← Real.rpow_mul (hS z), ← Real.rpow_natCast (S z) (4 * d - 3)]
    congr 1
    rw [Nat.cast_sub (by omega : 3 ≤ 4 * d), Nat.cast_mul]
    dsimp only [r]
    push_cast
    ring
  have hAbs (z : Vertex d) : |F z| = F z := abs_of_nonneg (hF z)
  have hnorm : (∑ z ∈ C, F z ^ 2) = cubeForm ω U u u :=
    sum_gradNormIn_sq_eq_cubeForm u
  rw [show 1 - r / 2 = (1 / 3 : ℝ) by norm_num [r],
    show r / 2 = (2 / 3 : ℝ) by norm_num [r]] at hH
  simp only [hAbs, hpower, Real.rpow_two, hnorm] at hH
  have hM : (∑ z ∈ C, S z ^ (4 * d - 3 : ℕ)) ≤
      partitionSizeSum ω U.toIntegerCube.vertices (4 * d - 3) := by
    simp only [partitionSizeSum, stoppingSize_goodCubes_eq hP]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun z _ _ => pow_nonneg (hS z) _)
  have hM₀ : 0 ≤ (∑ z ∈ C, S z ^ (4 * d - 3 : ℕ)) / V :=
    div_nonneg (Finset.sum_nonneg fun z _ => pow_nonneg (hS z) _) hV.le
  have hM' := Real.rpow_le_rpow hM₀ (div_le_div_of_nonneg_right hM hV.le)
    (by norm_num : (0 : ℝ) ≤ 1 / 3)
  refine (div_le_div_of_nonneg_right hE hV.le).trans ?_
  rw [mul_div_assoc, mul_assoc]
  have hEnergy : 0 ≤ (cubeForm ω U u u / V) ^ (2 / 3 : ℝ) :=
    Real.rpow_nonneg (div_nonneg (cubeForm_self_nonneg u) hV.le) _
  exact mul_le_mul_of_nonneg_left
    (hH.trans (mul_le_mul_of_nonneg_right hM' hEnergy))
    (Real.rpow_nonneg (coarseGradConstant_nonneg d) _)

end Rigidity.Percolation
