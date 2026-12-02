import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuTrimmedEnergy
import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuTrimmedMajorants
import PercolationClusterHomogenization.Proofs.Cluster.GeneralOmegaExpect

/-!
# Energy comparison without agreement of the partitions

The global partition-size power average controls each optimizer's
energy and thus the energy of their difference on the common cluster.
-/

namespace Rigidity.Percolation

open LatticeProb.Percolation
open scoped Classical

variable {d : ℕ} {ω : Configuration d} {U : TriadicCube d} {n : ℕ}

/-- On the partition event the global minimizer is controlled by the same
partition majorant as the local minimizer. -/
theorem cubeForm_cubeMuMinimizer_div_le_partitionSizeSum (hd : 0 < d)
    (hP : PartitionEvent ω) (q : Fin d → ℝ) :
    cubeForm ω U (cubeMuMinimizer ω U q) (cubeMuMinimizer ω U q) / U.latticeVolume ≤
      (2 * (d : ℝ)) * (∑ i, |q i|) ^ 2 * coarseGradConstant d ^ 2 *
        (partitionSizeSum ω U.toIntegerCube.vertices (2 * (d - 1)) / U.latticeVolume) := by
  let M := partitionSizeSum ω U.toIntegerCube.vertices (2 * (d - 1))
  have hM : 0 ≤ M := partitionSizeSum_nonneg _ _
  have hconst : 0 ≤ (2 * (d : ℝ)) * (∑ i, |q i|) ^ 2 * coarseGradConstant d ^ 2 := by positivity
  by_cases hU : PartitionResolved ω U
  · obtain ⟨hu, hv⟩ := cubeMuMinimizer_spec hd hP hU q
    have henergy := cubeForm_cubeMu_minimizer_le hd hP hU q hu hv
    have hsize : (∑ z ∈ crossingClusterVertices ω U,
        ((3 : ℝ) ^ (partitionCube ω z).scale) ^ (2 * (d - 1))) ≤ M := by
      simp only [M, partitionSizeSum, stoppingSize_goodCubes_eq hP]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun z _ _ => by positivity)
    refine henergy.trans ?_
    rw [show 2 * (d : ℝ) * coarseGradConstant d ^ 2 * (∑ i, |q i|) ^ 2 =
      2 * (d : ℝ) * (∑ i, |q i|) ^ 2 * coarseGradConstant d ^ 2 by ring, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsize U.latticeVolume_pos.le) hconst
  · rw [cubeMuMinimizer, dif_neg (fun h => hU h.2.2), map_zero, zero_div]
    exact mul_nonneg hconst (div_nonneg hM U.latticeVolume_pos.le)

/-- The energy discrepancy is controlled by the global cell-size majorant
throughout the partition event, including configurations with
disagreement in the trim. -/
theorem cubeMuLocalEnergyDiscrepancy_le_partitionSizeSum (hd : 0 < d) (hn : n < U.scale)
    (hP : PartitionEvent ω) (q : Fin d → ℝ) :
    cubeMuLocalEnergyDiscrepancy ω U n q ≤
      (8 * (d : ℝ)) * (∑ i, |q i|) ^ 2 * coarseGradConstant d ^ 2 *
        (partitionSizeSum ω U.toIntegerCube.vertices (2 * (d - 1)) / U.latticeVolume) := by
  let M := partitionSizeSum ω U.toIntegerCube.vertices (2 * (d - 1))
  let K := (2 * (d : ℝ)) * (∑ i, |q i|) ^ 2 * coarseGradConstant d ^ 2 *
    (M / U.latticeVolume)
  by_cases hC : localCrossingClusterVertices ω U n = crossingClusterVertices ω U
  · let v := localCubeMuMinimizer ω U n q
    let v' := cast (congrArg FiniteClusterFun hC) v
    let u := cubeMuMinimizer ω U q
    have hU : cubeForm ω U u u / U.latticeVolume ≤ K :=
      cubeForm_cubeMuMinimizer_div_le_partitionSizeSum hd hP q
    have hV : cubeForm ω U v' v' / U.latticeVolume ≤ K := by
      rw [← finiteClusterForm_crossingClusterVertices_eq_cubeForm,
        finiteClusterForm_cast hC v v]
      exact finiteClusterForm_localCubeMuMinimizer_div_le hd hn hP q
    rw [cubeMuLocalEnergyDiscrepancy, dif_pos hC]
    change cubeForm ω U (u - v') (u - v') / U.latticeVolume ≤ _
    calc
      _ ≤ (2 * cubeForm ω U u u + 2 * cubeForm ω U v' v') / U.latticeVolume :=
        div_le_div_of_nonneg_right (cubeForm_sub_le u v') U.latticeVolume_pos.le
      _ = 2 * (cubeForm ω U u u / U.latticeVolume) +
          2 * (cubeForm ω U v' v' / U.latticeVolume) := by ring
      _ ≤ 2 * K + 2 * K :=
        add_le_add (mul_le_mul_of_nonneg_left hU (by norm_num))
          (mul_le_mul_of_nonneg_left hV (by norm_num))
      _ = _ := by dsimp only [K, M]; ring
  · rw [cubeMuLocalEnergyDiscrepancy, dif_neg hC]
    exact mul_nonneg (by positivity) (div_nonneg (partitionSizeSum_nonneg _ _) U.latticeVolume_pos.le)

end Rigidity.Percolation
