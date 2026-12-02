import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuCollarEnergy
import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuTrimmedComparison

/-!
# The energy difference of the local and global minimizers

On equal clusters the energy compares their open gradients directly.
The agreement of the partition cells on the trim leaves only the
collar contribution to the difference of their first variations.
-/

namespace Rigidity.Percolation

open LatticeProb.Percolation
open scoped Classical

variable {d : ℕ} {ω : Configuration d} {U : TriadicCube d} {n : ℕ}

/-- Normalized energy of the difference on the common cluster, with the
indicator convention in Armstrong and Dario, (4.44). -/
noncomputable def cubeMuLocalEnergyDiscrepancy (ω : Configuration d) (U : TriadicCube d)
    (n : ℕ) (q : Fin d → ℝ) : ℝ :=
  if h : localCrossingClusterVertices ω U n = crossingClusterVertices ω U then
    let v := cast (congrArg FiniteClusterFun h) (localCubeMuMinimizer ω U n q)
    let e := cubeMuMinimizer ω U q - v
    cubeForm ω U e e / U.latticeVolume
  else 0

theorem cubeMuLocalEnergyDiscrepancy_nonneg (q : Fin d → ℝ) :
    0 ≤ cubeMuLocalEnergyDiscrepancy ω U n q := by
  unfold cubeMuLocalEnergyDiscrepancy
  split_ifs
  · exact div_nonneg (cubeForm_self_nonneg _) U.latticeVolume_pos.le
  · exact le_rfl

/-- On the strict cap and cell agreement event the actual local
minimizer satisfies the collar bound with rate `3^(-(m - n)/2)`. -/
theorem cubeMuLocalEnergyDiscrepancy_le_of_agreement (hd : 0 < d)
    (hP : PartitionEvent ω) (hn : n < U.scale)
    (hsmall : ∀ x ∈ U.vertices, (partitionCube ω x).scale < n)
    (hagree : ∀ x ∈ U.boundaryInterior n,
      localCappedPartitionCube ω U.vertices n x = partitionCube ω x) (q : Fin d → ℝ) :
    cubeMuLocalEnergyDiscrepancy ω U n q ≤
      (∑ i, |q i|) ^ 2 * (2 * (d : ℝ)) * coarseGradConstant d ^ 2 * √(4 * (d : ℝ)) *
        √(((1 : ℝ) / 3) ^ (U.scale - n)) *
        √(partitionSizeSum ω U.toIntegerCube.vertices (4 * d - 3) / U.latticeVolume) := by
  have hC := localCrossingClusterVertices_eq_crossingClusterVertices hd hP hn hsmall hagree
  have hA := mem_localCappedStrictEvent_of_partitionCube_scale_lt hP U n hsmall
  obtain ⟨hv, hg⟩ := localCubeMuMinimizer_cast_spec hd hn hA hC hagree q
  have hres : PartitionResolved ω U := fun x hx => (hsmall x hx).le.trans hn.le
  rw [cubeMuLocalEnergyDiscrepancy, dif_pos hC]
  exact cubeForm_cubeMuMinimizer_sub_self_div_le_of_innerCube_variation hd hP hres hn q hv hg

end Rigidity.Percolation
