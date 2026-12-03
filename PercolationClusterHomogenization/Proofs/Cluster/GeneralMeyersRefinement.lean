import PercolationClusterHomogenization.Proofs.Cluster.GeneralMeyersPartition
import PercolationClusterHomogenization.Proofs.Partition.GoodCubesLocal
import PercolationClusterHomogenization.Proofs.Partition.Finer

/-!
# A common geometric and Meyers partition

Intersecting the geometric and Meyers good families gives a partition coarser than each of
those obtained separately. This construction does not identify the original Meyers partition
with a coarsening of the geometric partition.
-/

namespace Rigidity.Proofs.Cluster.GeneralDim

open MeasureTheory LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped Classical ENNReal

variable {d : ℕ}

/-- Cubes satisfying both geometric and Meyers goodness. -/
def geometricMeyersGood (ε C : ℝ) (ω : Configuration d) : Set (TriadicCube d) :=
  TriadicCube.goodCubes ω ∩ meyersGood ε C ω

/-- The geometric cell is contained in the cell of the common partition. -/
theorem partitionCube_subset_geometricMeyers (ε C : ℝ) {ω : Configuration d}
    (hP : PartitionEvent ω)
    (hQ : ∀ x : Vertex d, ∃! Q : TriadicCube d,
      x ∈ Q.vertices ∧ Q.IsMaximalStopping (geometricMeyersGood ε C ω)) (x : Vertex d) :
    (partitionCube ω x).vertices ⊆
      (⟨stoppingScale (geometricMeyersGood ε C ω) x,
        idx (stoppingScale (geometricMeyersGood ε C ω) x) x⟩ : TriadicCube d).vertices := by
  have hx := mem_triadicCube_idx_iff.2 (mem_cube_self (stoppingScale (geometricMeyersGood ε C ω) x) x)
  exact TriadicCube.IsMaximalStopping.vertices_subset_of_subset
    (Set.inter_subset_left : geometricMeyersGood ε C ω ⊆ TriadicCube.goodCubes ω)
    (stoppingScale_spec hQ x).1 hx (partitionCube_spec hP x).2 (mem_partitionCube hP x)

/-- Failure of the common condition is measurable in the local edge sigma algebra. -/
theorem measurableSet_not_mem_geometricMeyersGood_local (ε C : ℝ) (T : TriadicCube d) :
    MeasurableSet[localEdgeSigma T.centeredTriple]
      {ω : Configuration d | T ∉ geometricMeyersGood ε C ω} := by
  have heq : {ω : Configuration d | T ∉ geometricMeyersGood ε C ω} =
      {ω | T ∉ TriadicCube.goodCubes ω} ∪ {ω | T ∉ meyersGood ε C ω} := by
    ext ω
    simp only [geometricMeyersGood, Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff, not_and_or]
  rw [heq]
  exact (TriadicCube.measurableSet_not_mem_goodCubes_localEdge T).union
    (measurableSet_not_mem_meyersGood_local ε C T)

/-- The failure probability of the common condition is bounded by the sum of the two
failure probabilities. -/
theorem measure_not_mem_geometricMeyersGood_le (ε C : ℝ) (p : unitInterval)
    (T : TriadicCube d) :
    latticeBondLaw d p {ω | T ∉ geometricMeyersGood ε C ω} ≤
      latticeBondLaw d p {ω | T ∉ TriadicCube.goodCubes ω} +
        latticeBondLaw d p {ω | T ∉ meyersGood ε C ω} := by
  have heq : {ω : Configuration d | T ∉ geometricMeyersGood ε C ω} =
      {ω | T ∉ TriadicCube.goodCubes ω} ∪ {ω | T ∉ meyersGood ε C ω} := by
    ext ω
    simp only [geometricMeyersGood, Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff, not_and_or]
  rw [heq]
  exact measure_union_le _ _

end Rigidity.Proofs.Cluster.GeneralDim
