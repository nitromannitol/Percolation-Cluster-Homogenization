import PercolationClusterHomogenization.Proofs.Cluster.GeneralMeyersCommonScales
import PercolationClusterHomogenization.Proofs.Continuum.MollifiedGradientUniform

/-!
# Comparison with the common geometric and Meyers partition

Containment of geometric cells in the common partition transfers cell-size bounds to the
partition used to construct the continuum boundary datum.
-/

open MeasureTheory LatticeProb.Percolation Rigidity.Dirichlet Rigidity.External Rigidity.Percolation
open Rigidity.Proofs.Cluster Rigidity.Proofs.Cluster.GeneralDim
open scoped Classical

namespace Rigidity.Continuum

/-- The geometric cell has no larger scale than the common stopping cell. -/
theorem partitionCube_scale_le_geometricMeyers {d : ℕ} (hd : 0 < d)
    {ω : Configuration d} (ε C : ℝ) (hP : PartitionEvent ω)
    (hQ : ∀ x : Vertex d, ∃! Q : TriadicCube d,
      x ∈ Q.vertices ∧ Q.IsMaximalStopping (geometricMeyersGood ε C ω)) (x : Vertex d) :
    (partitionCube ω x).scale ≤ stoppingScale (geometricMeyersGood ε C ω) x := by
  let Q : TriadicCube d := ⟨stoppingScale (geometricMeyersGood ε C ω) x,
    idx (stoppingScale (geometricMeyersGood ε C ω) x) x⟩
  have hsub : (partitionCube ω x).vertices ⊆ Q.vertices :=
    partitionCube_subset_geometricMeyers ε C hP hQ x
  have hc : (partitionCube ω x).toIntegerCube.vertices.card ≤ Q.toIntegerCube.vertices.card := by
    apply Finset.card_le_card
    intro y hy
    exact (Q.mem_toIntegerCube_vertices y).2
      (hsub (((partitionCube ω x).mem_toIntegerCube_vertices y).1 hy))
  rw [IntegerCube.card_vertices, IntegerCube.card_vertices] at hc
  change ((3 : ℕ) ^ (partitionCube ω x).scale) ^ d ≤
    ((3 : ℕ) ^ stoppingScale (geometricMeyersGood ε C ω) x) ^ d at hc
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).1
    ((Nat.pow_le_pow_iff_left (by omega : d ≠ 0)).1 hc)

end Rigidity.Continuum
