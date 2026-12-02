import PercolationClusterHomogenization.Proofs.Regularity.FixedMeyersParentEnergy
import PercolationClusterHomogenization.Proofs.Dirichlet.SmoothedDatumEnergy

/-!
# Cluster energy inputs for the smoothed datum comparison
-/

namespace Rigidity.Proofs.Regularity

open Finset LatticeProb LatticeHC LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open Rigidity.Dirichlet Rigidity.Proofs.Cluster Rigidity.Proofs.S2
open scoped Classical

variable {d : ℕ} {ω : Configuration d}

/-- The parent incident-energy moment controls the directed gradient on the
smoothing sample. The quadratic energy of the comparison cube has the same
normalized amplitude. -/
theorem cube_energy_inputs_of_parent_moments {m : ℕ} {S B : Finset (Vertex d)}
    {u : Vertex d → ℝ} {q M C₂ Cq : ℝ} (hq : 0 ≤ q)
    (hQU : crossingClusterVertices ω ⟨m, 0⟩ ⊆ crossingClusterVertices ω ⟨m + 1, 0⟩)
    (hUS : crossingClusterVertices ω ⟨m + 1, 0⟩ ⊆ S) :
    let T : TriadicCube d := ⟨m, 0⟩
    let U : TriadicCube d := ⟨m + 1, 0⟩
    let V := T.latticeVolume
    (∑ x ∈ U.toIntegerCube.vertices, clusterEnergy ω S u x) ≤ C₂ * U.latticeVolume * M ^ 2 →
    (∑ x ∈ B, clusterEnergy ω S u x ^ q) ≤ Cq * U.latticeVolume * M ^ (2 * q) →
    innerEdgeEnergy (cubeCond ω T) T.toIntegerCube u ≤ (2 * 3 ^ d * C₂) * (V * M ^ 2) ∧
    (∑ x ∈ B, cubeEnergy ω U u x ^ q) ≤ (2 ^ q * 3 ^ d * Cq) * (V * M ^ (2 * q)) := by
  dsimp only
  intro hbase hhigh
  let T : TriadicCube d := ⟨m, 0⟩
  let U : TriadicCube d := ⟨m + 1, 0⟩
  let V := T.latticeVolume
  have hvol : U.latticeVolume = (3 : ℝ) ^ d * V := by
    dsimp only [U, V, T, TriadicCube.latticeVolume]
    rw [pow_succ', mul_pow]
  have hsub : T.toIntegerCube.vertices ⊆ U.toIntegerCube.vertices := by
    intro x hx
    exact (U.mem_toIntegerCube_vertices x).2 (T.vertices_subset_parent
      ((T.mem_toIntegerCube_vertices x).1 hx))
  have hpoint : ∀ x, 0 ≤ clusterEnergy ω S u x := fun _ => clusterEnergy_nonneg _ _ _ _
  constructor
  · rw [← sum_cubeEnergy_eq_innerEdgeEnergy]
    calc
      _ ≤ ∑ x ∈ T.toIntegerCube.vertices, 2 * clusterEnergy ω S u x :=
        Finset.sum_le_sum fun x _ => cubeEnergy_le_two_clusterEnergy T (hQU.trans hUS) u x
      _ ≤ ∑ x ∈ U.toIntegerCube.vertices, 2 * clusterEnergy ω S u x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => mul_nonneg (by norm_num) (hpoint x))
      _ = 2 * (∑ x ∈ U.toIntegerCube.vertices, clusterEnergy ω S u x) := by rw [Finset.mul_sum]
      _ ≤ _ := (mul_le_mul_of_nonneg_left hbase (by norm_num)).trans_eq (by rw [hvol]; ring)
  · calc
      _ ≤ ∑ x ∈ B, (2 * clusterEnergy ω S u x) ^ q :=
        Finset.sum_le_sum fun x _ => Real.rpow_le_rpow (cubeEnergy_nonneg _ _ _)
          (cubeEnergy_le_two_clusterEnergy U hUS u x) hq
      _ = 2 ^ q * (∑ x ∈ B, clusterEnergy ω S u x ^ q) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => Real.mul_rpow (by norm_num) (hpoint x)
      _ ≤ _ := (mul_le_mul_of_nonneg_left hhigh (by positivity)).trans_eq (by rw [hvol]; ring)

end Rigidity.Proofs.Regularity
