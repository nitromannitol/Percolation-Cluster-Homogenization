import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuBoxGradientAgreement
import PercolationClusterHomogenization.Proofs.Partition.FiniteLocalizationAgreement
import PercolationClusterHomogenization.Proofs.Partition.PartitionSizeAverage

/-!
# Probability and partition moments on translated cubes

The finite-set bounds give constants uniform in the cube's
translation, even away from the triadic grid at the cube's scale.
-/

namespace Rigidity.Percolation

open LatticeProb LatticeProb.Percolation
open scoped ENNReal Classical

variable {d : ℕ}

theorem translatedCube_vertices_nonempty (m : ℕ) (z : Vertex d) :
    (translatedCube m z).vertices.Nonempty :=
  Finset.card_pos.mp (by exact_mod_cast translatedCube_card_pos (m := m) z)

theorem exists_measure_translatedCubeLocalizationAgreement_compl_le [NeZero d] (hd : 2 ≤ d)
    {p : unitInterval} (hp : criticalProbability d < (p : ℝ)) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ (m n : ℕ) (z : Vertex d),
      n < m → K * m ≤ (3 : ℝ) ^ n →
      latticeBondLaw d p
          (localizationAgreementOn (translatedCube m z).vertices
            ((translatedCube m z).triadicTrim n).vertices n)ᶜ ≤
        ENNReal.ofReal (Real.exp (-c * (3 : ℝ) ^ n)) := by
  obtain ⟨K, c, hK, hc, h⟩ := exists_measure_localizationAgreementOn_compl_le_exp hd hp
  refine ⟨K, c, hK, hc, fun m n z hn hs => ?_⟩
  let B := translatedCube m z
  have hsize := (two_mul_three_pow_lt_translatedCube_size hn z).le
  refine h n m B.vertices (B.triadicTrim n).vertices hn hs
    (B.triadicTrim_vertices_subset n hsize) ?_ ?_
  · rw [IntegerCube.card_vertices_eq]
    change ((3 ^ m) ^ d : ℕ) ≤ 3 ^ (d * m)
    rw [← pow_mul, mul_comm m d]
  · exact fun x hx y hy => B.exists_coord_distance_le_of_mem_triadicTrim n hsize hx hy

theorem partitionSizeSum_le_of_exponent_le {ω : Configuration d} (hP : PartitionEvent ω)
    (U : Finset (Vertex d)) {j k : ℕ} (hjk : j ≤ k) :
    partitionSizeSum ω U j ≤ partitionSizeSum ω U k := by
  unfold partitionSizeSum
  apply Finset.sum_le_sum
  intro x _
  rw [stoppingSize_goodCubes_eq hP]
  exact pow_le_pow_right₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)) hjk

theorem one_le_partitionSizeSum_div {ω : Configuration d} (hP : PartitionEvent ω)
    {U : Finset (Vertex d)} (hU : U.Nonempty) (k : ℕ) : 1 ≤ partitionSizeSum ω U k / U.card := by
  rw [le_div_iff₀ (by exact_mod_cast hU.card_pos), one_mul]
  rw [show (U.card : ℝ) = ∑ _x ∈ U, (1 : ℝ) by simp]
  apply Finset.sum_le_sum
  intro x _
  rw [stoppingSize_goodCubes_eq hP]
  exact one_le_pow₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3))

end Rigidity.Percolation
