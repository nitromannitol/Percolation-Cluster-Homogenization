import PercolationClusterHomogenization.Proofs.Dirichlet.GeneralClusterEdges
import PercolationClusterHomogenization.Proofs.Cluster.MeyersCluster

/-!
# Comparing directed and incident cluster energies
-/

namespace Rigidity.Proofs.Regularity

open Finset LatticeProb LatticeHC LatticeProb.Percolation Rigidity.Percolation
open Rigidity.Dirichlet Rigidity.Proofs.Cluster
open scoped Classical

variable {d : ℕ} {ω : Configuration d}

/-- The positive-coordinate energy at a vertex is at most twice the incident
energy, computed in any cluster containing the smaller crossing cluster. -/
theorem cubeEnergy_le_two_clusterEnergy (U : TriadicCube d) {S : Finset (Vertex d)}
    (hS : crossingClusterVertices ω U ⊆ S) (u : Vertex d → ℝ) (x : Vertex d) :
    Dirichlet.cubeEnergy ω U u x ≤ 2 * clusterEnergy ω S u x := by
  by_cases hx : x ∈ crossingClusterVertices ω U
  · have hfilter : ((openGraph ω).neighborFinset x).filter (fun y => y ∈ S) =
        S.filter (fun y => (openGraph ω).Adj x y) := by
      ext y
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      exact and_comm
    rw [clusterEnergy, if_pos (hS hx), clusterGradSq, hfilter, Finset.sum_filter]
    rw [show (2 : ℝ) * (1 / 2 * ∑ y ∈ S, if (openGraph ω).Adj x y
      then (u x - u y) ^ 2 else 0) =
        (∑ y ∈ S, if (openGraph ω).Adj x y then (u x - u y) ^ 2 else 0) by ring]
    rw [sum_openAdj_eq_sum_unit]
    unfold Dirichlet.cubeEnergy
    refine Finset.sum_le_sum fun j _ => ?_
    calc
      _ ≤ (if x + unit j ∈ S ∧ (openGraph ω).Adj x (x + unit j)
            then (u x - u (x + unit j)) ^ 2 else 0) := by
          unfold cubeCond
          split_ifs with h h'
          · rw [one_mul]
            nlinarith
          · exact False.elim (h' ⟨hS h.2.1, h.2.2⟩)
          · simpa only [zero_mul] using sq_nonneg (u x - u (x + unit j))
          · rw [zero_mul]
      _ ≤ _ := le_add_of_nonneg_right (by split_ifs <;> positivity)
  · have hE : Dirichlet.cubeEnergy ω U u x = 0 := by
      simp only [Dirichlet.cubeEnergy, cubeCond, hx, false_and, if_false, zero_mul, Finset.sum_const_zero]
    rw [hE]
    exact mul_nonneg (by norm_num) (clusterEnergy_nonneg ω S u x)

end Rigidity.Proofs.Regularity
