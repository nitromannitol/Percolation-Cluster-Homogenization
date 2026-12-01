import PercolationClusterHomogenization.Proofs.Regularity.GeneralGradNormBound

/-!
# Quadratic energy comparisons between nested clusters
-/

namespace Rigidity.Proofs.Regularity

open Finset LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open Rigidity.Proofs.Cluster
open scoped Classical

variable {d : ℕ} {ω : Configuration d}

/-- The quadratic gradient at a vertex can be dominated by the energy on a
larger cluster. -/
theorem gradNormIn_sq_le_clusterEnergy_of_subset {S S' : Finset (Vertex d)} (hSS' : S ⊆ S')
    (u : Vertex d → ℝ) {x : Vertex d} (hx : x ∈ S) :
    gradNormIn (openGraph ω) S u x ^ 2 ≤ clusterEnergy ω S' u x := by
  rw [gradNormIn, Real.sq_sqrt (mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)), clusterEnergy, if_pos (hSS' hx),
    clusterGradSq, ← Finset.sum_filter]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => sq_nonneg _
  intro y hy
  obtain ⟨hyS, hadj⟩ := Finset.mem_filter.1 hy
  exact Finset.mem_filter.2 ⟨(SimpleGraph.mem_neighborFinset _ _ _).2 hadj, hSS' hyS⟩

/-- The sum of the smaller cluster's squared gradients can be estimated on
any region containing that cluster using the larger cluster's energy. -/
theorem sum_gradNormIn_sq_le_sum_clusterEnergy {S S' B : Finset (Vertex d)}
    (hSS' : S ⊆ S') (hSB : S ⊆ B) (u : Vertex d → ℝ) :
    ∑ x ∈ S, gradNormIn (openGraph ω) S u x ^ 2 ≤ ∑ x ∈ B, clusterEnergy ω S' u x :=
  (Finset.sum_le_sum fun _ hx => gradNormIn_sq_le_clusterEnergy_of_subset hSS' u hx).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hSB fun x _ _ => clusterEnergy_nonneg ω S' u x)

/-- The quadratic datum norm is the square root of its normalized cluster
gradient sum. -/
theorem cubeGradNorm_two_eq (ω : Configuration d) (j : ℕ) (u : Vertex d → ℝ) :
    Dirichlet.cubeGradNorm ω j 2 u =
      √((∑ x ∈ crossingClusterVertices ω ⟨j, 0⟩,
        gradNormIn (openGraph ω) (crossingClusterVertices ω ⟨j, 0⟩) u x ^ 2) /
        ((3 : ℝ) ^ j) ^ d) := by
  unfold Dirichlet.cubeGradNorm
  rw [Real.sqrt_eq_rpow]
  norm_num [Real.rpow_two]

end Rigidity.Proofs.Regularity
