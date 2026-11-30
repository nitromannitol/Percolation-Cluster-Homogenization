import PercolationClusterHomogenization.Proofs.Regularity.GeneralHarmonicDist

/-!
# Quadratic energy of a comparison residual
-/

namespace Rigidity.Proofs.Regularity

open Finset LatticeProb LatticeHC LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open Rigidity.Dirichlet
open scoped Classical

variable {d : ℕ} {ω : Configuration d}

private theorem sum_gradNormIn_sq_eq_cubeForm_restrict (U : TriadicCube d) (f : Vertex d → ℝ) :
    ∑ z ∈ crossingClusterVertices ω U,
      gradNormIn (openGraph ω) (crossingClusterVertices ω U) f z ^ 2 =
        cubeForm ω U (fun z => f z) (fun z => f z) := by
  rw [← sum_gradNormIn_sq_eq_cubeForm]
  refine Finset.sum_congr rfl fun z hz => ?_
  unfold gradNormIn
  apply congrArg (fun value : ℝ => √(1 / 2 * value) ^ 2)
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [cubeExtend_apply_of_mem _ hz, cubeExtend_apply_of_mem _ hy]

/-- The unit lattice energy bounds the energy of the restriction to a crossing cluster. -/
theorem sum_gradNormIn_sq_le_innerEdgeEnergy (U : TriadicCube d) (w : Vertex d → ℝ) :
    ∑ z ∈ crossingClusterVertices ω U, gradNormIn (openGraph ω)
      (crossingClusterVertices ω U) w z ^ 2 ≤
        innerEdgeEnergy (constCond fun _ => (1 : ℝ)) U.toIntegerCube w := by
  rw [sum_gradNormIn_sq_eq_cubeForm_restrict, cubeForm_eq_sum_edges]
  unfold innerEdgeEnergy
  simp only [constCond, one_mul, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  have hsub : crossingClusterVertices ω U ⊆ U.toIntegerCube.vertices :=
    Finset.filter_subset _ _
  refine (Finset.sum_le_sum fun z _ => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => by split_ifs <;> positivity)
  split_ifs with h₁ h₂
  · exact le_rfl
  · exact False.elim (h₂ (hsub h₁.1))
  · positivity
  · exact le_rfl

/-- The cluster energy of a residual is bounded by the sum of the cluster energy of the
first function and the lattice energy of the comparison function. -/
theorem sum_gradNormIn_residual_sq_le (U : TriadicCube d) (u w : Vertex d → ℝ) :
    ∑ z ∈ crossingClusterVertices ω U, gradNormIn (openGraph ω)
      (crossingClusterVertices ω U) (fun x => u x - w x) z ^ 2 ≤
        2 * (∑ z ∈ crossingClusterVertices ω U, gradNormIn (openGraph ω)
          (crossingClusterVertices ω U) u z ^ 2) +
          2 * innerEdgeEnergy (constCond fun _ => (1 : ℝ)) U.toIntegerCube w := by
  rw [sum_gradNormIn_sq_eq_cubeForm_restrict, sum_gradNormIn_sq_eq_cubeForm_restrict]
  let a : CubeFun ω U := fun z => u z
  let b : CubeFun ω U := fun z => w z
  change cubeForm ω U (a - b) (a - b) ≤ 2 * cubeForm ω U a a + _
  refine (cubeForm_sub_le a b).trans ?_
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have hw := sum_gradNormIn_sq_le_innerEdgeEnergy (ω := ω) U w
  rwa [sum_gradNormIn_sq_eq_cubeForm_restrict] at hw

end Rigidity.Proofs.Regularity
