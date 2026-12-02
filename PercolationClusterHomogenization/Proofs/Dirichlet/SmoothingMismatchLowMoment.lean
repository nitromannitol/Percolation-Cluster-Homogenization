import PercolationClusterHomogenization.Proofs.Dirichlet.MesoscopicPoincare
import PercolationClusterHomogenization.Proofs.Cluster.PartitionCoarseData

/-!
# Low-moment comparison with smoothed anchored data

The `L¹` mismatch between a cluster function and an average of its anchored coarsening is bounded
by a reach moment, the cluster gradient energy, and the variation of the anchored coarsening.
-/

open Finset LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped Classical

namespace Rigidity.Dirichlet

variable {d : ℕ} {ω : Configuration d}

/-- The `L¹` mismatch with the smoothed anchored datum is bounded by the order-`2d` reach
moment, the quadratic cluster-gradient sum, and the `L¹` anchored gradient on `B`. -/
theorem sum_abs_sub_cubeAverage_anchor_le (hd : 0 < d) (hP : PartitionEvent ω)
    {U : TriadicCube d} (hU : PartitionResolved ω U) (u : Vertex d → ℝ)
    (A B : Finset (Vertex d)) (hA : A ⊆ crossingClusterVertices ω U)
    {N : ℕ} (hN : 0 < N)
    (hB : ∀ x ∈ A, ∀ o ∈ (cornerCube 0 N).vertices, x + o ∈ B) {G : ℝ}
    (hG : (∑ y ∈ B, ∑ j : Fin d,
      |u (partitionAnchor ω (y + unit j)) - u (partitionAnchor ω y)|) ≤ G) :
    ∑ x ∈ A, |u x - cubeAverage N (fun y => u (partitionAnchor ω y)) x| ≤
      (3 / 2 * (2 * ((3 : ℕ) : ℝ) + 2) ^ d * (2 * ((3 : ℕ) : ℝ) + 1) ^ d *
        (2 * √(d : ℝ))) *
        √(∑ z ∈ crossingClusterVertices ω U,
          ((3 : ℝ) ^ (partitionCoarseData hd hP U hU).reachScale z) ^ (2 * d)) *
        √(∑ z ∈ crossingClusterVertices ω U,
          gradNormIn (openGraph ω) (crossingClusterVertices ω U) u z ^ 2) + (N : ℝ) * G := by
  let f : Vertex d → ℝ := fun y => u (partitionAnchor ω y)
  let T := crossingClusterVertices ω U
  let a : Vertex d → ℝ := fun z => ((3 : ℝ) ^ (partitionCoarseData hd hP U hU).reachScale z) ^ d
  let g : Vertex d → ℝ := fun z => gradNormIn (openGraph ω) T u z
  let C : ℝ := 3 / 2 * (2 * ((3 : ℕ) : ℝ) + 2) ^ d * (2 * ((3 : ℕ) : ℝ) + 1) ^ d *
    (2 * √(d : ℝ))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hcoarse := partition_sum_abs_sub_coarseAnchor_rpow_le hd hP hU u (s := 1) (by norm_num)
  simp only [Real.rpow_one, one_mul, Real.rpow_natCast] at hcoarse
  have hcoarse' : ∑ x ∈ T, |u x - f x| ≤ C * ∑ z ∈ T, a z * g z := hcoarse
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq T a g
  have ha2 : ∑ z ∈ T, a z ^ 2 = ∑ z ∈ T,
      ((3 : ℝ) ^ (partitionCoarseData hd hP U hU).reachScale z) ^ (2 * d) := by
    refine Finset.sum_congr rfl fun z _ => ?_
    dsimp [a]
    rw [← pow_mul, mul_comm d 2]
  have hcs' : ∑ z ∈ T, a z * g z ≤ √(∑ z ∈ T, a z ^ 2) * √(∑ z ∈ T, g z ^ 2) := by
    calc ∑ z ∈ T, a z * g z ≤ |∑ z ∈ T, a z * g z| := le_abs_self _
      _ = √((∑ z ∈ T, a z * g z) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ √((∑ z ∈ T, a z ^ 2) * (∑ z ∈ T, g z ^ 2)) := Real.sqrt_le_sqrt hcs
      _ = _ := Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _) _
  have hrestrict : ∑ x ∈ A, |u x - f x| ≤ ∑ x ∈ T, |u x - f x| :=
    Finset.sum_le_sum_of_subset_of_nonneg hA fun _ _ _ => abs_nonneg _
  have hsmooth := sum_abs_cubeAverage_sub_rpow_le A B hN f (s := 1) (by norm_num) hB
  simp only [sub_self, Real.rpow_zero, Real.rpow_one, one_mul] at hsmooth
  have hsmooth' : ∑ x ∈ A, |f x - cubeAverage N f x| ≤ (N : ℝ) * G := by
    have he : (∑ x ∈ A, |f x - cubeAverage N f x|) =
        ∑ x ∈ A, |cubeAverage N f x - f x| := by
      exact Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _
    rw [he]
    exact hsmooth.trans (mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg _))
  have htri : ∑ x ∈ A, |u x - cubeAverage N f x| ≤
      (∑ x ∈ A, |u x - f x|) + ∑ x ∈ A, |f x - cubeAverage N f x| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ => abs_sub_le _ _ _
  have hmain := hrestrict.trans (hcoarse'.trans (mul_le_mul_of_nonneg_left hcs' hC))
  rw [ha2] at hmain
  simpa only [C, T, g, f, mul_assoc] using htri.trans (add_le_add hmain hsmooth')

end Rigidity.Dirichlet
