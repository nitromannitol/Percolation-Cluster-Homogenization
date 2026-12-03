import PercolationClusterHomogenization.Proofs.Continuum.AppendixASubcubeMeanLimit

/-!
# Limits of physical block averages

Coordinatewise strong convergence passes through each finite block sum.
-/

open MeasureTheory Filter LatticeProb.Percolation Rigidity.Percolation Rigidity.Proofs.Multiscale
open scoped ENNReal Topology BigOperators

namespace PercolationClusterHomogenization.Continuum

/-- The normalized sum of squared coordinate means converges at each physical scale. -/
theorem tendsto_appendixAPhysicalSubcube_gradient_mean_sq {d k m : ℕ} (hkm : k ≤ m)
    (g : Fin d → Point d → ℝ) (G : ℕ → Fin d → Point d → ℝ)
    (hg : ∀ i, MemLp (g i) 2 (volume.restrict (appendixACube d m)))
    (hG : ∀ n i, MemLp (G n i) 2 (volume.restrict (appendixACube d m)))
    (hconv : ∀ i, Tendsto (fun n => eLpNorm (G n i - g i) 2
      (volume.restrict (appendixACube d m))) atTop (𝓝 0)) :
    Tendsto (fun n => (((3 : ℝ) ^ (m - k)) ^ d)⁻¹ *
      ∑ j ∈ cube (m - k) (0 : Vertex d), ∑ i : Fin d,
        (appendixAAverage k (appendixAPhysicalSubcube d k j) (G n i)) ^ 2) atTop
      (𝓝 ((((3 : ℝ) ^ (m - k)) ^ d)⁻¹ *
        ∑ j ∈ cube (m - k) (0 : Vertex d), ∑ i : Fin d,
          (appendixAAverage k (appendixAPhysicalSubcube d k j) (g i)) ^ 2)) := by
  apply Filter.Tendsto.const_mul
  apply tendsto_finsetSum
  intro j hj
  apply tendsto_finsetSum
  intro i hi
  exact (tendsto_appendixAPhysicalSubcube_average hkm hj (g i) (fun n => G n i)
    (hg i) (fun n => hG n i) (hconv i)).pow 2

end PercolationClusterHomogenization.Continuum
