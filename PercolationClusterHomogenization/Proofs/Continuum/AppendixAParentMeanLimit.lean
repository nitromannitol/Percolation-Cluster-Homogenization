import PercolationClusterHomogenization.Proofs.Continuum.AppendixASubcubeMeanLimit

/-!
# Convergence of physical cube means

Strong convergence controls the mean on the parent physical cube.
-/

open MeasureTheory Filter LatticeProb.Percolation Rigidity.Percolation Rigidity.Proofs.Multiscale
open scoped ENNReal Topology

namespace PercolationClusterHomogenization.Continuum

/-- The physical cube mean is continuous under strong square-mean convergence. -/
theorem tendsto_appendixACube_average {d m : ℕ} (f : Point d → ℝ)
    (F : ℕ → Point d → ℝ)
    (hf : MemLp f 2 (volume.restrict (appendixACube d m)))
    (hF : ∀ n, MemLp (F n) 2 (volume.restrict (appendixACube d m)))
    (hconv : Tendsto (fun n => eLpNorm (F n - f) 2 (volume.restrict (appendixACube d m)))
      atTop (𝓝 0)) :
    Tendsto (fun n => appendixAAverage m (appendixACube d m) (F n)) atTop
      (𝓝 (appendixAAverage m (appendixACube d m) f)) := by
  have hj : (0 : Vertex d) ∈ cube (m - m) (0 : Vertex d) := by
    rw [mem_cube_iff]
    intro i
    simp
  have ht := tendsto_appendixAPhysicalSubcube_average (le_refl m) hj f F hf hF hconv
  have hs : appendixAPhysicalSubcube d m (0 : Vertex d) = appendixACube d m := by
    have hz : (fun a : Fin d => (3 : ℝ) ^ m * ((0 : Vertex d) a : ℝ)) = 0 := by
      ext i
      simp
    simp only [appendixAPhysicalSubcube, hz, add_zero, Set.image_id']
  simpa only [hs] using ht

end PercolationClusterHomogenization.Continuum
