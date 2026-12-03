import PercolationClusterHomogenization.Proofs.Continuum.AppendixASquareMeanLimit
import PercolationClusterHomogenization.Proofs.Continuum.AppendixAChildAverages

/-!
# Limits of physical gradient energies

Coordinatewise strong convergence implies convergence of the physical gradient energy.
-/

open MeasureTheory Filter
open scoped ENNReal Topology BigOperators

namespace PercolationClusterHomogenization.Continuum

/-- Strong coordinate convergence passes to the normalized gradient energy. -/
theorem tendsto_appendixACube_gradient_energy {d m : ℕ}
    (g : Fin d → Point d → ℝ) (G : ℕ → Fin d → Point d → ℝ)
    (hg : ∀ i, MemLp (g i) 2 (volume.restrict (appendixACube d m)))
    (hG : ∀ n i, MemLp (G n i) 2 (volume.restrict (appendixACube d m)))
    (hconv : ∀ i, Tendsto (fun n => eLpNorm (G n i - g i) 2
      (volume.restrict (appendixACube d m))) atTop (𝓝 0)) :
    Tendsto (fun n => appendixAAverage m (appendixACube d m)
      (fun x => ∑ i : Fin d, (G n i x) ^ 2)) atTop
      (𝓝 (appendixAAverage m (appendixACube d m)
        (fun x => ∑ i : Fin d, (g i x) ^ 2))) := by
  have ht := (tendsto_finsetSum Finset.univ (fun i _ =>
    tendsto_integral_sq_appendixACube (g i) (fun n => G n i) (hg i)
      (fun n => hG n i) (hconv i))).const_mul ((((3 : ℝ) ^ m) ^ d)⁻¹)
  simpa only [appendixAAverage, smul_eq_mul, integral_finsetSum _
    (fun i _ => (hg i).integrable_sq), integral_finsetSum _
    (fun i _ => (hG _ i).integrable_sq)] using ht

end PercolationClusterHomogenization.Continuum
