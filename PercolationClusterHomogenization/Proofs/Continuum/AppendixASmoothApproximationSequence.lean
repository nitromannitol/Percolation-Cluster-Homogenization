import PercolationClusterHomogenization.Proofs.Continuum.PhysicalCubeSmoothApproximation
import PercolationClusterHomogenization.Proofs.Continuum.AppendixACube

/-!
# Smooth approximation sequences on physical cubes

A weak Sobolev graph admits simultaneous strong approximations of its value and coordinates.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Filter
open scoped ENNReal Topology

/-- Simultaneous square-mean approximation of a weak graph by smooth functions. -/
theorem WeakW1.exists_smooth_sequence_appendixACube {d m : ℕ}
    (u : WeakW1 (appendixACube d m) 2) :
    ∃ f : ℕ → Point d → ℝ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (f n)) ∧
      Tendsto (fun n => eLpNorm (f n - u.value) 2 (volume.restrict (appendixACube d m)))
        atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => eLpNorm (partialDeriv i (f n) - u.grad i) 2
        (volume.restrict (appendixACube d m))) atTop (𝓝 0) := by
  have hex (n : ℕ) := u.exists_smooth_approximation_physical_cube
    (ε := ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _))
  choose f hf hval hgrad using hex
  refine ⟨f, hf, ?_, ?_⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1))
    · intro n; exact bot_le
    · intro n; exact (hval n).le
  · intro i
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1))
    · intro n; exact bot_le
    · intro n; exact (hgrad n i).le

end PercolationClusterHomogenization.Continuum
