import PercolationClusterHomogenization.Proofs.Continuum.ZeroSetMeanControl
import PercolationClusterHomogenization.Proofs.Continuum.CubeExteriorDensity

/-!
# Boundary oscillation control for cubes

The zero extension of a cube function is controlled by its oscillation on balls
centred outside the cube.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The zero extension of a cube function is controlled by its oscillation on
any ball centred outside the cube. -/
theorem integral_sq_indicator_le_of_not_mem_triadicOpenCube {d : ℕ} (hd : 0 < d)
    {k : ℕ} {a z : Point d} (hz : z ∉ triadicOpenCube k a) {r : ℝ} (hr : 0 < r)
    (u : WeakW1 (triadicOpenCube k a) 2) (m : ℝ) :
    (∫ x in euclideanBall z r, (triadicOpenCube k a).indicator u.value x ^ 2) ≤
      2 * (1 + ((1 / 2 : ℝ) ^ d)⁻¹) *
        ∫ x in euclideanBall z r, ((triadicOpenCube k a).indicator u.value x - m) ^ 2 := by
  have hu : MemLp ((triadicOpenCube k a).indicator u.value) 2
      (volume.restrict (euclideanBall z r)) :=
    ((memLp_indicator_iff_restrict (isOpen_triadicOpenCube k a).measurableSet).2
      u.value_memLp).mono_measure Measure.restrict_le_self
  apply integral_sq_le_of_ae_eq_zero_on volume (volume_euclideanBall_ne_top hd z r)
    sdiff_subset (by positivity) (volume_euclideanBall_sdiff_triadicOpenCube hd hz hr) hu
  apply ae_restrict_of_ae_restrict_of_subset (show
    euclideanBall z r \ triadicOpenCube k a ⊆ (triadicOpenCube k a)ᶜ from sdiff_subset_compl _ _)
  apply ae_restrict_of_forall_mem (isOpen_triadicOpenCube k a).measurableSet.compl
  intro x hx
  simp only [Set.indicator_of_notMem hx]

end
end PercolationClusterHomogenization.Continuum
