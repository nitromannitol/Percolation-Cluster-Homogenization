import PercolationClusterHomogenization.Proofs.Continuum.CubeMeasure

/-!
# Normalized powers and restricted volume

The same lattice normalization can be factored out on arbitrary sets.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Set
open scoped ENNReal

/-- A normalized power is a fixed multiple of the restricted-volume Lᵖ norm. -/
theorem normalizedPower_eq_mul_eLpNorm {d : ℕ} (m : ℕ) (U : Set (Point d))
    (p : ℝ) (hp : 0 < p) (g : Point d → ℝ) :
    normalizedPower m U p g =
      (cubeNormalization d m)⁻¹ ^ (1 / p) * eLpNorm g (ENNReal.ofReal p) (volume.restrict U) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top]
  rw [ENNReal.toReal_ofReal hp.le, normalizedPower,
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le)]
  congr 2
  apply lintegral_congr
  intro x
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]

/-- A restricted-volume L² bound transfers to normalized powers at a common scale. -/
theorem normalizedPower_two_le_of_eLpNorm_le {d : ℕ} (m : ℕ)
    (U V : Set (Point d)) (f g : Point d → ℝ) (C : ℝ≥0∞)
    (h : eLpNorm f (ENNReal.ofReal 2) (volume.restrict U) ≤
      C * eLpNorm g (ENNReal.ofReal 2) (volume.restrict V)) :
    normalizedPower m U 2 f ≤ C * normalizedPower m V 2 g := by
  rw [normalizedPower_eq_mul_eLpNorm m U 2 (by norm_num),
    normalizedPower_eq_mul_eLpNorm m V 2 (by norm_num)]
  calc
    _ ≤ (cubeNormalization d m)⁻¹ ^ (1 / (2 : ℝ)) *
        (C * eLpNorm g (ENNReal.ofReal 2) (volume.restrict V)) := mul_le_mul_right h _
    _ = _ := by ac_rfl

end PercolationClusterHomogenization.Continuum
