import PercolationClusterHomogenization.Proofs.Continuum.InteriorHessianEnergyBound
import PercolationClusterHomogenization.Proofs.Continuum.NormalizedPowerVolume

/-!
# Normalized square energies

Square-integral estimates transfer to normalized powers at a common outer scale.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory
open scoped ENNReal

/-- Squaring the normalized L² power recovers the normalized square integral. -/
theorem normalizedPower_two_sq {d : ℕ} (m : ℕ) (U : Set (Point d)) (f : Point d → ℝ)
    (hf : Integrable (fun x => f x ^ 2) (volume.restrict U)) :
    normalizedPower m U 2 f ^ 2 =
      (cubeNormalization d m)⁻¹ * ENNReal.ofReal (∫ x in U, f x ^ 2) := by
  unfold normalizedPower
  simp only [Real.rpow_two, sq_abs]
  rw [← ofReal_integral_eq_lintegral_ofReal hf (Filter.Eventually.of_forall fun x => sq_nonneg _)]
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

/-- A square energy estimate transfers to normalized powers at the same scale. -/
theorem normalizedPower_two_le_of_integral_sq_le {d : ℕ} (m : ℕ)
    (U V : Set (Point d)) (f g : Point d → ℝ) (D K : ℝ)
    (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hf : Integrable (fun x => f x ^ 2) (volume.restrict U))
    (hg : Integrable (fun x => g x ^ 2) (volume.restrict V))
    (h : D ^ 2 * (∫ x in U, f x ^ 2) ≤ K ^ 2 * ∫ x in V, g x ^ 2) :
    ENNReal.ofReal D * normalizedPower m U 2 f ≤
      ENNReal.ofReal K * normalizedPower m V 2 g := by
  apply (ENNReal.pow_le_pow_left_iff (n := 2) (by norm_num)).1
  rw [mul_pow, mul_pow, normalizedPower_two_sq m U f hf, normalizedPower_two_sq m V g hg]
  have hh := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_mul (sq_nonneg D), ENNReal.ofReal_mul (sq_nonneg K),
    ENNReal.ofReal_pow hD, ENNReal.ofReal_pow hK] at hh
  calc
    _ = (cubeNormalization d m)⁻¹ * (ENNReal.ofReal D ^ 2 *
        ENNReal.ofReal (∫ x in U, f x ^ 2)) := by ac_rfl
    _ ≤ (cubeNormalization d m)⁻¹ * (ENNReal.ofReal K ^ 2 *
        ENNReal.ofReal (∫ x in V, g x ^ 2)) := mul_le_mul_right hh _
    _ = _ := by ac_rfl

end PercolationClusterHomogenization.Continuum
