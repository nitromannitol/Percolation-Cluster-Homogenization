module

public import PercolationClusterHomogenization.Proofs.Continuum.Gehring.Measure.AxisBoxVolume
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Cube volume normalization for reverse Hölder estimates

The exact factor relating the integral on the larger cube to its normalized
average, multiplied by the volume of the smaller cube.
-/

namespace PDE

open MeasureTheory

/-- Exact conversion from a power of a cube average to a power of its integral. -/
theorem volume_centeredAxisCube_mul_div_rpow {d : ℕ} (hd : 0 < d)
    (z : Vec d) {r J : ℝ} (hr : 0 < r) (hJ : 0 ≤ J) :
    (volume (centeredAxisCube z r)).toReal *
        (J / (volume (centeredAxisCube z (2 * r))).toReal) ^
          (((d : ℝ) + 1) / d) =
      ((2 : ℝ) ^ d / 4 ^ (d + 1)) / r * J ^ (((d : ℝ) + 1) / d) := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have hp : ((4 * r) ^ d) ^ (((d : ℝ) + 1) / d) = (4 * r) ^ (d + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have he : (d : ℝ) * (((d : ℝ) + 1) / d) = (d + 1 : ℕ) := by
      push_cast
      field_simp
    rw [he, Real.rpow_natCast]
  rw [volume_centeredAxisCube_toReal z hr.le,
    volume_centeredAxisCube_toReal z (by positivity : 0 ≤ 2 * r)]
  have hscale : 2 * (2 * r) = 4 * r := by ring
  rw [hscale, Real.div_rpow hJ (by positivity), hp]
  simp only [mul_pow, pow_succ]
  have hr0 : r ≠ 0 := ne_of_gt hr
  have h4 : (4 : ℝ) ^ d ≠ 0 := pow_ne_zero _ (by norm_num)
  have hrpow : r ^ d ≠ 0 := pow_ne_zero _ hr0
  field_simp

end PDE
