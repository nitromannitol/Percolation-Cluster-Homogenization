import PercolationClusterHomogenization.Proofs.Continuum.CubeMeasure

/-!
# Uniform volume bounds for triadic cubes

The continuum cube volume is comparable to the lattice normalization uniformly at every
positive scale.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory
open scoped ENNReal

/-- In positive dimension the scale-zero cube is empty. -/
theorem triadicOpenCube_zero_eq_empty {d : ℕ} (hd : 0 < d) (corner : Point d) :
    triadicOpenCube 0 corner = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have h := hx ⟨0, hd⟩
  simp only [pow_zero, sub_self, add_zero] at h
  exact (lt_asymm h.1 h.2)

/-- At scale zero, every function belongs to every `Lᵖ` class on the cube. -/
theorem memLp_triadicOpenCube_zero {d : ℕ} (hd : 0 < d) (corner : Point d)
    (p : ℝ≥0∞) (f : Point d → ℝ) :
    MemLp f p (volume.restrict (triadicOpenCube 0 corner)) := by
  rw [triadicOpenCube_zero_eq_empty hd, Measure.restrict_empty]
  exact memLp_measure_zero

/-- At scale zero, normalized powers vanish for positive exponents. -/
theorem normalizedPower_triadicOpenCube_zero {d : ℕ} (hd : 0 < d) (corner : Point d)
    (p : ℝ) (hp : 0 < p) (f : Point d → ℝ) :
    normalizedPower 0 (triadicOpenCube 0 corner) p f = 0 := by
  rw [triadicOpenCube_zero_eq_empty hd, normalizedPower, Measure.restrict_empty,
    lintegral_zero_measure, mul_zero, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp)]

/-- At positive scales, the cube volume is at least `2⁻ᵈ` times the lattice normalization. -/
theorem normalization_mul_two_inv_pow_le_volume_triadicOpenCube {d m : ℕ}
    (hm : 0 < m) (corner : Point d) :
    (2 : ℝ≥0∞)⁻¹ ^ d * cubeNormalization d m ≤ volume (triadicOpenCube m corner) := by
  have hpow : (3 : ℝ) ≤ 3 ^ m := by
    simpa only [pow_one] using
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (show 1 ≤ m by omega))
  have hbase : (2 : ℝ≥0∞)⁻¹ * (3 : ℝ≥0∞) ^ m ≤
      ENNReal.ofReal ((3 : ℝ) ^ m - 1) := by
    calc
      _ = ENNReal.ofReal ((3 : ℝ) ^ m / 2) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_pow (by norm_num)]
        norm_num [div_eq_mul_inv, mul_comm]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
  rw [volume_triadicOpenCube, cubeNormalization, Nat.mul_comm d m, pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hbase d

end PercolationClusterHomogenization.Continuum
