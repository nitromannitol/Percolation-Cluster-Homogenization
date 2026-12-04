import Mathlib

/-!
# Triadic interior scales

The inner cube of side `3^m - 3^l` has a boundary margin comparable to `3^l`,
and its side is comparable to the outer lattice scale.
-/

namespace PercolationClusterHomogenization.Continuum

/-- The paper's inner scale has a positive comparable margin and a comparable side
when `1 ≤ l < m`. -/
theorem triadic_inner_scale_bounds {l m : ℕ} (hl : 1 ≤ l) (hlm : l < m) :
    (3 : ℝ) ^ l ≤ 3 * (((3 : ℝ) ^ l - 1) / 2) ∧
      (2 / 3 : ℝ) * (3 : ℝ) ^ m ≤ (3 : ℝ) ^ m - (3 : ℝ) ^ l := by
  have hlow : (3 : ℝ) ≤ (3 : ℝ) ^ l := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hl
  have hscale : 3 * (3 : ℝ) ^ l ≤ (3 : ℝ) ^ m := by
    calc
      _ = (3 : ℝ) ^ (l + 1) := by rw [pow_succ, mul_comm]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlm)
  constructor <;> linarith

end PercolationClusterHomogenization.Continuum
