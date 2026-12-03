import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic

/-!
# Positive convolution estimates

A pointwise estimate for products of nonnegative functions, used in Young's inequality.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory
open scoped ENNReal

/-- The squared integral of a product is controlled by a weighted integral and the two
power integrals at conjugate Young exponents. -/
theorem lintegral_mul_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    {q s : ℝ} (hq1 : 1 < q) (hq2 : q < 2) (hs1 : 1 < s) (hs2 : s < 2)
    (hqs : 1 / q + 1 / s = 3 / 2) :
    (∫⁻ y, f y * g y ∂μ) ^ 2 ≤
      (∫⁻ y, f y ^ q * g y ^ s ∂μ) *
        (∫⁻ y, f y ^ q ∂μ) ^ (2 / q - 1) *
        (∫⁻ y, g y ^ s ∂μ) ^ (2 / s - 1) := by
  have hq0 : 0 < q := by linarith
  have hs0 : 0 < s := by linarith
  have ha : 0 ≤ 2 / q - 1 := by rw [sub_nonneg, le_div_iff₀ hq0]; linarith
  have hb : 0 ≤ 2 / s - 1 := by rw [sub_nonneg, le_div_iff₀ hs0]; linarith
  have hab : (2 / q - 1) + (2 / s - 1) = 1 := by
    simp only [div_eq_mul_inv] at hqs ⊢
    linarith
  let A : α → ℝ≥0∞ := fun y => f y ^ (q / 2) * g y ^ (s / 2)
  let B : α → ℝ≥0∞ := fun y => f y ^ (1 - q / 2) * g y ^ (1 - s / 2)
  have hA : AEMeasurable A μ := (hf.pow_const _).mul (hg.pow_const _)
  have hB : AEMeasurable B μ := (hf.pow_const _).mul (hg.pow_const _)
  have hprod : ∀ y, A y * B y = f y * g y := by
    intro y
    dsimp [A, B]
    rw [mul_mul_mul_comm, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by linarith),
      ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by linarith)]
    simp only [show q / 2 + (1 - q / 2) = 1 by ring,
      show s / 2 + (1 - s / 2) = 1 by ring, ENNReal.rpow_one]
  have hA2 : ∀ y, A y ^ (2 : ℝ) = f y ^ q * g y ^ s := by
    intro y
    dsimp [A]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul]
    congr 1 <;> congr 1 <;> ring
  have hB2 : ∀ y, B y ^ (2 : ℝ) =
      (f y ^ q) ^ (2 / q - 1) * (g y ^ s) ^ (2 / s - 1) := by
    intro y
    dsimp [B]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    congr 1 <;> congr 1 <;> field_simp
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hA hB
  have hsecond := ENNReal.lintegral_mul_norm_pow_le (hf.pow_const q) (hg.pow_const s) ha hb hab
  have hsq := pow_le_pow_left' hholder 2
  simp only [Pi.mul_apply, hprod] at hsq
  simp only [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at hsq
  norm_num only [Nat.cast_ofNat, show (1 : ℝ) / 2 * 2 = 1 by norm_num,
    ENNReal.rpow_one, ENNReal.rpow_natCast] at hsq
  simp_rw [hA2, hB2] at hsq
  rw [show (2 : ℝ) = ↑(2 : ℕ) by norm_num, ENNReal.rpow_natCast] at hsq
  calc
    _ ≤ (∫⁻ a, f a ^ q * g a ^ s ∂μ) *
        (∫⁻ a, (f a ^ q) ^ (2 / q - 1) * (g a ^ s) ^ (2 / s - 1) ∂μ) := by
      exact hsq
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_right hsecond _

end PercolationClusterHomogenization.Continuum
