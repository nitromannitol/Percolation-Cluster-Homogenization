import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Squared magnitudes and Lebesgue norms

A bound for squared magnitudes at exponent `1 + ε` yields a bound for the
magnitudes at exponent `2 * (1 + ε)`.
-/

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The Lebesgue seminorm of a square is the square of the seminorm at twice the exponent. -/
theorem eLpNorm_sq_eq (U : α → ℝ) {p : ℝ} (hp : 0 ≤ p) :
    eLpNorm (fun x => U x ^ 2) (ENNReal.ofReal p) μ =
      (eLpNorm U (ENNReal.ofReal (2 * p)) μ) ^ 2 := by
  have h := eLpNorm_norm_rpow (μ := μ) (p := ENNReal.ofReal p) U (q := 2) (by norm_num)
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, ENNReal.rpow_two] at h
  rw [← ENNReal.ofReal_mul hp] at h
  simpa only [mul_comm] using h

/-- A squared-norm estimate implies the corresponding estimate for magnitudes. -/
theorem eLpNorm_le_of_eLpNorm_sq_le {U F : α → ℝ} {ε : ℝ} (hε : 0 < ε)
    {K A : ℝ≥0∞}
    (h : eLpNorm (fun x => U x ^ 2) (ENNReal.ofReal (1 + ε)) μ ≤
      K * (A + eLpNorm (fun x => F x ^ 2) (ENNReal.ofReal (1 + ε)) μ)) :
    eLpNorm U (ENNReal.ofReal (2 * (1 + ε))) μ ≤
      K ^ (1 / 2 : ℝ) * (A ^ (1 / 2 : ℝ) +
        eLpNorm F (ENNReal.ofReal (2 * (1 + ε))) μ) := by
  have hp : 0 ≤ 1 + ε := by linarith
  rw [eLpNorm_sq_eq U hp, eLpNorm_sq_eq F hp] at h
  have hs := ENNReal.rpow_le_rpow h (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at hs
  have hr (a : ℝ≥0∞) : (a ^ 2) ^ (1 / 2 : ℝ) = a := by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  rw [hr] at hs
  calc
    _ ≤ K ^ (1 / 2 : ℝ) * (A + (eLpNorm F (ENNReal.ofReal (2 * (1 + ε))) μ) ^ 2) ^ (1 / 2 : ℝ) := hs
    _ ≤ _ := by
      gcongr
      calc
        _ ≤ A ^ (1 / 2 : ℝ) + ((eLpNorm F (ENNReal.ofReal (2 * (1 + ε))) μ) ^ 2) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)
        _ = _ := by rw [hr]

/-- Finite data in the squared estimate give membership in the higher Lebesgue space. -/
theorem memLp_of_eLpNorm_sq_le {U F : α → ℝ} {ε : ℝ} (hε : 0 < ε)
    {K A : ℝ≥0∞} (hK : K < ∞) (hA : A < ∞)
    (hF : MemLp F (ENNReal.ofReal (2 * (1 + ε))) μ)
    (hU : AEStronglyMeasurable U μ)
    (h : eLpNorm (fun x => U x ^ 2) (ENNReal.ofReal (1 + ε)) μ ≤
      K * (A + eLpNorm (fun x => F x ^ 2) (ENNReal.ofReal (1 + ε)) μ)) :
    MemLp U (ENNReal.ofReal (2 * (1 + ε))) μ := by
  refine ⟨hU, (eLpNorm_le_of_eLpNorm_sq_le hε h).trans_lt ?_⟩
  have hKr : K ^ (1 / 2 : ℝ) < ∞ := ENNReal.rpow_lt_top_of_nonneg (by norm_num) hK.ne
  have hAr : A ^ (1 / 2 : ℝ) < ∞ := ENNReal.rpow_lt_top_of_nonneg (by norm_num) hA.ne
  exact ENNReal.mul_lt_top hKr (ENNReal.add_lt_top.mpr ⟨hAr, hF.2⟩)

end MeasureTheory
