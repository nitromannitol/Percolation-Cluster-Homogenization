import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Real oscillation power bounds

An extended nonnegative integral estimate for a squared oscillation gives the corresponding
real integral estimate when the power on the right is integrable.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory
open scoped ENNReal

/-- Convert an extended squared oscillation estimate to a real power integral estimate. -/
theorem integral_sq_sub_le_of_lintegral_rpow_le
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f G : α → ℝ} {c q : ℝ}
    {C : ℝ≥0∞} (hq : 0 < q) (hC : C ≠ ∞)
    (hf : Integrable (fun x => (f x - c) ^ 2) μ)
    (hG : ∀ x, 0 ≤ G x) (hGp : MemLp G (ENNReal.ofReal q) μ)
    (h : (∫⁻ x, ENNReal.ofReal ((f x - c) ^ 2) ∂μ) ≤
      C * (∫⁻ x, (ENNReal.ofReal (G x)) ^ q ∂μ) ^ (2 / q)) :
    Integrable (fun x => (G x) ^ q) μ ∧
      (∫ x, (f x - c) ^ 2 ∂μ) ≤ C.toReal * (∫ x, (G x) ^ q ∂μ) ^ (2 / q) := by
  have hp0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hGi : Integrable (fun x => (G x) ^ q) μ := by
    simpa only [ENNReal.toReal_ofReal hq.le, Real.norm_eq_abs, abs_of_nonneg (hG _)] using
      hGp.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
  refine ⟨hGi, ?_⟩
  have hleft := ofReal_integral_eq_lintegral_ofReal hf
    (Filter.Eventually.of_forall fun x => sq_nonneg (f x - c))
  have hright := ofReal_integral_eq_lintegral_ofReal hGi
    (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (hG x) q)
  have hr : (∫⁻ x, (ENNReal.ofReal (G x)) ^ q ∂μ) =
      ENNReal.ofReal (∫ x, (G x) ^ q ∂μ) := by
    rw [hright]
    apply lintegral_congr
    intro x
    exact ENNReal.ofReal_rpow_of_nonneg (hG x) hq.le
  rw [← hleft, hr] at h
  have hfin : C * ENNReal.ofReal (∫ x, (G x) ^ q ∂μ) ^ (2 / q) ≠ ∞ :=
    ENNReal.mul_ne_top hC (ENNReal.rpow_ne_top_of_nonneg (div_nonneg (by norm_num) hq.le)
      ENNReal.ofReal_ne_top)
  have ht := ENNReal.toReal_mono hfin h
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (integral_nonneg fun x => sq_nonneg (f x - c)),
    ENNReal.toReal_ofReal (integral_nonneg fun x => Real.rpow_nonneg (hG x) q)] at ht
  exact ht

end PercolationClusterHomogenization.Continuum
