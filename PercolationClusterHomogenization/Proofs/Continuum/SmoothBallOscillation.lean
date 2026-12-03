import PercolationClusterHomogenization.Proofs.Continuum.SmoothBallSegment
import PercolationClusterHomogenization.Proofs.Continuum.SmoothBallSegmentPotential
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Smooth ball oscillation

A smooth function's oscillation from its ball average is controlled by the radial
potential of its derivative.
-/

open Set MeasureTheory MeasureTheory.Measure Metric AffineMap
open scoped ENNReal Interval

namespace PercolationClusterHomogenization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- The pointwise oscillation from a ball average is controlled by a radial potential. -/
theorem ofReal_measure_mul_abs_sub_average_le_potential
    (μ : Measure E) [IsAddHaarMeasure μ] {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    {c x : E} {r : ℝ} (hx : x ∈ ball c r) (hd : 0 < Module.finrank ℝ E) :
    ENNReal.ofReal (μ.real (ball c r) * |f x - (μ.real (ball c r))⁻¹ *
      ∫ y in ball c r, f y ∂μ|) ≤
    ENNReal.ofReal ((2 * r) ^ Module.finrank ℝ E / Module.finrank ℝ E) *
      ∫⁻ v in ball c r,
        ENNReal.ofReal (‖v - x‖ ^ (1 - (Module.finrank ℝ E : ℝ))) *
          ENNReal.ofReal ‖fderiv ℝ f v‖ ∂μ := by
  have hr : 0 < r := nonempty_ball.mp ⟨x, hx⟩
  have hm : 0 < μ.real (ball c r) := by
    exact ENNReal.toReal_pos (measure_ball_pos μ c hr).ne' measure_ball_lt_top.ne
  have hfi : IntegrableOn f (ball c r) μ :=
    (hf.continuous.continuousOn.integrableOn_compact (isCompact_closedBall c r)).mono_set
      ball_subset_closedBall
  have hci : IntegrableOn (fun _ : E => f x) (ball c r) μ :=
    integrableOn_const (measure_ball_lt_top.ne)
  have hdiff : IntegrableOn (fun y => f x - f y) (ball c r) μ := hci.sub hfi
  have heq : μ.real (ball c r) * (f x - (μ.real (ball c r))⁻¹ *
      ∫ y in ball c r, f y ∂μ) = ∫ y in ball c r, (f x - f y) ∂μ := by
    rw [integral_sub hci hfi, integral_const, measureReal_restrict_apply_univ,
      smul_eq_mul]
    field_simp [hm.ne']
  have havg : μ.real (ball c r) * |f x - (μ.real (ball c r))⁻¹ *
      ∫ y in ball c r, f y ∂μ| ≤ ∫ y in ball c r, |f x - f y| ∂μ := by
    calc
      _ = |μ.real (ball c r) * (f x - (μ.real (ball c r))⁻¹ *
          ∫ y in ball c r, f y ∂μ)| := by rw [abs_mul, abs_of_pos hm]
      _ = |∫ y in ball c r, (f x - f y) ∂μ| := by rw [heq]
      _ ≤ _ := by
        simpa only [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm (μ := μ.restrict (ball c r)) (fun y => f x - f y))
  calc
    _ ≤ ENNReal.ofReal (∫ y in ball c r, |f x - f y| ∂μ) := ENNReal.ofReal_le_ofReal havg
    _ = ∫⁻ y in ball c r, ENNReal.ofReal |f x - f y| ∂μ :=
      ofReal_integral_eq_lintegral_ofReal hdiff.abs (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    _ ≤ ∫⁻ y in ball c r, ∫⁻ t in Ioc (0 : ℝ) 1,
        ENNReal.ofReal ‖y - x‖ * ENNReal.ofReal ‖fderiv ℝ f (lineMap x y t)‖ ∂volume ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      obtain ⟨hi, hb⟩ := abs_sub_le_norm_sub_mul_integral_fderiv_of_mem_ball
        hf.contDiffOn hx hy
      calc
        _ ≤ ENNReal.ofReal (‖y - x‖ * ∫ t in (0 : ℝ)..1,
            ‖fderiv ℝ f (lineMap x y t)‖) := by
          apply ENNReal.ofReal_le_ofReal
          simpa only [norm_sub_rev] using hb
        _ = _ := by
          rw [ENNReal.ofReal_mul (norm_nonneg _), intervalIntegral.integral_of_le zero_le_one,
            ofReal_integral_eq_lintegral_ofReal hi.1 (Filter.Eventually.of_forall fun _ => norm_nonneg _),
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ _ := lintegral_ball_segment_le_potential μ hx hd _
      ((hf.continuous_fderiv (by norm_num)).norm.measurable.ennreal_ofReal)

end PercolationClusterHomogenization
