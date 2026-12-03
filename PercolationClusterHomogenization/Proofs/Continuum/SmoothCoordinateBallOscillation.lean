import PercolationClusterHomogenization.Proofs.Continuum.SmoothBallOscillation
import PercolationClusterHomogenization.Proofs.Continuum.CubeExteriorDensity

/-!
# Oscillation on coordinate Euclidean balls

The oscillation of a smooth function from its ball average is bounded by the
radial potential of its derivative, with a dimension-dependent coefficient.
-/

open Set MeasureTheory MeasureTheory.Measure Metric
open scoped ENNReal

namespace PercolationClusterHomogenization.Continuum

noncomputable section

/-- The dimension-dependent coefficient in the ball oscillation estimate. -/
def ballOscillationConstant (d : ℕ) : ℝ :=
  (2 : ℝ) ^ d / (d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))

/-- A Euclidean ball has volume equal to the unit-ball volume times the radius to the dimension. -/
theorem euclidean_volume_ball_eq (d : ℕ) (hd : 0 < d)
    (c : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    volume.real (Metric.ball c r) = r ^ d *
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [Measure.real, Measure.real, EuclideanSpace.volume_ball, EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le]

/-- The dimension-dependent coefficient is strictly positive. -/
theorem ballOscillationConstant_pos (d : ℕ) (hd : 0 < d) :
    0 < ballOscillationConstant d := by
  have hm : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  exact div_pos (pow_pos (by norm_num) _) (mul_pos hd' hm)

/-- The scale coefficient in the ball estimate is independent of centre and radius. -/
theorem ball_oscillation_coefficient_eq (d : ℕ) (hd : 0 < d)
    (c : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    (2 * r) ^ d / (d * volume.real (Metric.ball c r)) = ballOscillationConstant d := by
  rw [euclidean_volume_ball_eq d hd c hr]
  unfold ballOscillationConstant
  rw [mul_pow]
  have hrne : r ^ d ≠ 0 := ne_of_gt (pow_pos hr _)
  field_simp

/-- The normalized oscillation estimate on Euclidean balls. -/
theorem ofReal_abs_sub_average_le_ball_potential {d : ℕ} (hd : 0 < d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f)
    {c x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hx : x ∈ Metric.ball c r) :
    IntegrableOn f (Metric.ball c r) ∧
    ENNReal.ofReal |f x - (volume.real (Metric.ball c r))⁻¹ *
      ∫ y in Metric.ball c r, f y| ≤
    ENNReal.ofReal (ballOscillationConstant d) *
      ∫⁻ v in Metric.ball c r,
        ENNReal.ofReal (‖v - x‖ ^ (1 - (d : ℝ))) * ENNReal.ofReal ‖fderiv ℝ f v‖ := by
  refine ⟨(hf.continuous.continuousOn.integrableOn_compact (isCompact_closedBall c r)).mono_set
    Metric.ball_subset_closedBall, ?_⟩
  have hr : 0 < r := Metric.nonempty_ball.mp ⟨x, hx⟩
  have hm : 0 < volume.real (Metric.ball c r) :=
    ENNReal.toReal_pos (measure_ball_pos volume c hr).ne' measure_ball_lt_top.ne
  have h := ofReal_measure_mul_abs_sub_average_le_potential volume hf hx
    (by simpa only [finrank_euclideanSpace_fin] using hd)
  simp only [finrank_euclideanSpace_fin] at h
  have hcoeff : (2 * r) ^ d / d / volume.real (Metric.ball c r) =
      ballOscillationConstant d := by
    rw [← div_mul_eq_div_div, ball_oscillation_coefficient_eq d hd c hr]
  have hdiv := mul_le_mul_right h (ENNReal.ofReal ((volume.real (Metric.ball c r))⁻¹))
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hm.le), ← mul_assoc,
    inv_mul_cancel₀ hm.ne', one_mul] at hdiv
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hm.le)] at hdiv
  rw [show (volume.real (Metric.ball c r))⁻¹ * ((2 * r) ^ d / d) =
    (2 * r) ^ d / d / volume.real (Metric.ball c r) by ring, hcoeff] at hdiv
  exact hdiv

/-- A coordinate Euclidean ball of positive radius has positive finite volume. -/
theorem euclideanBall_volume_pos_ne_top {d : ℕ} (z : Point d) {r : ℝ} (hr : 0 < r) :
    0 < volume.real (euclideanBall z r) ∧ volume (euclideanBall z r) ≠ ⊤ := by
  have hv := (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
    (measurableSet_ball (x := (WithLp.toLp 2 z : EuclideanSpace ℝ (Fin d)))
      (ε := r)).nullMeasurableSet
  change volume (euclideanBall z r) = _ at hv
  constructor
  · rw [Measure.real, hv]
    exact ENNReal.toReal_pos (measure_ball_pos volume _ hr).ne' measure_ball_lt_top.ne
  · rw [hv]
    exact measure_ball_lt_top.ne

/-- The coordinate-ball coefficient depends only on the dimension. -/
theorem euclideanBall_oscillation_coefficient_eq {d : ℕ} (hd : 0 < d)
    (z : Point d) {r : ℝ} (hr : 0 < r) :
    (2 * r) ^ d / (d * volume.real (euclideanBall z r)) = ballOscillationConstant d := by
  have hv : volume.real (euclideanBall z r) =
      volume.real (Metric.ball (WithLp.toLp 2 z : EuclideanSpace ℝ (Fin d)) r) := by
    exact congrArg ENNReal.toReal ((PiLp.volume_preserving_toLp (Fin d)).measure_preimage
      measurableSet_ball.nullMeasurableSet)
  rw [hv]
  exact ball_oscillation_coefficient_eq d hd (WithLp.toLp 2 z) hr

/-- The normalized oscillation estimate in coordinate Euclidean balls. -/
theorem ofReal_abs_sub_euclideanBall_average_le_potential {d : ℕ} (hd : 0 < d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f)
    {z x : Point d} {r : ℝ} (hx : x ∈ euclideanBall z r) :
    IntegrableOn (fun y => f (WithLp.toLp 2 y)) (euclideanBall z r) ∧
    ENNReal.ofReal |f (WithLp.toLp 2 x) - (volume.real (euclideanBall z r))⁻¹ *
      ∫ y in euclideanBall z r, f (WithLp.toLp 2 y)| ≤
    ENNReal.ofReal (ballOscillationConstant d) *
      ∫⁻ v in euclideanBall z r,
        ENNReal.ofReal (‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d)) -
          WithLp.toLp 2 x‖ ^ (1 - (d : ℝ))) *
          ENNReal.ofReal ‖fderiv ℝ f (WithLp.toLp 2 v)‖ := by
  let e : Point d → EuclideanSpace ℝ (Fin d) := WithLp.toLp 2
  have he : MeasurePreserving e := PiLp.volume_preserving_toLp (Fin d)
  have hemb : MeasurableEmbedding e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
  have hv : volume.real (euclideanBall z r) = volume.real (Metric.ball (e z) r) := by
    rw [Measure.real, Measure.real]
    exact congrArg ENNReal.toReal (he.measure_preimage measurableSet_ball.nullMeasurableSet)
  have hi : (∫ y in euclideanBall z r, f (e y)) = ∫ y in Metric.ball (e z) r, f y :=
    he.setIntegral_preimage_emb hemb f _
  have hp : (∫⁻ v in euclideanBall z r,
      ENNReal.ofReal (‖e v - e x‖ ^ (1 - (d : ℝ))) *
        ENNReal.ofReal ‖fderiv ℝ f (e v)‖) =
      ∫⁻ v in Metric.ball (e z) r,
        ENNReal.ofReal (‖v - e x‖ ^ (1 - (d : ℝ))) *
          ENNReal.ofReal ‖fderiv ℝ f v‖ :=
    he.setLIntegral_comp_preimage_emb hemb
      (fun v : EuclideanSpace ℝ (Fin d) =>
        ENNReal.ofReal (‖v - e x‖ ^ (1 - (d : ℝ))) * ENNReal.ofReal ‖fderiv ℝ f v‖)
      (Metric.ball (e z) r)
  have h := ofReal_abs_sub_average_le_ball_potential hd hf (show e x ∈ Metric.ball (e z) r from hx)
  constructor
  · exact (he.integrableOn_comp_preimage hemb).2 h.1
  · rw [hv, hi, hp]
    exact h.2

end
end PercolationClusterHomogenization.Continuum
