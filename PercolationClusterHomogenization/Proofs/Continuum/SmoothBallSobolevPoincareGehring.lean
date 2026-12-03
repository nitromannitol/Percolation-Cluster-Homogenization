import PercolationClusterHomogenization.Proofs.Continuum.SmoothCoordinateBallOscillation
import PercolationClusterHomogenization.Proofs.Continuum.BallRieszPotentialGehring

/-!
# Smooth Sobolev–Poincaré inequality at the Gehring exponent

A squared oscillation estimate on Euclidean balls.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Smooth functions satisfy the Gehring-exponent Sobolev–Poincaré inequality on balls. -/
theorem lintegral_smooth_euclideanBall_oscillation_sq_le_gehring {d : ℕ} (hd : 2 ≤ d) :
    let q : ℝ := 2 * (d : ℝ) / ((d : ℝ) + 1)
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (z : Point d) (r : ℝ), 0 < r →
      ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 1 f →
      IntegrableOn (fun y => f (WithLp.toLp 2 y)) (euclideanBall z r) ∧
      (∫⁻ x in euclideanBall z r,
        (ENNReal.ofReal |f (WithLp.toLp 2 x) -
          (volume.real (euclideanBall z r))⁻¹ *
            ∫ y in euclideanBall z r, f (WithLp.toLp 2 y)|) ^ 2 ∂volume) ≤
      C * ENNReal.ofReal (2 * r) *
        (∫⁻ v in euclideanBall z r,
          (ENNReal.ofReal ‖fderiv ℝ f (WithLp.toLp 2 v)‖) ^ q ∂volume) ^ (2 / q) := by
  classical
  dsimp only
  obtain ⟨C, hC, hbound⟩ := lintegral_ball_riesz_sq_le_gehring hd
  let q : ℝ := 2 * (d : ℝ) / ((d : ℝ) + 1)
  let A : ℝ≥0∞ := ENNReal.ofReal (ballOscillationConstant d) ^ 2
  refine ⟨A * C, ENNReal.mul_lt_top (by simp [A]) hC, ?_⟩
  intro z r hr f hf
  have hd0 : 0 < d := by omega
  have hz : z ∈ euclideanBall z r := by
    change dist (WithLp.toLp 2 z : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 z) < r
    simpa using hr
  refine ⟨(ofReal_abs_sub_euclideanBall_average_le_potential hd0 hf hz).1, ?_⟩
  let G : Point d → ℝ≥0∞ := fun v => ENNReal.ofReal ‖fderiv ℝ f (WithLp.toLp 2 v)‖
  let P : Point d → ℝ≥0∞ := fun x => ∫⁻ v in euclideanBall z r,
    ENNReal.ofReal (‖(WithLp.toLp 2 (x - v) : EuclideanSpace ℝ (Fin d))‖ ^
      (1 - (d : ℝ))) * G v ∂volume
  have hG : Measurable G :=
    ((hf.continuous_fderiv (by norm_num)).norm.measurable.comp
      (WithLp.measurable_toLp 2 _)).ennreal_ofReal
  have hpoint (x : Point d) (hx : x ∈ euclideanBall z r) :
      ENNReal.ofReal |f (WithLp.toLp 2 x) - (volume.real (euclideanBall z r))⁻¹ *
        ∫ y in euclideanBall z r, f (WithLp.toLp 2 y)| ≤
        ENNReal.ofReal (ballOscillationConstant d) * P x := by
    have h := (ofReal_abs_sub_euclideanBall_average_le_potential hd0 hf hx).2
    simpa only [P, G, WithLp.toLp_sub, norm_sub_rev] using h
  have hA : A ≠ ∞ := ne_of_lt (by simp [A])
  calc
    _ ≤ ∫⁻ x in euclideanBall z r, A * P x ^ 2 ∂volume := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (measurableSet_ball.preimage
        (WithLp.measurable_toLp 2 _))] with x hx
      simpa only [A, mul_pow] using (pow_le_pow_left' (hpoint x hx) 2)
    _ = A * ∫⁻ x in euclideanBall z r, P x ^ 2 ∂volume :=
      lintegral_const_mul' A _ hA
    _ ≤ A * (C * ENNReal.ofReal (2 * r) *
        (∫⁻ v in euclideanBall z r, G v ^ q ∂volume) ^ (2 / q)) :=
      mul_le_mul_right (hbound z r hr G hG) A
    _ = _ := by simp only [G, q]; ring

end
end PercolationClusterHomogenization.Continuum
