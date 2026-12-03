import PercolationClusterHomogenization.Proofs.Continuum.TruncatedRieszKernel
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Scaling of truncated Riesz kernels

Scaling of integrals of powers of the Euclidean norm on balls.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Set
open scoped ENNReal Pointwise

noncomputable section

private theorem integral_ball_norm_rpow_scale {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {R α : ℝ} (hR : 0 < R) :
    (∫ x in Metric.ball (0 : E) R, ‖x‖ ^ (-α) ∂μ) =
      (∫ x in Metric.ball (0 : E) 1, ‖x‖ ^ (-α) ∂μ) *
        R ^ ((Module.finrank ℝ E : ℝ) - α) := by
  have hscale := Measure.setIntegral_comp_smul_of_pos μ
    (fun x : E => ‖x‖ ^ (-α)) (Metric.ball (0 : E) 1) hR
  rw [smul_ball hR.ne', smul_zero, Real.norm_eq_abs, abs_of_pos hR, mul_one] at hscale
  have hlhs : (∫ x in Metric.ball (0 : E) 1, ‖R • x‖ ^ (-α) ∂μ) =
      R ^ (-α) * ∫ x in Metric.ball (0 : E) 1, ‖x‖ ^ (-α) ∂μ := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    dsimp only
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, Real.mul_rpow hR.le (norm_nonneg x)]
  rw [hlhs, smul_eq_mul] at hscale
  have hn : R ^ Module.finrank ℝ E ≠ 0 := pow_ne_zero _ hR.ne'
  have hp : R ^ Module.finrank ℝ E * R ^ (-α) =
      R ^ ((Module.finrank ℝ E : ℝ) - α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hR]
    congr 1
  calc
    _ = (R ^ Module.finrank ℝ E) * ((R ^ Module.finrank ℝ E)⁻¹ *
        ∫ x in Metric.ball (0 : E) R, ‖x‖ ^ (-α) ∂μ) := by
      rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]
    _ = (R ^ Module.finrank ℝ E) * (R ^ (-α) *
        ∫ x in Metric.ball (0 : E) 1, ‖x‖ ^ (-α) ∂μ) := by rw [hscale]
    _ = _ := by rw [← mul_assoc, hp, mul_comm]


/-- Powers of the Euclidean norm scale on coordinate-space balls. -/
theorem integral_euclideanBall_norm_rpow_scale {d : ℕ} {R α : ℝ} (hR : 0 < R) :
    (∫ x in euclideanBall (0 : Point d) R,
      ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ ^ (-α) ∂volume) =
    (∫ x in euclideanBall (0 : Point d) 1,
      ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ ^ (-α) ∂volume) *
        R ^ ((d : ℝ) - α) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hconv (r : ℝ) :
      (∫ x in euclideanBall (0 : Point d) r,
        ‖(WithLp.toLp 2 x : E)‖ ^ (-α) ∂volume) =
      (∫ x in Metric.ball (0 : E) r, ‖x‖ ^ (-α) ∂volume) := by
    simpa only [euclideanBall, WithLp.toLp_zero] using
      (PiLp.volume_preserving_toLp (Fin d)).setIntegral_preimage_emb
        (MeasurableEquiv.toLp 2 (Point d)).measurableEmbedding
        (fun x : E => ‖x‖ ^ (-α)) (Metric.ball 0 r)
  rw [hconv R, hconv 1]
  simpa only [E, finrank_euclideanSpace_fin] using
    (integral_ball_norm_rpow_scale (E := E) volume (α := α) hR)


/-- The kernel power integral is the radial integral, since the origin has measure zero. -/
theorem lintegral_truncatedRieszKernel_rpow_eq {d : ℕ} (hd : 0 < d) {R s : ℝ}
    (hs : 0 < s) (hsub : ((d : ℝ) - 1) * s < d) :
    (∫⁻ x, truncatedRieszKernel d R x ^ s ∂volume) =
      ENNReal.ofReal (∫ x in euclideanBall (0 : Point d) R,
        ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ ^ (-(((d : ℝ) - 1) * s)) ∂volume) := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let B := euclideanBall (0 : Point d) R
  let f : Point d → ℝ := fun x =>
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ ^ (-(((d : ℝ) - 1) * s))
  have hB : MeasurableSet B := measurableSet_ball.preimage (WithLp.measurable_toLp 2 _)
  have hzero : ∀ᵐ x ∂(volume : Measure (Point d)), x ≠ 0 := by
    rw [ae_iff]
    simp
  have hnonneg : ∀ x, 0 ≤ f x := fun x => Real.rpow_nonneg (norm_nonneg _) _
  calc
    _ = ∫⁻ x, B.indicator (fun y => ENNReal.ofReal (f y)) x ∂volume := by
      apply lintegral_congr_ae
      filter_upwards [hzero] with x hx0
      by_cases hx : x ∈ B
      · have hnorm : 0 ≤ ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ := norm_nonneg _
        rw [show truncatedRieszKernel d R x =
          ENNReal.ofReal (‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ ^ (1 - (d : ℝ))) by
            simp [truncatedRieszKernel, B, hx, hx0],
          Set.indicator_of_mem hx,
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hnorm _) hs.le, ← Real.rpow_mul hnorm]
        dsimp [f]
        congr 2
        ring
      · simp [truncatedRieszKernel, B, hx, ENNReal.zero_rpow_of_pos hs]
    _ = ∫⁻ x in B, ENNReal.ofReal (f x) ∂volume := lintegral_indicator hB _
    _ = _ := (ofReal_integral_eq_lintegral_ofReal
      (integrableOn_euclideanBall_norm_rpow hd hsub)
      (Filter.Eventually.of_forall hnonneg)).symm

/-- The radius dependence of the truncated kernel's subcritical power integral. -/
theorem lintegral_truncatedRieszKernel_rpow_scale {d : ℕ} (hd : 0 < d) {R s : ℝ}
    (hR : 0 < R) (hs : 0 < s) (hsub : ((d : ℝ) - 1) * s < d) :
    (∫⁻ x, truncatedRieszKernel d R x ^ s ∂volume) =
      (∫⁻ x, truncatedRieszKernel d 1 x ^ s ∂volume) *
        ENNReal.ofReal (R ^ ((d : ℝ) - ((d : ℝ) - 1) * s)) := by
  rw [lintegral_truncatedRieszKernel_rpow_eq hd hs hsub,
    lintegral_truncatedRieszKernel_rpow_eq hd hs hsub,
    integral_euclideanBall_norm_rpow_scale hR, ENNReal.ofReal_mul]
  exact integral_nonneg (fun x => Real.rpow_nonneg (norm_nonneg _) _)

end
end PercolationClusterHomogenization.Continuum
