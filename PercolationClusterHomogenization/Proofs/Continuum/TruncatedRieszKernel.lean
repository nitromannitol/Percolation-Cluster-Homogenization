import PercolationClusterHomogenization.Proofs.Continuum.CubeExteriorDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Truncated Riesz kernels

Measurability and integrability of truncated Riesz kernels on coordinate space.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The positive Riesz kernel truncated to a Euclidean ball and set to zero at the origin. -/
def truncatedRieszKernel (d : ℕ) (R : ℝ) (x : Point d) : ℝ≥0∞ := by
  classical
  exact if x ∈ euclideanBall 0 R ∧ x ≠ 0 then
    ENNReal.ofReal (‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ ^ (1 - (d : ℝ)))
  else 0

private theorem measurable_real_rpow_const (p : ℝ) : Measurable (fun x : ℝ => x ^ p) := by
  apply measurable_of_continuousOn_compl_singleton 0
  intro x hx
  exact (Real.continuousAt_rpow_const x p (Or.inl hx)).continuousWithinAt

/-- The truncated Riesz kernel is measurable. -/
theorem measurable_truncatedRieszKernel (d : ℕ) (R : ℝ) :
    Measurable (truncatedRieszKernel d R) := by
  have hm : Measurable (fun x : Point d =>
      ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖) :=
    continuous_norm.measurable.comp (WithLp.measurable_toLp 2 _)
  have hb : MeasurableSet (euclideanBall (0 : Point d) R) :=
    measurableSet_ball.preimage (WithLp.measurable_toLp 2 _)
  classical
  change Measurable (fun x : Point d =>
    if x ∈ euclideanBall 0 R ∩ {0}ᶜ then
      ENNReal.ofReal (‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ ^ (1 - (d : ℝ)))
    else 0)
  exact ((measurable_real_rpow_const (1 - (d : ℝ))).comp hm).ennreal_ofReal.ite
    (hb.inter (measurableSet_singleton 0).compl) measurable_const


/-- A power of the Euclidean norm below the dimension is integrable on a ball. -/
theorem integrableOn_euclideanBall_norm_rpow {d : ℕ} (hd : 0 < d) {α R : ℝ}
    (hα : α < d) :
    IntegrableOn (fun x : Point d =>
      ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ ^ (-α))
      (euclideanBall 0 R) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hdim : 1 ≤ Module.finrank ℝ E := by simpa [E] using (show 1 ≤ d from hd)
  have ha : α < (Module.finrank ℝ E : ℝ) := by simpa [E] using hα
  have hm : AEStronglyMeasurable (fun x : E => ‖x‖ ^ (-α)) volume :=
    ((measurable_real_rpow_const _).comp continuous_norm.measurable).aestronglyMeasurable
  have hi : IntegrableOn (fun x : E => ‖x‖ ^ (-α)) (Metric.ball 0 R) volume := by
    apply integrableOn_ball_of_norm_le_rpow (C := 1) hdim ha _ hm
    filter_upwards with x
    simpa only [Real.norm_eq_abs, one_mul] using
      (le_of_eq (abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) (-α))))
  have ht := (PiLp.volume_preserving_toLp (Fin d)).integrableOn_comp_preimage
    (MeasurableEquiv.toLp 2 (Point d)).measurableEmbedding (f := fun x : E => ‖x‖ ^ (-α))
    (s := Metric.ball 0 R)
  simpa [euclideanBall, E, Function.comp_def] using ht.mpr hi

/-- The truncated Riesz kernel has finite `s`-power integral in the subcritical range. -/
theorem lintegral_truncatedRieszKernel_rpow_lt_top {d : ℕ} (hd : 0 < d) {R s : ℝ}
    (hs : 0 < s) (hsub : ((d : ℝ) - 1) * s < d) :
    (∫⁻ x, truncatedRieszKernel d R x ^ s ∂volume) < ∞ := by
  classical
  let g : Point d → ℝ := fun x =>
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ ^ (-(((d : ℝ) - 1) * s))
  have hg : IntegrableOn g (euclideanBall 0 R) :=
    integrableOn_euclideanBall_norm_rpow hd hsub
  have hn : 0 ≤ᵐ[volume.restrict (euclideanBall (0 : Point d) R)] g :=
    Filter.Eventually.of_forall (fun x => Real.rpow_nonneg (norm_nonneg _) _)
  have hf : (∫⁻ x in euclideanBall (0 : Point d) R, ENNReal.ofReal (g x) ∂volume) < ∞ :=
    (hasFiniteIntegral_iff_ofReal hn).mp hg.hasFiniteIntegral
  have hb : MeasurableSet (euclideanBall (0 : Point d) R) :=
    measurableSet_ball.preimage (WithLp.measurable_toLp 2 _)
  calc
    _ ≤ ∫⁻ x, (euclideanBall (0 : Point d) R).indicator (fun x => ENNReal.ofReal (g x)) x ∂volume := by
      apply lintegral_mono
      intro x
      dsimp only
      by_cases hx : x ∈ euclideanBall (0 : Point d) R
      · by_cases hx0 : x = 0
        · simp [truncatedRieszKernel, hx0, ENNReal.zero_rpow_of_pos hs]
        · have hnorm : 0 < ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ := by
            exact norm_pos_iff.mpr ((WithLp.toLp_eq_zero 2).not.mpr hx0)
          rw [show truncatedRieszKernel d R x =
            ENNReal.ofReal (‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ ^ (1 - (d : ℝ))) by
              simp [truncatedRieszKernel, hx, hx0], Set.indicator_of_mem hx]
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hnorm.le _) hs.le,
            ← Real.rpow_mul hnorm.le]
          apply le_of_eq
          dsimp [g]
          congr 2
          ring
      · simp [truncatedRieszKernel, hx, ENNReal.zero_rpow_of_pos hs]
    _ = _ := lintegral_indicator hb _
    _ < ∞ := hf

end
end PercolationClusterHomogenization.Continuum
