import PercolationClusterHomogenization.Proofs.Continuum.TruncatedRieszPotential

/-!
# Riesz potentials on balls

Comparison with the truncated convolution and its squared integral estimate.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- On a ball, the radial potential is the convolution of the zero extension
with the kernel truncated at twice the radius. -/
theorem lintegral_ball_riesz_eq_truncated {d : ℕ} (hd : 0 < d)
    {z x : Point d} {r : ℝ} (hx : x ∈ euclideanBall z r) (G : Point d → ℝ≥0∞) :
    (∫⁻ v in euclideanBall z r,
      ENNReal.ofReal (‖(WithLp.toLp 2 (x - v) : EuclideanSpace ℝ (Fin d))‖ ^
        (1 - (d : ℝ))) * G v ∂volume) =
    ∫⁻ v, (euclideanBall z r).indicator G v * truncatedRieszKernel d (2 * r) (x - v) ∂volume := by
  classical
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let B := euclideanBall z r
  have hB : MeasurableSet B := measurableSet_ball.preimage (WithLp.measurable_toLp 2 _)
  rw [← lintegral_indicator hB]
  apply lintegral_congr_ae
  filter_upwards [volume.ae_ne x] with v hv
  by_cases h : v ∈ B
  · have hdist : dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))
        (WithLp.toLp 2 v) < 2 * r := by
      have hx' : dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 z) < r := hx
      have hv' : dist (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 z) < r := h
      calc
        _ ≤ dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 z) +
            dist (WithLp.toLp 2 z : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 v) := dist_triangle _ _ _
        _ < 2 * r := by rw [dist_comm (WithLp.toLp 2 z : EuclideanSpace ℝ (Fin d))]; linarith
    have hmem : x - v ∈ euclideanBall 0 (2 * r) := by
      simpa [euclideanBall, Metric.mem_ball, dist_eq_norm, ← WithLp.toLp_sub] using hdist
    have hne : x - v ≠ 0 := sub_ne_zero.mpr hv.symm
    change B.indicator _ v = B.indicator G v * truncatedRieszKernel d (2 * r) (x - v)
    rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    rw [show truncatedRieszKernel d (2 * r) (x - v) =
      ENNReal.ofReal (‖(WithLp.toLp 2 (x - v) : EuclideanSpace ℝ (Fin d))‖ ^
        (1 - (d : ℝ))) by
          unfold truncatedRieszKernel
          rw [if_pos ⟨hmem, hne⟩]]
    exact mul_comm _ _
  · change B.indicator _ v = B.indicator G v * truncatedRieszKernel d (2 * r) (x - v)
    simp only [Set.indicator_of_notMem h, zero_mul]

/-- The radial potential on a ball satisfies the squared truncated-potential bound. -/
theorem lintegral_ball_riesz_sq_le {d : ℕ} (hd : 0 < d) :
    let q : ℝ := 2 * ((d : ℝ) + 1) / ((d : ℝ) + 2)
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (z : Point d) (r : ℝ), 0 < r →
      ∀ G : Point d → ℝ≥0∞, Measurable G →
      (∫⁻ x in euclideanBall z r, (∫⁻ v in euclideanBall z r,
        ENNReal.ofReal (‖(WithLp.toLp 2 (x - v) : EuclideanSpace ℝ (Fin d))‖ ^
          (1 - (d : ℝ))) * G v ∂volume) ^ 2 ∂volume) ≤
      C * ENNReal.ofReal ((2 * r) ^ (2 + (d : ℝ) - 2 * (d : ℝ) / q)) *
        (∫⁻ v in euclideanBall z r, G v ^ q ∂volume) ^ (2 / q) := by
  classical
  dsimp only
  obtain ⟨C, hC, hbound⟩ := lintegral_truncatedRieszPotential_sq_le hd
  refine ⟨C, hC, ?_⟩
  intro z r hr G hG
  let q : ℝ := 2 * ((d : ℝ) + 1) / ((d : ℝ) + 2)
  let B := euclideanBall z r
  have hB : MeasurableSet B := measurableSet_ball.preimage (WithLp.measurable_toLp 2 _)
  have hq : 0 < q := by
    dsimp [q]
    positivity
  have hp : (∫⁻ v, (B.indicator G v) ^ q ∂volume) =
      ∫⁻ v in B, G v ^ q ∂volume := by
    rw [← lintegral_indicator hB]
    apply lintegral_congr
    intro v
    by_cases hv : v ∈ B
    · simp [Set.indicator_of_mem hv]
    · simp [Set.indicator_of_notMem hv, ENNReal.zero_rpow_of_pos hq]
  have h := hbound (2 * r) (by positivity) (B.indicator G) (hG.indicator hB)
  change _ ≤ C * ENNReal.ofReal ((2 * r) ^ (2 + (d : ℝ) - 2 * (d : ℝ) / q)) *
    (∫⁻ v in B, G v ^ q ∂volume) ^ (2 / q)
  rw [← hp]
  calc
    _ = ∫⁻ x in B, (∫⁻ v, B.indicator G v * truncatedRieszKernel d (2 * r) (x - v) ∂volume) ^ 2 ∂volume := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hB] with x hx
      rw [lintegral_ball_riesz_eq_truncated hd hx]
    _ ≤ ∫⁻ x, (∫⁻ v, B.indicator G v * truncatedRieszKernel d (2 * r) (x - v) ∂volume) ^ 2 ∂volume :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ ≤ _ := h

end
end PercolationClusterHomogenization.Continuum
