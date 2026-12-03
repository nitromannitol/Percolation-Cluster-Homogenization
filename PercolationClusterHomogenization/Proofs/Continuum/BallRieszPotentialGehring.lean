import PercolationClusterHomogenization.Proofs.Continuum.BallRieszPotential

/-!
# Ball Riesz potential at the Gehring exponent

A squared potential estimate with a linear radius factor.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The radial potential on a ball satisfies the squared Gehring-exponent bound. -/
theorem lintegral_ball_riesz_sq_le_gehring {d : ℕ} (hd : 2 ≤ d) :
    let q : ℝ := 2 * (d : ℝ) / ((d : ℝ) + 1)
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (z : Point d) (r : ℝ), 0 < r →
      ∀ G : Point d → ℝ≥0∞, Measurable G →
      (∫⁻ x in euclideanBall z r, (∫⁻ v in euclideanBall z r,
        ENNReal.ofReal (‖(WithLp.toLp 2 (x - v) : EuclideanSpace ℝ (Fin d))‖ ^
          (1 - (d : ℝ))) * G v ∂volume) ^ 2 ∂volume) ≤
      C * ENNReal.ofReal (2 * r) *
        (∫⁻ v in euclideanBall z r, G v ^ q ∂volume) ^ (2 / q) := by
  classical
  dsimp only
  obtain ⟨C, hC, hbound⟩ := lintegral_truncatedRieszPotential_sq_le_gehring hd
  refine ⟨C, hC, ?_⟩
  intro z r hr G hG
  let q : ℝ := 2 * (d : ℝ) / ((d : ℝ) + 1)
  let B := euclideanBall z r
  have hB : MeasurableSet B := measurableSet_ball.preimage (WithLp.measurable_toLp 2 _)
  have hq : 0 < q := by
    dsimp [q]
    have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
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
  change _ ≤ C * ENNReal.ofReal (2 * r) *
    (∫⁻ v in B, G v ^ q ∂volume) ^ (2 / q)
  rw [← hp]
  calc
    _ = ∫⁻ x in B, (∫⁻ v, B.indicator G v * truncatedRieszKernel d (2 * r) (x - v) ∂volume) ^ 2 ∂volume := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hB] with x hx
      rw [lintegral_ball_riesz_eq_truncated (by omega) hx]
    _ ≤ ∫⁻ x, (∫⁻ v, B.indicator G v * truncatedRieszKernel d (2 * r) (x - v) ∂volume) ^ 2 ∂volume :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ ≤ _ := h

end
end PercolationClusterHomogenization.Continuum
