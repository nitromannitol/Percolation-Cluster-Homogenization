import PercolationClusterHomogenization.Proofs.Continuum.InteriorMollification
import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-!
# Almost everywhere convergence of interior mollifications

Normalized shrinking bump kernels approximate the original representatives on the domain.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Filter ContinuousLinearMap
open scoped Convolution Topology

noncomputable section

/-- Normalized bump mollifications converge almost everywhere to the original function. -/
theorem ae_tendsto_interiorMollification {d : ℕ} {U : Set (Point d)}
    (hU : MeasurableSet U) (hfinite : volume U ≠ ⊤) {f : Point d → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) (φ : ℕ → ContDiffBump (0 : Point d))
    (hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0))
    {K : ℝ} (hK : ∀ᶠ n in atTop, (φ n).rOut ≤ K * (φ n).rIn) :
    ∀ᵐ x ∂volume.restrict U,
      Tendsto (fun n => interiorMollification U f ((φ n).normed volume) x) atTop (𝓝 (f x)) := by
  have h := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (μ := volume) (g := U.indicator f) hφ hK
    (integrable_indicator_of_memLp hU hfinite hf).locallyIntegrable
  have hmul : (ContinuousLinearMap.mul ℝ ℝ).flip = lsmul ℝ ℝ := by
    ext
    simp
  filter_upwards [ae_restrict_of_ae h, ae_restrict_mem hU] with x hx hxU
  have heq (n : ℕ) : interiorMollification U f ((φ n).normed volume) x =
      (((φ n).normed volume) ⋆[lsmul ℝ ℝ, volume] U.indicator f) x := by
    rw [interiorMollification, ← convolution_flip, hmul]
  simpa only [← heq, Set.indicator_of_mem hxU] using hx

/-- Bumps with outer radius `1 / (n + 1)` and inner radius half as large. -/
def shrinkingBump (d n : ℕ) : ContDiffBump (0 : Point d) where
  rIn := (1 / ((n : ℝ) + 1)) / 2
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have h : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith

/-- The outer radii of the standard bumps tend to zero. -/
theorem tendsto_shrinkingBump_rOut (d : ℕ) :
    Tendsto (fun n => (shrinkingBump d n).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- The outer radius is twice the inner radius for the standard bumps. -/
theorem shrinkingBump_rOut_eq (d n : ℕ) :
    (shrinkingBump d n).rOut = 2 * (shrinkingBump d n).rIn := by
  simp only [shrinkingBump]
  ring

/-- The normalized standard bumps have mass one in extended nonnegative reals. -/
theorem lintegral_shrinkingBump_normed (d n : ℕ) :
    (∫⁻ x, ENNReal.ofReal ((shrinkingBump d n).normed volume x)) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (shrinkingBump d n).integrable_normed
    (Filter.Eventually.of_forall (shrinkingBump d n).nonneg_normed),
    (shrinkingBump d n).integral_normed]
  exact ENNReal.ofReal_one

/-- The support of a normalized standard bump lies in its closed outer ball. -/
theorem tsupport_shrinkingBump_normed (d n : ℕ) :
    tsupport ((shrinkingBump d n).normed volume) =
      Metric.closedBall 0 (1 / ((n : ℝ) + 1)) :=
  (shrinkingBump d n).tsupport_normed_eq

end
end PercolationClusterHomogenization.Continuum
