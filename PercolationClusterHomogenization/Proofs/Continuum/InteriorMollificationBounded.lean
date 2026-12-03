import PercolationClusterHomogenization.Proofs.Continuum.InteriorMollificationApproximation
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-!
# Bounded interior mollification

Normalized shrinking mollifiers converge in square mean for bounded representatives.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal Topology Convolution

/-- A normalized bump preserves a uniform bound on a zero extension. -/
theorem norm_interiorMollification_shrinkingBump_le {d : ℕ} {U : Set (Point d)}
    (hU : MeasurableSet U) {f : Point d → ℝ} (hf : AEStronglyMeasurable f volume)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, ‖f x‖ ≤ C) (n : ℕ) (x : Point d) :
    ‖interiorMollification U f ((shrinkingBump d n).normed volume) x‖ ≤ C := by
  have hmul : (ContinuousLinearMap.mul ℝ ℝ).flip = lsmul ℝ ℝ := by
    ext
    simp
  have h := dist_convolution_le (μ := volume) (g := U.indicator f) (x₀ := x) (z₀ := 0)
    hC (shrinkingBump d n).support_normed_eq.subset
    (shrinkingBump d n).nonneg_normed (shrinkingBump d n).integral_normed
    (hf.indicator hU) (by
      intro y hy
      by_cases hyU : y ∈ U
      · simpa [Set.indicator_of_mem hyU] using hb y
      · simpa [Set.indicator_of_notMem hyU] using hC)
  rw [interiorMollification, ← convolution_flip, hmul]
  simpa using h

/-- Normalized shrinking mollifications converge in `L²` for a bounded representative. -/
theorem tendsto_eLpNorm_interiorMollification_sub_of_bounded {d : ℕ} {U : Set (Point d)}
    (hU : MeasurableSet U) (hfinite : volume U ≠ ⊤) {f : Point d → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) (hfm : AEStronglyMeasurable f volume)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, ‖f x‖ ≤ C) :
    Tendsto (fun n => eLpNorm
      (interiorMollification U f ((shrinkingBump d n).normed volume) - f)
      2 (volume.restrict U)) atTop (𝓝 0) := by
  letI : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hfinite
  let F : ℕ → Point d → ℝ := fun n =>
    interiorMollification U f ((shrinkingBump d n).normed volume)
  have hF (n : ℕ) : AEStronglyMeasurable (F n) (volume.restrict U) :=
    (contDiff_interiorMollification hU hfinite hf (shrinkingBump d n).contDiff_normed
      (shrinkingBump d n).hasCompactSupport_normed).continuous.aestronglyMeasurable.restrict
  have hUI : UnifIntegrable F 2 (volume.restrict U) := by
    have hc : MemLp (fun _ : Point d => C) 2 (volume.restrict U) := memLp_const C
    have hconst := unifIntegrable_const (ι := ℕ) (p := 2) (by norm_num) (by norm_num) hc
    intro ε hε
    obtain ⟨δ, hδ, hδbound⟩ := hconst hε
    refine ⟨δ, hδ, fun n s hs hμs => ?_⟩
    calc
      eLpNorm (s.indicator (F n)) 2 (volume.restrict U) ≤
          eLpNorm (s.indicator (fun _ : Point d => C)) 2 (volume.restrict U) := by
        apply eLpNorm_mono
        intro x
        by_cases hx : x ∈ s
        · simpa [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg hC] using
            norm_interiorMollification_shrinkingBump_le hU hfm hC hb n x
        · simp [Set.indicator_of_notMem hx]
      _ ≤ ENNReal.ofReal ε := hδbound n s hs hμs
  apply tendsto_Lp_finite_of_tendsto_ae (by norm_num) (by norm_num) hF hf hUI
  exact ae_tendsto_interiorMollification hU hfinite hf (shrinkingBump d)
    (tendsto_shrinkingBump_rOut d)
    (Filter.Eventually.of_forall fun n => (shrinkingBump_rOut_eq d n).le)

end PercolationClusterHomogenization.Continuum
