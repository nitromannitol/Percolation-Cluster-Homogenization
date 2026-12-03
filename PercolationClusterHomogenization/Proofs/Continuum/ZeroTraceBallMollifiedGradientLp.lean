import PercolationClusterHomogenization.Proofs.Continuum.ZeroTraceWeakDerivative
import PercolationClusterHomogenization.Proofs.Continuum.InteriorMollificationInterpolation

/-!
# Lᵗ convergence of mollified zero-extension gradients

On a coordinate Euclidean ball, each mollified component of a zero-extension gradient
converges to that component in Lᵗ for `1 < t < 2`.
-/

namespace PercolationClusterHomogenization.Continuum

open Filter MeasureTheory
open scoped ENNReal Topology

noncomputable section

private theorem euclidean_ball_subset_sup_ball {d : ℕ} (z : Point d) (r : ℝ) :
    {x : Point d | ‖(WithLp.toLp 2 (x - z) : EuclideanSpace ℝ (Fin d))‖ < r} ⊆
      Metric.ball z (r + 1) := by
  intro x hx
  have hnorm : ‖x - z‖ < r := by
    apply lt_of_le_of_lt _ hx
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro i
    exact PiLp.norm_apply_le (WithLp.toLp 2 (x - z) : EuclideanSpace ℝ (Fin d)) i
  rw [Metric.mem_ball, dist_eq_norm]
  linarith

/-- Each component of the zero-extension gradient belongs to Lᵗ on the ball. -/
theorem WeakW1.memLp_zeroExtension_grad_euclideanBall {d : ℕ} {U : Set (Point d)}
    (hU : MeasurableSet U) (u : WeakW1 U 2) (hu : HasZeroTrace u)
    (z : Point d) (r : ℝ) (i : Fin d) {q : ℝ} (hq2 : q ≤ 2) :
    MemLp ((u.zeroExtension hU hu).grad i) (ENNReal.ofReal q)
      (volume.restrict {x : Point d |
        ‖(WithLp.toLp 2 (x - z) : EuclideanSpace ℝ (Fin d))‖ < r}) := by
  letI : IsFiniteMeasure (volume.restrict (Metric.ball z (r + 1))) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let v := (u.zeroExtension hU hu).restrict (Set.subset_univ (Metric.ball z (r + 1)))
  exact ((v.grad_memLp i).mono_exponent (by simpa using ENNReal.ofReal_le_ofReal hq2)).mono_measure
    (Measure.restrict_mono_set volume (euclidean_ball_subset_sup_ball z r))

/-- Each mollified component of the zero-extension gradient belongs to Lᵗ on the ball. -/
theorem WeakW1.memLp_mollified_zeroExtension_grad_euclideanBall {d : ℕ}
    {U : Set (Point d)} (hU : MeasurableSet U) (u : WeakW1 U 2) (hu : HasZeroTrace u)
    (z : Point d) (r : ℝ) (i : Fin d) (n : ℕ) {q : ℝ} (hq2 : q ≤ 2) :
    MemLp (interiorMollification (Metric.ball z (r + 1))
      ((u.zeroExtension hU hu).grad i) ((shrinkingBump d n).normed volume))
      (ENNReal.ofReal q) (volume.restrict {x : Point d |
        ‖(WithLp.toLp 2 (x - z) : EuclideanSpace ℝ (Fin d))‖ < r}) := by
  letI : IsFiniteMeasure (volume.restrict (Metric.ball z (r + 1))) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let v := (u.zeroExtension hU hu).restrict (Set.subset_univ (Metric.ball z (r + 1)))
  have hs := contDiff_interiorMollification Metric.isOpen_ball.measurableSet
    measure_ball_lt_top.ne (v.grad_memLp i) ((shrinkingBump d n).contDiff_normed (μ := volume))
    ((shrinkingBump d n).hasCompactSupport_normed (μ := volume))
  have hb := eLpNorm_interiorMollification_le Metric.isOpen_ball.measurableSet (v.grad_memLp i)
    ((shrinkingBump d n).contDiff_normed (n := ⊤)).continuous.measurable
    (shrinkingBump d n).nonneg_normed (lintegral_shrinkingBump_normed d n)
  have hm : MemLp (interiorMollification (Metric.ball z (r + 1))
      ((u.zeroExtension hU hu).grad i) ((shrinkingBump d n).normed volume)) 2 volume :=
    ⟨hs.continuous.aestronglyMeasurable, lt_of_le_of_lt hb (v.grad_memLp i).2⟩
  exact ((hm.mono_measure Measure.restrict_le_self).mono_exponent
    (by simpa using ENNReal.ofReal_le_ofReal hq2)).mono_measure
      (Measure.restrict_mono_set volume (euclidean_ball_subset_sup_ball z r))

/-- Mollified components of the zero-extension gradient converge in Lᵗ on the ball. -/
theorem WeakW1.tendsto_eLpNorm_mollified_zeroExtension_grad_sub_euclideanBall
    {d : ℕ} {U : Set (Point d)} (hU : MeasurableSet U) (u : WeakW1 U 2)
    (hu : HasZeroTrace u) (z : Point d) (r : ℝ) (i : Fin d) {q : ℝ}
    (hq1 : 1 < q) (hq2 : q < 2) :
    Tendsto (fun n => eLpNorm
      (interiorMollification (Metric.ball z (r + 1)) ((u.zeroExtension hU hu).grad i)
        ((shrinkingBump d n).normed volume) - (u.zeroExtension hU hu).grad i)
      (ENNReal.ofReal q) (volume.restrict {x : Point d |
        ‖(WithLp.toLp 2 (x - z) : EuclideanSpace ℝ (Fin d))‖ < r})) atTop (𝓝 0) := by
  let v := (u.zeroExtension hU hu).restrict (Set.subset_univ (Metric.ball z (r + 1)))
  have h := v.tendsto_eLpNorm_mollified_grad_sub_of_one_lt_of_lt_two
    Metric.isOpen_ball.measurableSet measure_ball_lt_top.ne i hq1 hq2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
  · intro n
    exact bot_le
  · intro n
    exact eLpNorm_mono_measure _
      (Measure.restrict_mono_set volume (euclidean_ball_subset_sup_ball z r))

end
end PercolationClusterHomogenization.Continuum
