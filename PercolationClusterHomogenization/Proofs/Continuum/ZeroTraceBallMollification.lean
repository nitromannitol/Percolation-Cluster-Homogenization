import PercolationClusterHomogenization.Proofs.Continuum.ZeroTraceWeakDerivative
import PercolationClusterHomogenization.Proofs.Continuum.InteriorMollificationApproximation

/-!
# Mollification of zero extensions on balls

A finite sup-norm ball contains the translated supports of sufficiently small kernels
centered in a smaller Euclidean ball. The mollified weak gradient is then the actual
pointwise gradient of the mollified zero extension.
-/

namespace PercolationClusterHomogenization.Continuum

open Filter MeasureTheory
open scoped Topology

noncomputable section

/-- Shrinking kernels centered in a Euclidean ball eventually fit in a larger sup-norm ball. -/
theorem eventually_shrinkingBump_fits_euclideanBall {d : ℕ} (z : Point d) (r : ℝ) :
    ∀ᶠ n in atTop, ∀ x : Point d,
      ‖(WithLp.toLp 2 (x - z) : EuclideanSpace ℝ (Fin d))‖ < r →
      ∀ y, x - y ∈ tsupport ((shrinkingBump d n).normed volume) →
        y ∈ Metric.ball z (r + 1) := by
  filter_upwards [(tendsto_shrinkingBump_rOut d).eventually
    (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num))] with n hn x hx y hy
  have hnorm : ‖x - y‖ ≤ (shrinkingBump d n).rOut := by
    rw [tsupport_shrinkingBump_normed] at hy
    simpa only [Metric.mem_closedBall, dist_zero_right, shrinkingBump] using hy
  have hxnorm : ‖x - z‖ < r := by
    apply lt_of_le_of_lt _ hx
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro i
    exact PiLp.norm_apply_le (WithLp.toLp 2 (x - z) : EuclideanSpace ℝ (Fin d)) i
  rw [Metric.mem_ball, dist_eq_norm]
  have ht : ‖y - z‖ ≤ ‖x - y‖ + ‖x - z‖ := by
    calc
      ‖y - z‖ = ‖(y - x) + (x - z)‖ := by
        congr 1
        abel
      _ ≤ ‖y - x‖ + ‖x - z‖ := norm_add_le _ _
      _ = ‖x - y‖ + ‖x - z‖ := by rw [norm_sub_rev]
  linarith

/-- The finite-ball mollification of the zero extension is smooth. -/
theorem WeakW1.contDiff_zeroExtension_ballMollification {d : ℕ} {U : Set (Point d)}
    (hU : MeasurableSet U) (u : WeakW1 U 2) (hu : HasZeroTrace u)
    (z : Point d) (r : ℝ) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (interiorMollification (Metric.ball z (r + 1)) (u.zeroExtension hU hu).value
        ((shrinkingBump d n).normed volume)) := by
  let v := (u.zeroExtension hU hu).restrict (Set.subset_univ (Metric.ball z (r + 1)))
  exact contDiff_interiorMollification Metric.isOpen_ball.measurableSet measure_ball_lt_top.ne
    v.value_memLp (shrinkingBump d n).contDiff_normed
    (shrinkingBump d n).hasCompactSupport_normed

/-- On the Euclidean ball, mollification eventually commutes with each weak derivative. -/
theorem WeakW1.eventually_partialDeriv_zeroExtension_ballMollification
    {d : ℕ} {U : Set (Point d)} (hU : MeasurableSet U) (u : WeakW1 U 2)
    (hu : HasZeroTrace u) (z : Point d) (r : ℝ) :
    ∀ᶠ n in atTop, ∀ x : Point d,
      ‖(WithLp.toLp 2 (x - z) : EuclideanSpace ℝ (Fin d))‖ < r →
      ∀ i : Fin d,
        partialDeriv i
          (interiorMollification (Metric.ball z (r + 1)) (u.zeroExtension hU hu).value
            ((shrinkingBump d n).normed volume)) x =
        interiorMollification (Metric.ball z (r + 1)) ((u.zeroExtension hU hu).grad i)
          ((shrinkingBump d n).normed volume) x := by
  filter_upwards [eventually_shrinkingBump_fits_euclideanBall z r] with n hfit x hx i
  let v := (u.zeroExtension hU hu).restrict (Set.subset_univ (Metric.ball z (r + 1)))
  exact v.partialDeriv_interiorMollification Metric.isOpen_ball.measurableSet
    measure_ball_lt_top.ne _ (shrinkingBump d n).contDiff_normed
    (shrinkingBump d n).hasCompactSupport_normed i x (hfit x hx)

end
end PercolationClusterHomogenization.Continuum
