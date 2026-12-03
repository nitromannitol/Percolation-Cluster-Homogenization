import PercolationClusterHomogenization.Proofs.Continuum.ZeroTraceBallMollification
import PercolationClusterHomogenization.Proofs.Continuum.EuclideanDerivativeNorm

/-!
# Euclidean gradient of a mollified zero extension

The Euclidean representative of the mollification is smooth, and its derivative norm
agrees on the ball with the magnitude of the mollified zero-extension gradient.
-/

namespace PercolationClusterHomogenization.Continuum

open Filter MeasureTheory
open scoped Topology

noncomputable section

/-- The Euclidean representative of the mollified zero extension is continuously differentiable. -/
theorem WeakW1.contDiff_one_zeroExtension_ballMollification_ofLp {d : ℕ} {U : Set (Point d)}
    (hU : MeasurableSet U) (u : WeakW1 U 2) (hu : HasZeroTrace u)
    (z : Point d) (r : ℝ) (n : ℕ) :
    ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin d) =>
      interiorMollification (Metric.ball z (r + 1)) (u.zeroExtension hU hu).value
        ((shrinkingBump d n).normed volume) (WithLp.ofLp y)) := by
  have h : ContDiff ℝ 1
      (interiorMollification (Metric.ball z (r + 1)) (u.zeroExtension hU hu).value
        ((shrinkingBump d n).normed volume)) :=
    (u.contDiff_zeroExtension_ballMollification hU hu z r n).of_le (by simp)
  exact h.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).contDiff

/-- The Euclidean derivative norm is the magnitude of the mollified weak gradient on the ball. -/
theorem WeakW1.eventually_norm_fderiv_zeroExtension_ballMollification_ofLp
    {d : ℕ} {U : Set (Point d)} (hU : MeasurableSet U) (u : WeakW1 U 2)
    (hu : HasZeroTrace u) (z : Point d) (r : ℝ) :
    ∀ᶠ n in atTop, ∀ x : Point d,
      ‖(WithLp.toLp 2 (x - z) : EuclideanSpace ℝ (Fin d))‖ < r →
      ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) =>
        interiorMollification (Metric.ball z (r + 1)) (u.zeroExtension hU hu).value
          ((shrinkingBump d n).normed volume) (WithLp.ofLp y)) (WithLp.toLp 2 x)‖ =
      gradMagnitude (fun i => interiorMollification (Metric.ball z (r + 1))
        ((u.zeroExtension hU hu).grad i) ((shrinkingBump d n).normed volume)) x := by
  filter_upwards [u.eventually_partialDeriv_zeroExtension_ballMollification hU hu z r] with n hn x hx
  rw [norm_fderiv_ofLp_eq_gradMagnitude
    ((u.contDiff_zeroExtension_ballMollification hU hu z r n).differentiable (by simp) x)]
  unfold gradMagnitude
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun y : ℝ => y ^ 2) (hn x hx i)

end
end PercolationClusterHomogenization.Continuum
