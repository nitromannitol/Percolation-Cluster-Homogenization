import PercolationClusterHomogenization.Proofs.Continuum.WeakSobolev
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Euclidean norm of coordinate derivatives

The derivative of a real function in the Euclidean carrier has operator norm
equal to the Euclidean magnitude of its coordinate derivatives.
-/

namespace PercolationClusterHomogenization.Continuum

/-- The Euclidean derivative norm of a smooth representative is its coordinate gradient norm. -/
theorem norm_fderiv_ofLp_eq_gradMagnitude {d : ℕ} {f : Point d → ℝ} {x : Point d}
    (hf : DifferentiableAt ℝ f x) :
    ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) => f (WithLp.ofLp y))
        (WithLp.toLp 2 x)‖ =
      gradMagnitude (fun i => partialDeriv i f) x := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let e : E ≃L[ℝ] Point d := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  let x' : E := WithLp.toLp 2 x
  let D : E →L[ℝ] ℝ := fderiv ℝ (fun y : E => f (WithLp.ofLp y)) x'
  have hD : D = (fderiv ℝ f x).comp e.toContinuousLinearMap :=
    (hf.hasFDerivAt.comp x' e.toContinuousLinearMap.hasFDerivAt).fderiv
  have hcoord (i : Fin d) : D (EuclideanSpace.basisFun (Fin d) ℝ i) = partialDeriv i f x := by
    rw [hD, ContinuousLinearMap.comp_apply, EuclideanSpace.basisFun_apply]
    rfl
  have hsq : ‖D‖ ^ 2 = ∑ i, (partialDeriv i f x) ^ 2 := by
    rw [(EuclideanSpace.basisFun (Fin d) ℝ).norm_dual D]
    simp only [hcoord]
  change ‖D‖ = Real.sqrt (∑ i, (partialDeriv i f x) ^ 2)
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

end PercolationClusterHomogenization.Continuum
