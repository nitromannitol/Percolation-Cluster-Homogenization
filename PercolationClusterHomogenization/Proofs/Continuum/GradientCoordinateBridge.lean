import PercolationClusterHomogenization.Proofs.Continuum.MollifiedSobolevGraph
import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Euclidean and coordinate gradients

The coordinate weak gradient of the mollified datum has the same Euclidean
magnitude as the gradient used in the continuum estimates.
-/

open MeasureTheory LatticeProb.Percolation
open scoped ENNReal

namespace Rigidity.Continuum

/-- Coordinate derivatives and the Euclidean gradient give the same magnitude. -/
theorem gradMagnitude_mollifiedSobolevGraph {d : ℕ} (D : Finset (Vertex d))
    (f : Vertex d → ℝ) (ρ : CellKernel d) (U : Set (Fin d → ℝ))
    (hU : MeasurableSet U) (p : ℝ≥0∞) (x : Fin d → ℝ) :
    PercolationClusterHomogenization.Continuum.gradMagnitude
        (mollifiedSobolevGraph D f ρ U hU p).grad x =
      ‖gradient (cellMollification D f ρ.toFun)
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm x)‖ := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  let w := cellMollification D f ρ.toFun
  have hd : Differentiable ℝ w :=
    (contDiff_cellMollification D f ρ.smooth ρ.compactSupport).differentiable (by simp)
  have hcoord (i : Fin d) :
      PercolationClusterHomogenization.Continuum.partialDeriv i (w ∘ e.symm) x =
        gradient w (e.symm x) i := by
    rw [PercolationClusterHomogenization.Continuum.partialDeriv,
      fderiv_comp x (hd _) e.symm.differentiableAt]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.fderiv]
    change fderiv ℝ w (e.symm x) (EuclideanSpace.single i 1) = _
    rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply,
      EuclideanSpace.inner_single_right]
    simp
  change Real.sqrt (∑ i, (PercolationClusterHomogenization.Continuum.partialDeriv i
    (w ∘ e.symm) x) ^ 2) = ‖gradient w (e.symm x)‖
  simp only [hcoord, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]

end Rigidity.Continuum
