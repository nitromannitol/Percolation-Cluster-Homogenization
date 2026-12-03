import PercolationClusterHomogenization.Proofs.Continuum.CubeBoundaryReverseHolder
import PercolationClusterHomogenization.Proofs.Continuum.GradientNorm
import PercolationClusterHomogenization.Proofs.Continuum.ZeroTraceWeakDerivative

/-!
# Boundary ball energy estimates

Integrability of the squared magnitude of an indicator vector field on a ball.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Set
open scoped ENNReal BigOperators

/-- The square of the magnitude of an indicator vector field is integrable on a ball. -/
theorem integrable_indicator_gradMagnitude_sq {d : ℕ} {U B : Set (Point d)}
    (hU : MeasurableSet U) (F : Fin d → Point d → ℝ)
    (hF : ∀ i, MemLp (F i) 2 (volume.restrict U)) :
    Integrable (fun x => (gradMagnitude (fun i => U.indicator (F i)) x) ^ 2)
      (volume.restrict B) := by
  have hi (i : Fin d) : Integrable (fun x => (U.indicator (F i) x) ^ 2)
      (volume.restrict B) := by
    exact (((memLp_indicator_iff_restrict hU).2 (hF i)).mono_measure
      Measure.restrict_le_self).integrable_sq
  have heq : (fun x => (gradMagnitude (fun i => U.indicator (F i)) x) ^ 2) =
      (fun x => ∑ i, (U.indicator (F i) x) ^ 2) := by
    funext x
    exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (U.indicator (F i) x))
  rw [heq]
  exact integrable_finsetSum _ (fun i _ => hi i)

/-- The integral of an indicator vector field's squared magnitude restricts to its support. -/
theorem integral_indicator_gradMagnitude_sq {d : ℕ} {U B : Set (Point d)}
    (hU : MeasurableSet U) (F : Fin d → Point d → ℝ) :
    (∫ x in B, (gradMagnitude (fun i => U.indicator (F i)) x) ^ 2) =
      ∫ x in U ∩ B, ∑ i, (F i x) ^ 2 := by
  have heq : (fun x => (gradMagnitude (fun i => U.indicator (F i)) x) ^ 2) =
      U.indicator (fun x => ∑ i, (F i x) ^ 2) := by
    funext x
    rw [show gradMagnitude (fun i => U.indicator (F i)) x ^ 2 =
      ∑ i, (U.indicator (F i) x) ^ 2 from
      Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (U.indicator (F i) x))]
    by_cases hx : x ∈ U <;> simp [hx]
  rw [heq, setIntegral_indicator hU, inter_comm]

end PercolationClusterHomogenization.Continuum
