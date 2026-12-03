import PercolationClusterHomogenization.Proofs.Continuum.InteriorMollifiedGradient
import PercolationClusterHomogenization.Proofs.Continuum.InteriorLocalizedEquation
import PercolationClusterHomogenization.Proofs.Continuum.SmoothInteriorCaccioppoliEstimate

/-!
# Caccioppoli estimate for a mollified weak gradient

A cutoff supported where the kernel fits gives the smooth energy estimate for every
mollified weak gradient coordinate.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory
open scoped BigOperators

noncomputable section

/-- The smooth cutoff estimate applies to each mollified weak gradient coordinate. -/
theorem IsScalarHarmonic.mollified_gradient_caccioppoli {d : ℕ} {U V : Set (Point d)}
    (hU : MeasurableSet U) (hfinite : volume U ≠ ⊤) (hV : IsOpen V)
    {a : ℝ} {v : WeakW1 U 2} (hv : IsScalarHarmonic a v) (ha : a ≠ 0)
    (ρ : Point d → ℝ) (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hc : HasCompactSupport ρ)
    (hfit : ∀ x ∈ V, ∀ y, x - y ∈ tsupport ρ → y ∈ U)
    (j : Fin d) (η : TestFunction V) :
    Integrable (fun x => η.val x ^ 2 *
      ∑ i : Fin d, partialDeriv i (interiorMollification U (v.grad j) ρ) x ^ 2)
      (volume.restrict V) ∧
    Integrable (fun x => (interiorMollification U (v.grad j) ρ x) ^ 2 *
      ∑ i : Fin d, partialDeriv i η.val x ^ 2) (volume.restrict V) ∧
    (∫ x in V, η.val x ^ 2 *
      ∑ i : Fin d, partialDeriv i (interiorMollification U (v.grad j) ρ) x ^ 2) ≤
      4 * ∫ x in V, (interiorMollification U (v.grad j) ρ x) ^ 2 *
        ∑ i : Fin d, partialDeriv i η.val x ^ 2 := by
  exact smooth_caccioppoli η (interiorMollification U (v.grad j) ρ)
    (contDiff_interiorMollification hU hfinite (v.grad_memLp j) hρ hc)
    (fun φ => hv.test_mollified_gradient hU hfinite hV ha ρ hρ hc hfit j φ)

end
end PercolationClusterHomogenization.Continuum
