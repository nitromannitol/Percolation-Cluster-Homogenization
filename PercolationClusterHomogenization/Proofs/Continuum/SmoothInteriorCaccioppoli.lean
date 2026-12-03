import PercolationClusterHomogenization.Proofs.Continuum.WeakSobolev

/-!
# Smooth interior Caccioppoli estimate

The squared cutoff test for the scalar weak harmonic equation.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory
open scoped BigOperators Topology

noncomputable section

/-- The product of a squared test cutoff with a smooth function is again a test. -/
def cutoffSqTest {d : ℕ} {U : Set (Point d)} (η : TestFunction U)
    (h : Point d → ℝ) (hh : ContDiff ℝ (⊤ : ℕ∞) h) : TestFunction U where
  val := fun x => (η.val x * η.val x) * h x
  smooth := (η.smooth.mul η.smooth).mul hh
  compact := (η.compact.mul_right (f' := η.val)).mul_right
  supported := (tsupport_mul_subset_left.trans tsupport_mul_subset_left).trans η.supported

/-- The coordinate derivative of the squared cutoff test. -/
theorem partialDeriv_cutoffSqTest {d : ℕ} {U : Set (Point d)} (η : TestFunction U)
    (h : Point d → ℝ) (hh : ContDiff ℝ (⊤ : ℕ∞) h) (i : Fin d) (x : Point d) :
    partialDeriv i (cutoffSqTest η h hh).val x =
      2 * η.val x * partialDeriv i η.val x * h x + η.val x ^ 2 * partialDeriv i h x := by
  have hη := η.smooth.differentiable (by simp)
  have hhd := hh.differentiable (by simp)
  change fderiv ℝ ((η.val * η.val) * h) x (Pi.single i 1) = _
  rw [fderiv_mul ((hη x).mul (hη x)) (hhd x), fderiv_mul (hη x) (hη x)]
  simp only [add_apply, smul_apply, smul_eq_mul, Pi.mul_apply, partialDeriv]
  ring

end
end PercolationClusterHomogenization.Continuum
