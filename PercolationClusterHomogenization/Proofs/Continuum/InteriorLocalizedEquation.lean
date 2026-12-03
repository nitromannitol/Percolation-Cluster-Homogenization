import PercolationClusterHomogenization.Proofs.Continuum.InteriorDifferentiatedEquation

/-!
# Local differentiated weak equation

The differentiated scalar equation holds on subsets with the original representatives.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory
open scoped BigOperators

noncomputable section

/-- The differentiated equation localizes to a subset whenever its weak gradient
representatives have the stated local weak derivatives. -/
theorem IsScalarHarmonic.test_weak_derivative_on_subset {d : ℕ}
    {V U : Set (Point d)} {a : ℝ} {v : WeakW1 U 2}
    (hv : IsScalarHarmonic a v) (ha : a ≠ 0) (hVU : V ⊆ U)
    (j : Fin d) (g : Fin d → Point d → ℝ)
    (hg : ∀ i, IsWeakPartial V (v.grad i) (g i) j) (φ : TestFunction V) :
    (∑ i, ∫ x in V, g i x * partialDeriv i φ.val x) = 0 := by
  have h := hv.test_on_subset ha hVU (φ.deriv j)
  change (∑ i, ∫ x in V, v.grad i x *
    partialDeriv i (partialDeriv j φ.val) x) = 0 at h
  have heq (i : Fin d) :
      (∫ x in V, v.grad i x * partialDeriv i (partialDeriv j φ.val) x) =
        -(∫ x in V, g i x * partialDeriv i φ.val x) := by
    have hi := (hg i (φ.deriv i)).2.2
    change (∫ x in V, v.grad i x * partialDeriv j (partialDeriv i φ.val) x) =
      -(∫ x in V, g i x * partialDeriv i φ.val x) at hi
    simpa only [partialDeriv_partialDeriv_comm φ.val φ.smooth i j] using hi
  simpa only [heq, Finset.sum_neg_distrib, neg_eq_zero] using h

end
end PercolationClusterHomogenization.Continuum
