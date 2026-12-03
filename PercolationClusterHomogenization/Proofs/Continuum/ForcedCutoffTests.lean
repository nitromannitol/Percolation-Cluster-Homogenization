import PercolationClusterHomogenization.Proofs.Continuum.ForcedEquationTests

/-!
# Cutoff tests for scalar forced equations

Smooth cutoff multiples of supported tests give localized identities with independent forcing.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

/-- Multiplication by a smooth function preserves supported test functions. -/
def TestFunction.mulSmooth {d : ℕ} {U : Set (Point d)} (φ : TestFunction U)
    (θ : Point d → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) : TestFunction U where
  val := θ * φ.val
  smooth := hθ.mul φ.smooth
  compact := φ.compact.mul_left
  supported := tsupport_mul_subset_right.trans φ.supported

/-- The coordinate derivative of a cutoff test satisfies the product rule. -/
theorem partialDeriv_mulSmooth {d : ℕ} {U : Set (Point d)} (φ : TestFunction U)
    (θ : Point d → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (i : Fin d) (x : Point d) :
    partialDeriv i (φ.mulSmooth θ hθ).val x =
      θ x * partialDeriv i φ.val x + φ.val x * partialDeriv i θ x := by
  change fderiv ℝ (θ * φ.val) x (Pi.single i 1) = _
  rw [fderiv_mul (hθ.differentiable (by simp) x) (φ.smooth.differentiable (by simp) x)]
  simp only [add_apply, smul_apply, smul_eq_mul,
    partialDeriv]

/-- The forced equation tested against a smooth cutoff multiple, including integrability. -/
theorem isScalarForced_mulSmooth_test {d : ℕ} {U : Set (Point d)}
    (u : WeakW1 U 2) (F : Fin d → Point d → ℝ)
    (hF : ∀ i, MemLp (F i) 2 (volume.restrict U))
    (hu : IsScalarForced 1 u F hF) (φ : TestFunction U)
    (θ : Point d → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) :
    Integrable (fun x => ∑ i, (u.grad i x - F i x) *
      (θ x * partialDeriv i φ.val x + φ.val x * partialDeriv i θ x)) (volume.restrict U) ∧
    (∫ x in U, ∑ i, (u.grad i x - F i x) *
      (θ x * partialDeriv i φ.val x + φ.val x * partialDeriv i θ x)) = 0 := by
  have hint (i : Fin d) : Integrable (fun x => (u.grad i x - F i x) *
      partialDeriv i (φ.mulSmooth θ hθ).val x) (volume.restrict U) :=
    ((u.grad_memLp i).sub (hF i)).integrable_mul (test_partial_memLp (φ.mulSmooth θ hθ) i)
  have heq : (fun x => ∑ i, (u.grad i x - F i x) *
      partialDeriv i (φ.mulSmooth θ hθ).val x) =
      (fun x => ∑ i, (u.grad i x - F i x) *
        (θ x * partialDeriv i φ.val x + φ.val x * partialDeriv i θ x)) := by
    funext x
    simp only [partialDeriv_mulSmooth]
  constructor
  · rw [← heq]
    exact integrable_finsetSum _ (fun i _ => hint i)
  · rw [← heq]
    exact isScalarForced_test u F hF hu (φ.mulSmooth θ hθ)

end
end PercolationClusterHomogenization.Continuum
