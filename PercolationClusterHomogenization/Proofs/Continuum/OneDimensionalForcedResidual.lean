import PercolationClusterHomogenization.Proofs.Continuum.ForcedEquationTests

/-!
# One-dimensional forced residual

The difference between the gradient and the forcing has zero weak derivative in one dimension.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

/-- The residual of a one-dimensional scalar forced equation has zero weak derivative. -/
theorem isScalarForced_residual_isWeakPartial {U : Set (Point 1)}
    (u : WeakW1 U 2) (F : Fin 1 → Point 1 → ℝ)
    (hF : ∀ i, MemLp (F i) 2 (volume.restrict U))
    (hu : IsScalarForced 1 u F hF) :
    IsWeakPartial U (fun x => u.grad 0 x - F 0 x) (fun _ => 0) 0 := by
  intro φ
  refine ⟨((u.grad_memLp 0).sub (hF 0)).integrable_mul (test_partial_memLp φ 0), ?_, ?_⟩
  · simp
  · have h := isScalarForced_test u F hF hu φ
    simpa only [Fin.sum_univ_one, zero_mul, integral_zero, neg_zero] using h

/-- The residual is a Sobolev function with zero gradient. -/
def scalarForcedResidual {U : Set (Point 1)}
    (u : WeakW1 U 2) (F : Fin 1 → Point 1 → ℝ)
    (hF : ∀ i, MemLp (F i) 2 (volume.restrict U))
    (hu : IsScalarForced 1 u F hF) : WeakW1 U 2 where
  value := fun x => u.grad 0 x - F 0 x
  grad := fun _ _ => 0
  value_memLp := (u.grad_memLp 0).sub (hF 0)
  grad_memLp := fun _ => MemLp.zero'
  weak_grad := by
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact isScalarForced_residual_isWeakPartial u F hF hu

end
end PercolationClusterHomogenization.Continuum
