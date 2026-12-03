import PercolationClusterHomogenization.Proofs.Continuum.InteriorGradientPairing
import PercolationClusterHomogenization.Proofs.Continuum.WeakDerivativeRepresentation
import PercolationClusterHomogenization.Proofs.Continuum.InteriorWeakEquation

/-!
# Local weak Hessian of a harmonic function

Bounded test pairings represent the weak derivatives of the gradient by square-integrable
functions on an interior cube.
-/

namespace PercolationClusterHomogenization.Continuum

open Set MeasureTheory
open scoped ENNReal

noncomputable section

/-- The gradient of a scalar harmonic function has weak derivatives on an interior cube,
with coordinatewise L² bounds. -/
theorem exists_interior_weakH2_with_coordinate_bounds (d : ℕ) [Nonempty (Fin d)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b : Point d} {s t : ℝ}, 0 < s → 0 < t →
      ∀ (hsub : closure (openCube b t) ⊆ openCube a s),
      ∀ {A : ℝ} (v : WeakW1 (openCube a s) 2), IsScalarHarmonic A v → A ≠ 0 →
      (∀ j, Integrable (fun x => v.grad j x ^ 2) (volume.restrict (openCube a s))) ∧
      ∃ h : WeakH2 (openCube b t) (v.restrict (subset_closure.trans hsub)),
        ∀ j i, ‖(h.hess_memLp j i).toLp (h.hess j i)‖ ≤
          Real.sqrt ((C / (cubeBoundaryDistance (openCube a s) (openCube b t)) ^ 2) *
            ∫ x in openCube a s, v.grad j x ^ 2) := by
  obtain ⟨C, hC, hp⟩ := exists_bounded_gradient_test_pairing d
  refine ⟨C, hC, ?_⟩
  intro a b s t hs ht hsub A v hv hA
  refine ⟨fun j => (v.grad_memLp j).integrable_sq, ?_⟩
  have hVU : openCube b t ⊆ openCube a s := subset_closure.trans hsub
  have he (j i : Fin d) := exists_weakPartial_of_bound (v.grad j)
    ((v.grad_memLp j).mono_measure (Measure.restrict_mono_set _ hVU)) i
    (Real.sqrt ((C / (cubeBoundaryDistance (openCube a s) (openCube b t)) ^ 2) *
      ∫ x in openCube a s, v.grad j x ^ 2)) (Real.sqrt_nonneg _)
    (hp hs ht hsub hv hA i j)
  choose g hg hw hn using he
  refine ⟨⟨g, hg, ?_⟩, ?_⟩
  · intro j i
    exact hw j i
  · exact hn

end
end PercolationClusterHomogenization.Continuum
