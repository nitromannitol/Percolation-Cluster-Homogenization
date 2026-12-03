import PercolationClusterHomogenization.Proofs.Continuum.AnalyticEstimates

/-!
# Test-function form of the forced equation

The product-space variational identity implies the distributional equation with its
independent divergence datum.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

private theorem forcingGraph_inner_test {d : ℕ} {U : Set (Point d)}
    (F : Fin d → Point d → ℝ) (hF : ∀ i, MemLp (F i) 2 (volume.restrict U))
    (φ : TestFunction U) :
    inner ℝ (forcingGraph F hF) (graphGradient (testGraph φ)) =
      ∑ i, ∫ x in U, F i x * partialDeriv i φ.val x := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(hF i).coeFn_toLp, (test_partial_memLp φ i).coeFn_toLp] with x hx hy
  change ((hF i).toLp (F i)) x = F i x at hx
  change ((test_partial_memLp φ i).toLp (partialDeriv i φ.val)) x =
    partialDeriv i φ.val x at hy
  rw [Real.inner_apply]
  change ((hF i).toLp (F i)) x *
    ((test_partial_memLp φ i).toLp (partialDeriv i φ.val)) x = _
  rw [hx, hy]

/-- A forced zero-trace graph solves the corresponding equation against smooth tests. -/
theorem isScalarForced_test {d : ℕ} {U : Set (Point d)}
    (u : WeakW1 U 2) (F : Fin d → Point d → ℝ)
    (hF : ∀ i, MemLp (F i) 2 (volume.restrict U))
    (hu : IsScalarForced 1 u F hF) (φ : TestFunction U) :
    (∫ x in U, ∑ i, (u.grad i x - F i x) * partialDeriv i φ.val x) = 0 := by
  have h := hu (testGraph φ) (subset_closure ⟨φ, rfl⟩)
  simp only [one_mul] at h
  change inner ℝ (forcingGraph u.grad u.grad_memLp) (graphGradient (testGraph φ)) =
    inner ℝ (forcingGraph F hF) (graphGradient (testGraph φ)) at h
  rw [forcingGraph_inner_test, forcingGraph_inner_test] at h
  have hint (i : Fin d) : Integrable
      (fun x => (u.grad i x - F i x) * partialDeriv i φ.val x) (volume.restrict U) :=
    ((u.grad_memLp i).sub (hF i)).integrable_mul (test_partial_memLp φ i)
  rw [integral_finsetSum _ (fun i _ => hint i)]
  have hsub (i : Fin d) :
      (∫ x in U, (u.grad i x - F i x) * partialDeriv i φ.val x) =
        (∫ x in U, u.grad i x * partialDeriv i φ.val x) -
          (∫ x in U, F i x * partialDeriv i φ.val x) := by
    have heq : (fun x => (u.grad i x - F i x) * partialDeriv i φ.val x) =
        (fun x => u.grad i x * partialDeriv i φ.val x -
          F i x * partialDeriv i φ.val x) := by
      funext x
      exact sub_mul _ _ _
    rw [heq]
    exact integral_sub (f := fun x => u.grad i x * partialDeriv i φ.val x)
      (g := fun x => F i x * partialDeriv i φ.val x)
      ((u.grad_memLp i).integrable_mul (test_partial_memLp φ i))
      ((hF i).integrable_mul (test_partial_memLp φ i))
  simp_rw [hsub, Finset.sum_sub_distrib, h, sub_self]

end
end PercolationClusterHomogenization.Continuum
