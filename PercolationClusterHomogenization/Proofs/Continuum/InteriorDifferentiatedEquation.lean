import PercolationClusterHomogenization.Proofs.Continuum.InteriorWeakEquation

/-!
# Differentiated weak harmonic equation

Weak derivatives of the gradient satisfy the differentiated scalar equation.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory
open scoped BigOperators Topology

noncomputable section

/-- Smooth coordinate derivatives commute. -/
theorem partialDeriv_partialDeriv_comm {d : ℕ} (f : Point d → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i j : Fin d) (x : Point d) :
    partialDeriv i (partialDeriv j f) x = partialDeriv j (partialDeriv i f) x := by
  have ht : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by
    change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
    exact WithTop.coe_le_coe.mpr le_top
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := 1) (by rw [one_add_one_eq_two]; exact ht)).differentiable
      (by norm_num)) x
  have hs := (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simpa using ht)
    (Pi.single i 1) (Pi.single j 1)
  have he (v : Point d) : fderiv ℝ (fun y => fderiv ℝ f y v) x =
      (fderiv ℝ (fderiv ℝ f) x).flip v := by
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  change (fderiv ℝ (fun y => fderiv ℝ f y (Pi.single j 1)) x) (Pi.single i 1) =
    (fderiv ℝ (fun y => fderiv ℝ f y (Pi.single i 1)) x) (Pi.single j 1)
  rw [he, he]
  simpa only [ContinuousLinearMap.flip_apply] using hs

/-- A weak derivative of each gradient coordinate satisfies the differentiated equation. -/
theorem IsScalarHarmonic.test_weak_derivative {d : ℕ} {U : Set (Point d)} {a : ℝ}
    {v : WeakW1 U 2} (hv : IsScalarHarmonic a v) (ha : a ≠ 0)
    (j : Fin d) (g : Fin d → Point d → ℝ)
    (hg : ∀ i, IsWeakPartial U (v.grad i) (g i) j) (φ : TestFunction U) :
    (∑ i, ∫ x in U, g i x * partialDeriv i φ.val x) = 0 := by
  have h := hv.test_deriv ha φ j
  have heq (i : Fin d) :
      (∫ x in U, v.grad i x * partialDeriv i (partialDeriv j φ.val) x) =
        -(∫ x in U, g i x * partialDeriv i φ.val x) := by
    have hi := (hg i (φ.deriv i)).2.2
    change (∫ x in U, v.grad i x * partialDeriv j (partialDeriv i φ.val) x) =
      -(∫ x in U, g i x * partialDeriv i φ.val x) at hi
    simpa only [partialDeriv_partialDeriv_comm φ.val φ.smooth i j] using hi
  simpa only [heq, Finset.sum_neg_distrib, neg_eq_zero] using h

end
end PercolationClusterHomogenization.Continuum
