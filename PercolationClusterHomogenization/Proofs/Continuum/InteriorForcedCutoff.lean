import PercolationClusterHomogenization.Proofs.Continuum.ForcedZeroTraceCutoff
import PercolationClusterHomogenization.Proofs.Continuum.ForcedCutoffTests

/-!
# Shifted cutoff tests for forced solutions

A compactly supported cutoff permits testing a forced equation with a shifted solution.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

/-- The shifted squared-cutoff test identity, including integrability. -/
theorem isScalarForced_shifted_sq_cutoff_test {d : ℕ} {U : Set (Point d)}
    (u : WeakW1 U 2) (F : Fin d → Point d → ℝ)
    (hF : ∀ i, MemLp (F i) 2 (volume.restrict U))
    (htrace : HasZeroTrace u) (hu : IsScalarForced 1 u F hF)
    (η : TestFunction U) (c : ℝ) :
    Integrable (fun x => ∑ i, (u.grad i x - F i x) *
      (η.val x ^ 2 * u.grad i x + 2 * η.val x * (u.value x - c) *
        partialDeriv i η.val x)) (volume.restrict U) ∧
    (∫ x in U, ∑ i, (u.grad i x - F i x) *
      (η.val x ^ 2 * u.grad i x + 2 * η.val x * (u.value x - c) *
        partialDeriv i η.val x)) = 0 := by
  have hη₂ : MemLp (η.val * η.val) ∞ (volume.restrict U) :=
    (η.smooth.mul η.smooth).continuous.memLp_top_of_hasCompactSupport η.compact.mul_right _
  have hη₂' (i : Fin d) : MemLp (partialDeriv i (η.val * η.val)) ∞
      (volume.restrict U) :=
    (((η.smooth.mul η.smooth).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply
      contDiff_const).continuous.memLp_top_of_hasCompactSupport
      (η.compact.mul_right.fderiv_apply ℝ (Pi.single i 1)) _
  obtain ⟨h₁, hz₁⟩ := isScalarForced_sq_cutoff_test u F hF htrace hu η.val η.smooth hη₂ hη₂'
  obtain ⟨h₂, hz₂⟩ := isScalarForced_mulSmooth_test u F hF hu η η.val η.smooth
  have heq : (fun x => ∑ i, (u.grad i x - F i x) *
      (η.val x ^ 2 * u.grad i x + 2 * η.val x * (u.value x - c) *
        partialDeriv i η.val x)) =
      (fun x => (∑ i, (u.grad i x - F i x) *
        (η.val x ^ 2 * u.grad i x + 2 * η.val x * u.value x *
          partialDeriv i η.val x)) - c *
        (∑ i, (u.grad i x - F i x) *
          (η.val x * partialDeriv i η.val x + η.val x * partialDeriv i η.val x))) := by
    funext x
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [heq]
  constructor
  · exact h₁.sub (h₂.const_mul c)
  · rw [integral_sub h₁ (h₂.const_mul c), integral_const_mul, hz₁, hz₂]
    ring

end
end PercolationClusterHomogenization.Continuum
