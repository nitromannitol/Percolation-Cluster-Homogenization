import PercolationClusterHomogenization.Proofs.Continuum.InteriorForcedCutoff

/-!
# Weighted energy estimates for forced equations

Young's inequality controls the energy associated with a cutoff test identity.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

/-- Absorption of the terms in a weighted forced-equation identity. -/
theorem cutoff_energy_of_integral_eq_zero {d : ℕ} {U : Set (Point d)}
    (u : WeakW1 U 2) (F : Fin d → Point d → ℝ)
    (hF : ∀ i, MemLp (F i) 2 (volume.restrict U))
    (v η : Point d → ℝ) (hv : MemLp v 2 (volume.restrict U))
    (hη : MemLp η ∞ (volume.restrict U))
    (hη' : ∀ i, MemLp (partialDeriv i η) ∞ (volume.restrict U))
    (htest : Integrable (fun x => ∑ i, (u.grad i x - F i x) *
      (η x ^ 2 * u.grad i x + 2 * η x * v x * partialDeriv i η x))
      (volume.restrict U))
    (hzero : (∫ x in U, ∑ i, (u.grad i x - F i x) *
      (η x ^ 2 * u.grad i x + 2 * η x * v x * partialDeriv i η x)) = 0) :
    Integrable (fun x => η x ^ 2 * ∑ i, (u.grad i x) ^ 2) (volume.restrict U) ∧
    Integrable (fun x => v x ^ 2 * ∑ i, (partialDeriv i η x) ^ 2)
      (volume.restrict U) ∧
    Integrable (fun x => η x ^ 2 * ∑ i, (F i x) ^ 2) (volume.restrict U) ∧
    (∫ x in U, η x ^ 2 * ∑ i, (u.grad i x) ^ 2) ≤
      10 * (∫ x in U, v x ^ 2 * ∑ i, (partialDeriv i η x) ^ 2) +
      4 * (∫ x in U, η x ^ 2 * ∑ i, (F i x) ^ 2) := by
  have hA (i : Fin d) : MemLp (fun x => η x * u.grad i x) 2 (volume.restrict U) :=
    (u.grad_memLp i).mul' hη
  have hB (i : Fin d) : MemLp (fun x => v x * partialDeriv i η x) 2
      (volume.restrict U) := by
    simpa only [mul_comm] using hv.mul' (hη' i)
  have hC (i : Fin d) : MemLp (fun x => η x * F i x) 2 (volume.restrict U) :=
    (hF i).mul' hη
  have hAint : Integrable (fun x => η x ^ 2 * ∑ i, (u.grad i x) ^ 2)
      (volume.restrict U) := by
    refine (integrable_finsetSum Finset.univ (fun i _ => (hA i).integrable_mul (hA i))).congr ?_
    filter_upwards [] with x
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.mul_apply]
    ring
  have hBint : Integrable (fun x => v x ^ 2 * ∑ i, (partialDeriv i η x) ^ 2)
      (volume.restrict U) := by
    refine (integrable_finsetSum Finset.univ (fun i _ => (hB i).integrable_mul (hB i))).congr ?_
    filter_upwards [] with x
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.mul_apply]
    ring
  have hCint : Integrable (fun x => η x ^ 2 * ∑ i, (F i x) ^ 2)
      (volume.restrict U) := by
    refine (integrable_finsetSum Finset.univ (fun i _ => (hC i).integrable_mul (hC i))).congr ?_
    filter_upwards [] with x
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.mul_apply]
    ring
  refine ⟨hAint, hBint, hCint, ?_⟩
  have hpoint (x : Point d) :
      (1 / 2 : ℝ) * (η x ^ 2 * ∑ i, (u.grad i x) ^ 2) -
          5 * (v x ^ 2 * ∑ i, (partialDeriv i η x) ^ 2) -
          2 * (η x ^ 2 * ∑ i, (F i x) ^ 2) ≤
        ∑ i, (u.grad i x - F i x) *
          (η x ^ 2 * u.grad i x + 2 * η x * v x * partialDeriv i η x) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    have h₁ := sq_nonneg (η x * u.grad i x / 2 + 2 * (v x * partialDeriv i η x))
    have h₂ := sq_nonneg (η x * u.grad i x / 2 - η x * F i x)
    have h₃ := sq_nonneg (v x * partialDeriv i η x - η x * F i x)
    nlinarith [h₁, h₂, h₃]
  have hi := integral_mono_ae ((hAint.const_mul (1 / 2)).sub (hBint.const_mul 5) |>.sub
      (hCint.const_mul 2)) htest (Filter.Eventually.of_forall hpoint)
  dsimp only [Pi.sub_apply] at hi
  rw [integral_sub (f := fun x => (1 / 2 : ℝ) * (η x ^ 2 * ∑ i, (u.grad i x) ^ 2) -
        5 * (v x ^ 2 * ∑ i, (partialDeriv i η x) ^ 2))
      (g := fun x => 2 * (η x ^ 2 * ∑ i, (F i x) ^ 2))
      ((hAint.const_mul (1 / 2)).sub (hBint.const_mul 5)) (hCint.const_mul 2),
    integral_sub (hAint.const_mul (1 / 2)) (hBint.const_mul 5),
    integral_const_mul, integral_const_mul, integral_const_mul, hzero] at hi
  linarith


/-- The shifted local energy estimate for a forced equation. -/
theorem isScalarForced_shifted_cutoff_energy {d : ℕ} {U : Set (Point d)}
    (u : WeakW1 U 2) (F : Fin d → Point d → ℝ)
    (hF : ∀ i, MemLp (F i) 2 (volume.restrict U))
    (htrace : HasZeroTrace u) (hu : IsScalarForced 1 u F hF)
    (η : TestFunction U) (c : ℝ)
    (hv : MemLp (fun x => u.value x - c) 2 (volume.restrict U)) :
    Integrable (fun x => η.val x ^ 2 * ∑ i, (u.grad i x) ^ 2) (volume.restrict U) ∧
    Integrable (fun x => (u.value x - c) ^ 2 * ∑ i, (partialDeriv i η.val x) ^ 2)
      (volume.restrict U) ∧
    Integrable (fun x => η.val x ^ 2 * ∑ i, (F i x) ^ 2) (volume.restrict U) ∧
    (∫ x in U, η.val x ^ 2 * ∑ i, (u.grad i x) ^ 2) ≤
      10 * (∫ x in U, (u.value x - c) ^ 2 * ∑ i, (partialDeriv i η.val x) ^ 2) +
      4 * (∫ x in U, η.val x ^ 2 * ∑ i, (F i x) ^ 2) := by
  obtain ⟨htest, hzero⟩ := isScalarForced_shifted_sq_cutoff_test u F hF htrace hu η c
  apply cutoff_energy_of_integral_eq_zero u F hF (fun x => u.value x - c) η.val hv
  · exact η.smooth.continuous.memLp_top_of_hasCompactSupport η.compact _
  · intro i
    exact ((η.smooth.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply
      contDiff_const).continuous.memLp_top_of_hasCompactSupport
      (η.compact.fderiv_apply ℝ (Pi.single i 1)) _
  · exact htest
  · exact hzero

end
end PercolationClusterHomogenization.Continuum
