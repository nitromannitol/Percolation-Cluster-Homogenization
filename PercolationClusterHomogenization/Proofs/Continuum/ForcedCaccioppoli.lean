import PercolationClusterHomogenization.Proofs.Continuum.ForcedZeroTraceCutoff

/-!
# Local energy estimate for forced solutions

A bounded smooth cutoff localizes the energy estimate for a zero-trace solution
with independent divergence-form forcing.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

/-- A localized energy bound for a scalar forced equation. -/
theorem isScalarForced_cutoff_energy {d : ℕ} {U : Set (Point d)}
    (u : WeakW1 U 2) (F : Fin d → Point d → ℝ)
    (hF : ∀ i, MemLp (F i) 2 (volume.restrict U))
    (htrace : HasZeroTrace u) (hu : IsScalarForced 1 u F hF)
    (η : Point d → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bound : MemLp η ∞ (volume.restrict U))
    (hη'_bound : ∀ i, MemLp (partialDeriv i η) ∞ (volume.restrict U))
    (hη₂ : MemLp (η * η) ∞ (volume.restrict U))
    (hη₂' : ∀ i, MemLp (partialDeriv i (η * η)) ∞ (volume.restrict U)) :
    Integrable (fun x => η x ^ 2 * ∑ i, (u.grad i x) ^ 2) (volume.restrict U) ∧
    Integrable (fun x => u.value x ^ 2 * ∑ i, (partialDeriv i η x) ^ 2)
      (volume.restrict U) ∧
    Integrable (fun x => η x ^ 2 * ∑ i, (F i x) ^ 2) (volume.restrict U) ∧
    (∫ x in U, η x ^ 2 * ∑ i, (u.grad i x) ^ 2) ≤
      10 * (∫ x in U, u.value x ^ 2 * ∑ i, (partialDeriv i η x) ^ 2) +
      4 * (∫ x in U, η x ^ 2 * ∑ i, (F i x) ^ 2) := by
  have hA (i : Fin d) : MemLp (fun x => η x * u.grad i x) 2 (volume.restrict U) :=
    (u.grad_memLp i).mul' hη_bound
  have hB (i : Fin d) : MemLp (fun x => u.value x * partialDeriv i η x) 2
      (volume.restrict U) := by
    simpa only [mul_comm] using u.value_memLp.mul' (hη'_bound i)
  have hC (i : Fin d) : MemLp (fun x => η x * F i x) 2 (volume.restrict U) :=
    (hF i).mul' hη_bound
  have hAint : Integrable (fun x => η x ^ 2 * ∑ i, (u.grad i x) ^ 2)
      (volume.restrict U) := by
    refine (integrable_finsetSum Finset.univ (fun i _ => (hA i).integrable_mul (hA i))).congr ?_
    filter_upwards [] with x
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.mul_apply]
    ring
  have hBint : Integrable (fun x => u.value x ^ 2 * ∑ i, (partialDeriv i η x) ^ 2)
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
  obtain ⟨htest, hzero⟩ := isScalarForced_sq_cutoff_test u F hF htrace hu η hη hη₂ hη₂'
  have hpoint (x : Point d) :
      (1 / 2 : ℝ) * (η x ^ 2 * ∑ i, (u.grad i x) ^ 2) -
          5 * (u.value x ^ 2 * ∑ i, (partialDeriv i η x) ^ 2) -
          2 * (η x ^ 2 * ∑ i, (F i x) ^ 2) ≤
        ∑ i, (u.grad i x - F i x) *
          (η x ^ 2 * u.grad i x + 2 * η x * u.value x * partialDeriv i η x) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    have h₁ := sq_nonneg (η x * u.grad i x / 2 + 2 * (u.value x * partialDeriv i η x))
    have h₂ := sq_nonneg (η x * u.grad i x / 2 - η x * F i x)
    have h₃ := sq_nonneg (u.value x * partialDeriv i η x - η x * F i x)
    nlinarith [h₁, h₂, h₃]
  have hi := integral_mono_ae ((hAint.const_mul (1 / 2)).sub (hBint.const_mul 5) |>.sub
      (hCint.const_mul 2)) htest (Filter.Eventually.of_forall hpoint)
  dsimp only [Pi.sub_apply] at hi
  rw [integral_sub (f := fun x => (1 / 2 : ℝ) * (η x ^ 2 * ∑ i, (u.grad i x) ^ 2) -
        5 * (u.value x ^ 2 * ∑ i, (partialDeriv i η x) ^ 2))
      (g := fun x => 2 * (η x ^ 2 * ∑ i, (F i x) ^ 2))
      ((hAint.const_mul (1 / 2)).sub (hBint.const_mul 5)) (hCint.const_mul 2),
    integral_sub (hAint.const_mul (1 / 2)) (hBint.const_mul 5),
    integral_const_mul, integral_const_mul, integral_const_mul, hzero] at hi
  linarith


/-- The localized energy bound for a smooth compactly supported cutoff. -/
theorem isScalarForced_compact_cutoff_energy {d : ℕ} {U : Set (Point d)}
    (u : WeakW1 U 2) (F : Fin d → Point d → ℝ)
    (hF : ∀ i, MemLp (F i) 2 (volume.restrict U))
    (htrace : HasZeroTrace u) (hu : IsScalarForced 1 u F hF)
    (η : Point d → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η) :
    Integrable (fun x => η x ^ 2 * ∑ i, (u.grad i x) ^ 2) (volume.restrict U) ∧
    Integrable (fun x => u.value x ^ 2 * ∑ i, (partialDeriv i η x) ^ 2)
      (volume.restrict U) ∧
    Integrable (fun x => η x ^ 2 * ∑ i, (F i x) ^ 2) (volume.restrict U) ∧
    (∫ x in U, η x ^ 2 * ∑ i, (u.grad i x) ^ 2) ≤
      10 * (∫ x in U, u.value x ^ 2 * ∑ i, (partialDeriv i η x) ^ 2) +
      4 * (∫ x in U, η x ^ 2 * ∑ i, (F i x) ^ 2) := by
  apply isScalarForced_cutoff_energy u F hF htrace hu η hη
  · exact hη.continuous.memLp_top_of_hasCompactSupport hηc _
  · intro i
    exact ((hη.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply
      contDiff_const).continuous.memLp_top_of_hasCompactSupport
      (hηc.fderiv_apply ℝ (Pi.single i 1)) _
  · exact (hη.mul hη).continuous.memLp_top_of_hasCompactSupport hηc.mul_right _
  · intro i
    exact (((hη.mul hη).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply
      contDiff_const).continuous.memLp_top_of_hasCompactSupport
      (hηc.mul_right.fderiv_apply ℝ (Pi.single i 1)) _

end
end PercolationClusterHomogenization.Continuum
