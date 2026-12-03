import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Finite-cover bounds for nonnegative integrals. -/

open MeasureTheory
open scoped BigOperators

namespace Rigidity.Proofs.Regularity

/-- A nonnegative integrand on a set covered by finitely many measurable sets has integral
at most the sum of its integrals on the covering sets. The covering sets may overlap. -/
theorem setIntegral_le_sum_of_finite_cover {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (I : Finset ι) (S : Set α) (B : ι → Set α) (f : α → ℝ)
    (hS : MeasurableSet S) (hB : ∀ i ∈ I, MeasurableSet (B i))
    (hcover : S ⊆ ⋃ i ∈ I, B i) (hf : ∀ i ∈ I, IntegrableOn f (B i) μ)
    (hnonneg : ∀ᵐ x ∂μ, 0 ≤ f x) :
    ∫ x in S, f x ∂μ ≤ ∑ i ∈ I, ∫ x in B i, f x ∂μ := by
  classical
  have hfi : ∀ i ∈ I, Integrable ((B i).indicator f) μ :=
    fun i hi => (hf i hi).integrable_indicator (hB i hi)
  have hSi : Integrable (S.indicator f) μ :=
    ((integrableOn_finset_iUnion.mpr hf).mono_set hcover).integrable_indicator hS
  have hpoint : ∀ᵐ x ∂μ, S.indicator f x ≤ ∑ i ∈ I, (B i).indicator f x := by
    filter_upwards [hnonneg] with x hx
    have hn : ∀ i ∈ I, 0 ≤ (B i).indicator f x := by
      intro i hi
      by_cases h : x ∈ B i
      · simpa only [Set.indicator_of_mem h] using hx
      · simp only [Set.indicator_of_notMem h, le_refl]
    by_cases hs : x ∈ S
    · have hxcover := hcover hs
      simp only [Set.mem_iUnion] at hxcover
      obtain ⟨i, hi, hxi⟩ := hxcover
      rw [Set.indicator_of_mem hs]
      calc
        f x = (B i).indicator f x := by simp only [Set.indicator_of_mem hxi]
        _ ≤ _ := Finset.single_le_sum hn hi
    · rw [Set.indicator_of_notMem hs]
      exact Finset.sum_nonneg hn
  calc
    ∫ x in S, f x ∂μ = ∫ x, S.indicator f x ∂μ := (integral_indicator hS).symm
    _ ≤ ∫ x, ∑ i ∈ I, (B i).indicator f x ∂μ :=
      integral_mono_ae hSi (integrable_finsetSum I hfi) hpoint
    _ = ∑ i ∈ I, ∫ x in B i, f x ∂μ := by
      rw [integral_finsetSum I hfi]
      exact Finset.sum_congr rfl fun i hi => integral_indicator (hB i hi)

/-- A uniform local bound on at most `N` covering sets gives the bound `N * M`. -/
theorem setIntegral_le_card_mul_of_finite_cover {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (I : Finset ι) (S : Set α) (B : ι → Set α) (f : α → ℝ)
    (N : ℕ) (M : ℝ) (hS : MeasurableSet S) (hB : ∀ i ∈ I, MeasurableSet (B i))
    (hcover : S ⊆ ⋃ i ∈ I, B i) (hf : ∀ i ∈ I, IntegrableOn f (B i) μ)
    (hnonneg : ∀ᵐ x ∂μ, 0 ≤ f x) (hM : 0 ≤ M) (hcard : I.card ≤ N)
    (hlocal : ∀ i ∈ I, ∫ x in B i, f x ∂μ ≤ M) :
    ∫ x in S, f x ∂μ ≤ (N : ℝ) * M := by
  calc
    ∫ x in S, f x ∂μ ≤ ∑ i ∈ I, ∫ x in B i, f x ∂μ :=
      setIntegral_le_sum_of_finite_cover μ I S B f hS hB hcover hf hnonneg
    _ ≤ ∑ _i ∈ I, M := Finset.sum_le_sum hlocal
    _ = (I.card : ℝ) * M := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) * M := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hM

end Rigidity.Proofs.Regularity
