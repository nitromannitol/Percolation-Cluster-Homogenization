import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Limits of squared oscillation bounds

Strong convergence in L¹ gives convergence of averages. An almost everywhere limit then
inherits an eventual bound on the squared oscillation by Fatou's lemma.
-/

namespace PercolationClusterHomogenization.Continuum

open Filter MeasureTheory
open scoped ENNReal Topology

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Averages converge when the functions converge strongly in L¹. -/
theorem tendsto_average_of_L1 {f : α → ℝ} {F : ℕ → α → ℝ}
    (hf : Integrable f μ) (hF : ∀ n, Integrable (F n) μ)
    (hL1 : Tendsto (fun n ↦ eLpNorm (F n - f) 1 μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ⨍ x, F n x ∂μ) atTop (𝓝 (⨍ x, f x ∂μ)) := by
  have h := tendsto_integral_of_L1' f hf.aestronglyMeasurable
    (Filter.Eventually.of_forall hF) hL1
  simp only [average_eq, smul_eq_mul]
  exact tendsto_const_nhds.mul h

/-- An eventual bound on squared deviations from the average passes to an almost everywhere
limit if the functions also converge strongly in L¹. -/
theorem lintegral_sq_sub_average_le_of_tendsto {f : α → ℝ} {F : ℕ → α → ℝ}
    {A : ℕ → ℝ≥0∞} {a : ℝ≥0∞}
    (hf : Integrable f μ) (hF : ∀ n, Integrable (F n) μ)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x)))
    (hL1 : Tendsto (fun n ↦ eLpNorm (F n - f) 1 μ) atTop (𝓝 0))
    (hA : Tendsto A atTop (𝓝 a))
    (hbound : ∀ᶠ n in atTop,
      (∫⁻ x, ENNReal.ofReal ((F n x - ⨍ y, F n y ∂μ) ^ 2) ∂μ) ≤ A n) :
    (∫⁻ x, ENNReal.ofReal ((f x - ⨍ y, f y ∂μ) ^ 2) ∂μ) ≤ a := by
  have hmean := tendsto_average_of_L1 hf hF hL1
  have hpoint : ∀ᵐ x ∂μ,
      Tendsto (fun n ↦ ENNReal.ofReal ((F n x - ⨍ y, F n y ∂μ) ^ 2)) atTop
        (𝓝 (ENNReal.ofReal ((f x - ⨍ y, f y ∂μ) ^ 2))) := by
    filter_upwards [hae] with x hx
    exact ENNReal.tendsto_ofReal ((hx.sub hmean).pow 2)
  calc
    (∫⁻ x, ENNReal.ofReal ((f x - ⨍ y, f y ∂μ) ^ 2) ∂μ) =
        ∫⁻ x, liminf (fun n ↦ ENNReal.ofReal ((F n x - ⨍ y, F n y ∂μ) ^ 2)) atTop ∂μ :=
      lintegral_congr_ae (hpoint.mono fun _ hx ↦ hx.liminf_eq.symm)
    _ ≤ liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal ((F n x - ⨍ y, F n y ∂μ) ^ 2) ∂μ) atTop := by
      apply lintegral_liminf_le'
      intro n
      exact (((hF n).aestronglyMeasurable.aemeasurable.sub_const _).pow_const 2).ennreal_ofReal
    _ ≤ liminf A atTop := liminf_le_liminf hbound
    _ = a := hA.liminf_eq

end PercolationClusterHomogenization.Continuum
