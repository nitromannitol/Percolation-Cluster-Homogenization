import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Jensen's inequality for a probability kernel

A square-integrable function satisfies Jensen's inequality for a nonnegative
mass-one density.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory
open scoped ENNReal

/-- The square of a kernel average is bounded by the kernel average of the square. -/
theorem sq_integral_mul_le_integral_mul_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {ρ f : α → ℝ} (hρ : Measurable ρ) (hρ_nonneg : ∀ x, 0 ≤ ρ x)
    (hρ_mass : (∫⁻ x, ENNReal.ofReal (ρ x) ∂μ) = 1)
    (hf : Measurable f)
    (hf_sq : Integrable (fun x => f x ^ 2)
      (μ.withDensity (fun x => ENNReal.ofReal (ρ x)))) :
    (∫ x, ρ x * f x ∂μ) ^ 2 ≤ ∫ x, ρ x * f x ^ 2 ∂μ := by
  let ν := μ.withDensity (fun x => ENNReal.ofReal (ρ x))
  letI : IsProbabilityMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hρ_mass⟩
  have hfi : Integrable f ν :=
    ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 hf_sq).integrable (by norm_num)
  have hj := (Even.convexOn_pow (𝕜 := ℝ) (n := 2) (by norm_num)).map_integral_le
    (by fun_prop) isClosed_univ (Filter.Eventually.of_forall fun _ => Set.mem_univ _)
    hfi hf_sq
  have hrewrite (g : α → ℝ) :
      (∫ x, g x ∂ν) = ∫ x, ρ x * g x ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul hρ.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g]
    simp only [ENNReal.toReal_ofReal (hρ_nonneg _), smul_eq_mul]
  simpa only [Function.comp_def, hrewrite] using hj

end PercolationClusterHomogenization.Continuum
