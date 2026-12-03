import PercolationClusterHomogenization.Proofs.Continuum.AppendixACube
import PercolationClusterHomogenization.Proofs.Continuum.LpPowerIntegralConvergence

/-!
# Square-mean convergence on physical cubes

Strong square-mean convergence passes to the normalized square integral.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace PercolationClusterHomogenization.Continuum

/-- Strong convergence in the parent cube passes to the integral of the square. -/
theorem tendsto_integral_sq_appendixACube {d m : ℕ} (f : Point d → ℝ)
    (F : ℕ → Point d → ℝ)
    (hf : MemLp f 2 (volume.restrict (appendixACube d m)))
    (hF : ∀ n, MemLp (F n) 2 (volume.restrict (appendixACube d m)))
    (hconv : Tendsto (fun n => eLpNorm (F n - f) 2 (volume.restrict (appendixACube d m)))
      atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in appendixACube d m, (F n x) ^ 2) atTop
      (𝓝 (∫ x in appendixACube d m, (f x) ^ 2)) := by
  let μ := volume.restrict (appendixACube d m)
  have heq (g : Point d → ℝ) (hg : MemLp g 2 μ) :
      (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ) =
        ENNReal.ofReal (∫ x, (g x) ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hg.integrable_sq
      (Filter.Eventually.of_forall fun x => sq_nonneg (g x))]
    apply lintegral_congr
    intro x
    rw [Real.enorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have ht := tendsto_lintegral_rpow_enorm_of_tendsto_eLpNorm_sub (q := 2)
    (by norm_num) (by simpa using hF) (by simpa using hf) (by simpa using hconv)
  have hfin : (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ≠ ∞ := by
    rw [heq f hf]
    exact ENNReal.ofReal_ne_top
  have hreal := (ENNReal.tendsto_toReal hfin).comp ht
  have heqF (n : ℕ) : (∫⁻ x, ‖F n x‖ₑ ^ (2 : ℝ) ∂μ).toReal =
      ∫ x, (F n x) ^ 2 ∂μ := by
    rw [heq (F n) (hF n), ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
  change Tendsto (fun n => (∫⁻ x, ‖F n x‖ₑ ^ (2 : ℝ) ∂μ).toReal) atTop _ at hreal
  simp only [heqF, heq f hf,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)] at hreal
  exact hreal

end PercolationClusterHomogenization.Continuum
