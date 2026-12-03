import PercolationClusterHomogenization.Proofs.Continuum.InwardDilation
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The dilation norm factor near one

The change-of-variables factor converges to one as the dilation tends to one.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Filter
open scoped ENNReal Topology

/-- The `L²` dilation factor converges to one. -/
theorem tendsto_inward_dilation_factor (d : ℕ) :
    Tendsto (fun a : ℝ => (ENNReal.ofReal |(a ^ d)⁻¹|) ^ (1 / (2 : ℝ≥0∞)).toReal)
      (𝓝 1) (𝓝 1) := by
  have h : ContinuousAt (fun a : ℝ => |(a ^ d)⁻¹|) 1 :=
    ((continuous_id.pow d).continuousAt.inv₀ (by simp)).abs
  have hr : Continuous (fun x : ℝ≥0∞ => x ^ (1 / (2 : ℝ≥0∞)).toReal) :=
    ENNReal.continuous_rpow_const
  have h' := (hr.tendsto (ENNReal.ofReal |((1 : ℝ) ^ d)⁻¹|)).comp
    ((ENNReal.continuous_ofReal.tendsto _).comp h.tendsto)
  simpa only [Function.comp_def, one_pow, inv_one, abs_one, ENNReal.ofReal_one,
    ENNReal.one_rpow] using h'

end PercolationClusterHomogenization.Continuum
