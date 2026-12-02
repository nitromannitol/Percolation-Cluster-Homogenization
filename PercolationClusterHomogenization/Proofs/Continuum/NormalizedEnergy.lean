import PercolationClusterHomogenization.Proofs.Continuum.ScalarEnergyIntegral

/-!
# Normalized Euclidean energy

The energy comparison holds for the normalized L² gradient magnitude.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory
open scoped ENNReal BigOperators

/-- The square of the Euclidean gradient magnitude is integrable. -/
theorem integrable_gradMagnitude_sq {d : ℕ} {U : Set (Point d)} (v : WeakW1 U 2) :
    Integrable (fun x => (gradMagnitude v.grad x) ^ 2) (volume.restrict U) := by
  have hi (i : Fin d) : Integrable (fun x => (v.grad i x) ^ 2) (volume.restrict U) := by
    have h := (v.grad_memLp i).integrable_mul (v.grad_memLp i)
    change Integrable (fun x => v.grad i x * v.grad i x) (volume.restrict U) at h
    simpa only [pow_two] using h
  have heq : (fun x => (gradMagnitude v.grad x) ^ 2) =
      (fun x => ∑ i, (v.grad i x) ^ 2) := by
    funext x
    exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (v.grad i x))
  rw [heq]
  exact integrable_finsetSum _ (fun i _ => hi i)

/-- Testing with the zero-trace difference controls the normalized L² gradient magnitude. -/
theorem normalizedEnergy_le {d : ℕ} {U : Set (Point d)} {a : ℝ}
    (m : ℕ) (ha : 0 < a) (v f : WeakW1 U 2) (htrace : SameTrace v f)
    (hv : IsScalarHarmonic a v) :
    normalizedPower m U 2 (gradMagnitude v.grad) ≤
      normalizedPower m U 2 (gradMagnitude f.grad) := by
  unfold normalizedPower
  simp only [Real.rpow_two, sq_abs]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gradMagnitude_sq v)
      (Filter.Eventually.of_forall fun x => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal (integrable_gradMagnitude_sq f)
      (Filter.Eventually.of_forall fun x => sq_nonneg _)]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (scalar_energy_integral ha v f htrace hv)) _

end PercolationClusterHomogenization.Continuum
