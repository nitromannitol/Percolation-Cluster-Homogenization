import PercolationClusterHomogenization.Proofs.Continuum.ScalarEnergy

/-!
# The integral form of the scalar energy estimate

The squared L² gradient estimate is stated using the explicit weak derivatives.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory
open scoped ENNReal BigOperators

/-- The energy comparison in coordinate-integral form. -/
theorem scalar_energy_integrals {d : ℕ} {U : Set (Point d)} {a : ℝ}
    (ha : 0 < a) (v f : WeakW1 U 2) (htrace : SameTrace v f)
    (hv : IsScalarHarmonic a v) :
    (∑ i, ∫ x in U, (v.grad i x) ^ 2) ≤
      ∑ i, ∫ x in U, (f.grad i x) ^ 2 := by
  rw [← gradient_norm_sq_eq_integrals v, ← gradient_norm_sq_eq_integrals f]
  have h := scalar_energy_estimate ha v f htrace hv
  have hn := norm_nonneg (graphGradient (graph v))
  have hm := norm_nonneg (graphGradient (graph f))
  nlinarith

/-- The same energy comparison divided by `3^(d*m)`. -/
theorem scalar_energy_normalized_integrals {d : ℕ} {U : Set (Point d)} {a : ℝ}
    (m : ℕ) (ha : 0 < a) (v f : WeakW1 U 2) (htrace : SameTrace v f)
    (hv : IsScalarHarmonic a v) :
    ((3 : ℝ) ^ (d * m))⁻¹ * (∑ i, ∫ x in U, (v.grad i x) ^ 2) ≤
      ((3 : ℝ) ^ (d * m))⁻¹ * (∑ i, ∫ x in U, (f.grad i x) ^ 2) :=
  mul_le_mul_of_nonneg_left (scalar_energy_integrals ha v f htrace hv) (by positivity)

/-- The squared Hilbert gradient norm is the integral of the Euclidean squared magnitude. -/
theorem gradient_norm_sq_eq_integral {d : ℕ} {U : Set (Point d)}
    (v : WeakW1 U 2) :
    ‖graphGradient (graph v)‖ ^ 2 = ∫ x in U, (gradMagnitude v.grad x) ^ 2 := by
  rw [gradient_norm_sq_eq_integrals]
  have hi (i : Fin d) : Integrable (fun x => (v.grad i x) ^ 2) (volume.restrict U) := by
    have h := (v.grad_memLp i).integrable_mul (v.grad_memLp i)
    change Integrable (fun x => v.grad i x * v.grad i x) (volume.restrict U) at h
    simpa only [pow_two] using h
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  apply integral_congr_ae
  filter_upwards [] with x
  symm
  exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (v.grad i x))

/-- The energy estimate written with the Euclidean gradient magnitude. -/
theorem scalar_energy_integral {d : ℕ} {U : Set (Point d)} {a : ℝ}
    (ha : 0 < a) (v f : WeakW1 U 2) (htrace : SameTrace v f)
    (hv : IsScalarHarmonic a v) :
    (∫ x in U, (gradMagnitude v.grad x) ^ 2) ≤
      ∫ x in U, (gradMagnitude f.grad x) ^ 2 := by
  rw [← gradient_norm_sq_eq_integral v, ← gradient_norm_sq_eq_integral f]
  have h := scalar_energy_estimate ha v f htrace hv
  have hn := norm_nonneg (graphGradient (graph v))
  have hm := norm_nonneg (graphGradient (graph f))
  nlinarith

end PercolationClusterHomogenization.Continuum
