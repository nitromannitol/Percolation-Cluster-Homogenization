import PercolationClusterHomogenization.Proofs.Continuum.CoordinateDerivativeBound

/-!
# Lᵖ bounds for derivatives of test functions

Coordinate L² bounds control the derivative at every exponent between one and two.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory
open scoped ENNReal BigOperators

/-- The derivative Lᵖ norm is controlled by the L² graph norm. -/
theorem TestFunction.eLpNorm_fderiv_le_graph {d : ℕ} {U : Set (Point d)}
    (φ : TestFunction U) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp2 : p ≤ 2) :
    eLpNorm (fderiv ℝ φ.val) p (volume.restrict U) ≤
      ∑ _i : Fin d, (ENNReal.ofReal ‖testGraph φ‖ *
        (volume.restrict U) Set.univ ^ (1 / p.toReal - 1 / (2 : ℝ≥0∞).toReal)) := by
  classical
  let μ := volume.restrict U
  have hcoord (i : Fin d) : eLpNorm (partialDeriv i φ.val) 2 μ ≤
      ENNReal.ofReal ‖testGraph φ‖ := by
    calc
      _ = ‖(test_partial_memLp φ i).toLp (partialDeriv i φ.val)‖ₑ :=
        (Lp.enorm_toLp (test_partial_memLp φ i)).symm
      _ ≤ ‖testGraph φ‖ₑ := by
        apply enorm_le_iff_norm_le.mpr
        simpa only [testGraph, WithLp.ofLp_toLp, Fin.cons_succ] using
          PiLp.norm_apply_le (testGraph φ) i.succ
      _ = ENNReal.ofReal ‖testGraph φ‖ := (ofReal_norm (testGraph φ)).symm
  calc
    eLpNorm (fderiv ℝ φ.val) p μ ≤
        eLpNorm (∑ i : Fin d, fun x => ‖partialDeriv i φ.val x‖) p μ := by
      apply eLpNorm_mono_ae_real
      exact Filter.Eventually.of_forall fun x => by
        simpa only [Finset.sum_apply, Real.norm_eq_abs] using
          norm_fderiv_le_sum_partialDeriv φ.val x
    _ ≤ ∑ i : Fin d, eLpNorm (fun x => ‖partialDeriv i φ.val x‖) p μ := by
      exact eLpNorm_sum_le (fun i _ => (test_partial_memLp φ i).aestronglyMeasurable.norm) hp
    _ ≤ ∑ _i : Fin d, (ENNReal.ofReal ‖testGraph φ‖ *
        μ Set.univ ^ (1 / p.toReal - 1 / (2 : ℝ≥0∞).toReal)) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [eLpNorm_norm]
      exact (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp2
        (test_partial_memLp φ i).aestronglyMeasurable).trans
        (mul_le_mul_left (hcoord i) _)

end PercolationClusterHomogenization.Continuum
