import PercolationClusterHomogenization.Proofs.Continuum.WeakSobolev

/-!
# Coordinate derivative bounds

The operator norm of a derivative is bounded by the sum of its coordinate derivatives.
-/

namespace PercolationClusterHomogenization.Continuum

open scoped BigOperators

/-- A linear functional on coordinate space is bounded by the sum of its coordinate values. -/
theorem norm_coordinate_functional_le_sum {d : ℕ} (L : Point d →L[ℝ] ℝ) :
    ‖L‖ ≤ ∑ i, ‖L (Pi.single i 1)‖ := by
  classical
  apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  intro x
  calc
    ‖L x‖ = ‖∑ i, x i • L (Pi.single i 1)‖ := by
      have hs (i : Fin d) : L (Pi.single i (x i)) = x i • L (Pi.single i 1) := by
        rw [← map_smul, ← Pi.single_smul]
        simp only [smul_eq_mul, mul_one]
      conv_lhs => rw [← Finset.univ_sum_single x]
      rw [map_sum]
      simp only [hs]
    _ ≤ ∑ i, ‖x i • L (Pi.single i 1)‖ := norm_sum_le _ _
    _ ≤ (∑ i, ‖L (Pi.single i 1)‖) * ‖x‖ := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul, Real.norm_eq_abs]
      simpa only [mul_comm, Real.norm_eq_abs] using
        mul_le_mul_of_nonneg_right (norm_le_pi_norm x i) (norm_nonneg (L (Pi.single i 1)))

/-- The norm of the Fréchet derivative is bounded by the coordinate derivatives. -/
theorem norm_fderiv_le_sum_partialDeriv {d : ℕ} (f : Point d → ℝ) (x : Point d) :
    ‖fderiv ℝ f x‖ ≤ ∑ i, |partialDeriv i f x| := by
  simpa only [partialDeriv, Real.norm_eq_abs] using
    norm_coordinate_functional_le_sum (fderiv ℝ f x)

end PercolationClusterHomogenization.Continuum
