import PercolationClusterHomogenization.Proofs.Continuum.AppendixACube

/-!
# Outer-scale averages for physical triadic cubes

The comparison of a parent average with child averages reduces to a finite
root-mean-square estimate. The cells below are the half-open translates of
physical cubes, indexed by their three positions in each coordinate.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Set
open scoped BigOperators

noncomputable section

/-- The half-open child of the centered physical cube at the next scale. -/
def appendixAChild (d m : ℕ) (j : Fin d → Fin 3) : Set (Point d) :=
  {x | ∀ i, ((j i : ℝ) - 1) * (3 : ℝ) ^ m - (3 : ℝ) ^ m / 2 ≤ x i ∧
    x i < ((j i : ℝ) - 1) * (3 : ℝ) ^ m + (3 : ℝ) ^ m / 2}

/-- The mean of the vectors indexed by the children is bounded by their root mean square. -/
theorem norm_child_mean_le_rms {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (v : (Fin d → Fin 3) → E) :
    ‖(((3 : ℝ) ^ d)⁻¹) • ∑ i, v i‖ ≤
      Real.sqrt (((3 : ℝ) ^ d)⁻¹ * ∑ i, ‖v i‖ ^ 2) := by
  classical
  let n : ℝ := (3 : ℝ) ^ d
  have hn : 0 < n := by positivity
  have ht : 0 ≤ ∑ i, ‖v i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hc : (∑ i, ‖v i‖) ^ 2 ≤ n * ∑ i, ‖v i‖ ^ 2 := by
    simpa [n] using (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin d → Fin 3 => (1 : ℝ)) (fun i => ‖v i‖))
  have hm : ‖∑ i, v i‖ ≤ ∑ i, ‖v i‖ := norm_sum_le _ _
  have hsq : ‖∑ i, v i‖ ^ 2 ≤ n * ∑ i, ‖v i‖ ^ 2 := by
    nlinarith [norm_nonneg (∑ i, v i)]
  apply Real.le_sqrt_of_sq_le
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn)]
  change (n⁻¹ * ‖∑ i, v i‖) ^ 2 ≤ n⁻¹ * ∑ i, ‖v i‖ ^ 2
  have hid : n⁻¹ ^ 2 * n = n⁻¹ := by field_simp
  calc
    (n⁻¹ * ‖∑ i, v i‖) ^ 2 = n⁻¹ ^ 2 * ‖∑ i, v i‖ ^ 2 := by ring
    _ ≤ n⁻¹ ^ 2 * (n * ∑ i, ‖v i‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    _ = n⁻¹ * ∑ i, ‖v i‖ ^ 2 := by rw [← mul_assoc, hid]

end
end PercolationClusterHomogenization.Continuum
