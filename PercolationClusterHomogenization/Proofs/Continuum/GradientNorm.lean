import PercolationClusterHomogenization.Proofs.Continuum.HessianEstimate

/-!
# Euclidean gradient norm inequalities

The normalized Euclidean gradient magnitudes obey the triangle inequality.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

/-- A vector field evaluated in the Euclidean norm on its coordinates. -/
def vectorAt {d : ℕ} (g : Fin d → Point d → ℝ) (x : Point d) :
    PiLp 2 (fun _ : Fin d => ℝ) := WithLp.toLp 2 (fun i => g i x)

/-- The magnitude is the Euclidean norm of the coordinate vector. -/
theorem gradMagnitude_eq_norm {d : ℕ} (g : Fin d → Point d → ℝ) (x : Point d) :
    gradMagnitude g x = ‖vectorAt g x‖ := by
  rw [PiLp.norm_eq_of_L2]
  simp only [vectorAt, gradMagnitude, Real.norm_eq_abs, sq_abs]

/-- Coordinate membership implies membership of the Euclidean magnitude. -/
theorem memLp_gradMagnitude {d : ℕ} {μ : Measure (Point d)} {p : ℝ≥0∞}
    (g : Fin d → Point d → ℝ) (hg : ∀ i, MemLp (g i) p μ) :
    MemLp (gradMagnitude g) p μ := by
  have hvec : MemLp (vectorAt g) p μ := memLp_piLp_iff.mpr hg
  convert hvec.norm using 1
  funext x
  exact gradMagnitude_eq_norm g x

/-- Euclidean magnitudes satisfy the pointwise triangle inequality. -/
theorem gradMagnitude_add_le {d : ℕ} (g h : Fin d → Point d → ℝ) (x : Point d) :
    gradMagnitude (g + h) x ≤ gradMagnitude g x + gradMagnitude h x := by
  rw [gradMagnitude_eq_norm, gradMagnitude_eq_norm, gradMagnitude_eq_norm]
  have heq : vectorAt (g + h) x = vectorAt g x + vectorAt h x := by
    rw [WithLp.ext_iff]
    rfl
  rw [heq]
  exact norm_add_le _ _

/-- The normalized Euclidean gradient seminorm satisfies Minkowski's inequality. -/
theorem normalizedPower_grad_add_le {d : ℕ} (m : ℕ) (corner : Point d) (p : ℝ)
    (hp : 1 ≤ p) (g h : Fin d → Point d → ℝ)
    (hg : AEStronglyMeasurable (gradMagnitude g) (cubeMeasure m corner))
    (hh : AEStronglyMeasurable (gradMagnitude h) (cubeMeasure m corner)) :
    normalizedPower m (triadicOpenCube m corner) p (gradMagnitude (g + h)) ≤
      normalizedPower m (triadicOpenCube m corner) p (gradMagnitude g) +
        normalizedPower m (triadicOpenCube m corner) p (gradMagnitude h) := by
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp
  simp only [normalizedPower_eq_eLpNorm m corner p hp0]
  calc
    _ ≤ eLpNorm (gradMagnitude g + gradMagnitude h) (ENNReal.ofReal p)
        (cubeMeasure m corner) := by
      apply eLpNorm_mono_real
      intro x
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ gradMagnitude (g + h) x from
        Real.sqrt_nonneg _)]
      exact gradMagnitude_add_le g h x
    _ ≤ _ := eLpNorm_add_le hg hh (by simpa using ENNReal.ofReal_le_ofReal hp)

/-- Euclidean magnitudes scale by the absolute value of the scalar. -/
theorem gradMagnitude_smul {d : ℕ} (c : ℝ) (g : Fin d → Point d → ℝ) (x : Point d) :
    gradMagnitude (c • g) x = |c| * gradMagnitude g x := by
  rw [gradMagnitude_eq_norm, gradMagnitude_eq_norm]
  have heq : vectorAt (c • g) x = c • vectorAt g x := by
    rw [WithLp.ext_iff]
    rfl
  rw [heq, norm_smul, Real.norm_eq_abs]

/-- Normalized Euclidean gradient seminorms scale by the absolute value. -/
theorem normalizedPower_grad_smul {d : ℕ} (m : ℕ) (corner : Point d) (p : ℝ)
    (hp : 0 < p) (c : ℝ) (g : Fin d → Point d → ℝ) :
    normalizedPower m (triadicOpenCube m corner) p (gradMagnitude (c • g)) =
      ENNReal.ofReal |c| * normalizedPower m (triadicOpenCube m corner) p (gradMagnitude g) := by
  simp only [normalizedPower_eq_eLpNorm m corner p hp]
  have heq : gradMagnitude (c • g) = |c| • gradMagnitude g := by
    funext x
    exact gradMagnitude_smul c g x
  rw [heq, eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_abs]

end
end PercolationClusterHomogenization.Continuum
