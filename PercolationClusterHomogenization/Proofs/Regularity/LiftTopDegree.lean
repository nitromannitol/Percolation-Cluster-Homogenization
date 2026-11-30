import PercolationClusterHomogenization.Proofs.Regularity.HomogeneousLiftError

/-!
# Removing the top homogeneous lift
-/

namespace Rigidity.Proofs.Regularity

open MvPolynomial

variable {d : ℕ}

/-- Homogeneous coefficients at two radii differ by the corresponding power of the radius ratio. -/
theorem norm_continuumScaledCoefficients_eq_ratio_pow {k j : ℕ} {p : MvPolynomial (Fin d) ℝ}
    (hp : p.IsHomogeneous j) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 < s) :
    ‖continuumScaledCoefficients k p r‖ =
      (r / s) ^ j * ‖continuumScaledCoefficients k p s‖ := by
  rw [continuumScaledCoefficients_eq_smul_of_isHomogeneous k p hp r,
    continuumScaledCoefficients_eq_smul_of_isHomogeneous k p hp s, norm_smul, norm_smul,
    Real.norm_of_nonneg (pow_nonneg hr _), Real.norm_of_nonneg (pow_nonneg hs.le _), div_pow]
  field_simp

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

/-- The top component of a lifted polynomial can be removed with an error of its homogeneous
order. The coefficient norm of the original polynomial is read at the larger radius. -/
theorem harmonicPolynomialLift_drop_top_le (N : ℝ → AddGroupSeminorm F)
    (lift : ∀ j, homogeneousHarmonicPolynomials d j →ₗ[ℝ] F)
    (k : ℕ) {r s CU CL : ℝ} (hr : 0 ≤ r) (hs : 0 < s) (hCU : 0 ≤ CU)
    (hTop : ∀ q : homogeneousHarmonicPolynomials d (k + 1),
      N r (lift (k + 1) q) ≤ CU * ‖continuumScaledCoefficients (k + 1) q.val r‖)
    (hLow : ∀ p : harmonicPolynomials d (k + 1),
      ‖continuumScaledCoefficients (k + 1) p.val s‖ ≤ CL * N s (harmonicPolynomialLift d (k + 1) lift p))
    (p : harmonicPolynomials d (k + 1)) :
    N r (harmonicPolynomialLift d (k + 1) lift p -
        harmonicPolynomialLift d k lift
          ⟨p.val - homogeneousComponent (k + 1) p.val,
            sub_homogeneousComponent_mem_harmonicPolynomials p⟩) ≤
      CU * CL * (r / s) ^ (k + 1) * N s (harmonicPolynomialLift d (k + 1) lift p) := by
  rw [harmonicPolynomialLift_sub_drop_top lift p]
  let q := harmonicHomogeneousComponent d (k + 1) (k + 1) p
  have hq := ((mem_homogeneousHarmonicPolynomials (k + 1) _).1 q.property).1
  have hc : ‖continuumScaledCoefficients (k + 1) q.val s‖ ≤
      CL * N s (harmonicPolynomialLift d (k + 1) lift p) :=
    (norm_continuumScaledCoefficients_homogeneousComponent_le (k + 1) (k + 1) p.val s).trans (hLow p)
  calc
    _ ≤ CU * ‖continuumScaledCoefficients (k + 1) q.val r‖ := hTop q
    _ = CU * (r / s) ^ (k + 1) * ‖continuumScaledCoefficients (k + 1) q.val s‖ := by
      rw [norm_continuumScaledCoefficients_eq_ratio_pow hq hr hs, mul_assoc]
    _ ≤ CU * (r / s) ^ (k + 1) *
        (CL * N s (harmonicPolynomialLift d (k + 1) lift p)) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by ring

end Rigidity.Proofs.Regularity
