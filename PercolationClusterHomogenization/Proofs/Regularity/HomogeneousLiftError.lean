import PercolationClusterHomogenization.Proofs.Regularity.HarmonicPolynomialLiftSums
import PercolationClusterHomogenization.Proofs.Regularity.HomogeneousPolynomialNorm
import PercolationClusterHomogenization.Proofs.Regularity.LinearPolynomialLifts

/-!
# Relative error of a lift defined by homogeneous components
-/

namespace Rigidity.Proofs.Regularity

open Finset MvPolynomial

variable {d : ℕ}

/-- Increasing the coordinate cutoff retains all the tensor coefficients at the previous cutoff. -/
theorem norm_continuumScaledCoefficients_mono {j k : ℕ} (hjk : j ≤ k)
    (p : MvPolynomial (Fin d) ℝ) (R : ℝ) :
    ‖continuumScaledCoefficients j p R‖ ≤ ‖continuumScaledCoefficients k p R‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro a
  let b : Fin d → Fin (k + 1) := fun i => Fin.castLE (Nat.succ_le_succ hjk) (a i)
  have he : tensorIndexExponent a = tensorIndexExponent b := by
    ext i
    simp only [tensorIndexExponent_apply, b, Fin.val_castLE]
  calc
    _ = ‖continuumScaledCoefficients k p R b‖ := by
      simp only [continuumScaledCoefficients, he, b, Fin.val_castLE]
    _ ≤ _ := norm_le_pi_norm (continuumScaledCoefficients k p R) b

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

/-- Summing the lifts of the homogeneous components preserves the relative error bound. -/
theorem harmonicPolynomialLift_error_le (N : ℝ → AddGroupSeminorm F)
    (P : MvPolynomial (Fin d) ℝ →ₗ[ℝ] F)
    (lift : ∀ j, homogeneousHarmonicPolynomials d j →ₗ[ℝ] F) (k : ℕ)
    (K : ℕ → ℝ) (hK : ∀ j, 0 ≤ K j) {r δ : ℝ} (hr : 0 < r)
    (hErr : ∀ j ≤ k, ∀ q : homogeneousHarmonicPolynomials d j,
      N r (lift j q - P q.val) ≤ K j * r ^ (-δ) * ‖continuumScaledCoefficients j q.val r‖)
    (p : harmonicPolynomials d k) :
    N r (harmonicPolynomialLift d k lift p - P p.val) ≤
      (∑ j ∈ range (k + 1), K j) * r ^ (-δ) * ‖continuumScaledCoefficients k p.val r‖ := by
  rw [map_eq_sum_harmonicHomogeneousComponent P k p]
  simp only [harmonicPolynomialLift, LinearMap.sum_apply, LinearMap.comp_apply, ← sum_sub_distrib]
  refine (addGroupSeminorm_sum_le (N r) _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ range (k + 1), K j * (r ^ (-δ) * ‖continuumScaledCoefficients k p.val r‖) := by
      refine sum_le_sum fun j hj => ?_
      let q := harmonicHomogeneousComponent d k j p
      have hjk : j ≤ k := Nat.le_of_lt_succ (mem_range.1 hj)
      have hcomp : ‖continuumScaledCoefficients j q.val r‖ ≤
          ‖continuumScaledCoefficients k p.val r‖ := by
        exact (norm_continuumScaledCoefficients_mono hjk q.val r).trans
          (norm_continuumScaledCoefficients_homogeneousComponent_le k j p.val r)
      exact (hErr j hjk q).trans ((mul_le_mul_of_nonneg_left hcomp
        (mul_nonneg (hK _) (Real.rpow_nonneg hr.le _))).trans_eq (by ring))
    _ = _ := by rw [← sum_mul]; ring

/-- A ∥·∥ bound in terms of the unit coefficients becomes a relative bound in terms of the
rescaled coefficients at radius r. -/
theorem rpow_sub_mul_norm_unitCoefficients (j : ℕ) (q : homogeneousHarmonicPolynomials d j)
    {r δ : ℝ} (hr : 0 < r) :
    r ^ ((j : ℝ) - δ) * ‖continuumScaledCoefficients j q.val 1‖ =
      r ^ (-δ) * ‖continuumScaledCoefficients j q.val r‖ := by
  have hq := ((mem_homogeneousHarmonicPolynomials j _).1 q.property).1
  rw [continuumScaledCoefficients_eq_smul_of_isHomogeneous j q.val hq r,
    norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ r ^ j),
    sub_eq_add_neg, Real.rpow_add hr, Real.rpow_natCast]
  ring

end Rigidity.Proofs.Regularity
