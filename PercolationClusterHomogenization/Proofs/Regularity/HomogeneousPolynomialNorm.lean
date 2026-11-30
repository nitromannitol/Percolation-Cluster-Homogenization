import PercolationClusterHomogenization.Proofs.Regularity.ContinuumPolynomialNorm
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Homogeneous polynomial norms

Rescaled coefficients of a homogeneous polynomial all scale by the same power. The norm
of each homogeneous component is uniformly bounded by that of the whole polynomial.
-/

namespace Rigidity.Proofs.Regularity

open Finset MvPolynomial

variable {d : ℕ}

/-- The coefficients of a homogeneous polynomial all scale by its homogeneous degree. -/
theorem continuumScaledCoefficients_eq_smul_of_isHomogeneous (k : ℕ)
    (p : MvPolynomial (Fin d) ℝ) {j : ℕ} (hp : p.IsHomogeneous j) (R : ℝ) :
    continuumScaledCoefficients k p R = R ^ j • continuumScaledCoefficients k p 1 := by
  funext a
  simp only [continuumScaledCoefficients, Pi.smul_apply, smul_eq_mul, one_pow, prod_const_one, mul_one]
  by_cases h : coeff (tensorIndexExponent a) p = 0
  · rw [h, zero_mul, mul_zero]
  · have hd := hp h
    have hd' : ∑ i, (a i : ℕ) = j := by
      rw [Pi.one_def, ← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum] at hd
      simpa only [tensorIndexExponent_apply] using hd
    rw [prod_pow_eq_pow_sum, hd', mul_comm]

/-- Removing all coefficients except a fixed homogeneous degree does not increase the
rescaled coefficient norm. -/
theorem norm_continuumScaledCoefficients_homogeneousComponent_le (k j : ℕ)
    (p : MvPolynomial (Fin d) ℝ) (R : ℝ) :
    ‖continuumScaledCoefficients k (homogeneousComponent j p) R‖ ≤
      ‖continuumScaledCoefficients k p R‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro a
  simp only [continuumScaledCoefficients, coeff_homogeneousComponent]
  split_ifs
  · exact norm_le_pi_norm (continuumScaledCoefficients k p R) a
  · rw [zero_mul, norm_zero]; exact norm_nonneg _

/-- The continuum ball norm of each homogeneous component is controlled by the ball norm of
the whole polynomial, uniformly over positive radii. -/
theorem exists_continuumBallSeminorm_homogeneousComponent_le [NeZero d] (k : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (p : MvPolynomial (Fin d) ℝ), p.totalDegree ≤ k →
      ∀ (j : ℕ) (R : ℝ), 0 < R →
        continuumBallSeminorm 0 R (continuumPolynomial (homogeneousComponent j p)) ≤
          K * continuumBallSeminorm 0 R (continuumPolynomial p) := by
  obtain ⟨C, hC, hCoef⟩ := exists_continuumScaledCoefficients_le (d := d) k
  let n : ℝ := Fintype.card (Fin d → Fin (k + 1))
  have hn : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨n * C, mul_pos hn hC, ?_⟩
  intro p hp j R hR
  have hs : (homogeneousComponent j p).support ⊆ p.support := by
    rw [support_homogeneousComponent]
    exact Finset.filter_subset _ _
  have hdeg := (totalDegree_le_of_support_subset hs).trans hp
  calc
    _ ≤ n * ‖continuumScaledCoefficients k (homogeneousComponent j p) R‖ :=
      continuumBallSeminorm_polynomial_le k _ hdeg hR
    _ ≤ n * ‖continuumScaledCoefficients k p R‖ :=
      mul_le_mul_of_nonneg_left (norm_continuumScaledCoefficients_homogeneousComponent_le k j p R) hn.le
    _ ≤ n * (C * continuumBallSeminorm 0 R (continuumPolynomial p)) :=
      mul_le_mul_of_nonneg_left (hCoef p hp R hR) hn.le
    _ = _ := by rw [mul_assoc]

end Rigidity.Proofs.Regularity
