import PercolationClusterHomogenization.Proofs.Regularity.NewtonContinuumCoefficients
import PercolationClusterHomogenization.Proofs.Regularity.ScaledBinomialBasis
import PercolationClusterHomogenization.Proofs.Regularity.TensorPolynomialCoefficients

/-!
# Scaled Newton expansions

On the rescaled unit box, the Newton and monomial expansions have the same
coefficients and differ by a small change of basis.
-/

namespace Rigidity.Proofs.Regularity

open Finset MvPolynomial

variable {d : ℕ}

noncomputable def scaledNewtonExpansion (k : ℕ) (c : (Fin d →₀ ℕ) → ℝ)
    (R : ℝ) (x : Fin d → ℝ) (t : ℝ) : ℝ :=
  ∑ a ∈ latticePolynomialIndices d k,
    ((c a / (multiIndexFactorial a : ℝ)) * ∏ i, R ^ a i) * scaledBinomialBasis a x t

/-- At parameter zero the scaled expansion is the continuum polynomial. -/
theorem scaledNewtonExpansion_zero (k : ℕ) (c : (Fin d →₀ ℕ) → ℝ)
    (R : ℝ) (x : Fin d → ℝ) :
    scaledNewtonExpansion k c R x 0 =
      eval (fun i => R * x i) (polynomialOfLatticeNewtonCoefficients k c) := by
  rw [eval_polynomialOfLatticeNewtonCoefficients, scaledNewtonExpansion]
  simp only [scaledBinomialBasis_zero, mul_pow, prod_mul_distrib, mul_assoc]

/-- At parameter `1/R` and rescaled integer inputs the expansion is the lattice polynomial. -/
theorem scaledNewtonExpansion_inv (k : ℕ) (c : (Fin d →₀ ℕ) → ℝ)
    (R : ℝ) (hR : 0 < R) (x : Fin d → ℤ) :
    scaledNewtonExpansion k c R (fun i => (x i : ℝ) / R) (1 / R) = latticeNewtonSum k c x := by
  unfold scaledNewtonExpansion latticeNewtonSum
  apply sum_congr rfl
  intro a _
  rw [scaledBinomialBasis_inv a _ _ hR]
  have hx (i : Fin d) : R * ((x i : ℝ) / R) = x i := by field_simp
  simp only [hx, prod_mul_distrib, latticeBinomial]
  have hf : (multiIndexFactorial a : ℝ) = ∏ i, ((a i).factorial : ℝ) := by
    simp [multiIndexFactorial, Nat.cast_prod]
  rw [← hf]
  have hg : (multiIndexFactorial a : ℝ) ≠ 0 := (Nat.cast_pos.2 (multiIndexFactorial_pos a)).ne'
  have hprod : ∏ i : Fin d, R ^ a i ≠ 0 := prod_ne_zero_iff.2 (fun i _ => pow_ne_zero _ hR.ne')
  field_simp

private theorem coordinate_le_of_mem_latticePolynomialIndices {k : ℕ} {a : Fin d →₀ ℕ}
    (ha : a ∈ latticePolynomialIndices d k) (i : Fin d) : a i ≤ k := by
  have h := mem_latticePolynomialIndices.mp ha
  rw [Finsupp.sum_fintype a (fun _ n => n) (fun _ => rfl)] at h
  exact (single_le_sum (fun j _ => Nat.zero_le (a j)) (mem_univ i)).trans h

/-- Uniform variation of the expansion on the scaled unit box in terms of the continuum
coefficient norm. This controls both the discrete slope and the change of basis. -/
theorem exists_scaledNewtonExpansion_lipschitz (d k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (c : (Fin d →₀ ℕ) → ℝ) (R : ℝ)
      (x y : Fin d → ℝ) (t u : ℝ),
      (∀ i, |x i| ≤ 1) → (∀ i, |y i| ≤ 1) → |t| ≤ 1 → |u| ≤ 1 →
      |scaledNewtonExpansion k c R x t - scaledNewtonExpansion k c R y u| ≤
        B * ‖fun a : Fin d → Fin (k + 1) =>
          coeff (tensorIndexExponent a) (polynomialOfLatticeNewtonCoefficients k c) *
            ∏ i, R ^ (a i : ℕ)‖ * (‖x - y‖ + |t - u|) := by
  obtain ⟨C, hC, hLip⟩ := exists_scaledBinomialBasis_lipschitz d k
  let I := latticePolynomialIndices d k
  refine ⟨((I.card : ℝ) + 1) * C, by positivity, ?_⟩
  intro c R x y t u hx hy ht hu
  let D := ‖x - y‖ + |t - u|
  let b (a : Fin d →₀ ℕ) := (c a / (multiIndexFactorial a : ℝ)) * ∏ i, R ^ a i
  let A (a : Fin d → Fin (k + 1)) :=
    coeff (tensorIndexExponent a) (polynomialOfLatticeNewtonCoefficients k c) *
      ∏ i, R ^ (a i : ℕ)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hcoeff (a : Fin d →₀ ℕ) (ha : a ∈ I) : |b a| ≤ ‖A‖ := by
    let j : Fin d → Fin (k + 1) := fun i =>
      ⟨a i, Nat.lt_succ_of_le (coordinate_le_of_mem_latticePolynomialIndices ha i)⟩
    have hj : tensorIndexExponent j = a := by ext i; rfl
    have he : A j = b a := by
      simp only [A, hj, b]
      rw [coeff_polynomialOfLatticeNewtonCoefficients k c a ha]
    simpa only [Real.norm_eq_abs, he] using norm_le_pi_norm A j
  unfold scaledNewtonExpansion
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ a ∈ I, |b a * scaledBinomialBasis a x t - b a * scaledBinomialBasis a y u| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ I, ‖A‖ * (C * D) := by
      apply sum_le_sum
      intro a ha
      rw [← mul_sub, abs_mul]
      exact mul_le_mul (hcoeff a ha) (hLip a
        (coordinate_le_of_mem_latticePolynomialIndices ha) x y t u hx hy ht hu)
        (abs_nonneg _) (norm_nonneg _)
    _ = (I.card : ℝ) * C * ‖A‖ * D := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hD
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hC.le

end Rigidity.Proofs.Regularity
