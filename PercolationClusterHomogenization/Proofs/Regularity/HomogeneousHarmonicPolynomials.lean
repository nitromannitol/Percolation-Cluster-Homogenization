import PercolationClusterHomogenization.Proofs.Regularity.ContinuumPolynomialLaplacian
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Homogeneous components of continuum harmonic polynomials

Coordinate differentiation lowers homogeneous degree by one. Each homogeneous component
of a harmonic polynomial is therefore harmonic, and each space of homogeneous harmonic
polynomials has finite dimension.
-/

namespace Rigidity.Proofs.Regularity

open Finset MvPolynomial

variable {d : ℕ}

/-- The coordinate polynomial Laplacian as a linear map. -/
noncomputable def polynomialLaplacianLinear (d : ℕ) :
    MvPolynomial (Fin d) ℝ →ₗ[ℝ] MvPolynomial (Fin d) ℝ where
  toFun := polynomialLaplacian
  map_add' p q := by simp [polynomialLaplacian, Finset.sum_add_distrib]
  map_smul' c p := by simp [polynomialLaplacian, Finset.smul_sum]

@[simp] theorem polynomialLaplacianLinear_apply (p : MvPolynomial (Fin d) ℝ) :
    polynomialLaplacianLinear d p = polynomialLaplacian p := rfl

/-- Every homogeneous part of a harmonic polynomial is harmonic. -/
theorem polynomialLaplacian_homogeneousComponent_eq_zero (p : MvPolynomial (Fin d) ℝ)
    (hp : polynomialLaplacian p = 0) (k : ℕ) :
    polynomialLaplacian (homogeneousComponent k p) = 0 := by
  classical
  ext a
  rw [coeff_zero]
  have hf : (multiIndexFactorial a : ℝ) ≠ 0 :=
    (Nat.cast_pos.2 (multiIndexFactorial_pos a)).ne'
  suffices h : (multiIndexFactorial a : ℝ) *
      coeff a (polynomialLaplacian (homogeneousComponent k p)) = 0 from
    (mul_eq_zero.mp h).resolve_left hf
  rw [factorial_mul_coeff_polynomialLaplacian]
  simp only [coeff_homogeneousComponent, map_add, Finsupp.degree_single]
  by_cases ha : a.degree + 2 = k
  · simp only [ha, if_true]; rw [← factorial_mul_coeff_polynomialLaplacian, hp, coeff_zero, mul_zero]
  · simp [ha]

/-- The subspace of homogeneous harmonic polynomials of degree `k`. -/
noncomputable def homogeneousHarmonicPolynomials (d k : ℕ) :
    Submodule ℝ (MvPolynomial (Fin d) ℝ) :=
  homogeneousSubmodule (Fin d) ℝ k ⊓ LinearMap.ker (polynomialLaplacianLinear d)

@[simp] theorem mem_homogeneousHarmonicPolynomials (k : ℕ) (p : MvPolynomial (Fin d) ℝ) :
    p ∈ homogeneousHarmonicPolynomials d k ↔ p.IsHomogeneous k ∧ polynomialLaplacian p = 0 :=
  Iff.rfl

instance (k : ℕ) : Module.Finite ℝ (homogeneousHarmonicPolynomials d k) := by
  apply Module.Finite.of_injective
    (Submodule.inclusion (p' := restrictTotalDegree (Fin d) ℝ k) ?_) (Submodule.inclusion_injective _)
  intro p hp
  rw [mem_restrictTotalDegree]
  obtain ⟨hh, _⟩ := (mem_homogeneousHarmonicPolynomials k p).mp hp
  by_cases hp : p = 0
  · simp [hp]
  · exact (hh.totalDegree hp).le

theorem homogeneousComponent_mem_homogeneousHarmonicPolynomials (p : MvPolynomial (Fin d) ℝ)
    (hp : polynomialLaplacian p = 0) (k : ℕ) :
    homogeneousComponent k p ∈ homogeneousHarmonicPolynomials d k :=
  (mem_homogeneousHarmonicPolynomials k _).2
    ⟨homogeneousComponent_isHomogeneous k p, polynomialLaplacian_homogeneousComponent_eq_zero p hp k⟩


end Rigidity.Proofs.Regularity
