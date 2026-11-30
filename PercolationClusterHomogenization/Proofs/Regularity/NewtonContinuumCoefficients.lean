import PercolationClusterHomogenization.Proofs.Regularity.LatticeNewtonHarmonicCoefficients
import PercolationClusterHomogenization.Proofs.Regularity.ContinuumPolynomialLaplacian

/-!
# Correspondence of lattice and continuum harmonic polynomials

The centered Newton basis on the lattice and the factorial-normalized monomial
basis in the continuum give the same coefficient equations for harmonicity.
-/

namespace Rigidity.Proofs.Regularity

open Finset MvPolynomial

variable {d : ℕ}

private noncomputable def latticeNewtonCoefficientFinsupp (k : ℕ)
    (c : (Fin d →₀ ℕ) → ℝ) : (Fin d →₀ ℕ) →₀ ℝ :=
  Finsupp.onFinset (latticePolynomialIndices d k)
    (fun a => if a ∈ latticePolynomialIndices d k then c a else 0) (by
      intro a ha
      by_contra hn
      exact ha (if_neg hn))

private theorem latticeNewtonCoefficientFinsupp_apply (k : ℕ)
    (c : (Fin d →₀ ℕ) → ℝ) (a : Fin d →₀ ℕ) :
    latticeNewtonCoefficientFinsupp k c a =
      if a ∈ latticePolynomialIndices d k then c a else 0 :=
  Finsupp.onFinset_apply

private theorem support_latticeNewtonCoefficientFinsupp_subset (k : ℕ)
    (c : (Fin d →₀ ℕ) → ℝ) :
    (latticeNewtonCoefficientFinsupp k c).support ⊆ latticePolynomialIndices d k :=
  Finsupp.support_onFinset_subset

/-- Replace the centered Newton basis with factorial-normalized coordinate monomials. -/
noncomputable def polynomialOfLatticeNewtonCoefficients (k : ℕ)
    (c : (Fin d →₀ ℕ) → ℝ) : MvPolynomial (Fin d) ℝ :=
  polynomialOfFactorialCoefficients (latticeNewtonCoefficientFinsupp k c)

theorem coeff_polynomialOfLatticeNewtonCoefficients (k : ℕ)
    (c : (Fin d →₀ ℕ) → ℝ) (a : Fin d →₀ ℕ) (ha : a ∈ latticePolynomialIndices d k) :
    coeff a (polynomialOfLatticeNewtonCoefficients k c) = c a / (multiIndexFactorial a : ℝ) := by
  rw [polynomialOfLatticeNewtonCoefficients, coeff_polynomialOfFactorialCoefficients,
    latticeNewtonCoefficientFinsupp_apply, if_pos ha]

theorem totalDegree_polynomialOfLatticeNewtonCoefficients_le (k : ℕ)
    (c : (Fin d →₀ ℕ) → ℝ) :
    (polynomialOfLatticeNewtonCoefficients k c).totalDegree ≤ k := by
  rw [totalDegree, polynomialOfLatticeNewtonCoefficients, support_polynomialOfFactorialCoefficients]
  exact Finset.sup_le fun _ ha =>
    mem_latticePolynomialIndices.mp (support_latticeNewtonCoefficientFinsupp_subset k c ha)

private theorem degree_add_single_two (a : Fin d →₀ ℕ) (i : Fin d) :
    (a + Finsupp.single i 2).sum (fun _ n => n) = (a.sum fun _ n => n) + 2 := by
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index (by rfl)]

/-- Lattice harmonicity of a finite Newton expansion is equivalent to vanishing of the
continuum polynomial Laplacian with the same coefficients. -/
theorem polynomialLaplacian_polynomialOfLatticeNewtonCoefficients_eq_zero_iff
    (k : ℕ) (c : (Fin d →₀ ℕ) → ℝ) :
    polynomialLaplacian (polynomialOfLatticeNewtonCoefficients k c) = 0 ↔
      ∀ x, latticeLaplacian (latticeNewtonSum k c) x = 0 := by
  rw [polynomialOfLatticeNewtonCoefficients,
    polynomialLaplacian_polynomialOfFactorialCoefficients_eq_zero_iff,
    latticeLaplacian_latticeNewtonSum_eq_zero_iff]
  simp only [latticeNewtonCoefficientFinsupp_apply, mem_latticePolynomialIndices,
    degree_add_single_two]
  constructor
  · intro h a ha
    simpa only [if_pos ha] using h a
  · intro h a
    by_cases ha : a.sum (fun _ n => n) + 2 ≤ k
    · simpa only [if_pos ha] using h a ha
    · simp only [if_neg ha, sum_const_zero]

/-- Converting a polynomial of degree at most `k` to Newton coefficients and back
preserves the polynomial. -/
theorem polynomialOfLatticeNewtonCoefficients_polynomialFactorialCoefficients
    (k : ℕ) (p : MvPolynomial (Fin d) ℝ) (hp : p.totalDegree ≤ k) :
    polynomialOfLatticeNewtonCoefficients k (polynomialFactorialCoefficients p) = p := by
  have he : latticeNewtonCoefficientFinsupp k (polynomialFactorialCoefficients p) =
      polynomialFactorialCoefficients p := by
    ext a
    rw [latticeNewtonCoefficientFinsupp_apply]
    split
    · rfl
    · rename_i ha
      have hn : a ∉ p.support := fun hm => ha (mem_latticePolynomialIndices.mpr
        ((le_totalDegree hm).trans hp))
      rw [polynomialFactorialCoefficients_apply, notMem_support_iff.mp hn, mul_zero]
  rw [polynomialOfLatticeNewtonCoefficients, he,
    polynomialOfFactorialCoefficients_polynomialFactorialCoefficients]

/-- Evaluation of the continuum polynomial paired with a Newton expansion. -/
theorem eval_polynomialOfLatticeNewtonCoefficients (k : ℕ)
    (c : (Fin d →₀ ℕ) → ℝ) (x : Fin d → ℝ) :
    eval x (polynomialOfLatticeNewtonCoefficients k c) =
      ∑ a ∈ latticePolynomialIndices d k,
        (c a / (multiIndexFactorial a : ℝ)) * ∏ i, x i ^ a i := by
  rw [polynomialOfLatticeNewtonCoefficients, eval_polynomialOfFactorialCoefficients _ _
    (support_latticeNewtonCoefficientFinsupp_subset k c)]
  apply sum_congr rfl
  intro a ha
  rw [latticeNewtonCoefficientFinsupp_apply, if_pos ha]

end Rigidity.Proofs.Regularity
