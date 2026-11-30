import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# The Laplacian in the factorial-normalized monomial basis

Factorial weights make the coefficient formula for the continuum Laplacian
the same as the formula for second differences in the Newton basis.
-/

namespace Rigidity.Proofs.Regularity

open Finset MvPolynomial

variable {d : ℕ}

/-- The product of the coordinate factorials of a multi-index. -/
def multiIndexFactorial (a : Fin d →₀ ℕ) : ℕ := ∏ i, (a i).factorial

theorem multiIndexFactorial_pos (a : Fin d →₀ ℕ) : 0 < multiIndexFactorial a := by
  unfold multiIndexFactorial
  exact prod_pos fun _ _ => Nat.factorial_pos _

theorem multiIndexFactorial_add_single_two (a : Fin d →₀ ℕ) (i : Fin d) :
    multiIndexFactorial (a + Finsupp.single i 2) =
      (a i + 2) * (a i + 1) * multiIndexFactorial a := by
  classical
  let e : Fin d →₀ ℕ := a + Finsupp.single i 2
  change (∏ j : Fin d, (e j).factorial) =
    (a i + 2) * (a i + 1) * ∏ j : Fin d, (a j).factorial
  have hleft := mul_prod_erase univ (fun j : Fin d => (e j).factorial) (mem_univ i)
  have hright := mul_prod_erase univ (fun j : Fin d => (a j).factorial) (mem_univ i)
  rw [← hleft, ← hright]
  have hrest : (∏ j ∈ univ.erase i, (e j).factorial) =
      ∏ j ∈ univ.erase i, (a j).factorial := by
    apply prod_congr rfl
    intro j hj
    simp [e, Finsupp.single_eq_of_ne (ne_of_mem_erase hj)]
  rw [hrest]
  have hei : e i = a i + 2 := by simp [e]
  rw [hei, Nat.factorial_succ, Nat.factorial_succ]
  ring

/-- The polynomial Laplacian in the Euclidean coordinate variables. -/
noncomputable def polynomialLaplacian (p : MvPolynomial (Fin d) ℝ) :
    MvPolynomial (Fin d) ℝ := ∑ i, pderiv i (pderiv i p)

/-- In the factorial-normalized basis, the Laplacian sums the coefficients
whose multi-indices are higher by two in one coordinate. -/
theorem factorial_mul_coeff_polynomialLaplacian (p : MvPolynomial (Fin d) ℝ)
    (a : Fin d →₀ ℕ) :
    (multiIndexFactorial a : ℝ) * coeff a (polynomialLaplacian p) =
      ∑ i, (multiIndexFactorial (a + Finsupp.single i 2) : ℝ) *
        coeff (a + Finsupp.single i 2) p := by
  rw [polynomialLaplacian, coeff_sum, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [coeff_pderiv, coeff_pderiv, multiIndexFactorial_add_single_two]
  have h : a + Finsupp.single i 1 + Finsupp.single i 1 = a + Finsupp.single i 2 := by
    rw [add_assoc, ← Finsupp.single_add]
  have hi : (a + (Finsupp.single i 1 : Fin d →₀ ℕ)) i = a i + 1 := by simp
  rw [h, hi]
  push_cast
  ring

/-- The polynomial whose coefficients in the factorial-normalized monomials are `c`. -/
noncomputable def polynomialOfFactorialCoefficients (c : (Fin d →₀ ℕ) →₀ ℝ) :
    MvPolynomial (Fin d) ℝ :=
  c.sum fun a x => monomial a (x / (multiIndexFactorial a : ℝ))

theorem coeff_polynomialOfFactorialCoefficients (c : (Fin d →₀ ℕ) →₀ ℝ)
    (a : Fin d →₀ ℕ) :
    coeff a (polynomialOfFactorialCoefficients c) = c a / (multiIndexFactorial a : ℝ) := by
  classical
  simp only [polynomialOfFactorialCoefficients, Finsupp.sum, coeff_sum, coeff_monomial]
  rw [sum_eq_single a]
  · rw [if_pos rfl]
  · intro b _ hba
    exact if_neg hba
  · intro ha
    rw [Finsupp.notMem_support_iff.mp ha, zero_div, if_pos rfl]

theorem polynomialLaplacian_polynomialOfFactorialCoefficients_eq_zero_iff
    (c : (Fin d →₀ ℕ) →₀ ℝ) :
    polynomialLaplacian (polynomialOfFactorialCoefficients c) = 0 ↔
      ∀ a : Fin d →₀ ℕ, (∑ i, c (a + Finsupp.single i 2)) = 0 := by
  have h (a : Fin d →₀ ℕ) :
      (multiIndexFactorial a : ℝ) *
          coeff a (polynomialLaplacian (polynomialOfFactorialCoefficients c)) =
        ∑ i, c (a + Finsupp.single i 2) := by
    rw [factorial_mul_coeff_polynomialLaplacian]
    apply sum_congr rfl
    intro i _
    rw [coeff_polynomialOfFactorialCoefficients]
    have hne : (multiIndexFactorial (a + Finsupp.single i 2) : ℝ) ≠ 0 :=
      (Nat.cast_pos.2 (multiIndexFactorial_pos _)).ne'
    field_simp
  constructor
  · intro hzero a
    have ha := h a
    rw [hzero, coeff_zero, mul_zero] at ha
    exact ha.symm
  · intro hzero
    ext a
    rw [coeff_zero]
    exact (mul_eq_zero.mp ((h a).trans (hzero a))).resolve_left
      (Nat.cast_pos.2 (multiIndexFactorial_pos _)).ne'

end Rigidity.Proofs.Regularity

namespace Rigidity.Proofs.Regularity

open Finset MvPolynomial

variable {d : ℕ}

/-- The coefficients of a polynomial in the factorial-normalized monomial basis. -/
noncomputable def polynomialFactorialCoefficients (p : MvPolynomial (Fin d) ℝ) :
    (Fin d →₀ ℕ) →₀ ℝ :=
  Finsupp.onFinset p.support (fun a => (multiIndexFactorial a : ℝ) * coeff a p) (by
    intro a ha
    exact mem_support_iff.mpr (fun h => ha (by rw [h, mul_zero])))

@[simp] theorem polynomialFactorialCoefficients_apply (p : MvPolynomial (Fin d) ℝ)
    (a : Fin d →₀ ℕ) :
    polynomialFactorialCoefficients p a = (multiIndexFactorial a : ℝ) * coeff a p :=
  Finsupp.onFinset_apply

@[simp] theorem polynomialOfFactorialCoefficients_polynomialFactorialCoefficients
    (p : MvPolynomial (Fin d) ℝ) :
    polynomialOfFactorialCoefficients (polynomialFactorialCoefficients p) = p := by
  ext a
  rw [coeff_polynomialOfFactorialCoefficients, polynomialFactorialCoefficients_apply]
  have h : (multiIndexFactorial a : ℝ) ≠ 0 := (Nat.cast_pos.2 (multiIndexFactorial_pos a)).ne'
  field_simp

@[simp] theorem polynomialFactorialCoefficients_polynomialOfFactorialCoefficients
    (c : (Fin d →₀ ℕ) →₀ ℝ) :
    polynomialFactorialCoefficients (polynomialOfFactorialCoefficients c) = c := by
  ext a
  rw [polynomialFactorialCoefficients_apply, coeff_polynomialOfFactorialCoefficients]
  have h : (multiIndexFactorial a : ℝ) ≠ 0 := (Nat.cast_pos.2 (multiIndexFactorial_pos a)).ne'
  field_simp

/-- Factorial normalization preserves the set of nonzero coefficients. -/
theorem support_polynomialOfFactorialCoefficients (c : (Fin d →₀ ℕ) →₀ ℝ) :
    (polynomialOfFactorialCoefficients c).support = c.support := by
  ext a
  rw [mem_support_iff, Finsupp.mem_support_iff, coeff_polynomialOfFactorialCoefficients]
  have h : (multiIndexFactorial a : ℝ) ≠ 0 := (Nat.cast_pos.2 (multiIndexFactorial_pos a)).ne'
  exact ⟨fun ha hc => ha (by rw [hc, zero_div]), fun ha => div_ne_zero ha h⟩

/-- Evaluation in the factorial-normalized monomial basis, summed over any superset
of the coefficient support. -/
theorem eval_polynomialOfFactorialCoefficients (c : (Fin d →₀ ℕ) →₀ ℝ)
    (s : Finset (Fin d →₀ ℕ)) (hs : c.support ⊆ s) (x : Fin d → ℝ) :
    eval x (polynomialOfFactorialCoefficients c) =
      ∑ a ∈ s, (c a / (multiIndexFactorial a : ℝ)) * ∏ i, x i ^ a i := by
  unfold polynomialOfFactorialCoefficients Finsupp.sum
  simp only [map_sum, eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  apply sum_subset hs
  intro a _ ha
  rw [Finsupp.notMem_support_iff.mp ha, zero_div, zero_mul]

end Rigidity.Proofs.Regularity
