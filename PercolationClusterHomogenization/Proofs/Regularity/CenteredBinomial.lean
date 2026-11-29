import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Centered binomial polynomials

The shifted falling factorials form an integer-centered basis. Their symmetric second
finite differences lower the degree by two, and their roots give interpolation nodes.
-/

namespace Rigidity.Proofs.Regularity

open Polynomial

/-- The normalized falling factorial centered at the integer interpolation nodes. -/
noncomputable def centeredBinomial (n : ℕ) : Polynomial ℝ :=
  Polynomial.C ((n.factorial : ℝ)⁻¹) *
    (descPochhammer ℝ n).comp (Polynomial.X + Polynomial.C (((n / 2 : ℕ) : ℝ)))

@[simp] theorem centeredBinomial_zero : centeredBinomial 0 = 1 := by
  simp [centeredBinomial]

@[simp] theorem centeredBinomial_one : centeredBinomial 1 = Polynomial.X := by
  simp [centeredBinomial]

theorem centeredBinomial_natDegree (n : ℕ) : (centeredBinomial n).natDegree = n := by
  rw [centeredBinomial, natDegree_C_mul (by positivity), natDegree_comp,
    descPochhammer_natDegree, natDegree_X_add_C, mul_one]

theorem centeredBinomial_leadingCoeff (n : ℕ) :
    (centeredBinomial n).leadingCoeff = (n.factorial : ℝ)⁻¹ := by
  rw [centeredBinomial, leadingCoeff_mul, leadingCoeff_C,
    leadingCoeff_comp (by rw [natDegree_X_add_C]; decide),
    (monic_descPochhammer ℝ n).leadingCoeff, leadingCoeff_X_add_C, one_pow, mul_one, mul_one]

theorem centeredBinomial_degree (n : ℕ) : (centeredBinomial n).degree = n := by
  have hp : centeredBinomial n ≠ 0 := by
    apply leadingCoeff_ne_zero.mp
    rw [centeredBinomial_leadingCoeff]
    positivity
  rw [degree_eq_natDegree hp, centeredBinomial_natDegree]

/-- The normalized falling factorial evaluated at a real point. -/
noncomputable def normalizedDescPochhammer (n : ℕ) (x : ℝ) : ℝ :=
  (n.factorial : ℝ)⁻¹ * (descPochhammer ℝ n).eval x

/-- The forward difference of a normalized falling factorial lowers its order by one. -/
theorem normalizedDescPochhammer_fwd (n : ℕ) (x : ℝ) :
    normalizedDescPochhammer (n + 1) (x + 1) - normalizedDescPochhammer (n + 1) x =
      normalizedDescPochhammer n x := by
  have h := congrArg (fun p : Polynomial ℝ => p.eval (x + 1))
    (descPochhammer_succ_comp_X_sub_one ℝ n)
  simp only [eval_comp, eval_sub, eval_X, eval_one, smul_eq_mul, eval_mul,
    eval_add, eval_natCast, add_sub_cancel_right] at h
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  simp only [normalizedDescPochhammer, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  field_simp
  nlinarith

theorem centeredBinomial_eval_eq_normalizedDescPochhammer (n : ℕ) (x : ℝ) :
    (centeredBinomial n).eval x = normalizedDescPochhammer n (x + (n / 2 : ℕ)) := by
  simp [centeredBinomial, normalizedDescPochhammer]

private theorem normalizedDescPochhammer_bwd (n : ℕ) (x : ℝ) :
    normalizedDescPochhammer (n + 1) x - normalizedDescPochhammer (n + 1) (x - 1) =
      normalizedDescPochhammer n (x - 1) := by
  simpa using normalizedDescPochhammer_fwd n (x - 1)

/-- The symmetric second difference lowers the degree by two. -/
theorem centeredBinomial_second_difference (n : ℕ) (x : ℝ) :
    (centeredBinomial (n + 2)).eval (x + 1) -
      2 * (centeredBinomial (n + 2)).eval x +
      (centeredBinomial (n + 2)).eval (x - 1) = (centeredBinomial n).eval x := by
  have hdiv : (n + 2) / 2 = n / 2 + 1 := by omega
  simp only [centeredBinomial_eval_eq_normalizedDescPochhammer, hdiv, Nat.cast_add, Nat.cast_one]
  have h1 := normalizedDescPochhammer_bwd (n + 1) (x + (n / 2 : ℕ) + 2)
  have h2 := normalizedDescPochhammer_bwd (n + 1) (x + (n / 2 : ℕ) + 1)
  have h3 := normalizedDescPochhammer_bwd n (x + (n / 2 : ℕ) + 1)
  simp only [show n + 1 + 1 = n + 2 by omega] at h1 h2
  ring_nf at h1 h2 h3 ⊢
  linarith [h1, h2, h3]

/-- The polynomial form of the symmetric second-difference identity. -/
theorem centeredBinomial_second_difference_polynomial (n : ℕ) :
    (centeredBinomial (n + 2)).comp (Polynomial.X + 1) -
      2 * centeredBinomial (n + 2) +
      (centeredBinomial (n + 2)).comp (Polynomial.X - 1) = centeredBinomial n := by
  apply Polynomial.funext
  intro x
  simpa only [eval_add, eval_sub, eval_mul, eval_comp, eval_X, eval_one, eval_ofNat] using
    centeredBinomial_second_difference n x

theorem centeredBinomial_eval_int_eq_zero (n : ℕ) (j : ℤ)
    (hj₁ : -((n / 2 : ℕ) : ℤ) ≤ j) (hj₂ : j < (n : ℤ) - ((n / 2 : ℕ) : ℤ)) :
    (centeredBinomial n).eval (j : ℝ) = 0 := by
  have h0 : 0 ≤ j + ((n / 2 : ℕ) : ℤ) := by omega
  let k := (j + ((n / 2 : ℕ) : ℤ)).toNat
  have hk : (k : ℤ) = j + ((n / 2 : ℕ) : ℤ) := Int.toNat_of_nonneg h0
  have hkn : k < n := by omega
  rw [centeredBinomial_eval_eq_normalizedDescPochhammer, normalizedDescPochhammer]
  have heq : (j : ℝ) + ((n / 2 : ℕ) : ℝ) = k := by
    have hk' := congrArg (fun z : ℤ => (z : ℝ)) hk.symm
    simpa only [Int.cast_add, Int.cast_natCast] using hk'
  rw [heq, descPochhammer_eval_coe_nat_of_lt hkn, mul_zero]

theorem centeredBinomial_eval_even (m : ℕ) :
    (centeredBinomial (2 * m)).eval (m : ℝ) = 1 := by
  rw [centeredBinomial_eval_eq_normalizedDescPochhammer, normalizedDescPochhammer]
  have hdiv : 2 * m / 2 = m := by omega
  rw [hdiv]
  have heq : (m : ℝ) + m = (2 * m : ℕ) := by push_cast; ring
  rw [heq, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_self]
  exact inv_mul_cancel₀ (by positivity)

theorem centeredBinomial_eval_odd (m : ℕ) :
    (centeredBinomial (2 * m + 1)).eval (-((m + 1 : ℕ) : ℝ)) = -1 := by
  rw [centeredBinomial_eval_eq_normalizedDescPochhammer, normalizedDescPochhammer]
  have hdiv : (2 * m + 1) / 2 = m := by omega
  rw [hdiv]
  have heq : -((m + 1 : ℕ) : ℝ) + (m : ℝ) = -1 := by push_cast; ring
  rw [heq]
  have hneg := ascPochhammer_eval_neg_eq_descPochhammer ℝ (-1 : ℝ) (2 * m + 1)
  simp only [neg_neg, ascPochhammer_eval_one] at hneg
  have hp : (-1 : ℝ) ^ (2 * m + 1) = -1 := by simp [pow_add, pow_mul]
  rw [hp] at hneg
  have hf : (descPochhammer ℝ (2 * m + 1)).eval (-1) =
      -(((2 * m + 1).factorial : ℕ) : ℝ) := by linarith
  rw [hf, mul_neg, inv_mul_cancel₀ (by positivity)]

end Rigidity.Proofs.Regularity
