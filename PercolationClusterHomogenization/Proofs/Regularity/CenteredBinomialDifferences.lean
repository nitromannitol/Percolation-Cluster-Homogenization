import PercolationClusterHomogenization.Proofs.Regularity.CenteredBinomial
import Mathlib.Algebra.Group.ForwardDiff

/-!
# Centered differences and binomial polynomials

Centered iterated forward differences are dual to the integer-centered binomial polynomials.
Their first and second increments are higher centered differences.
-/

namespace Rigidity.Proofs.Regularity

open Polynomial

/-- The forward difference with unit step on the integers. -/
def intFwd (f : ℤ → ℝ) : ℤ → ℝ := fwdDiff (1 : ℤ) f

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

/-- One forward difference of a centered binomial polynomial. -/
theorem centeredBinomial_eval_fwd (m : ℕ) (x : ℝ) :
    (centeredBinomial (m + 1)).eval (x + 1) - (centeredBinomial (m + 1)).eval x =
      (centeredBinomial m).eval
        (x + (((m + 1) / 2 : ℕ) : ℝ) - ((m / 2 : ℕ) : ℝ)) := by
  simp only [centeredBinomial_eval_eq_normalizedDescPochhammer]
  have h := normalizedDescPochhammer_fwd m (x + ((m + 1) / 2 : ℕ))
  convert h using 1 <;> congr 1 <;> ring

theorem centeredBinomial_eval_zero_fwd (x : ℝ) :
    (centeredBinomial 0).eval (x + 1) - (centeredBinomial 0).eval x = 0 := by
  simp

/-- The nth forward difference sampled at the left-centered lattice point. -/
def centeredIntDifference (n : ℕ) (f : ℤ → ℝ) (x : ℤ) : ℝ :=
  (intFwd^[n] f) (x - (((n + 1) / 2 : ℕ) : ℤ))

/-- Iterated forward differences of centered binomial polynomials. -/
theorem iter_intFwd_centeredBinomial (n m : ℕ) (x : ℤ) :
    (intFwd^[n] (fun y : ℤ => (centeredBinomial (n + m)).eval (y : ℝ))) x =
      (centeredBinomial m).eval
        ((x : ℝ) + (((n + m) / 2 : ℕ) : ℝ) - ((m / 2 : ℕ) : ℝ)) := by
  induction n generalizing m x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change (intFwd^[n] (fun y : ℤ => (centeredBinomial (n + 1 + m)).eval (y : ℝ))) (x + 1) -
      (intFwd^[n] (fun y : ℤ => (centeredBinomial (n + 1 + m)).eval (y : ℝ))) x = _
    have heq : n + 1 + m = n + (m + 1) := by omega
    rw [heq, ih, ih]
    have h := centeredBinomial_eval_fwd m
      ((x : ℝ) + (((n + (m + 1)) / 2 : ℕ) : ℝ) - (((m + 1) / 2 : ℕ) : ℝ))
    push_cast at h ⊢
    convert h using 1 <;> congr 1 <;> ring

/-- The centered differences at zero are dual to the centered binomial basis. -/
theorem centeredIntDifference_centeredBinomial (n m : ℕ) :
    centeredIntDifference n (fun y : ℤ => (centeredBinomial m).eval (y : ℝ)) 0 =
      if n = m then 1 else 0 := by
  rcases lt_trichotomy n m with hlt | rfl | hgt
  · have hm : n + (m - n) = m := by omega
    rw [if_neg (by omega), centeredIntDifference, ← hm, iter_intFwd_centeredBinomial]
    let j : ℤ := -(((n + 1) / 2 : ℕ) : ℤ) + (((m / 2 : ℕ) : ℤ)) -
      ((((m - n) / 2 : ℕ) : ℤ))
    have hj₁ : -(((m - n) / 2 : ℕ) : ℤ) ≤ j := by dsimp [j]; omega
    have hj₂ : j < ((m - n : ℕ) : ℤ) - (((m - n) / 2 : ℕ) : ℤ) := by
      dsimp [j]; omega
    have hz := centeredBinomial_eval_int_eq_zero (m - n) j hj₁ hj₂
    have hj : (0 : ℤ) - (((n + 1) / 2 : ℕ) : ℤ) +
        (((n + (m - n)) / 2 : ℕ) : ℤ) - (((m - n) / 2 : ℕ) : ℤ) = j := by
      dsimp only [j]
      rw [hm]
      omega
    have he : (((0 : ℤ) - (((n + 1) / 2 : ℕ) : ℤ) : ℤ) : ℝ) +
        (((n + (m - n)) / 2 : ℕ) : ℝ) - (((m - n) / 2 : ℕ) : ℝ) = (j : ℝ) := by
      have hj' := congrArg (fun t : ℤ => (t : ℝ)) hj
      simpa only [Int.cast_add, Int.cast_sub, Int.cast_natCast] using hj'
    rw [he, hz]
  · rw [if_pos rfl, centeredIntDifference]
    have h := iter_intFwd_centeredBinomial n 0
      (0 - (((n + 1) / 2 : ℕ) : ℤ))
    simpa using h
  · rw [if_neg (by omega), centeredIntDifference]
    have hconst : (intFwd^[m] (fun y : ℤ => (centeredBinomial m).eval (y : ℝ))) =
        fun _ => (1 : ℝ) := by
      funext y
      have h := iter_intFwd_centeredBinomial m 0 y
      simpa using h
    have heq : n = (n - m) + m := by omega
    rw [heq, Function.iterate_add_apply, hconst]
    obtain ⟨k, hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - m ≠ 0)
    rw [hk', Function.iterate_succ_apply]
    have hzero : (intFwd^[k] (fun _ : ℤ => (0 : ℝ))) = fun _ => 0 := by
      apply Function.iterate_fixed
      simp [intFwd]
    rw [show intFwd (fun _ : ℤ => (1 : ℝ)) = (fun _ : ℤ => 0) by simp [intFwd]]
    exact congrFun hzero _

/-- The forward increment is the next centered difference, at its shifted center. -/
theorem centeredIntDifference_fwd (n : ℕ) (f : ℤ → ℝ) (x : ℤ) :
    centeredIntDifference n f (x + 1) - centeredIntDifference n f x =
      centeredIntDifference (n + 1) f
        (x + (((n + 2) / 2 : ℕ) : ℤ) - (((n + 1) / 2 : ℕ) : ℤ)) := by
  simp only [centeredIntDifference, Function.iterate_succ_apply', intFwd, fwdDiff]
  simp only [show n + 1 + 1 = n + 2 by omega]
  have h1 : x + (((n + 2) / 2 : ℕ) : ℤ) - (((n + 1) / 2 : ℕ) : ℤ) -
      (((n + 2) / 2 : ℕ) : ℤ) + 1 = x + 1 - (((n + 1) / 2 : ℕ) : ℤ) := by omega
  have h2 : x + (((n + 2) / 2 : ℕ) : ℤ) - (((n + 1) / 2 : ℕ) : ℤ) -
      (((n + 2) / 2 : ℕ) : ℤ) = x - (((n + 1) / 2 : ℕ) : ℤ) := by omega
  rw [h1, h2]

/-- The backward increment has the corresponding shift of the next difference. -/
theorem centeredIntDifference_bwd (n : ℕ) (f : ℤ → ℝ) (x : ℤ) :
    centeredIntDifference n f x - centeredIntDifference n f (x - 1) =
      centeredIntDifference (n + 1) f
        (x - 1 + (((n + 2) / 2 : ℕ) : ℤ) - (((n + 1) / 2 : ℕ) : ℤ)) := by
  have h := centeredIntDifference_fwd n f (x - 1)
  simpa using h

/-- On even orders the forward increment is centered one step to the right. -/
theorem centeredIntDifference_fwd_even (k : ℕ) (f : ℤ → ℝ) (x : ℤ) :
    centeredIntDifference (2 * k) f (x + 1) - centeredIntDifference (2 * k) f x =
      centeredIntDifference (2 * k + 1) f (x + 1) := by
  have h := centeredIntDifference_fwd (2 * k) f x
  have h1 : (2 * k + 1) / 2 = k := by omega
  have h2 : (2 * k + 2) / 2 = k + 1 := by omega
  simp only [h1, h2, Nat.cast_add, Nat.cast_one] at h
  have hx : x + ((k : ℤ) + 1) - k = x + 1 := by omega
  rw [hx] at h
  exact h

/-- On odd orders the forward increment has the same center. -/
theorem centeredIntDifference_fwd_odd (k : ℕ) (f : ℤ → ℝ) (x : ℤ) :
    centeredIntDifference (2 * k + 1) f (x + 1) - centeredIntDifference (2 * k + 1) f x =
      centeredIntDifference (2 * k + 1 + 1) f x := by
  have h := centeredIntDifference_fwd (2 * k + 1) f x
  have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  have h2 : (2 * k + 1 + 2) / 2 = k + 1 := by omega
  simp only [h1, h2, add_sub_cancel_right] at h
  exact h

/-- On even orders the backward increment has the same center. -/
theorem centeredIntDifference_bwd_even (k : ℕ) (f : ℤ → ℝ) (x : ℤ) :
    centeredIntDifference (2 * k) f x - centeredIntDifference (2 * k) f (x - 1) =
      centeredIntDifference (2 * k + 1) f x := by
  have h := centeredIntDifference_bwd (2 * k) f x
  have h1 : (2 * k + 1) / 2 = k := by omega
  have h2 : (2 * k + 2) / 2 = k + 1 := by omega
  simp only [h1, h2, Nat.cast_add, Nat.cast_one] at h
  have hx : x - 1 + ((k : ℤ) + 1) - k = x := by omega
  rw [hx] at h
  exact h

/-- On odd orders the backward increment is centered one step to the left. -/
theorem centeredIntDifference_bwd_odd (k : ℕ) (f : ℤ → ℝ) (x : ℤ) :
    centeredIntDifference (2 * k + 1) f x - centeredIntDifference (2 * k + 1) f (x - 1) =
      centeredIntDifference (2 * k + 1 + 1) f (x - 1) := by
  have h := centeredIntDifference_bwd (2 * k + 1) f x
  have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  have h2 : (2 * k + 1 + 2) / 2 = k + 1 := by omega
  simp only [h1, h2, add_sub_cancel_right] at h
  exact h

/-- The symmetric second difference increases the order by two. -/
theorem centeredIntDifference_second (n : ℕ) (f : ℤ → ℝ) (x : ℤ) :
    centeredIntDifference (n + 2) f x =
      centeredIntDifference n f (x + 1) - 2 * centeredIntDifference n f x +
        centeredIntDifference n f (x - 1) := by
  have hd : (n + 3) / 2 = (n + 1) / 2 + 1 := by omega
  simp only [centeredIntDifference, Function.iterate_succ_apply', intFwd, fwdDiff]
  rw [hd]
  simp only [Nat.cast_add, Nat.cast_one, sub_add_eq_sub_sub]
  have e1 : x - ((n + 1) / 2 : ℕ) - 1 + 1 + 1 = x + 1 - ((n + 1) / 2 : ℕ) := by omega
  have e2 : x - ((n + 1) / 2 : ℕ) - 1 + 1 = x - ((n + 1) / 2 : ℕ) := by omega
  have e3 : x - ((n + 1) / 2 : ℕ) - 1 = x - 1 - ((n + 1) / 2 : ℕ) := by omega
  rw [e1, e2, e3]
  ring

end Rigidity.Proofs.Regularity
