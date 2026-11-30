import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Polynomial evaluation on tensor grids

Polynomials with degree at most `k` in each variable are determined by their values on the
product of `k + 1` distinct real nodes in each coordinate.
-/

namespace Rigidity.Proofs.Regularity

open Finset

variable {d k : ℕ}

/-- Evaluate the polynomial with the given tensor-indexed monomial coefficients. -/
noncomputable def tensorPolynomialEval (c : (Fin d → Fin (k + 1)) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ a, c a * ∏ i, x i ^ (a i : ℕ)

/-- Evaluation at the tensor product of the nodes `t`. -/
noncomputable def tensorPolynomialGrid (t : Fin (k + 1) → ℝ) :
    ((Fin d → Fin (k + 1)) → ℝ) →ₗ[ℝ] ((Fin d → Fin (k + 1)) → ℝ) where
  toFun c b := tensorPolynomialEval c (fun i => t (b i))
  map_add' c c' := by
    ext b
    simp [tensorPolynomialEval, add_mul, sum_add_distrib]
  map_smul' a c := by
    ext b
    simp [tensorPolynomialEval, mul_sum, mul_assoc]

private noncomputable def tensorExponent (a : Fin d → Fin (k + 1)) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (a i : ℕ)

private theorem tensorExponent_apply (a : Fin d → Fin (k + 1)) (i : Fin d) :
    tensorExponent a i = (a i : ℕ) := rfl

private theorem tensorExponent_injective :
    Function.Injective (tensorExponent (d := d) (k := k)) := by
  intro a b h
  funext i
  apply Fin.ext
  simpa only [tensorExponent_apply] using congrArg (fun s : Fin d →₀ ℕ => s i) h

private noncomputable def tensorPolynomial (c : (Fin d → Fin (k + 1)) → ℝ) :
    MvPolynomial (Fin d) ℝ :=
  ∑ a, MvPolynomial.monomial (tensorExponent a) (c a)

private theorem tensorPolynomial_eval (c : (Fin d → Fin (k + 1)) → ℝ) (x : Fin d → ℝ) :
    MvPolynomial.eval x (tensorPolynomial c) = tensorPolynomialEval c x := by
  classical
  simp only [tensorPolynomial, map_sum, MvPolynomial.eval_monomial, tensorPolynomialEval]
  apply sum_congr rfl
  intro a _
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [tensorExponent_apply]

private theorem tensorPolynomial_coeff (c : (Fin d → Fin (k + 1)) → ℝ)
    (a : Fin d → Fin (k + 1)) : MvPolynomial.coeff (tensorExponent a) (tensorPolynomial c) = c a := by
  classical
  simp only [tensorPolynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  simp only [tensorExponent_injective.eq_iff, sum_ite_eq', mem_univ, if_true]

private theorem tensorPolynomial_degreeOf_le (c : (Fin d → Fin (k + 1)) → ℝ) (i : Fin d) :
    (tensorPolynomial c).degreeOf i ≤ k := by
  classical
  unfold tensorPolynomial
  refine (MvPolynomial.degreeOf_sum_le i _ _).trans (Finset.sup_le fun a _ => ?_)
  by_cases h : c a = 0
  · simp [h]
  · rw [MvPolynomial.degreeOf_monomial_eq _ _ h, tensorExponent_apply]
    exact Nat.le_of_lt_succ (a i).isLt

/-- Distinct nodes determine every tensor-indexed coefficient, including in dimension zero. -/
theorem tensorPolynomialGrid_injective (t : Fin (k + 1) → ℝ) (ht : Function.Injective t) :
    Function.Injective (tensorPolynomialGrid (d := d) t) := by
  classical
  intro c c' hcc
  have hc : tensorPolynomialGrid (d := d) t (c - c') = 0 := by rw [map_sub, hcc, sub_self]
  set a := c - c' with ha
  have hc' : ∀ b : Fin d → Fin (k + 1), tensorPolynomialEval a (fun i => t (b i)) = 0 := by
    intro b
    exact congrFun hc b
  let S : Finset ℝ := univ.image t
  have hS : S.card = k + 1 := by
    simp [S, Finset.card_image_of_injective _ ht]
  have hzero : tensorPolynomial a = 0 := by
    apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset (tensorPolynomial a) (fun _ => S)
    · intro i
      rw [hS]
      exact Nat.lt_succ_of_le (tensorPolynomial_degreeOf_le a i)
    · intro x hx
      have hex : ∀ i, ∃ j : Fin (k + 1), t j = x i := by
        intro i
        obtain ⟨j, _, hj⟩ := mem_image.mp (hx i)
        exact ⟨j, hj⟩
      choose b hb using hex
      rw [tensorPolynomial_eval]
      have he : x = fun i => t (b i) := funext fun i => (hb i).symm
      rw [he]
      exact hc' b
  apply sub_eq_zero.mp
  funext i
  have hcoeff := congrArg (MvPolynomial.coeff (tensorExponent i)) hzero
  simpa only [tensorPolynomial_coeff, MvPolynomial.coeff_zero, ha, Pi.zero_apply] using hcoeff

/-- The coefficients are bounded by the grid values in the finite-product sup norms. -/
theorem exists_tensorPolynomialGrid_norm_le (t : Fin (k + 1) → ℝ)
    (ht : Function.Injective t) :
    ∃ K : ℝ, 0 < K ∧ ∀ c : (Fin d → Fin (k + 1)) → ℝ,
      ‖c‖ ≤ K * ‖tensorPolynomialGrid (d := d) t c‖ := by
  obtain ⟨K, hK, hbound⟩ :=
    (tensorPolynomialGrid (d := d) t).injective_iff_antilipschitz.mp
      (tensorPolynomialGrid_injective t ht)
  refine ⟨K, by exact_mod_cast hK, fun c => ?_⟩
  exact ZeroHomClass.bound_of_antilipschitz (tensorPolynomialGrid (d := d) t) hbound c

end Rigidity.Proofs.Regularity
