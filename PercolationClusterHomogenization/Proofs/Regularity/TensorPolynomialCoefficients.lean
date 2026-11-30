import PercolationClusterHomogenization.Proofs.Regularity.TensorPolynomialGrid

/-!
# Tensor coefficients of rescaled multivariate polynomials
-/

namespace Rigidity.Proofs.Regularity

open Finset MvPolynomial

variable {d k : ℕ}

/-- The multi-index associated with a tensor coefficient index. -/
noncomputable def tensorIndexExponent (a : Fin d → Fin (k + 1)) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (a i : ℕ)

@[simp] theorem tensorIndexExponent_apply (a : Fin d → Fin (k + 1)) (i : Fin d) :
    tensorIndexExponent a i = (a i : ℕ) := rfl

theorem tensorIndexExponent_injective :
    Function.Injective (tensorIndexExponent (d := d) (k := k)) := by
  intro a b h
  funext i
  apply Fin.ext
  exact congrArg (fun e : Fin d →₀ ℕ => e i) h

/-- Rescaling the variables multiplies each tensor coefficient by the corresponding powers
of the radius. -/
theorem tensorPolynomialEval_rescaled_coeff (p : MvPolynomial (Fin d) ℝ)
    (hp : ∀ i : Fin d, p.degreeOf i ≤ k) (R : ℝ) (x : Fin d → ℝ) :
    tensorPolynomialEval
      (fun a : Fin d → Fin (k + 1) => coeff (tensorIndexExponent a) p *
        ∏ i, R ^ (a i : ℕ)) x =
    eval (fun i => R * x i) p := by
  classical
  let e : (Fin d → Fin (k + 1)) ↪ (Fin d →₀ ℕ) :=
    ⟨tensorIndexExponent, tensorIndexExponent_injective⟩
  have hsub : p.support ⊆ univ.map e := by
    intro b hb
    let a : Fin d → Fin (k + 1) := fun i =>
      ⟨b i, Nat.lt_succ_of_le ((monomial_le_degreeOf i hb).trans (hp i))⟩
    exact mem_map.2 ⟨a, mem_univ _, by ext i; rfl⟩
  symm
  calc
    _ = eval (fun i => R * x i) (∑ a ∈ p.support, monomial a (coeff a p)) :=
      congrArg _ p.as_sum
    _ = ∑ a ∈ p.support, coeff a p * ∏ i, (R * x i) ^ a i := by
      simp only [map_sum, eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    _ = ∑ a ∈ univ.map e, coeff a p * ∏ i, (R * x i) ^ a i := by
      apply sum_subset hsub
      intro a _ ha
      rw [notMem_support_iff.mp ha, zero_mul]
    _ = _ := by
      rw [sum_map]
      simp only [e, Function.Embedding.coeFn_mk, tensorIndexExponent_apply,
        tensorPolynomialEval, mul_pow, ← prod_mul_distrib, mul_assoc]

end Rigidity.Proofs.Regularity
