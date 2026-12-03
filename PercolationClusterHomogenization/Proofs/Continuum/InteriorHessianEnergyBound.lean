import PercolationClusterHomogenization.Proofs.Continuum.InteriorHessianEnergy

/-!
# Summed interior Hessian energy

Coordinatewise estimates combine into a Frobenius energy estimate.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory
open scoped ENNReal BigOperators

/-- Coordinatewise square-root bounds imply a bound for the full Hessian energy. -/
theorem integral_hessMagnitude_sq_le {d : ℕ} {U V : Set (Point d)}
    (v : WeakW1 U 2) {w : WeakW1 V 2} (h : WeakH2 V w) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ j i, ‖(h.hess_memLp j i).toLp (h.hess j i)‖ ≤
      Real.sqrt (B * ∫ x in U, v.grad j x ^ 2)) :
    Integrable (fun x => (hessMagnitude h.hess x) ^ 2) (volume.restrict V) ∧
    Integrable (fun x => (gradMagnitude v.grad x) ^ 2) (volume.restrict U) ∧
    (∫ x in V, (hessMagnitude h.hess x) ^ 2) ≤
      (d : ℝ) * B * ∫ x in U, (gradMagnitude v.grad x) ^ 2 := by
  refine ⟨integrable_hessMagnitude_sq h, integrable_gradMagnitude_sq v, ?_⟩
  have hi (j : Fin d) : 0 ≤ ∫ x in U, v.grad j x ^ 2 :=
    integral_nonneg fun x => sq_nonneg _
  have hs (j i : Fin d) : ‖(h.hess_memLp j i).toLp (h.hess j i)‖ ^ 2 ≤
      B * ∫ x in U, v.grad j x ^ 2 := by
    have hh := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).2 (hb j i)
    rw [Real.sq_sqrt (mul_nonneg hB (hi j))] at hh
    exact hh
  rw [integral_hessMagnitude_sq h, ← gradient_norm_sq_eq_integral v,
    gradient_norm_sq_eq_integrals]
  calc
    _ ≤ ∑ j, ∑ _i : Fin d, B * ∫ x in U, v.grad j x ^ 2 :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => hs j i
    _ = _ := by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; ring

end PercolationClusterHomogenization.Continuum
