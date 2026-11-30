import PercolationClusterHomogenization.Proofs.Dirichlet.ChainSums

/-!
# Gradient moments from directed lattice energy
-/

namespace Rigidity.Dirichlet

open Finset LatticeProb LatticeHC LatticeProb.Percolation Rigidity.Percolation

variable {d : ℕ}

/-- On a cube, scalar constant conductance multiplies the squared increment sum. -/
theorem innerEdgeEnergy_constCond_eq_mul_innerSqSum (Q : IntegerCube d)
    (w : Vertex d → ℝ) (σ : ℝ) :
    innerEdgeEnergy (constCond fun _ => σ) Q w = σ * innerSqSum Q w := by
  rw [innerEdgeEnergy_eq_sum_ite, innerSqSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [constCond]
  split_ifs <;> simp

/-- The (2q)-increment sum on interior edges is bounded by the (q)-moment
of the full positive-coordinate energy at the starting vertices. -/
theorem innerRpowSum_le_sum_directed_energy_rpow (Q : IntegerCube d)
    (w : Vertex d → ℝ) {σ q : ℝ} (hσ : 0 < σ) (hq : 0 ≤ q) :
    innerRpowSum Q w (2 * q) ≤ (d : ℝ) * σ ^ (-q) *
      ∑ x ∈ Q.vertices, (∑ j : Fin d, σ * (w (x + unit j) - w x) ^ 2) ^ q := by
  let E (x : Vertex d) := ∑ j : Fin d, σ * (w (x + unit j) - w x) ^ 2
  have hE (x : Vertex d) : 0 ≤ E x :=
    Finset.sum_nonneg fun _ _ => mul_nonneg hσ.le (sq_nonneg _)
  unfold innerRpowSum
  change _ ≤ (d : ℝ) * σ ^ (-q) * ∑ x ∈ Q.vertices, E x ^ q
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  calc
    _ ≤ ∑ _j : Fin d, σ ^ (-q) * E x ^ q := by
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs
      · have hj : σ * (w (x + unit j) - w x) ^ 2 ≤ E x :=
          Finset.single_le_sum (f := fun l : Fin d => σ * (w (x + unit l) - w x) ^ 2)
            (fun l _ => mul_nonneg hσ.le (sq_nonneg _)) (Finset.mem_univ j)
        have h := Real.rpow_le_rpow (sq_nonneg (w (x + unit j) - w x))
          ((le_div_iff₀ hσ).2 (by simpa only [mul_comm] using hj)) hq
        rw [Real.div_rpow (hE x) hσ.le, div_eq_mul_inv, ← Real.rpow_neg hσ.le] at h
        rw [Real.rpow_mul (abs_nonneg _), Real.rpow_two, sq_abs]
        simpa only [mul_comm] using h
      · exact mul_nonneg (Real.rpow_nonneg hσ.le _) (Real.rpow_nonneg (hE x) _)
    _ = (d : ℝ) * σ ^ (-q) * E x ^ q := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, mul_assoc]

end Rigidity.Dirichlet
