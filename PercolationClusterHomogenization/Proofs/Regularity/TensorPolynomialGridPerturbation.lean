import PercolationClusterHomogenization.Proofs.Regularity.TensorPolynomialGrid
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-!
# Tensor polynomial evaluation at perturbed nodes

The coefficient bound on a fixed tensor grid persists when every sample point is sufficiently
close to its grid point.
-/

namespace Rigidity.Proofs.Regularity

open Finset Matrix

variable {d k : ℕ}

/-- The matrix whose rows evaluate tensor monomials at the sample points. -/
noncomputable def tensorSampleMatrix
    (y : (Fin d → Fin (k + 1)) → Fin d → ℝ) :
    Matrix (Fin d → Fin (k + 1)) (Fin d → Fin (k + 1)) ℝ :=
  fun b a => ∏ i, y b i ^ (a i : ℕ)

private theorem tensorSampleMatrix_mulVec
    (y : (Fin d → Fin (k + 1)) → Fin d → ℝ)
    (c : (Fin d → Fin (k + 1)) → ℝ) :
    tensorSampleMatrix y *ᵥ c = fun b => tensorPolynomialEval c (y b) := by
  funext b
  simp [tensorSampleMatrix, tensorPolynomialEval, Matrix.mulVec, dotProduct, mul_comm]

/-- An entrywise perturbation preserves a finite-dimensional inverse bound. -/
private theorem norm_le_mulVec_of_entrywise_close {ι κ : Type*}
    [Fintype ι] [Fintype κ] [Nonempty κ]
    (A B : Matrix ι κ ℝ) {K : ℝ} (hK : 0 < K)
    (hA : ∀ v : κ → ℝ, ‖v‖ ≤ K * ‖A *ᵥ v‖)
    (hclose : ∀ i j, |A i j - B i j| ≤ 1 / (2 * K * Fintype.card κ))
    (v : κ → ℝ) : ‖v‖ ≤ 2 * K * ‖B *ᵥ v‖ := by
  classical
  have hn : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  have hdiff : ‖A *ᵥ v - B *ᵥ v‖ ≤ ‖v‖ / (2 * K) := by
    rw [← Matrix.sub_mulVec, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [Real.norm_eq_abs]
    change |∑ j : κ, (A i j - B i j) * v j| ≤ _
    calc
      _ ≤ ∑ j : κ, |(A i j - B i j) * v j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : κ, (1 / (2 * K * Fintype.card κ)) * ‖v‖ := by
        apply sum_le_sum
        intro j _
        rw [abs_mul, ← Real.norm_eq_abs (v j)]
        exact mul_le_mul (hclose i j) (norm_le_pi_norm v j) (norm_nonneg _) (by positivity)
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; field_simp [hK.ne', hn.ne']
  have htri : ‖A *ᵥ v‖ ≤ ‖B *ᵥ v‖ + ‖A *ᵥ v - B *ᵥ v‖ := by
    have he : B *ᵥ v + (A *ᵥ v - B *ᵥ v) = A *ᵥ v := by abel
    calc
      ‖A *ᵥ v‖ = ‖B *ᵥ v + (A *ᵥ v - B *ᵥ v)‖ := congrArg norm he.symm
      _ ≤ _ := norm_add_le _ _
  have hsum : ‖A *ᵥ v‖ ≤ ‖B *ᵥ v‖ + ‖v‖ / (2 * K) := by
    linarith only [htri, hdiff]
  have hbound : ‖v‖ ≤ K * ‖B *ᵥ v‖ + (1 / 2 : ℝ) * ‖v‖ := by
    calc
      _ ≤ K * ‖A *ᵥ v‖ := hA v
      _ ≤ K * (‖B *ᵥ v‖ + ‖v‖ / (2 * K)) :=
        mul_le_mul_of_nonneg_left hsum hK.le
      _ = _ := by field_simp [hK.ne']
  nlinarith only [hbound]

/-- Uniform coefficient control for sufficiently small perturbations of a tensor grid. -/
theorem exists_tensorPolynomialGrid_perturbation (t : Fin (k + 1) → ℝ)
    (ht : Function.Injective t) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ (y : (Fin d → Fin (k + 1)) → Fin d → ℝ),
        (∀ b i, |y b i - t (b i)| ≤ ε) →
          ∀ c : (Fin d → Fin (k + 1)) → ℝ,
            ‖c‖ ≤ C * ‖fun b => tensorPolynomialEval c (y b)‖ := by
  classical
  let I := Fin d → Fin (k + 1)
  letI : Nonempty I := ⟨fun _ => 0⟩
  obtain ⟨K, hK, hgrid⟩ := exists_tensorPolynomialGrid_norm_le (d := d) t ht
  let y₀ : I → Fin d → ℝ := fun b i => t (b i)
  let δ : ℝ := 1 / (2 * K * Fintype.card I)
  have hδ : 0 < δ := by
    dsimp [δ]
    have hn : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.2 Fintype.card_pos
    positivity
  let E : (I → Fin d → ℝ) → I → I → ℝ := fun y b a => ∏ i, y b i ^ (a i : ℕ)
  have hcont : Continuous E := by
    dsimp [E]
    fun_prop
  have hcont₀ : ContinuousAt E y₀ := hcont.continuousAt
  obtain ⟨η, hη, hηbound⟩ := (Metric.continuousAt_iff.mp hcont₀) δ hδ
  refine ⟨η / 2, 2 * K, by positivity, by positivity, ?_⟩
  intro y hy c
  have hydist : dist y y₀ ≤ η / 2 := by
    apply (dist_pi_le_iff (by positivity)).2
    intro b
    apply (dist_pi_le_iff (by positivity)).2
    intro i
    simpa [Real.dist_eq, y₀] using hy b i
  have hdist : dist (E y) (E y₀) < δ :=
    hηbound (x := y) (lt_of_le_of_lt hydist (by linarith))
  have hclose : ∀ b a : I,
      |tensorSampleMatrix y₀ b a - tensorSampleMatrix y b a| ≤
        1 / (2 * K * Fintype.card I) := by
    intro b a
    have hba := ((dist_pi_lt_iff hδ).1 ((dist_pi_lt_iff hδ).1 hdist b)) a
    exact le_of_lt (by simpa [E, tensorSampleMatrix, Real.dist_eq, abs_sub_comm, δ] using hba)
  have hA : ∀ v : I → ℝ, ‖v‖ ≤ K * ‖tensorSampleMatrix y₀ *ᵥ v‖ := by
    intro v
    simpa [tensorSampleMatrix_mulVec, tensorPolynomialGrid, y₀] using hgrid v
  have h := norm_le_mulVec_of_entrywise_close (tensorSampleMatrix y₀) (tensorSampleMatrix y)
    hK hA hclose c
  simpa only [tensorSampleMatrix_mulVec] using h

end Rigidity.Proofs.Regularity
