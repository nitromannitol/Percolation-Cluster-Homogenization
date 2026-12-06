import PercolationClusterHomogenization.Proofs.Conductance.UniformNuLowerEnv
import PercolationClusterHomogenization.Proofs.Conductance.AhomIsotropic
import PercolationClusterHomogenization.Proofs.Cluster.GeneralConvergenceRate

/-!
# The inverse of `ā` is a bounded multiple of the identity, uniformly in the law

By `exists_envCubeAhom_eq_smul_one` and `envCubeAhom_bounds_unif`, for every law with occupation
probability `prob` the matrix `ā` is `σ I` with `σ ≥ σ_lo`, so `ā⁻¹ = t I` with `0 < t ≤ s₀ = σ_lo⁻¹`
(`exists_envCubeAhom_inv_scalar_unif`). The three sums of the entries of `t I` used by the tail
files of Section 5 (`S = ∑ |ā⁻¹ ij|`, the sum of the squared columns and the trace) are `d t`,
`d t²`, `d t`; they are bounded by `d s₀`, `d s₀²`, `d s₀` for all laws at once.
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped Classical Matrix

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **`ā⁻¹ = t I` with `0 < t ≤ s₀`**, with `s₀` chosen before the law. -/
theorem exists_envCubeAhom_inv_scalar_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∃ t : ℝ, 0 < t ∧ t ≤ s₀ ∧
        (envCubeAhom h)⁻¹ = t • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  obtain ⟨σlo, σhi, hlo, hb⟩ := envCubeAhom_bounds_unif (lam := lam) hd hpc
  refine ⟨σlo⁻¹, inv_pos.2 hlo, fun P₀ h hp => ?_⟩
  obtain ⟨σ, hσ, hA⟩ := exists_envCubeAhom_eq_smul_one h
  refine ⟨σ⁻¹, inv_pos.2 hσ, inv_anti₀ hlo (hb P₀ h hp σ hA).1, ?_⟩
  rw [hA, inv_smul_one_eq hσ.ne']

/-- The sum of the absolute values of the entries of `t I` is `d t`. -/
theorem sum_sum_abs_smul_one {t : ℝ} (ht : 0 ≤ t) :
    ∑ i : Fin d, ∑ j : Fin d, |(t • (1 : Matrix (Fin d) (Fin d) ℝ)) i j| = d * t := by
  have : ∀ i j : Fin d, |(t • (1 : Matrix (Fin d) (Fin d) ℝ)) i j| = if i = j then t else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp [abs_of_nonneg ht]
    · simp [hij]
  simp only [this, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp

/-- The sum of the squared columns of `t I` is `d t²`. -/
theorem sum_sum_sq_mulVec_single_smul_one (t : ℝ) :
    ∑ i : Fin d, ∑ a : Fin d,
      (((t • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ Pi.single i 1) a) ^ 2 = d * t ^ 2 := by
  have : ∀ i a : Fin d,
      (((t • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ Pi.single i 1) a) ^ 2 =
        if a = i then t ^ 2 else 0 := by
    intro i a
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    by_cases hai : a = i
    · subst hai
      simp
    · simp [hai]
  simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp

/-- The trace of `t I` computed on the columns is `d t`. -/
theorem sum_mulVec_single_diag_smul_one (t : ℝ) :
    ∑ j : Fin d, (((t • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ Pi.single j 1) j) = d * t := by
  have : ∀ j : Fin d, (((t • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ Pi.single j 1) j) = t := by
    intro j
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    simp
  simp only [this]
  simp

end Rigidity.Conductance
