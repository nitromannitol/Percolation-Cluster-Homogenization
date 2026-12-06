import PercolationClusterHomogenization.Proofs.Conductance.OmegaRateEnv

/-!
# Geometric decay of `D_n` and `τ_n` with conductances, uniformly in the law

Lemma 5.10 of Armstrong and Dario with the constants chosen before the law `P₀` (carried by
`{0} ∪ [λ, 1]`, with `openProbability P₀ = prob` for a fixed `prob` above the critical probability):

* `exists_envCubeOmegaD_le_pow_unif`: `D_n ≤ K lⁿ` for `n ≥ N`;
* `exists_envCubeTau_le_pow_unif`: `τ_n ≤ K lⁿ` for `n ≥ N`.

Both are corollaries of `exists_envCubeOmegaD_le_pow_of_decay_unif` and
`exists_envCubeTau_le_pow_of_decay_unif` (`OmegaDecayIteration`) applied to the constants of
Lemma 5.9 (`exists_envH59_unif`).
-/

open MeasureTheory Filter Topology LatticeProb LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External
open scoped ENNReal Classical Matrix

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **Geometric decay of `D_n`, uniformly** (Armstrong and Dario, proof of Lemma 5.10): `K`, `l` and
`N` are chosen before `P₀`. -/
theorem exists_envCubeOmegaD_le_pow_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ K l : ℝ, 0 < l ∧ l < 1 ∧ ∃ N : ℕ,
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ n, N ≤ n → envCubeOmegaD h n ≤ K * l ^ n := by
  obtain ⟨C₉, σ₉, ρ₉, N₉, hC₉, hσ₉, hσ₉1, hρ₉, hρ₉1, h59⟩ :=
    exists_envH59_unif (lam := lam) hd hpc
  obtain ⟨K, l, hl0, hl1, N, hN⟩ :=
    exists_envCubeOmegaD_le_pow_of_decay_unif (lam := lam) hd hpc hC₉ hσ₉ hσ₉1 hρ₉
      hρ₉1 (N₉ := N₉)
  exact ⟨K, l, hl0, hl1, N, fun P₀ h hp n hn => hN P₀ h hp (h59 P₀ h hp) n hn⟩

/-- **Geometric decay of `τ_n`, uniformly** (Armstrong and Dario, proof of Lemma 5.10): `K`, `l` and
`N` are chosen before `P₀`. -/
theorem exists_envCubeTau_le_pow_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ K l : ℝ, 0 < l ∧ l < 1 ∧ ∃ N : ℕ,
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ n, N ≤ n → envCubeTau h n ≤ K * l ^ n := by
  obtain ⟨C₉, σ₉, ρ₉, N₉, hC₉, hσ₉, hσ₉1, hρ₉, hρ₉1, h59⟩ :=
    exists_envH59_unif (lam := lam) hd hpc
  obtain ⟨K, l, hl0, hl1, N, hN⟩ :=
    exists_envCubeTau_le_pow_of_decay_unif (lam := lam) hd hpc hC₉ hσ₉ hσ₉1 hρ₉
      hρ₉1 (N₉ := N₉)
  exact ⟨K, l, hl0, hl1, N, fun P₀ h hp n hn => hN P₀ h hp (h59 P₀ h hp) n hn⟩

end Rigidity.Conductance
