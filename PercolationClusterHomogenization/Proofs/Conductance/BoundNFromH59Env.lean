import PercolationClusterHomogenization.Proofs.Conductance.BoundNEnv
import PercolationClusterHomogenization.Proofs.Conductance.MesoscopicConvergenceEnv

/-!
# The uniform bound `EnvBoundNUnif` from the uniform decay of Lemma 5.9

`EnvH59Unif d lam prob` is the uniform form of the decay of `envCubeOmegaD` of Lemma 5.9 of
Armstrong and Dario with conductances: the constants `C₉ σ₉ ρ₉ N₉` are chosen before the law.
`envBoundNUnif_of_h59` derives `EnvBoundNUnif` (`MesoscopicConvergenceEnv.lean`) from it, by the
uniform lifts `exists_envCubeBoundN_general_of_decay_unif` of the `_of_decay` chain with `L = 8` and
`nf m = ⌈m / 8⌉`.
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped BigOperators Classical

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **Uniform decay of Lemma 5.9 with conductances**: the constants `C₉, σ₉, ρ₉, N₉` are chosen
before the law, for laws with occupation probability `prob`. -/
def EnvH59Unif (d : ℕ) [NeZero d] (lam : Set.Ioc (0 : ℝ) 1) (prob : unitInterval) : Prop :=
  ∃ C₉ σ₉ ρ₉ : ℝ, ∃ N₉ : ℕ, 0 ≤ C₉ ∧ 0 ≤ σ₉ ∧ σ₉ < 1 ∧ 0 ≤ ρ₉ ∧ ρ₉ < 1 ∧
    ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ n, N₉ ≤ n →
        envCubeOmegaD h n ≤
          C₉ * σ₉ ^ n + C₉ * ∑ l ∈ Finset.range (n + 1), ρ₉ ^ (n - l) * envCubeTau h l

/-- **Proposition 5.13 with conductances, uniformly in the law, from the uniform decay of
Lemma 5.9.** -/
theorem envBoundNUnif_of_h59 [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) (h59u : EnvH59Unif d lam prob) :
    EnvBoundNUnif d lam prob := by
  obtain ⟨C₉, σ₉, ρ₉, N₉, hC₉, hσ₉, hσ₉1, hρ₉, hρ₉1, h59⟩ := h59u
  obtain ⟨K, κ, r, θ, hK, hκ0, hκ1, hr, hθ, hN⟩ :=
    exists_envCubeBoundN_general_of_decay_unif (lam := lam) hd hpc hC₉ hσ₉ hσ₉1 hρ₉ hρ₉1
      (N₉ := N₉) (L := 8) (by norm_num) (fun m => (m + 7) / 8) (fun m => ⟨by omega, by omega⟩)
  exact ⟨K, κ, r, θ, hK, hκ0, hκ1, hr, hθ, fun P₀ h hp => hN P₀ h hp (h59 P₀ h hp)⟩

end Rigidity.Conductance
