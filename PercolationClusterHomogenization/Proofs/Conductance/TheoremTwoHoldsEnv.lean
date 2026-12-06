import PercolationClusterHomogenization.Proofs.Conductance.HigherRegularityInputsEnv
import PercolationClusterHomogenization.Proofs.Conductance.RegularityAssemblyEnv

/-!
# Theorem 2 of Armstrong and Dario with conductances

The approved statement `envHigherOrderRegularity_holds` (`RegularityStatementEnv.lean` states
`EnvHigherOrderRegularity`): the three common inputs `exists_envHigherRegularityInputs` for
`𝔭_c(d) < 𝔭 ≤ 1` give the higher-order regularity by the deterministic assembly
`envHigherOrderRegularity_of_inputs`.
-/

namespace Rigidity.Conductance

open LatticeProb.Percolation Rigidity.External

variable {d : ℕ}

/-- Theorem 2 with conductances, for every `𝔭_c(d) < 𝔭 ≤ 1`. -/
theorem envHigherOrderRegularity_holds [NeZero d] (hd : 2 ≤ d) (lam : Set.Ioc (0 : ℝ) 1)
    {prob : unitInterval} (hpc : criticalProbability d < (prob : ℝ)) :
    EnvHigherOrderRegularity d lam prob :=
  envHigherOrderRegularity_of_inputs (exists_envHigherRegularityInputs hd lam hpc prob.2.2)

end Rigidity.Conductance
