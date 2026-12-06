import PercolationClusterHomogenization.Proofs.Conductance.ContinuumTheoremOneEnv
import PercolationClusterHomogenization.Proofs.Conductance.BoundNFromH59Env
import PercolationClusterHomogenization.Proofs.Conductance.OmegaRateEnv

/-!
# Theorem 1 with conductances in `{0} ∪ [λ, 1]`

Armstrong and Dario, Theorem 1 (AD18.tex:428–455), for conductances in `{0} ∪ [λ, 1]`: the statement
`EnvCubeContinuumHomogenizationError` of `TheoremOneStatement.lean` holds. The proof chains the
uniform form of Lemma 5.9 (`exists_envH59_unif`), Proposition 5.13 uniformly in the law
(`envBoundNUnif_of_h59`), the mesoscopic convergence (`envMesoscopicConvergence_of_unif`) and the
continuum form of the error estimate (`envCubeContinuumHomogenizationError_of_mesoscopic_all`).
-/

open MeasureTheory LatticeProb LatticeHC LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External Rigidity.Dirichlet

namespace Rigidity.Conductance

variable {d : ℕ}

/-- **Theorem 1 with conductances in `{0} ∪ [λ, 1]`** (Armstrong and Dario, Theorem 1,
AD18.tex:428–455). -/
theorem envCubeContinuumHomogenizationError_holds [NeZero d] (hd : 2 ≤ d)
    (lam : Set.Ioc (0 : ℝ) 1) {prob : unitInterval} (hpc : criticalProbability d < (prob : ℝ))
    {p' : ℝ} (hp' : 2 < p') : EnvCubeContinuumHomogenizationError d lam prob p' :=
  envCubeContinuumHomogenizationError_of_mesoscopic_all hd hpc hp' fun _ hc _ =>
    envMesoscopicConvergence_of_unif hc (envBoundNUnif_of_h59 hd hpc (exists_envH59_unif hd hpc))

end Rigidity.Conductance
