import PercolationClusterHomogenization.Proofs.Dirichlet.GeneralScaleForms
import PercolationClusterHomogenization.Proofs.Cluster.GeneralRhoCenteredDecay

/-!
# Dimension-dependent tails for the mesoscopic variational quantities
-/

namespace Rigidity.Dirichlet

open LatticeProb.Percolation Rigidity.Percolation

variable {d : ℕ}

/-- The mesoscopic convergence scale has a stretched-exponential exponent determined by the
dimension. The geometric convergence rate and the constants may depend on the bond law. -/
theorem cubeMesoscopicConvergence_holds_with_dimension_exponent [NeZero d] (hd : 2 ≤ d)
    {p : unitInterval} (hpc : criticalProbability d < (p : ℝ)) :
    CubeMesoscopicConvergenceWithExponent d p (centeredRhoTailExponent d / 8) := by
  obtain ⟨C, σ, ρ, N, hC, hσ, hσ1, hρ, hρ1, hmean⟩ := exists_h59 hd hpc
  obtain ⟨K, lam, c, K', hK, hlam, hlam1, hc, hK', htail⟩ :=
    exists_cubeSubaddGood_tail_centered_of_decay hd hpc hC hσ hσ1 hρ hρ1 hmean
  have hs1 : centeredRhoTailExponent d ≤ 1 := by
    have hD : (1 : ℝ) ≤ centeredRhoCapDivisor d := by
      exact_mod_cast centeredRhoCapDivisor_pos d
    unfold centeredRhoTailExponent
    exact (div_le_one (by linarith)).2 (by linarith)
  exact cubeMesoscopicConvergence_with_exponent_of_origin_tail hd hpc hK hlam hlam1
    (centeredRhoTailExponent_pos d) hs1 hc hK' htail

end Rigidity.Dirichlet
