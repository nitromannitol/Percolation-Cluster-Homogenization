import PercolationClusterHomogenization.Proofs.Conductance.MuMeans
import PercolationClusterHomogenization.Proofs.Conductance.Identification
import PercolationClusterHomogenization.Proofs.Conductance.OmegaRateEnv

/-!
# The limit of the means of `μ` with conductances

Part F of the conductance setting: the closure means `E[-μ(□_n, q)]` converge to `½ q · ā⁻¹ q`
(Armstrong and Dario, Proposition 5.2, qualitative part, AD18.tex:2696, with conductances in
`{0} ∪ [λ, 1]`). The means converge to the limit `envCubeMuLimit` of the cube means
(`tendsto_envNegMuMean_envCubeMuLimit`); this limit is `½ q · ā⁻¹ q` under the bound of Lemma 5.9
(`envCubeMuLimit_eq_envAhom_of_decay`), which holds by `exists_envH59`.
-/

open MeasureTheory Filter Topology
open scoped Matrix

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **Proposition 5.2 of Armstrong and Dario, qualitative part, with conductances**: the means
`E[-μ(□_n, q)]` converge to `½ q · ā⁻¹ q`. -/
theorem tendsto_envNegMuMean [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (q : Fin d → ℝ) :
    Tendsto (fun n => envNegMuMean h n q) atTop
      (𝓝 (1 / 2 * (q ⬝ᵥ ((envAhom h)⁻¹ *ᵥ q)))) := by
  obtain ⟨C₉, σ₉, ρ₉, N₉, hC, hσ, hσ1, hρ, hρ1, h59⟩ := exists_envH59 h
  have hlim := tendsto_envNegMuMean_envCubeMuLimit h q
  rw [envCubeMuLimit_eq_envAhom_of_decay h hC hσ hσ1 hρ hρ1 h59 q] at hlim
  simpa only [dotProduct] using hlim

end Rigidity.Conductance
