import PercolationClusterHomogenization.Proofs.Continuum.MollifiedGradientReal
import PercolationClusterHomogenization.Proofs.Continuum.GeometricMeyersGradient

/-!
# The Sobolev datum gradient at the common partition scale

The common geometric and Meyers scale controls the normalized gradient of the
actual mollified boundary graph at the exponent used in the Dirichlet application.
-/

open MeasureTheory LatticeProb.Percolation Rigidity.Dirichlet Rigidity.External Rigidity.Percolation
open Rigidity.Proofs.Cluster Rigidity.Proofs.Cluster.GeneralDim
open PercolationClusterHomogenization.Continuum
open scoped ENNReal

namespace Rigidity.Continuum

/-- The normalized Sobolev gradient of the boundary datum is controlled above the
common geometric and Meyers minimal scale. -/
theorem exists_mollifiedCubeDatumGraph_gradient_geometricMeyers_scale
    {d : ℕ} [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) {p : ℝ} (hp : 2 < p) (ρ : CellKernel d) :
    ∃ ε C K r θ : ℝ, 0 < ε ∧ 0 ≤ C ∧ 1 ≤ K ∧ 0 < r ∧ 0 < θ ∧
      ∃ M : Configuration d → ℝ, Measurable M ∧ (∀ ω, 0 ≤ M ω) ∧ IsOsBond d prob M r θ ∧
        ∀ᵐ ω ∂latticeBondLaw d prob, ∃ hP : PartitionEvent ω,
          (∀ x : Vertex d, ∃! Q : TriadicCube d,
            x ∈ Q.vertices ∧ Q.IsMaximalStopping (geometricMeyersGood ε C ω)) ∧
          ∀ m : ℕ, M ω ≤ (3 : ℝ) ^ m →
            ∃ hU : PartitionResolved ω (originCube d m),
              ∀ u : Vertex d → ℝ,
                normalizedPower m (triadicOpenCube m
                  (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2))) ((p + 2) / 2)
                  (gradMagnitude (mollifiedCubeDatumGraph (by omega : 0 < d) hP m hU u ρ
                    (ENNReal.ofReal ((p + 2) / 2))).grad) ≤
                  ENNReal.ofReal (K * cubeGradNorm ω m p u) := by
  obtain ⟨ε, C, K, r, θ, hε, hC, hK, hr, hθ, M, hMm, hM0, hMos, hM⟩ :=
    exists_mollifiedBoundaryGradient_geometricMeyers_scale hd hpc hp ρ
  refine ⟨ε, C, K, r, θ, hε, hC, hK, hr, hθ, M, hMm, hM0, hMos, ?_⟩
  filter_upwards [hM] with ω hω
  obtain ⟨hP, hQ, hscales⟩ := hω
  refine ⟨hP, hQ, fun m hm => ?_⟩
  obtain ⟨hU, hbound⟩ := hscales m hm
  refine ⟨hU, fun u => ?_⟩
  have ht : 0 < (p + 2) / 2 := by linarith
  obtain ⟨hi, hb⟩ := hbound u (show 2 ≤ (p + 2) / 2 by linarith) le_rfl
  exact normalizedPower_mollifiedCubeDatumGraph_le_of_real (by omega) hP m hU u ρ ht hi hb

end Rigidity.Continuum
