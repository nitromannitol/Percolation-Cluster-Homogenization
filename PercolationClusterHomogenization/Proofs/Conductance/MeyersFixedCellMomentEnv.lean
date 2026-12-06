import PercolationClusterHomogenization.Proofs.Conductance.RHMeyersEnv
import PercolationClusterHomogenization.Proofs.Cluster.MeyersFixedCellMoment

/-!
# The Meyers estimate with a fixed moment of the cell sizes, with conductances

The weighted version of `meyers_rh_fixed_cell_moment`: the statement of the unit file with
`openLaplacian ω` replaced by `envLaplacian a`, the configuration `ω` by `openEdges a` and
`rhGood A₀ ω` by `rhGoodLam lam A₀ (openEdges a)`. The proof is the unit proof, with
`avg_clusterEnergy_le_of_rhGoodLam` of `RHMeyersEnv` in place of its unit analogue. The constant
`A₀` of the reverse Hölder inequality is quantified before `ε`, `K` and `C`.
-/

namespace Rigidity.Conductance

open Finset LatticeProb.Percolation Rigidity.Percolation Rigidity.External
  Rigidity.Proofs.Cluster Rigidity.Proofs.Cluster.GeneralDim Rigidity.Proofs.Section5
open scoped BigOperators Classical

variable {d : ℕ}

/-- The reverse Hölder partition gives the cluster Meyers estimate with conductances and a cell
moment of order `2d`. -/
theorem meyers_rh_fixed_cell_moment_env (hd : 1 ≤ d) (lam : Set.Ioc (0 : ℝ) 1) (A₀ : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ K : ℝ, 0 ≤ K → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (a : Environment d lam) (U₀ : Finset (Vertex d)) (u : Vertex d → ℝ) (n : ℕ)
        (x₀ : Vertex d) (s : Vertex d → ℕ),
        (∀ p ∈ U₀, ∀ b, (openGraph (openEdges a)).Adj p b → b ∈ enl 1 n x₀ → b ∈ U₀) →
        (∀ p ∈ U₀, p ∈ enl 1 n x₀ → (∀ b, (openGraph (openEdges a)).Adj p b → b ∈ U₀) →
          envLaplacian a u p = 0) →
        (∀ x, ∀ z ∈ cube (s x) x, s z = s x) →
        (∀ x y, supDist x y ≤ 1 → s y ≤ s x + 1) →
        (∀ z ∈ enl 1 n x₀, cube (s z) z ⊆ enl 1 n x₀) →
        (∀ z ∈ cube n x₀, cube (s z) z ⊆ cube n x₀) →
        (∀ k y, s y ≤ k → enl 1 k y ⊆ enl 1 n x₀ →
          (⟨k, idx k y⟩ : TriadicCube d) ∈ rhGoodLam lam A₀ (openEdges a)) →
        ∑ x ∈ cube n x₀, ((3 : ℝ) ^ s x) ^ (2 * d : ℕ) ≤ K * (cube n x₀).card →
        avg (cube n x₀) (fun x => clusterEnergy (openEdges a) U₀ u x ^ (1 + ε / 2)) ≤
          C * avg (enl 1 n x₀) (clusterEnergy (openEdges a) U₀ u) ^ (1 + ε / 2) := by
  have hA : (1 : ℝ) ≤ 3 ^ (d + 1) * max 1 A₀ :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (le_max_left _ _)
  obtain ⟨ε, hε, η, _, C, hC, hM⟩ := meyers_triadic_fixed_cell_moment hd hA
  refine ⟨ε, hε, fun K hK => ⟨C * K ^ η, mul_nonneg hC (Real.rpow_nonneg hK _), ?_⟩⟩
  intro a U₀ u n x₀ s hcl hu hcell hnb hΩ hinner hcubes hmom
  refine hM K hK n x₀ _ s (fun x => clusterEnergy_nonneg _ _ _ x) hcell hnb hΩ hinner ?_ hmom
  intro k y hk hsub
  exact avg_clusterEnergy_le_of_rhGoodLam hd (fun p ha b hadj hb => hcl p ha b hadj (hsub hb))
    (fun p ha haE hall => hu p ha (hsub haE) hall) (hcubes k y hk hsub)

end Rigidity.Conductance
