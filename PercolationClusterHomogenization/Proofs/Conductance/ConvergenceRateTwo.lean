import PercolationClusterHomogenization.Proofs.Conductance.ConvergenceRateEnv

/-!
# The rate of convergence of `E[ν]`, with conductances

The convergence rate of `E[ν(□_n, p)]` from the decay of Lemma 5.9 of Armstrong and Dario (AD18.tex
Section 5), uniformly in the law (`exists_abs_envCubeNuMean_sub_le_of_decay_unif`) and for a given
law; split off from `ConvergenceRateEnv` for length.
-/

open MeasureTheory Filter Topology LatticeProb LatticeProb.Percolation Rigidity.External
  Rigidity.Percolation
open scoped ENNReal Classical Matrix

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **Geometric rate of `E[ν(□_n, ξ)]` under the bound of Lemma 5.9, uniformly in the law**
(display (5.4) for `ν`, in expectation). -/
theorem exists_abs_envCubeNuMean_sub_le_of_decay_unif [NeZero d] (hd : 2 ≤ d)
    {prob : unitInterval} (hpc : criticalProbability d < (prob : ℝ))
    {C₉ σ₉ ρ₉ : ℝ} {N₉ : ℕ} (hC₉ : 0 ≤ C₉)
    (hσ₉ : 0 ≤ σ₉) (hσ₉1 : σ₉ < 1) (hρ₉ : 0 ≤ ρ₉) (hρ₉1 : ρ₉ < 1) :
    ∃ K l : ℝ, 0 ≤ K ∧ 0 < l ∧ l < 1 ∧ ∃ N : ℕ,
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → (∀ n, N₉ ≤ n → envCubeOmegaD h n ≤
        C₉ * σ₉ ^ n + C₉ * ∑ l ∈ Finset.range (n + 1), ρ₉ ^ (n - l) * envCubeTau h l) →
      ∀ n, N ≤ n → ∀ ξ : Fin d → ℝ,
      |envCubeNuMean h n ξ - 1 / 2 * ∑ i, ξ i * (envCubeAhom h *ᵥ ξ) i| ≤
        K * (∑ i, ξ i ^ 2) * l ^ n := by
  obtain ⟨B, s, hB, hs0, hs1, N, hNI⟩ :=
    exists_abs_envCubeNuIncrement_le_of_decay_unif hd hpc hC₉ hσ₉ hσ₉1 hρ₉ hρ₉1 (N₉ := N₉)
  have h1s : 0 < 1 - s := sub_pos.2 hs1
  refine ⟨B / (1 - s), s, div_nonneg hB h1s.le, hs0, hs1, N, fun P₀ h hp h59 n hn ξ => ?_⟩
  have hlim := tendsto_envCubeNuLimit h ξ
  have hL : envCubeNuLimit h ξ = 1 / 2 * ∑ i, ξ i * (envCubeAhom h *ᵥ ξ) i := by
    rw [envCubeNuLimit_eq_envCubeAhom h]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rw [hL] at hlim
  have hξ0 : 0 ≤ ∑ i, ξ i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb := abs_sub_lim_le_of_abs_sub_succ_le hlim (mul_nonneg hB hξ0) hs0.le hs1
    (fun k hk => by
      have := hNI P₀ h hp h59 k hk ξ
      unfold envCubeNuIncrement at this
      exact this) hn
  refine hb.trans (le_of_eq ?_)
  field_simp

/-- **Geometric rate of `E[ν(□_n, ξ)]` under the bound of Lemma 5.9** (display (5.4) for `ν`, in
expectation, every dimension `d ≥ 2`): from some scale on,
`|E[ν(□_n, ξ)] - (1/2) ξ · ā ξ| ≤ K |ξ|² lⁿ`. -/
theorem exists_abs_envCubeNuMean_sub_le_of_decay [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) {C₉ σ₉ ρ₉ : ℝ} {N₉ : ℕ} (hC₉ : 0 ≤ C₉)
    (hσ₉ : 0 ≤ σ₉) (hσ₉1 : σ₉ < 1) (hρ₉ : 0 ≤ ρ₉) (hρ₉1 : ρ₉ < 1)
    (h59 : ∀ n, N₉ ≤ n → envCubeOmegaD h n ≤
      C₉ * σ₉ ^ n + C₉ * ∑ l ∈ Finset.range (n + 1), ρ₉ ^ (n - l) * envCubeTau h l) :
    ∃ K l : ℝ, 0 ≤ K ∧ 0 < l ∧ l < 1 ∧ ∃ N : ℕ, ∀ n, N ≤ n → ∀ ξ : Fin d → ℝ,
      |envCubeNuMean h n ξ - 1 / 2 * ∑ i, ξ i * (envCubeAhom h *ᵥ ξ) i| ≤
        K * (∑ i, ξ i ^ 2) * l ^ n := by
  obtain ⟨K, l, hK, hl0, hl1, N, hN⟩ :=
    exists_abs_envCubeNuMean_sub_le_of_decay_unif (lam := lam) h.two_le h.supercritical
      hC₉ hσ₉ hσ₉1 hρ₉ hρ₉1 (N₉ := N₉)
  exact ⟨K, l, hK, hl0, hl1, N, fun n hn ξ => hN P₀ h rfl h59 n hn ξ⟩

end Rigidity.Conductance
