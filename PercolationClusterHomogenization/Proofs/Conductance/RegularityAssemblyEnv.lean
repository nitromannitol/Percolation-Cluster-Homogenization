import PercolationClusterHomogenization.Proofs.Conductance.RegularityInductionEnv

/-!
# Higher-order regularity with conductances from the three common inputs

The weighted version of `higherOrderRegularity_of_inputs`. Given the uniqueness of the infinite
open component and, for every source law, the three regularity inputs above one random scale
(sampling density, mesoscopic polynomial decay at every degree, local homogeneous polynomial
lifts), with constants that do not depend on the source law, `EnvHigherOrderRegularity` follows
by the deterministic lifting argument.
-/

namespace Rigidity.Conductance

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.External
  Rigidity.Proofs.Regularity

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- The three common inputs imply all parts of higher-order regularity with conductances. -/
theorem envHigherOrderRegularity_of_inputs [NeZero d] {prob : unitInterval}
    (hCommon :
      ∃ s θ α δ κ κ₀ : ℝ, 0 < s ∧ 0 < θ ∧ 0 < α ∧ 0 < δ ∧ δ < 1 ∧ 0 < κ ∧ 0 < κ₀ ∧
        ∃ K A : ℕ → ℝ, (∀ k, 0 < K k) ∧ (∀ k, 0 < A k) ∧
          ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
            openProbability P₀ = prob →
            ∃ X : Environment d lam → ℝ, Measurable X ∧ (∀ a, 1 ≤ X a) ∧
              IsOs (environmentLaw d lam P₀ h.carried) X s θ ∧
              ∀ᵐ a ∂environmentLaw d lam P₀ h.carried,
                openEdges a ∈ uniqueInfiniteComponentEvent d ∧
                ∀ hu : HasUniqueInfiniteOpenComponent (openEdges a),
                  let C := uniqueInfiniteComponent hu
                  PolynomialSamplingDensity C (X a) κ κ₀ ∧
                    (∀ k, EnvMesoscopicContinuumPolynomialDecayAt a C k (X a) (K k) α) ∧
                    ∀ k, EnvLocalHomogeneousPolynomialLiftsAt a C k (X a) (A k) δ) :
    EnvHigherOrderRegularity d lam prob := by
  obtain ⟨s, θ, α, δ, κ, κ₀, hs, hθ, hα, hδ, hδ₁, hκ, hκ₀, K₀, A, hK₀, hA, hInputs⟩ := hCommon
  let β := 1 - δ / 2
  have hβ₀ : 0 < β := by dsimp [β]; linarith
  have hβ : 1 - δ < β := by dsimp [β]; linarith
  have hβ₁ : β < 1 := by dsimp [β]; linarith
  choose L hL hFamily using fun k =>
    exists_envHomogeneousPolynomialLiftErrors (d := d) (lam := lam) hκ hκ₀ hα hδ hδ₁ hβ hβ₁ K₀ A
      hK₀ hA (k + 1)
  choose K hK hRegularity using fun k =>
    exists_envComponentPolynomialRegularityAt_of_lifts (d := d) (lam := lam) k hκ hκ₀ hα hδ hβ₀
      hβ₁ (hK₀ k) (hK₀ (k + 1)) (L k) (hL k)
  refine ⟨s, δ, θ, hs, hδ, hθ, K, hK, ?_⟩
  intro P₀ h hprob
  obtain ⟨X, hXm, hX₁, hXos, hAE⟩ := hInputs P₀ h hprob
  refine ⟨X, hXm, hX₁, hXos, ?_⟩
  filter_upwards [hAE] with a ha
  refine ⟨ha.1, fun hu => ?_⟩
  let C := uniqueInfiniteComponent hu
  obtain ⟨hDensity, hMeso, hLocal⟩ := ha.2 hu
  refine ⟨?_, fun k => ?_⟩
  · intro r hr
    have hr₀ := one_pos.trans_le ((hX₁ a).trans hr)
    have hcard := (mul_pos hκ₀ (pow_pos hr₀ d)).trans_le (hDensity.1 r hr)
    exact Finset.card_pos.1 (by exact_mod_cast hcard)
  · obtain ⟨H, hH⟩ := hFamily k a C (X a) (hX₁ a) hDensity hMeso hLocal
    exact hRegularity k a C H (X a) (hX₁ a) hDensity (hMeso k) (hMeso (k + 1)) hH

end Rigidity.Conductance
