import PercolationClusterHomogenization.Proofs.Regularity.ComponentPolynomialRegularity
import PercolationClusterHomogenization.Proofs.Regularity.HigherRegularityInputs
import PercolationClusterHomogenization.Proofs.Regularity.HomogeneousLiftInduction
import PercolationClusterHomogenization.Proofs.Percolation.SupercriticalUniqueness

/-!
# Polynomial approximation on the infinite component
-/

namespace Rigidity.Proofs.Regularity

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.External

variable {d : ℕ}

/-- The three common inputs imply all parts of higher-order regularity. -/
theorem higherOrderRegularity_of_inputs [NeZero d] {p : unitInterval}
    (hU : ∀ᵐ ω ∂latticeBondLaw d p, ω ∈ uniqueInfiniteComponentEvent d)
    (hCommon :
      ∃ s θ α δ κ κ₀ : ℝ, 0 < s ∧ 0 < θ ∧ 0 < α ∧ 0 < δ ∧ δ < 1 ∧ 0 < κ ∧ 0 < κ₀ ∧
        ∃ K A : ℕ → ℝ, (∀ k, 0 < K k) ∧ (∀ k, 0 < A k) ∧
          ∃ X : Configuration d → ℝ, Measurable X ∧ (∀ ω, 1 ≤ X ω) ∧ IsOsBond d p X s θ ∧
            ∀ᵐ ω ∂latticeBondLaw d p, ∀ h : HasUniqueInfiniteOpenComponent ω,
              let C := uniqueInfiniteComponent h
              PolynomialSamplingDensity C (X ω) κ κ₀ ∧
                (∀ k, MesoscopicContinuumPolynomialDecayAt C k (X ω) (K k) α) ∧
                ∀ k, LocalHomogeneousPolynomialLiftsAt C k (X ω) (A k) δ) :
    ∃ s δ θ : ℝ, 0 < s ∧ 0 < δ ∧ 0 < θ ∧
      ∃ K : ℕ → ℝ, (∀ k, 0 < K k) ∧
        ∃ X : Configuration d → ℝ, Measurable X ∧ (∀ ω, 1 ≤ X ω) ∧ IsOsBond d p X s θ ∧
          ∀ᵐ ω ∂latticeBondLaw d p, ω ∈ uniqueInfiniteComponentEvent d ∧
            ∀ h : HasUniqueInfiniteOpenComponent ω,
              let C := uniqueInfiniteComponent h
              (∀ r : ℝ, X ω ≤ r → (componentEuclideanBall C 0 r).Nonempty) ∧
              ∀ k, ComponentPolynomialRegularityAt C k (X ω) δ (K k) := by
  obtain ⟨s, θ, α, δ, κ, κ₀, hs, hθ, hα, hδ, hδ₁, hκ, hκ₀, K₀, A, hK₀, hA,
    X, hXm, hX₁, hXos, hInputs⟩ := hCommon
  let β := 1 - δ / 2
  have hβ₀ : 0 < β := by dsimp [β]; linarith
  have hβ : 1 - δ < β := by dsimp [β]; linarith
  have hβ₁ : β < 1 := by dsimp [β]; linarith
  choose L hL hFamily using fun k =>
    exists_homogeneousPolynomialLiftErrors (d := d) hκ hκ₀ hα hδ hδ₁ hβ hβ₁ K₀ A hK₀ hA (k + 1)
  choose K hK hRegularity using fun k =>
    exists_componentPolynomialRegularityAt_of_lifts (d := d) k hκ hκ₀ hα hδ hβ₀ hβ₁
      (hK₀ k) (hK₀ (k + 1)) (L k) (hL k)
  refine ⟨s, δ, θ, hs, hδ, hθ, K, hK, X, hXm, hX₁, hXos, ?_⟩
  filter_upwards [hInputs, hU] with ω hI hUω
  refine ⟨hUω, fun h => ?_⟩
  let C := uniqueInfiniteComponent h
  obtain ⟨hDensity, hMeso, hLocal⟩ := hI h
  refine ⟨?_, fun k => ?_⟩
  · intro r hr
    have hr₀ := one_pos.trans_le ((hX₁ ω).trans hr)
    have hcard := (mul_pos hκ₀ (pow_pos hr₀ d)).trans_le (hDensity.1 r hr)
    exact Finset.card_pos.1 (by exact_mod_cast hcard)
  · obtain ⟨H, hH⟩ := hFamily k C (X ω) (hX₁ ω) hDensity hMeso hLocal
    exact hRegularity k C H (X ω) (hX₁ ω) hDensity (hMeso k) (hMeso (k + 1)) hH

/-- Armstrong–Dario, Theorem 2, for one fixed strictly supercritical unit-bond law with
parameter below one. The three conclusions hold in every degree above the same random
scale, using the counting-normalized norm on nonempty origin balls. -/
theorem higherOrderRegularity_holds [NeZero d] (hd : 2 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ s δ θ : ℝ, 0 < s ∧ 0 < δ ∧ 0 < θ ∧
      ∃ K : ℕ → ℝ, (∀ k, 0 < K k) ∧
        ∃ X : Configuration d → ℝ, Measurable X ∧ (∀ ω, 1 ≤ X ω) ∧ IsOsBond d p X s θ ∧
          ∀ᵐ ω ∂latticeBondLaw d p, ω ∈ uniqueInfiniteComponentEvent d ∧
            ∀ h : HasUniqueInfiniteOpenComponent ω,
              let C := uniqueInfiniteComponent h
              (∀ r : ℝ, X ω ≤ r → (componentEuclideanBall C 0 r).Nonempty) ∧
              ∀ k, ComponentPolynomialRegularityAt C k (X ω) δ (K k) := by
  have hU : ∀ᵐ ω ∂latticeBondLaw d p, ω ∈ uniqueInfiniteComponentEvent d := by
    apply (ae_iff_measure_eq (measurableSet_uniqueInfiniteComponentEvent d).nullMeasurableSet).2
    rw [measure_univ]
    exact Rigidity.Percolation.supercritical_bond_uniqueness.2 d hd p hpc hp1
  exact higherOrderRegularity_of_inputs hU (exists_higherRegularityInputs hd hpc hp1)

end Rigidity.Proofs.Regularity
