import PercolationClusterHomogenization.Proofs.Regularity.HigherOrderRegularity
import PercolationClusterHomogenization.Proofs.Regularity.FullyOpenHigherRegularityInputs
import PercolationClusterHomogenization.Proofs.Regularity.LatticeMesoscopicContinuum
import LatticeProb.Prob.Percolation.LatticeUniqueClusterEvent

/-!
# Higher-order regularity for the strictly supercritical unit-bond laws
-/

namespace Rigidity.Proofs.Regularity

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.External

variable {d : ℕ}

/-- All three conclusions of Armstrong–Dario, Theorem 2, in every degree and for any fixed
strictly supercritical unit-bond law, above one random scale. -/
theorem higherOrderRegularity_unitBond_holds [NeZero d] (hd : 2 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < (p : ℝ)) :
    ∃ s δ θ : ℝ, 0 < s ∧ 0 < δ ∧ 0 < θ ∧
      ∃ K : ℕ → ℝ, (∀ k, 0 < K k) ∧
        ∃ X : Configuration d → ℝ, Measurable X ∧ (∀ ω, 1 ≤ X ω) ∧ IsOsBond d p X s θ ∧
          ∀ᵐ ω ∂latticeBondLaw d p, ω ∈ uniqueInfiniteComponentEvent d ∧
            ∀ h : HasUniqueInfiniteOpenComponent ω,
              let C := uniqueInfiniteComponent h
              (∀ r : ℝ, X ω ≤ r → (componentEuclideanBall C 0 r).Nonempty) ∧
              ∀ k, ComponentPolynomialRegularityAt C k (X ω) δ (K k) := by
  by_cases hp1 : (p : ℝ) < 1
  · exact higherOrderRegularity_holds hd hpc hp1
  · have hp : p = 1 := Subtype.ext (le_antisymm p.property.2 (le_of_not_gt hp1))
    subst p
    obtain ⟨X, κ₀, hX, hκ₀, hCard, hCube, K, hK, hDet⟩ :=
      exists_fullyOpenMesoscopicInputs (d := d)
    have hDensity : PolynomialSamplingDensity (latticeComponent d) X 1 κ₀ :=
      ⟨hCard, by simpa only [one_mul] using hCube⟩
    obtain ⟨s, θ, δ, hs, hθ, hδ, hδ₁, A, hA, Y, hYm, hY₁, hYos, hInputs⟩ :=
      exists_fullyOpenHigherRegularityInputs hd (by simpa using hpc) hX hκ₀ hDensity K hK hDet
    have hU : ∀ᵐ ω ∂latticeBondLaw d 1, ω ∈ uniqueInfiniteComponentEvent d := by
      rw [latticeBondLaw_one, ae_dirac_eq]
      simpa only [Filter.eventually_pure] using allOpen_mem_uniqueInfiniteComponentEvent d
    exact higherOrderRegularity_of_inputs hU
      ⟨s, θ, 1, δ, 1, κ₀, hs, hθ, one_pos, hδ, hδ₁, one_pos, hκ₀,
        K, A, hK, hA, Y, hYm, hY₁, hYos, hInputs⟩

end Rigidity.Proofs.Regularity
