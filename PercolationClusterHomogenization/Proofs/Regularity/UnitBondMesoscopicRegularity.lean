import PercolationClusterHomogenization.Proofs.Regularity.GeneralMesoscopicRegularity
import PercolationClusterHomogenization.Proofs.Regularity.LatticeMesoscopicContinuum
import PercolationClusterHomogenization.Proofs.Regularity.FullyOpenMesoscopicDirac

/-!
# Mesoscopic excess decay for the strictly supercritical unit-bond laws
-/

namespace Rigidity.Proofs.Regularity

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.External

variable {d : ℕ}

/-- Armstrong–Dario, Lemma 7.3, in every degree for any fixed strictly supercritical unit-bond
Bernoulli law. In the fully open case the minimal scale is deterministic. -/
theorem mesoscopicContinuumPolynomialDecay_unitBond_holds [NeZero d] (hd : 2 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < (p : ℝ)) :
    ∃ s α Θ : ℝ, 0 < s ∧ 0 < α ∧ 0 < Θ ∧
      ∃ X : Configuration d → ℝ, Measurable X ∧ (∀ ω, 1 ≤ X ω) ∧ IsOsBond d p X s Θ ∧
        ∃ K : ℕ → ℝ, (∀ k, 0 < K k) ∧
          ∀ᵐ ω ∂latticeBondLaw d p, ∀ h : HasUniqueInfiniteOpenComponent ω,
            let C := uniqueInfiniteComponent h
            ∀ (k : ℕ) (R : ℝ), 2 * X ω ≤ R → ∀ u : C → ℝ, IsHarmonicInBall C R u →
              let D (r : ℝ) := ⨅ w : clusterContinuumHarmonicPoly C k, clusterBallVolumeL2 C r (u - w)
              ∀ r : ℝ, X ω ≤ r → r ≤ R / 2 →
                D r ≤ K k * (r / R) ^ (k + 1) * D R +
                  K k * r ^ (-α) * (r / R) * clusterBallVolumeL2 C R u := by
  by_cases hp1 : (p : ℝ) < 1
  · exact mesoscopicContinuumPolynomialDecay_holds hd hpc hp1
  · have hp : p = 1 := Subtype.ext (le_antisymm p.property.2 (le_of_not_gt hp1))
    subst p
    obtain ⟨X, _, hX, _, _, _, K, hK, hDet⟩ := exists_fullyOpenMesoscopicInputs (d := d)
    obtain ⟨s, Θ, hs, hΘ, hXm, hX₁, hXos, _, hRegularity⟩ :=
      mesoscopicContinuumPolynomialDecay_one_of_lattice X hX K hK hDet
    exact ⟨s, 1, Θ, hs, one_pos, hΘ, fun _ => X, hXm, hX₁, hXos, K, hK, hRegularity⟩

end Rigidity.Proofs.Regularity
