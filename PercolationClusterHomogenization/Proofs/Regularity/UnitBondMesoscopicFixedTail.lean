import PercolationClusterHomogenization.Proofs.Regularity.SmoothedHarmonicApproximationAS
import PercolationClusterHomogenization.Proofs.Regularity.SmoothedCubeHarmonicDist
import PercolationClusterHomogenization.Proofs.Regularity.MesoscopicFixedTailTransfer
import PercolationClusterHomogenization.Proofs.Percolation.SupercriticalUniqueness

/-!
# The dimension-dependent scale exponent in Lemma 7.3
-/

namespace Rigidity.Proofs.Regularity

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.External Rigidity.Proofs.S2

variable {d : ℕ}

private noncomputable def partitionMomentTail (d τ : ℕ) : ℝ :=
  min ((1 : ℝ) / (2 * (2 * d + τ + 1) : ℕ)) ((d : ℝ) / (d + (τ : ℝ)))

/-- The scale exponent for mesoscopic regularity, depending only on the dimension. -/
noncomputable def mesoscopicTailExponent (d : ℕ) : ℝ :=
  min (smoothingInputExponent d) (min (partitionMomentTail d 1) (partitionMomentTail d d))

/-- **Armstrong–Dario, Lemma 7.3**, in every degree for strictly supercritical
unit-bond Bernoulli percolation, with a stretched-exponential exponent chosen
using only the dimension. -/
theorem mesoscopicContinuumPolynomialDecay_unitBond_with_dimension_exponent [NeZero d] (hd : 2 ≤ d) :
    ∃ s : ℝ, 0 < s ∧ ∀ p : unitInterval, criticalProbability d < (p : ℝ) →
      ∃ α Θ : ℝ, 0 < α ∧ 0 < Θ ∧
        ∃ X : Configuration d → ℝ, Measurable X ∧ (∀ ω, 1 ≤ X ω) ∧ IsOsBond d p X s Θ ∧
          ∃ K : ℕ → ℝ, (∀ k, 0 < K k) ∧
            ∀ᵐ ω ∂latticeBondLaw d p, ω ∈ uniqueInfiniteComponentEvent d ∧
              ∀ h : HasUniqueInfiniteOpenComponent ω,
                let C := uniqueInfiniteComponent h
                ∀ (k : ℕ) (R : ℝ), 2 * X ω ≤ R → ∀ u : C → ℝ, IsHarmonicInBall C R u →
                  let D (r : ℝ) := ⨅ w : clusterContinuumHarmonicPoly C k, clusterBallVolumeL2 C r (u - w)
                  ∀ r : ℝ, X ω ≤ r → r ≤ R / 2 →
                    D r ≤ K k * (r / R) ^ (k + 1) * D R +
                      K k * r ^ (-α) * (r / R) * clusterBallVolumeL2 C R u := by
  let s := mesoscopicTailExponent d
  have hdR : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hmoment (a : ℕ) : 0 < partitionMomentTail d a := by
    unfold partitionMomentTail
    exact lt_min (by positivity) (by positivity)
  have hs : 0 < s := lt_min (smoothingInputExponent_pos hd) (lt_min (hmoment 1) (hmoment d))
  have hsS : s ≤ smoothingInputExponent d := min_le_left _ _
  have hsD : s ≤ densityScaleExponent d :=
    hsS.trans (show smoothingInputExponent d ≤ densityScaleExponent d from min_le_right _ _)
  have hs₁ : s ≤ partitionMomentTail d 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hs₂ : s ≤ partitionMomentTail d d := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨s, hs, fun p hpc => ?_⟩
  obtain ⟨α, Θ, hα, hΘ, X, hXm, hX₁, hXos, K, hK, hDecay⟩ :=
    mesoscopicContinuumPolynomialDecay_unitBond_of_halfPower_fixedExponent hd hpc hs
      (fun _ => hsD)
      (by intro _; simpa only [partitionMomentTail, Nat.ceil_one, Nat.cast_one] using hs₁)
      (by intro _; simpa only [partitionMomentTail, Nat.ceil_natCast] using hs₂)
      (by
        intro hp1
        obtain ⟨Θ₀, A, α₀, K₀, hΘ₀, hA, hα₀, hK₀, Y, hYm, hY₁, hYos, hApp⟩ :=
          exists_cubeHarmonicApproximation_half_power_of_smoothed_comparison hd hpc hp1
            (fun hσ hδ hE hCM hKreg hB hκ hP =>
              exists_cubeHarmonicDist_le_of_smoothed_comparison hd hσ hδ hE hCM hKreg hB hκ hP)
        exact ⟨Θ₀ * 6 ^ (1 / s), A, α₀, K₀, by positivity, hA, hα₀, hK₀, Y, hYm, hY₁,
          IsOsBond.mono_exponent hs hsS hYm hYos, hApp⟩)
  have hUnique : ∀ᵐ ω ∂latticeBondLaw d p, ω ∈ uniqueInfiniteComponentEvent d :=
    (mem_ae_iff_prob_eq_one (measurableSet_uniqueInfiniteComponentEvent d)).2
      (Rigidity.Percolation.uniqueInfiniteComponentEvent_eq_one_of_criticalProbability_lt d p hpc)
  refine ⟨α, Θ, hα, hΘ, X, hXm, hX₁, hXos, K, hK, ?_⟩
  filter_upwards [hUnique, hDecay] with ω hω h using ⟨hω, h⟩

end Rigidity.Proofs.Regularity
