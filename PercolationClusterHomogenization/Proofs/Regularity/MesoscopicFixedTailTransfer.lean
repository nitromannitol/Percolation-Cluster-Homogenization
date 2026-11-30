import PercolationClusterHomogenization.Proofs.Regularity.GeneralMesoscopicInputsHalfPower
import PercolationClusterHomogenization.Proofs.Regularity.UnitBondMesoscopicRegularity

/-!
# Mesoscopic decay from fixed-tail half-power approximation

A supplied half-power approximation transfers to continuum polynomial decay while retaining
its stretched-exponential exponent. The fully open case has a deterministic scale.
-/

namespace Rigidity.Proofs.Regularity

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
  Rigidity.Proofs.S2

variable {d : ℕ} {ω : Configuration d}

/-- The half-power approximation is the power approximation at exponent `1/2`. -/
theorem CubeHarmonicApproximationAtHalfPower.power_half [NeZero d] {C : OpenComponent ω}
    {A α K X : ℝ} (h : CubeHarmonicApproximationAtHalfPower C A α K X) :
    CubeHarmonicApproximationAtPower C A α K X (1 / 2) := by
  simpa only [CubeHarmonicApproximationAtPower, CubeHarmonicApproximationAtHalfPower,
    Real.sqrt_eq_rpow] using h

/-- A fixed-tail half-power approximation gives all-degree mesoscopic decay for unit-bond laws. -/
theorem mesoscopicContinuumPolynomialDecay_unitBond_of_halfPower_fixedExponent [NeZero d]
    (hd : 2 ≤ d) {p : unitInterval} (hpc : criticalProbability d < (p : ℝ))
    {s : ℝ} (hs : 0 < s)
    (hsden : (p : ℝ) < 1 → s ≤ densityScaleExponent d)
    (hsM₁ : (p : ℝ) < 1 → s ≤ min ((1 : ℝ) / (2 * (2 * d + ⌈(1 : ℝ)⌉₊ + 1) : ℕ))
      ((d : ℝ) / (d + ⌈(1 : ℝ)⌉₊)))
    (hsM₂ : (p : ℝ) < 1 → s ≤ min ((1 : ℝ) / (2 * (2 * d + ⌈(d : ℝ)⌉₊ + 1) : ℕ))
      ((d : ℝ) / (d + ⌈(d : ℝ)⌉₊)))
    (hHA : (p : ℝ) < 1 → ∃ θ A α K : ℝ, 0 < θ ∧ 2 ≤ A ∧ 0 < α ∧ 0 ≤ K ∧
      ∃ X : Configuration d → ℝ, Measurable X ∧ (∀ ω, 1 ≤ X ω) ∧ IsOsBond d p X s θ ∧
        ∀ᵐ ω ∂latticeBondLaw d p, ∀ h : HasUniqueInfiniteOpenComponent ω,
          CubeHarmonicApproximationAtHalfPower (uniqueInfiniteComponent h) A α K (X ω)) :
    ∃ α Θ : ℝ, 0 < α ∧ 0 < Θ ∧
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
  · obtain ⟨Θ, A, α, K, K₀, K₁, K₂, κ, hΘ, hA, hα, hαhalf, hK, hK₀, hK₁, hK₂,
      hκ, -, X, hXm, hX₁, hXos, hInputs⟩ :=
      exists_generalMesoscopicInputs_halfPower_fixedExponent hd hpc hp1 hs (hsden hp1)
        (hsM₁ hp1) (hsM₂ hp1) (hHA hp1)
    have hα₁ : α ≤ 1 := hαhalf.trans (by norm_num)
    obtain ⟨Θ', hΘ', h⟩ := mesoscopicContinuumPolynomialDecay_of_power_inputs
      (β := 1 / 2) hΘ hA hα hα₁ hαhalf hK hK₀ hK₁ hK₂ hκ X hXm hX₁ hXos (by
        filter_upwards [hInputs] with ω hI
        refine ⟨hI.1, fun h => ?_⟩
        obtain ⟨hApprox, hZero, hpart, hcube⟩ := hI.2 h
        exact ⟨hApprox.power_half, hZero, hpart, hcube⟩)
    exact ⟨α, Θ', hα, hΘ', h⟩
  · have hp : p = 1 := Subtype.ext (le_antisymm p.property.2 (le_of_not_gt hp1))
    subst p
    obtain ⟨X, _, hX, _, _, _, K, hK, hDet⟩ := exists_fullyOpenMesoscopicInputs (d := d)
    obtain ⟨_, _, _, _, hXm, hX₁, _, _, hRegularity⟩ :=
      mesoscopicContinuumPolynomialDecay_one_of_lattice X hX K hK hDet
    have hX0 : 0 < X := zero_lt_one.trans_le hX
    exact ⟨1, X * 3 ^ (1 / s), one_pos, by positivity, fun _ => X, hXm, hX₁,
      isOsBond_const (d := d) (p := 1) hX0 hs, K, hK, hRegularity⟩

end Rigidity.Proofs.Regularity
