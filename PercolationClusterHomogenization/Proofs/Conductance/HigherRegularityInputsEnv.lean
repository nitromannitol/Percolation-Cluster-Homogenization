import PercolationClusterHomogenization.Proofs.Conductance.DensityUniquenessLeOne
import PercolationClusterHomogenization.Proofs.Conductance.LocalBallPolynomialLiftsEnv
import PercolationClusterHomogenization.Proofs.Conductance.MesoscopicRegularityEnv

/-!
# Common inputs for higher-order regularity, with conductances

The weighted version of `Proofs/Regularity/HigherRegularityInputs.lean`: the three inputs of
`envHigherOrderRegularity_of_inputs` (the sampling density of the infinite component, the
mesoscopic polynomial decay at every degree, the local homogeneous polynomial lifts) hold above
one random scale, with constants that do not depend on the source law. The scale is the maximum
of `c` times the common scale of `exists_envGeneralMesoscopicInputs`, the scale of
`envMesoscopicContinuumPolynomialDecay_holds` and the scale of `exists_envLocalBallPolynomialLifts`,
with `c = (6 √d + 6)(3 √d + 3)`; the maximum is for the law of the environment, with the explicit
`O_s` scale of `IsOs.max_explicit`. The proof is the unit proof.
-/

namespace Rigidity.Conductance

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.External
  Rigidity.Proofs.S2 Rigidity.Proofs.Regularity

variable {d : ℕ}

/-- **The three common inputs of Theorem 2 with conductances.** The conclusion is the hypothesis
`hCommon` of `envHigherOrderRegularity_of_inputs`. -/
theorem exists_envHigherRegularityInputs [NeZero d] (hd : 2 ≤ d) (lam : Set.Ioc (0 : ℝ) 1)
    {prob : unitInterval} (hpc : criticalProbability d < (prob : ℝ)) (hp1 : (prob : ℝ) ≤ 1) :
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
                  ∀ k, EnvLocalHomogeneousPolynomialLiftsAt a C k (X a) (A k) δ := by
  obtain ⟨sD, θD, _, _, _, _, _, _, κ, hsD, hθD, _, _, _, _, _, _, _, hκ, _, hInputs⟩ :=
    exists_envGeneralMesoscopicInputs hd lam hpc hp1
  obtain ⟨sM, α, ΘM, hsM, hα, hΘM, KM, hKM, hMeso⟩ :=
    envMesoscopicContinuumPolynomialDecay_holds hd lam hpc hp1
  let ca : ℝ := 6 * Real.sqrt d + 6
  let cb : ℝ := 3 * Real.sqrt d + 3
  have hca : 1 ≤ ca := by dsimp [ca]; linarith [Real.sqrt_nonneg (d : ℝ)]
  have hcb : 1 ≤ cb := by dsimp [cb]; linarith [Real.sqrt_nonneg (d : ℝ)]
  let c := ca * cb
  have hc : 1 ≤ c := one_le_mul_of_one_le_of_one_le hca hcb
  have hc₀ := zero_lt_one.trans_le hc
  let κ₀ := κ * (2 / ca) ^ d
  have hκ₀ : 0 < κ₀ := by dsimp [κ₀]; positivity
  obtain ⟨sL, δ, ΘL, hsL, hδ, hδ₁, hΘL, A, hA, hLifts⟩ :=
    exists_envLocalBallPolynomialLifts hd lam hpc hκ₀
  have hθ₁ : 0 < isOsMaxScale sD sM (c * θD) ΘM := isOsMaxScale_pos (mul_pos hc₀ hθD)
  refine ⟨min (min sD sM) sL, isOsMaxScale (min sD sM) sL (isOsMaxScale sD sM (c * θD) ΘM) ΘL,
    α, δ, κ, κ₀, lt_min (lt_min hsD hsM) hsL, isOsMaxScale_pos hθ₁, hα, hδ, hδ₁, hκ, hκ₀,
    KM, A, hKM, hA, ?_⟩
  intro P₀ h hp
  obtain ⟨D, hDm, hD₁, hDos, hDae⟩ := hInputs P₀ h hp
  obtain ⟨M, hMm, hM₁, hMos, hMae⟩ := hMeso P₀ h hp
  obtain ⟨L, hLm, hL₁, hLos, hLae⟩ := hLifts P₀ h hp
  have hU : ∀ᵐ ω ∂latticeBondLaw d (openProbability P₀), ω ∈ uniqueInfiniteComponentEvent d := by
    apply (ae_iff_measure_eq (measurableSet_uniqueInfiniteComponentEvent d).nullMeasurableSet).2
    rw [measure_univ, hp]
    exact supercritical_bond_uniqueness_le_one d hd prob hpc hp1
  have hDm' : Measurable fun ea : Environment d lam => c * D ea := hDm.const_mul c
  have hDos' := IsOs.const_mul hc₀ hDos
  have hT := IsOs.max_explicit hsD hsM (mul_pos hc₀ hθD) hΘM hDm' hMm hDos' hMos
  have hTm : Measurable fun ea : Environment d lam => max (c * D ea) (M ea) := hDm'.max hMm
  have hX := IsOs.max_explicit (lt_min hsD hsM) hsL hθ₁ hΘL hTm hLm hT hLos
  refine ⟨fun ea => max (max (c * D ea) (M ea)) (L ea), hTm.max hLm, fun ea => ?_, hX, ?_⟩
  · exact (hD₁ ea).trans ((le_mul_of_one_le_left (zero_le_one.trans (hD₁ ea)) hc).trans
      ((le_max_left _ _).trans (le_max_left _ _)))
  filter_upwards [hDae, hMae, hLae, ae_openEdges h.carried hU] with ea hDa hMa hLa hUa
  refine ⟨hUa, fun hu => ?_⟩
  dsimp only
  let C := uniqueInfiniteComponent hu
  obtain ⟨-, hI⟩ := hDa
  obtain ⟨-, -, -, hCube⟩ := hI hu
  have hDX : D ea ≤ max (max (c * D ea) (M ea)) (L ea) :=
    (le_mul_of_one_le_left (zero_le_one.trans (hD₁ ea)) hc).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  have hMX : M ea ≤ max (max (c * D ea) (M ea)) (L ea) :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hLX : L ea ≤ max (max (c * D ea) (M ea)) (L ea) := le_max_right _ _
  have hCard (r : ℝ) (hr : max (max (c * D ea) (M ea)) (L ea) ≤ r) :
      κ₀ * r ^ d ≤ (componentEuclideanBall C 0 r).card := by
    have hLimit : ca * max (max (D ea) cb) 1 ≤ c * D ea := by
      rw [max_eq_left ((hD₁ ea).trans (le_max_left (D ea) cb))]
      change ca * max (D ea) cb ≤ (ca * cb) * D ea
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (max_le (le_mul_of_one_le_left (zero_le_one.trans (hD₁ ea)) hcb)
          (le_mul_of_one_le_right (zero_le_one.trans hcb) (hD₁ ea))) (zero_le_one.trans hca)
    exact card_ball_ge_of_clusterCubeDensity_pow C hκ.le
      (clusterCubeDensity_of_quadratic_locality C 0 hCube)
      (hLimit.trans (((le_max_left _ _).trans (le_max_left _ _)).trans hr))
  refine ⟨⟨hCard, fun m j hm => hCube m j (hDX.trans hm)⟩, fun k => ?_, ?_⟩
  · intro R hR u hu'
    dsimp only
    intro r hr hrr
    exact hMa hu k R (by linarith) u hu' r (hMX.trans hr) hrr
  · exact hLa hu _ hLX hCard

end Rigidity.Conductance
