import PercolationClusterHomogenization.Proofs.Regularity.HigherRegularityInputsAt
import PercolationClusterHomogenization.Proofs.Regularity.LocalBallPolynomialLifts

/-!
# Common inputs for higher-order regularity
-/

namespace Rigidity.Proofs.Regularity

open MeasureTheory LatticeProb LatticeProb.Percolation MvPolynomial Rigidity.External

variable {d : ℕ}

/-- Sampling density, mesoscopic decay, and the local Dirichlet lifts hold above one
stretched-exponentially integrable random scale in every degree. -/
theorem exists_higherRegularityInputs [NeZero d] (hd : 2 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ s θ α δ κ κ₀ : ℝ, 0 < s ∧ 0 < θ ∧ 0 < α ∧ 0 < δ ∧ δ < 1 ∧ 0 < κ ∧ 0 < κ₀ ∧
      ∃ K A : ℕ → ℝ, (∀ k, 0 < K k) ∧ (∀ k, 0 < A k) ∧
        ∃ X : Configuration d → ℝ, Measurable X ∧ (∀ ω, 1 ≤ X ω) ∧ IsOsBond d p X s θ ∧
          ∀ᵐ ω ∂latticeBondLaw d p, ∀ h : HasUniqueInfiniteOpenComponent ω,
            let C := uniqueInfiniteComponent h
            PolynomialSamplingDensity C (X ω) κ κ₀ ∧
              (∀ k, MesoscopicContinuumPolynomialDecayAt C k (X ω) (K k) α) ∧
              ∀ k, LocalHomogeneousPolynomialLiftsAt C k (X ω) (A k) δ := by
  obtain ⟨sD, θD, _, _, _, _, _, _, κ, hsD, hθD, _, _, _, _, _, _, _, hκ, _,
    D, hDm, hD₁, hDos, hDensity⟩ := exists_generalMesoscopicInputs hd hpc hp1
  obtain ⟨sM, α, θM, hsM, hα, hθM, M, hMm, _, hMos, K, hK, hMeso⟩ :=
    mesoscopicContinuumPolynomialDecay_holds hd hpc hp1
  obtain ⟨J, hJ, sL, δ, θL, hsL, hδ, hδ₁, hθL, L, hLm, _, hLos, B, hB, hLifts⟩ :=
    exists_cube_harmonic_lifts hd hpc
  let a : ℝ := 6 * Real.sqrt d + 6
  let b : ℝ := 3 * Real.sqrt d + 3
  let c := a * b
  have ha : 1 ≤ a := by dsimp [a]; linarith [Real.sqrt_nonneg (d : ℝ)]
  have hb : 1 ≤ b := by dsimp [b]; linarith [Real.sqrt_nonneg (d : ℝ)]
  have hc : 1 ≤ c := one_le_mul_of_one_le_of_one_le ha hb
  have hc₀ := one_pos.trans_le hc
  let κ₀ := κ * (2 / a) ^ d
  have hκ₀ : 0 < κ₀ := by dsimp [κ₀]; positivity
  obtain ⟨A, hA, hBall⟩ := exists_localBallPolynomialLifts_of_cubeLifts (d := d)
    (δ := δ) hJ hκ₀ B hB
  obtain ⟨θ₁, hθ₁, hMax₁⟩ := Rigidity.Dirichlet.IsOsBond.exists_max hsD hsM
    (mul_pos hc₀ hθD) hθM (hDm.const_mul c) hMm (Rigidity.Proofs.S2.IsOsBond.const_mul hc₀ hDos) hMos
  obtain ⟨θ, hθ, hMax⟩ := Rigidity.Dirichlet.IsOsBond.exists_max (lt_min hsD hsM) hsL hθ₁ hθL
    ((hDm.const_mul c).max hMm) hLm hMax₁ hLos
  let X (ω : Configuration d) := max (max (c * D ω) (M ω)) (L ω)
  have hDX (ω : Configuration d) : D ω ≤ X ω :=
    (le_mul_of_one_le_left (zero_le_one.trans (hD₁ ω)) hc).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  have hX₁ (ω : Configuration d) := (hD₁ ω).trans (hDX ω)
  refine ⟨_, θ, α, δ, κ, κ₀, lt_min (lt_min hsD hsM) hsL, hθ, hα, hδ, hδ₁, hκ, hκ₀,
    K, A, hK, hA, X, ((hDm.const_mul c).max hMm).max hLm, hX₁, hMax, ?_⟩
  filter_upwards [hDensity, hMeso, hLifts] with ω hDensityω hMesoω hLiftsω
  intro h
  let C := uniqueInfiniteComponent h
  obtain ⟨_, _, _, hCube⟩ := hDensityω.2 h
  have hCard (r : ℝ) (hr : X ω ≤ r) : κ₀ * r ^ d ≤ (componentEuclideanBall C 0 r).card := by
    have hLimit : a * max (max (D ω) b) 1 ≤ c * D ω := by
      rw [max_eq_left ((hD₁ ω).trans (le_max_left (D ω) b))]
      change a * max (D ω) b ≤ (a * b) * D ω
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (max_le (le_mul_of_one_le_left (zero_le_one.trans (hD₁ ω)) hb)
          (le_mul_of_one_le_right (zero_le_one.trans hb) (hD₁ ω))) (zero_le_one.trans ha)
    exact card_ball_ge_of_clusterCubeDensity_pow C hκ.le
      (clusterCubeDensity_of_quadratic_locality C 0 hCube)
      (hLimit.trans (((le_max_left _ _).trans (le_max_left _ _)).trans hr))
  refine ⟨⟨hCard, fun m j hm => hCube m j ((hDX ω).trans hm)⟩, ?_, ?_⟩
  · intro k R hR u hu
    dsimp only
    intro r hr hrr
    have hMX : M ω ≤ X ω := (le_max_right _ _).trans (le_max_left _ _)
    exact hMesoω h k R (by linarith) u hu r (hMX.trans hr) hrr
  · have hd₀ : 0 < d := by omega
    exact hBall C hd₀ (uniqueInfiniteComponent_infinite h) (X ω) (hX₁ ω) hCard
      (fun n hn hnX => hLiftsω n hn ((le_max_right _ _).trans hnX))

end Rigidity.Proofs.Regularity
