import PercolationClusterHomogenization.Proofs.Regularity.GeneralMesoscopicInputs
import PercolationClusterHomogenization.Proofs.Regularity.MesoscopicContinuum
import PercolationClusterHomogenization.Proofs.Regularity.QuadraticCubeBallDensity
import PercolationClusterHomogenization.Proofs.Regularity.ExcessDecayComparison
import PercolationClusterHomogenization.Proofs.Regularity.ContinuumBallExcess

/-!
# Mesoscopic excess decay for all degrees

One minimal scale controls the cluster excess over the continuum harmonic polynomials in
every degree for a fixed strictly supercritical Bernoulli law with `p < 1`.
-/

namespace Rigidity.Proofs.Regularity

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External Rigidity.Proofs.S2

variable {d : ℕ}

/-- A common approximation and density scale yields mesoscopic excess decay
with the same scale exponent. -/
theorem mesoscopicContinuumPolynomialDecay_of_power_inputs [NeZero d] {p : unitInterval}
    {s Θ A α K K₀ K₁ K₂ κ β : ℝ} (hΘ : 0 < Θ) (hA : 2 ≤ A)
    (hα : 0 < α) (hα₁ : α ≤ 1) (hαβ : α ≤ β)
    (hK : 0 ≤ K) (hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hκ : 0 < κ)
    (X : Configuration d → ℝ) (hXm : Measurable X) (hX₁ : ∀ ω, 1 ≤ X ω)
    (hXos : IsOsBond d p X s Θ)
    (hInputs : ∀ᵐ ω ∂latticeBondLaw d p, PartitionEvent ω ∧
          ∀ h : HasUniqueInfiniteOpenComponent ω,
            CubeHarmonicApproximationAtPower (uniqueInfiniteComponent h) A α K (X ω) β ∧
            (∀ R : ℝ, 2 * X ω ≤ R → ∀ u : uniqueInfiniteComponent h → ℝ,
              IsHarmonicInBall (uniqueInfiniteComponent h) R u →
              ∀ r : ℝ, X ω ≤ r → r ≤ R / 2 →
                (⨅ a : ℝ, clusterBallVolumeL2 (uniqueInfiniteComponent h) r (u - fun _ => a)) ≤
                  K₀ * (r / R) *
                    (⨅ a : ℝ, clusterBallVolumeL2 (uniqueInfiniteComponent h) R (u - fun _ => a))) ∧
            (∀ R : ℝ, X ω ≤ R →
              (∀ y : Vertex d,
                dist (latticeEuclideanEmbedding y) (latticeEuclideanEmbedding (0 : Vertex d)) < R →
                  (3 : ℝ) ^ (partitionCube ω y).scale ≤ 9 * Real.sqrt R) ∧
              Real.sqrt d * (9 * Real.sqrt R) ≤ R / 4 ∧
              (∑ y ∈ latticeBallPointsD 0 R, (3 : ℝ) ^ (partitionCube ω y).scale ≤ K₁ * R ^ d) ∧
              ∑ y ∈ latticeBallPointsD 0 R, ((3 : ℝ) ^ (partitionCube ω y).scale) ^ d ≤ K₂ * R ^ d) ∧
            (∀ (m : ℕ) (j : Vertex d), X ω ≤ 3 ^ m →
              (∀ y ∈ triadicCube d m j, dist (latticeEuclideanEmbedding y)
                (latticeEuclideanEmbedding (0 : Vertex d)) < ((3 : ℝ) ^ m) ^ 2) →
              κ * (3 : ℝ) ^ (d * m) ≤
                (clusterCubePoints (uniqueInfiniteComponent h) 0 (((3 : ℝ) ^ m) ^ 2) m j).card)) :
    ∃ Θ : ℝ, 0 < Θ ∧
      ∃ Y : Configuration d → ℝ, Measurable Y ∧ (∀ ω, 1 ≤ Y ω) ∧ IsOsBond d p Y s Θ ∧
        ∃ K : ℕ → ℝ, (∀ k, 0 < K k) ∧
          ∀ᵐ ω ∂latticeBondLaw d p, ∀ h : HasUniqueInfiniteOpenComponent ω,
            let C := uniqueInfiniteComponent h
            ∀ (k : ℕ) (R : ℝ), 2 * Y ω ≤ R → ∀ u : C → ℝ, IsHarmonicInBall C R u →
              let D (r : ℝ) := ⨅ w : clusterContinuumHarmonicPoly C k, clusterBallVolumeL2 C r (u - w)
              ∀ r : ℝ, Y ω ≤ r → r ≤ R / 2 →
                D r ≤ K k * (r / R) ^ (k + 1) * D R +
                  K k * r ^ (-α) * (r / R) * clusterBallVolumeL2 C R u := by
  let a : ℝ := 6 * Real.sqrt d + 6
  let L : ℝ := 3 * Real.sqrt d + 3
  have ha : 1 ≤ a := by dsimp [a]; linarith [Real.sqrt_nonneg (d : ℝ)]
  have hL : 1 ≤ L := by dsimp [L]; linarith [Real.sqrt_nonneg (d : ℝ)]
  let c := a * L
  have hc : 1 ≤ c := one_le_mul_of_one_le_of_one_le ha hL
  have hc₀ := zero_lt_one.trans_le hc
  let Y (ω : Configuration d) := c * X ω
  have hXY (ω : Configuration d) : X ω ≤ Y ω :=
    le_mul_of_one_le_left (zero_le_one.trans (hX₁ ω)) hc
  have hY₁ (ω : Configuration d) : 1 ≤ Y ω := (hX₁ ω).trans (hXY ω)
  let κ₀ := κ * (2 / a) ^ d
  have hκ₀ : 0 < κ₀ := by dsimp [κ₀]; positivity
  choose B D hB hD hdecay using fun k => exists_mesoscopicContinuumPolynomialDecay_of_power (d := d) k
    hA hα hα₁ hαβ hK hK₀ hK₁ hK₂ hκ hκ₀
  let γ : ℝ := (d : ℝ) / 2
  have hγ : 0 ≤ γ := by dsimp [γ]; positivity
  let D' (k : ℕ) := (2 * B k) ^ γ * (2 * B k) ^ (k + 1) * max (D k) 1
  have hD' (k : ℕ) : 0 < D' k := by
    have hB₀ := zero_lt_one.trans_le (hB k)
    dsimp [D']
    positivity
  refine ⟨c * Θ, mul_pos hc₀ hΘ, Y, hXm.const_mul c, hY₁,
    IsOsBond.const_mul hc₀ hXos, D', hD', ?_⟩
  filter_upwards [hInputs] with ω hI
  intro h
  dsimp only
  intro k R hR u hu r hr hrR
  let C := uniqueInfiniteComponent h
  obtain ⟨hP, hI⟩ := hI
  obtain ⟨hApp, hZero, hPart, hCube⟩ := hI h
  have hCard (t : ℝ) (ht : Y ω ≤ t) :
      κ₀ * t ^ d ≤ (componentEuclideanBall C 0 t).card := by
    have hLimit : a * max (max (X ω) L) 1 ≤ Y ω := by
      rw [max_eq_left ((hX₁ ω).trans (le_max_left (X ω) L))]
      change a * max (X ω) L ≤ (a * L) * X ω
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans ha)
      exact max_le (le_mul_of_one_le_left (zero_le_one.trans (hX₁ ω)) hL)
        (le_mul_of_one_le_right (zero_le_one.trans hL) (hX₁ ω))
    exact card_ball_ge_of_clusterCubeDensity_pow C hκ.le
      (clusterCubeDensity_of_quadratic_locality C 0 hCube) (hLimit.trans ht)
  have hApp' : CubeHarmonicApproximationAtPower C A α K (Y ω) β := by
    intro T hT v hv
    have hTX : A * X ω ≤ T :=
      (mul_le_mul_of_nonneg_left (hXY ω) (by linarith : 0 ≤ A)).trans hT
    obtain ⟨happ, hclose, hosc⟩ := hApp T hTX v hv
    exact ⟨happ.mono_scale (hXY ω), fun t ht htT => hclose t ((hXY ω).trans ht) htT,
      fun t ht htT b => hosc t ((hXY ω).trans ht) htT b⟩
  obtain ⟨hsize, hside, hm₁, hm₂⟩ := hPart R (by linarith [hY₁ ω, hXY ω])
  let E (t : ℝ) := ⨅ w : clusterContinuumHarmonicPoly C k, clusterBallVolumeL2 C t (u - w)
  have hE (t : ℝ) : 0 ≤ E t := le_ciInf fun _ => Real.sqrt_nonneg _
  have hEmono {v t : ℝ} (hv : 0 < v) (hvt : v ≤ t) : E v ≤ (t / v) ^ γ * E t := by
    have he := iInf_clusterBallVolumeL2_le_of_leD C hv hvt u
      (fun w : clusterContinuumHarmonicPoly C k => w.val)
    rw [zero_add, ← rpow_half_eq_sqrt (div_nonneg (hv.le.trans hvt) hv.le)] at he
    exact he
  have hZero' := hZero R (by linarith [hXY ω]) u hu
  have hS : 0 ≤ 9 * Real.sqrt R := by positivity
  have hmain := hdecay k hP h u (hY₁ ω) hu hApp'
    (fun t ht htR => hZero' t ((hXY ω).trans ht) htR)
    hS hside hsize hm₁ hm₂ hCard (fun m j hm hj => hCube m j ((hXY ω).trans hm) hj)
  exact excessDecay_of_enlarged_scale E (Nat.succ_pos k) hγ hα.le
    (zero_lt_one.trans_le (hY₁ ω)) (hB k) (hD k).le (Real.sqrt_nonneg _) hE
    (fun hv hvt => hEmono hv hvt) (fun _ _ ht htR => hmain _ ht htR) hr hrR

/-- Armstrong–Dario, Lemma 7.3, for all degrees under one fixed strictly supercritical bond law,
with the rate and minimal-scale integrability allowed to depend on the law. The cluster norm
uses the ambient ball volume. -/
theorem mesoscopicContinuumPolynomialDecay_holds [NeZero d] (hd : 2 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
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
  obtain ⟨s, Θ, A, α, K, K₀, K₁, K₂, κ, hs, hΘ, hA, hα, hα₁, hK, hK₀, hK₁, hK₂,
    hκ, -, X, hXm, hX₁, hXos, hInputs⟩ := exists_generalMesoscopicInputs hd hpc hp1
  obtain ⟨Θ', hΘ', h⟩ := mesoscopicContinuumPolynomialDecay_of_power_inputs
    (β := 1) hΘ hA hα hα₁ hα₁ hK hK₀ hK₁ hK₂ hκ X hXm hX₁ hXos (by
      filter_upwards [hInputs] with ω hI
      refine ⟨hI.1, fun h => ?_⟩
      obtain ⟨hApprox, hZero, hpart, hcube⟩ := hI.2 h
      exact ⟨hApprox.power_one, hZero, hpart, hcube⟩)
  exact ⟨s, α, Θ', hs, hα, hΘ', h⟩

end Rigidity.Proofs.Regularity
