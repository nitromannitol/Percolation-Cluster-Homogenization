import PercolationClusterHomogenization.Proofs.Conductance.MesoscopicContinuumEnv
import PercolationClusterHomogenization.Proofs.Regularity.ContinuumBallExcess
import PercolationClusterHomogenization.Proofs.Regularity.ExcessDecayComparison
import PercolationClusterHomogenization.Proofs.Regularity.QuadraticCubeBallDensity

/-!
# Mesoscopic excess decay for all degrees, with conductances

The weighted version of `Proofs/Regularity/GeneralMesoscopicRegularity.lean`: Armstrong–Dario,
Lemma 7.3, for conductances in `{0} ∪ [λ, 1]`.

* `exists_envMesoscopicContinuumPolynomialDecay_of_power_inputs` is the deterministic part of
  `mesoscopicContinuumPolynomialDecay_of_power_inputs`: from the inputs at one scale `X`
  (Lemma 7.1, the order-zero decay, the partition moments and the density of the cluster in the
  triadic cubes) the excess decay at every degree above `c X`, `c = (6 √d + 6)(3 √d + 3)`. The
  constants `c` and `K k` do not depend on the environment.
* `envMesoscopicContinuumPolynomialDecay_holds` is the stochastic statement, the input
  `EnvMesoscopicContinuumPolynomialDecayAt` of `envHigherOrderRegularity_of_inputs`. It combines the
  common scale `exists_envGeneralMesoscopicInputs` with the deterministic part. The exponents
  `s, α`, the constant `Θ` and the constants `K k` are chosen before the law `P₀` of occupation
  probability `𝔭`; the scale is `O_s(Θ)` for the law of the environment (`IsOs.const_mul`).
-/

namespace Rigidity.Conductance

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
  Rigidity.Proofs.S2 Rigidity.Proofs.Regularity

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- A common approximation and density scale yields the mesoscopic excess decay with conductances
at every degree, above a fixed multiple of the scale (the deterministic part of the weighted
version of `mesoscopicContinuumPolynomialDecay_of_power_inputs`). -/
theorem exists_envMesoscopicContinuumPolynomialDecay_of_power_inputs [NeZero d]
    {A α K K₀ K₁ K₂ κ β : ℝ} (hA : 2 ≤ A) (hα : 0 < α) (hα₁ : α ≤ 1) (hαβ : α ≤ β)
    (hK : 0 ≤ K) (hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hκ : 0 < κ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∃ Kd : ℕ → ℝ, (∀ k, 0 < Kd k) ∧
      ∀ {ea : Environment d lam} (hP : PartitionEvent (openEdges ea))
        (h : HasUniqueInfiniteOpenComponent (openEdges ea)) {X : ℝ}, 1 ≤ X →
        EnvCubeHarmonicApproximationAtPower ea (uniqueInfiniteComponent h) A α K X β →
        (∀ R : ℝ, 2 * X ≤ R → ∀ u : uniqueInfiniteComponent h → ℝ,
          IsEnvHarmonicInBall ea (uniqueInfiniteComponent h) R u →
          ∀ r : ℝ, X ≤ r → r ≤ R / 2 →
            (⨅ c : ℝ, clusterBallVolumeL2 (uniqueInfiniteComponent h) r (u - fun _ => c)) ≤
              K₀ * (r / R) *
                (⨅ c : ℝ, clusterBallVolumeL2 (uniqueInfiniteComponent h) R (u - fun _ => c))) →
        (∀ R : ℝ, X ≤ R →
          (∀ y : Vertex d,
            dist (latticeEuclideanEmbedding y) (latticeEuclideanEmbedding (0 : Vertex d)) < R →
              (3 : ℝ) ^ (partitionCube (openEdges ea) y).scale ≤ 9 * Real.sqrt R) ∧
          Real.sqrt d * (9 * Real.sqrt R) ≤ R / 4 ∧
          (∑ y ∈ latticeBallPointsD 0 R,
            (3 : ℝ) ^ (partitionCube (openEdges ea) y).scale ≤ K₁ * R ^ d) ∧
          ∑ y ∈ latticeBallPointsD 0 R,
            ((3 : ℝ) ^ (partitionCube (openEdges ea) y).scale) ^ d ≤ K₂ * R ^ d) →
        (∀ (m : ℕ) (j : Vertex d), X ≤ 3 ^ m →
          (∀ y ∈ triadicCube d m j, dist (latticeEuclideanEmbedding y)
            (latticeEuclideanEmbedding (0 : Vertex d)) < ((3 : ℝ) ^ m) ^ 2) →
          κ * (3 : ℝ) ^ (d * m) ≤
            (clusterCubePoints (uniqueInfiniteComponent h) 0 (((3 : ℝ) ^ m) ^ 2) m j).card) →
        ∀ (k : ℕ) (R : ℝ), 2 * (c * X) ≤ R → ∀ u : uniqueInfiniteComponent h → ℝ,
          IsEnvHarmonicInBall ea (uniqueInfiniteComponent h) R u →
          let D (r : ℝ) := ⨅ w : clusterContinuumHarmonicPoly (uniqueInfiniteComponent h) k,
            clusterBallVolumeL2 (uniqueInfiniteComponent h) r (u - w)
          ∀ r : ℝ, c * X ≤ r → r ≤ R / 2 →
            D r ≤ Kd k * (r / R) ^ (k + 1) * D R +
              Kd k * r ^ (-α) * (r / R) * clusterBallVolumeL2 (uniqueInfiniteComponent h) R u := by
  let a : ℝ := 6 * Real.sqrt d + 6
  let L : ℝ := 3 * Real.sqrt d + 3
  have ha : 1 ≤ a := by dsimp [a]; linarith [Real.sqrt_nonneg (d : ℝ)]
  have hL : 1 ≤ L := by dsimp [L]; linarith [Real.sqrt_nonneg (d : ℝ)]
  let c := a * L
  have hc : 1 ≤ c := one_le_mul_of_one_le_of_one_le ha hL
  let κ₀ := κ * (2 / a) ^ d
  have hκ₀ : 0 < κ₀ := by dsimp [κ₀]; positivity
  choose B D hB hD hdecay using fun k =>
    exists_envMesoscopicContinuumPolynomialDecay_of_power (d := d) (lam := lam) k
      hA hα hα₁ hαβ hK hK₀ hK₁ hK₂ hκ hκ₀
  let γ : ℝ := (d : ℝ) / 2
  have hγ : 0 ≤ γ := by dsimp [γ]; positivity
  let D' (k : ℕ) := (2 * B k) ^ γ * (2 * B k) ^ (k + 1) * max (D k) 1
  have hD' (k : ℕ) : 0 < D' k := by
    have hB₀ := zero_lt_one.trans_le (hB k)
    dsimp [D']
    positivity
  refine ⟨c, hc, D', hD', ?_⟩
  intro ea hP h X hX hApp hZero hPart hCube k R hR u hu
  dsimp only
  intro r hr hrR
  let C := uniqueInfiniteComponent h
  have hXY : X ≤ c * X := le_mul_of_one_le_left (zero_le_one.trans hX) hc
  have hY₁ : 1 ≤ c * X := hX.trans hXY
  have hCard (t : ℝ) (ht : c * X ≤ t) :
      κ₀ * t ^ d ≤ (componentEuclideanBall C 0 t).card := by
    have hLimit : a * max (max X L) 1 ≤ c * X := by
      rw [max_eq_left (hX.trans (le_max_left X L))]
      change a * max X L ≤ (a * L) * X
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans ha)
      exact max_le (le_mul_of_one_le_left (zero_le_one.trans hX) hL)
        (le_mul_of_one_le_right (zero_le_one.trans hL) hX)
    exact card_ball_ge_of_clusterCubeDensity_pow C hκ.le
      (clusterCubeDensity_of_quadratic_locality C 0 hCube) (hLimit.trans ht)
  have hApp' : EnvCubeHarmonicApproximationAtPower ea C A α K (c * X) β := by
    intro T hT v hv
    have hTX : A * X ≤ T :=
      (mul_le_mul_of_nonneg_left hXY (by linarith : 0 ≤ A)).trans hT
    obtain ⟨happ, hclose, hosc⟩ := hApp T hTX v hv
    exact ⟨happ.mono_scale hXY, fun t ht htT => hclose t (hXY.trans ht) htT,
      fun t ht htT b => hosc t (hXY.trans ht) htT b⟩
  obtain ⟨hsize, hside, hm₁, hm₂⟩ := hPart R (by linarith [hY₁, hXY])
  let E (t : ℝ) := ⨅ w : clusterContinuumHarmonicPoly C k, clusterBallVolumeL2 C t (u - w)
  have hE (t : ℝ) : 0 ≤ E t := le_ciInf fun _ => Real.sqrt_nonneg _
  have hEmono {v t : ℝ} (hv : 0 < v) (hvt : v ≤ t) : E v ≤ (t / v) ^ γ * E t := by
    have he := iInf_clusterBallVolumeL2_le_of_leD C hv hvt u
      (fun w : clusterContinuumHarmonicPoly C k => w.val)
    rw [zero_add, ← rpow_half_eq_sqrt (div_nonneg (hv.le.trans hvt) hv.le)] at he
    exact he
  have hZero' := hZero R (by linarith [hXY]) u hu
  have hS : 0 ≤ 9 * Real.sqrt R := by positivity
  have hmain := hdecay k hP h u hY₁ hu hApp'
    (fun t ht htR => hZero' t (hXY.trans ht) htR)
    hS hside hsize hm₁ hm₂ hCard (fun m j hm hj => hCube m j (hXY.trans hm) hj)
  exact excessDecay_of_enlarged_scale E (Nat.succ_pos k) hγ hα.le
    (zero_lt_one.trans_le hY₁) (hB k) (hD k).le (Real.sqrt_nonneg _) hE
    (fun hv hvt => hEmono hv hvt) (fun _ _ ht htR => hmain _ ht htR) hr hrR

/-- **Armstrong–Dario, Lemma 7.3, for all degrees, with conductances in `{0} ∪ [λ, 1]`**, for a
strictly supercritical open edge law with `𝔭 < 1`: above one random scale `𝒳 ≤ O_s(Θ)` the cluster
excess over the continuum harmonic polynomials decays at every degree `k`, for functions
`a`-harmonic on `C ∩ B_R`. The exponents `s, α`, the constant `Θ` and the constants `K k` are chosen
before the law `P₀`; the scale is for the law of the environment. This is the input
`EnvMesoscopicContinuumPolynomialDecayAt` of `envHigherOrderRegularity_of_inputs`. -/
theorem envMesoscopicContinuumPolynomialDecay_holds [NeZero d] (hd : 2 ≤ d)
    (lam : Set.Ioc (0 : ℝ) 1) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) (hp1 : (prob : ℝ) < 1) :
    ∃ s α Θ : ℝ, 0 < s ∧ 0 < α ∧ 0 < Θ ∧ ∃ K : ℕ → ℝ, (∀ k, 0 < K k) ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀), openProbability P₀ = prob →
      ∃ X : Environment d lam → ℝ, Measurable X ∧ (∀ a, 1 ≤ X a) ∧
        IsOs (environmentLaw d lam P₀ h.carried) X s Θ ∧
        ∀ᵐ a ∂environmentLaw d lam P₀ h.carried,
          ∀ hU : HasUniqueInfiniteOpenComponent (openEdges a), ∀ k,
            EnvMesoscopicContinuumPolynomialDecayAt a (uniqueInfiniteComponent hU) k (X a)
              (K k) α := by
  obtain ⟨s, θ, A, α, K, K₀, K₁, K₂, κ, hs, hθ, hA, hα, hα₁, hK, hK₀, hK₁, hK₂, hκ, -,
    hInputs⟩ := exists_envGeneralMesoscopicInputs hd lam hpc hp1
  obtain ⟨c, hc, Kd, hKd, hdet⟩ :=
    exists_envMesoscopicContinuumPolynomialDecay_of_power_inputs (d := d) (lam := lam) (β := 1)
      hA hα hα₁ hα₁ hK hK₀ hK₁ hK₂ hκ
  have hc₀ : 0 < c := zero_lt_one.trans_le hc
  refine ⟨s, α, c * θ, hs, hα, mul_pos hc₀ hθ, Kd, hKd, fun P₀ h hp => ?_⟩
  obtain ⟨X, hXm, hX₁, hXos, hae⟩ := hInputs P₀ h hp
  refine ⟨fun a => c * X a, hXm.const_mul c,
    fun a => hc.trans (le_mul_of_one_le_right (zero_le_one.trans hc) (hX₁ a)),
    IsOs.const_mul hc₀ hXos, ?_⟩
  filter_upwards [hae] with a ha
  intro hU k R hR u hu
  obtain ⟨hP, hI⟩ := ha
  obtain ⟨hApprox, hZero, hPart, hCube⟩ := hI hU
  exact hdet hP hU (hX₁ a) hApprox.power_one hZero hPart hCube k R hR u hu

end Rigidity.Conductance
