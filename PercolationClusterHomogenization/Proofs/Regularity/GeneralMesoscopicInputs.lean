import PercolationClusterHomogenization.Proofs.Regularity.GeneralMesoscopicDegreeTwo
import PercolationClusterHomogenization.Proofs.Regularity.GeneralMesoscopicDegreeZero
import PercolationClusterHomogenization.Proofs.Regularity.ClusterCubeDensityOfConcentration

/-!
# Common scale for mesoscopic regularity inputs

A single random scale controls harmonic approximation, order-zero decay, partition moments,
partition-cube sizes, and density in quadratically local triadic cubes.
-/

namespace Rigidity.Proofs.Regularity

open Finset MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External Rigidity.Proofs.S2

variable {d : ℕ}

/-- Common stochastic inputs for mesoscopic regularity, with one scale for every degree. -/
theorem exists_generalMesoscopicInputs [NeZero d] (hd : 2 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ s θ A α K K₀ K₁ K₂ κ : ℝ,
      0 < s ∧ 0 < θ ∧ 2 ≤ A ∧ 0 < α ∧ α ≤ 1 ∧
      0 ≤ K ∧ 0 ≤ K₀ ∧ 0 ≤ K₁ ∧ 0 ≤ K₂ ∧ 0 < κ ∧ κ = theta d p / 2 ∧
      ∃ X : Configuration d → ℝ, Measurable X ∧ (∀ ω, 1 ≤ X ω) ∧ IsOsBond d p X s θ ∧
        ∀ᵐ ω ∂latticeBondLaw d p, PartitionEvent ω ∧
          ∀ h : HasUniqueInfiniteOpenComponent ω,
            CubeHarmonicApproximationAt (uniqueInfiniteComponent h) A α K (X ω) ∧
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
                (clusterCubePoints (uniqueInfiniteComponent h) 0 (((3 : ℝ) ^ m) ^ 2) m j).card) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hdpos : (0 : ℝ) < d := by linarith
  obtain ⟨s₁, θ₁, A, α, K, hs₁, hθ₁, hA, hα, hK, X₁, hX₁m, hX₁1, hX₁os, hae₁⟩ :=
    cubeHarmonicApproximation_holds hd p hpc hp1
  obtain ⟨s₀, θ₀, K₀, hs₀, hθ₀, hK₀, X₀, hX₀m, hX₀1, hX₀os, hae₀⟩ :=
    mesoscopicDegreeZeroAt_holds hd hpc hp1
  obtain ⟨s₂, K₁, hs₂, hK₁, M₁, hM₁m, hM₁0, hM₁os, hae₂⟩ :=
    Rigidity.Dirichlet.cubeMinimalScales_holds hd hpc 1 le_rfl
  obtain ⟨s₃, K₂, hs₃, hK₂, M₂, hM₂m, hM₂0, hM₂os, hae₃⟩ :=
    Rigidity.Dirichlet.cubeMinimalScales_holds hd hpc (d : ℝ) hd1
  have hθp : 0 < theta d p := theta_pos_of_criticalProbability_lt d p hpc
  obtain ⟨s₄, θ₄, hs₄, hθ₄, hden⟩ := exists_infiniteClusterCount_lower_bound hd p hθp
    (cluster_density_concentration d hd p hpc hp1)
  obtain ⟨M₃, hM₃m, hM₃0, hM₃os, hae₄⟩ := hden 0
  obtain ⟨θa, hθa, ha⟩ := Rigidity.Dirichlet.IsOsBond.exists_max hs₁ hs₀ hθ₁ hθ₀
    hX₁m hX₀m hX₁os hX₀os
  obtain ⟨θb, hθb, hb⟩ := Rigidity.Dirichlet.IsOsBond.exists_max (lt_min hs₁ hs₀) hs₂ hθa hK₁
    (hX₁m.max hX₀m) hM₁m ha hM₁os
  obtain ⟨θc, hθc, hc⟩ := Rigidity.Dirichlet.IsOsBond.exists_max (lt_min (lt_min hs₁ hs₀) hs₂)
    hs₃ hθb hK₂ ((hX₁m.max hX₀m).max hM₁m) hM₂m hb hM₂os
  obtain ⟨θd, hθd, hdmax⟩ := Rigidity.Dirichlet.IsOsBond.exists_max
    (lt_min (lt_min (lt_min hs₁ hs₀) hs₂) hs₃) hs₄ hθc hθ₄
    (((hX₁m.max hX₀m).max hM₁m).max hM₂m) hM₃m hc hM₃os
  let Y : Configuration d → ℝ := fun ω => max (max (max (max (X₁ ω) (X₀ ω)) (M₁ ω)) (M₂ ω)) (M₃ ω)
  let c : ℝ := 1296 * d + 1
  have hc1 : 1 ≤ c := by dsimp [c]; linarith [hd1]
  have hcpos : 0 < c := zero_lt_one.trans_le hc1
  have hYm : Measurable Y := (((hX₁m.max hX₀m).max hM₁m).max hM₂m).max hM₃m
  have hle₁ (ω) : X₁ ω ≤ Y ω :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hle₀ (ω) : X₀ ω ≤ Y ω :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hleM₁ (ω) : M₁ ω ≤ Y ω :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hleM₂ (ω) : M₂ ω ≤ Y ω := (le_max_right _ _).trans (le_max_left _ _)
  have hleM₃ (ω) : M₃ ω ≤ Y ω := le_max_right _ _
  have hY1 (ω) : 1 ≤ Y ω := (hX₁1 ω).trans (hle₁ ω)
  have hYle (ω) : Y ω ≤ c * Y ω := le_mul_of_one_le_left (by linarith [hY1 ω]) hc1
  refine ⟨_, c * θd, A, min α 1, K, K₀, 9 ^ d * K₁, 9 ^ d * K₂, theta d p / 2,
    lt_min (lt_min (lt_min (lt_min hs₁ hs₀) hs₂) hs₃) hs₄, by positivity,
    hA, lt_min hα one_pos, min_le_right _ _, hK, hK₀.le, by positivity, by positivity,
    by positivity, rfl, fun ω => c * Y ω, hYm.const_mul c,
    fun ω => (hY1 ω).trans (hYle ω), IsOsBond.const_mul hcpos hdmax, ?_⟩
  filter_upwards [hae₁, hae₀, hae₂, hae₃, hae₄, (partition_estimates hd hpc).1] with
    ω happrox hzero hm₁ hm₂ hdensity hP
  have hX₁ : X₁ ω ≤ c * Y ω := (hle₁ ω).trans (hYle ω)
  have hX₀ : X₀ ω ≤ c * Y ω := (hle₀ ω).trans (hYle ω)
  have hM₁ : M₁ ω ≤ c * Y ω := (hleM₁ ω).trans (hYle ω)
  have hM₂ : M₂ ω ≤ c * Y ω := (hleM₂ ω).trans (hYle ω)
  have hM₃ : M₃ ω ≤ c * Y ω := (hleM₃ ω).trans (hYle ω)
  refine ⟨hP, ?_⟩
  intro h
  refine ⟨?_, ?_, ?_, ?_⟩
  · have H : CubeHarmonicApproximationAt (uniqueInfiniteComponent h) A (min α 1) K (X₁ ω) :=
      (happrox h).mono_exponent hA hK (hX₁1 ω) (min_le_left α 1)
    intro R hR u hu
    obtain ⟨happ, hclose, hosc⟩ := H R ((mul_le_mul_of_nonneg_left hX₁ (by linarith)).trans hR) u hu
    exact ⟨happ.mono_scale hX₁, fun r hr hrR => hclose r (hX₁.trans hr) hrR,
      fun r hr hrR a => hosc r (hX₁.trans hr) hrR a⟩
  · intro R hR u hu r hr hrR
    exact hzero h R (by linarith) u hu r (hX₀.trans hr) hrR
  · intro R hR
    have hR1 : 1 ≤ R := (hY1 ω).trans ((hYle ω).trans hR)
    have ht : (d : ℝ) / (d + d) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    obtain ⟨hsize, hmo₁, hmo₂⟩ := cube_boundsD (ω := ω) (β := (1 / 2 : ℝ)) (t := (d : ℝ))
      (by norm_num) (by norm_num) ht hR1 (hM₁.trans hR) (hM₂.trans hR) (hM₂.trans hR)
      (fun m hm => (hm₁ m hm).1) (fun m hm => (hm₂ m hm).1) (fun m hm => (hm₂ m hm).2)
    have hsize' : ∀ y : Vertex d,
        dist (latticeEuclideanEmbedding y) (latticeEuclideanEmbedding (0 : Vertex d)) < R →
          (3 : ℝ) ^ (partitionCube ω y).scale ≤ 9 * Real.sqrt R := by
      intro y hy
      simpa only [Real.sqrt_eq_rpow] using hsize y hy
    have hRd : 1296 * (d : ℝ) ≤ R := by
      have hcY : c ≤ c * Y ω := le_mul_of_one_le_right hcpos.le (hY1 ω)
      dsimp [c] at hcY
      linarith
    have hsq : 36 * Real.sqrt d ≤ Real.sqrt R := by
      rw [← Real.sqrt_mul_self (by positivity : (0 : ℝ) ≤ 36 * Real.sqrt d)]
      apply Real.sqrt_le_sqrt
      have he : (36 * Real.sqrt d) * (36 * Real.sqrt d) = 1296 * d := by
        rw [show (36 * Real.sqrt d) * (36 * Real.sqrt d) = 1296 * (Real.sqrt d * Real.sqrt d) by ring,
          Real.mul_self_sqrt (by positivity)]
      linarith
    have hRR : Real.sqrt R * Real.sqrt R = R := Real.mul_self_sqrt (by linarith)
    have hside : Real.sqrt d * (9 * Real.sqrt R) ≤ R / 4 := by
      have h := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg R)
      nlinarith
    exact ⟨hsize', hside, by simpa only [mul_assoc] using hmo₁,
      by simpa only [mul_assoc] using hmo₂⟩
  · intro m j hm hj
    have hcount := hdensity m j (hM₃.trans hm) hj
    have hle := infiniteClusterCount_le_card_clusterCubePoints h (0 : Vertex d) hj
    exact hcount.trans (by exact_mod_cast hle)

end Rigidity.Proofs.Regularity
