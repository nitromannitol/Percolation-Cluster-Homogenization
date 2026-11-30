import PercolationClusterHomogenization.Proofs.Regularity.GeneralMesoscopicInputs
import PercolationClusterHomogenization.Proofs.Regularity.HarmonicApproximationHalfPower
import PercolationClusterHomogenization.Proofs.Dirichlet.GeneralScaleForms

/-!
# Fixed-exponent inputs for mesoscopic decay

A half-power harmonic approximation, partition moments and density estimates share one random
scale with the prescribed stretched-exponential exponent.
-/

namespace Rigidity.Proofs.Regularity

open Finset MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External Rigidity.Proofs.S2

variable {d : ℕ}

/-- The approximation exponent can be lowered while preserving the half-power discrepancy. -/
theorem CubeHarmonicApproximationAtHalfPower.mono_exponent [NeZero d] {ω : Configuration d}
    {C : OpenComponent ω} {A α α' K X : ℝ} (H : CubeHarmonicApproximationAtHalfPower C A α K X)
    (hA : 2 ≤ A) (hK : 0 ≤ K) (hX : 1 ≤ X) (hαα : α' ≤ α) :
    CubeHarmonicApproximationAtHalfPower C A α' K X := by
  intro R hR u hu
  obtain ⟨h1, h2, h3⟩ := H R hR u hu
  have hR0 : 0 ≤ R := le_trans (mul_nonneg (by linarith) (by linarith)) hR
  exact ⟨h1.mono_exponent hX (by linarith) (mul_nonneg (div_nonneg hK hR0)
    (iInf_nonneg_of_nonneg fun _ => Real.sqrt_nonneg _)) hαα, h2, h3⟩

private theorem exists_max_same_exponent {p : unitInterval} {X Y : Configuration d → ℝ}
    {s θ θ' : ℝ} (hs : 0 < s) (hθ : 0 < θ) (hθ' : 0 < θ')
    (hXm : Measurable X) (hYm : Measurable Y) (hX : IsOsBond d p X s θ)
    (hY : IsOsBond d p Y s θ') :
    ∃ Θ : ℝ, 0 < Θ ∧ IsOsBond d p (fun ω => max (X ω) (Y ω)) s Θ :=
  ⟨_, by positivity, IsOsBond.max hs hθ hθ' hXm hYm hX hY⟩

/-- The half-power approximation and cluster density give order-zero excess decay at the same
stretched-exponential exponent. -/
theorem exists_mesoscopicDegreeZero_halfPower_fixedExponent [NeZero d] (hd : 2 ≤ d)
    {p : unitInterval} (hpc : criticalProbability d < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {s θ A α K : ℝ} (hs : 0 < s) (hsden : s ≤ densityScaleExponent d)
    (hθ : 0 < θ) (hA : 2 ≤ A) (hα : 0 < α) (hK : 0 ≤ K)
    (X : Configuration d → ℝ) (hXm : Measurable X) (hX1 : ∀ ω, 1 ≤ X ω)
    (hXos : IsOsBond d p X s θ)
    (hae : ∀ᵐ ω ∂latticeBondLaw d p, ∀ h : HasUniqueInfiniteOpenComponent ω,
      CubeHarmonicApproximationAtHalfPower (uniqueInfiniteComponent h) A α K (X ω)) :
    ∃ θ₀ K₀ : ℝ, 0 < θ₀ ∧ 0 < K₀ ∧
      ∃ X₀ : Configuration d → ℝ, Measurable X₀ ∧ (∀ ω, 1 ≤ X₀ ω) ∧ IsOsBond d p X₀ s θ₀ ∧
        ∀ᵐ ω ∂latticeBondLaw d p, ∀ h : HasUniqueInfiniteOpenComponent ω,
          ∀ R : ℝ, 2 * X₀ ω ≤ R → ∀ u : uniqueInfiniteComponent h → ℝ,
            IsHarmonicInBall (uniqueInfiniteComponent h) R u →
            ∀ r : ℝ, X₀ ω ≤ r → r ≤ R / 2 →
              (⨅ a : ℝ, clusterBallVolumeL2 (uniqueInfiniteComponent h) r (u - fun _ => a)) ≤
                K₀ * (r / R) *
                  (⨅ a : ℝ, clusterBallVolumeL2 (uniqueInfiniteComponent h) R (u - fun _ => a)) := by
  have hθp : 0 < theta d p := theta_pos_of_criticalProbability_lt d p hpc
  obtain ⟨θM, hθM, hdensity⟩ := exists_clusterCubeDensity_of_concentration_dimensionExponent hd p
    (cluster_density_concentration d hd p hpc hp1) (3 * Real.sqrt d + 3)
  obtain ⟨M, hMm, _, hMos, hMae⟩ := hdensity 0
  have hMos' := IsOsBond.mono_exponent hs hsden hMm hMos
  have hθM' : 0 < θM * 6 ^ (1 / s) := by positivity
  obtain ⟨θM1, hθM1, hM1os⟩ := exists_max_same_exponent hs hθM' (by positivity)
    hMm measurable_const hMos' (isOsBond_const (d := d) (p := p) one_pos hs)
  let a : ℝ := 6 * Real.sqrt d + 6
  have ha : 1 ≤ a := by dsimp [a]; linarith [Real.sqrt_nonneg (d : ℝ)]
  have ha0 : 0 < a := one_pos.trans_le ha
  let L : Configuration d → ℝ := fun ω => a * max (M ω) 1
  have hLm : Measurable L := (hMm.max measurable_const).const_mul a
  have hL1 : ∀ ω, 1 ≤ L ω := fun ω =>
    ha.trans (le_mul_of_one_le_right ha0.le (le_max_right _ _))
  have hLos : IsOsBond d p L s (a * θM1) := IsOsBond.const_mul ha0 hM1os
  let κ : ℝ := theta d p / 2 * (2 / a) ^ d
  have hκ : 0 < κ := by dsimp [κ]; positivity
  obtain ⟨c₁, K', hc₁, hK', hdecay⟩ := exists_cubeOrderZeroDecay_halfPower (d := d) hA hα hK hκ
  have hc₁0 : 0 < c₁ := one_pos.trans_le hc₁
  have hA2 : 1 ≤ A ^ 2 := one_le_pow₀ (by linarith)
  obtain ⟨θXL, hθXL, hXLos⟩ := exists_max_same_exponent hs hθ (by positivity)
    hXm hLm hXos hLos
  obtain ⟨θZ, hθZ, hZos⟩ := exists_max_same_exponent hs hθXL (by positivity)
    (hXm.max hLm) measurable_const hXLos (isOsBond_const (d := d) (p := p) hc₁0 hs)
  let X₀ : Configuration d → ℝ := fun ω => A ^ 2 * max (max (X ω) (L ω)) c₁
  have hX₀m : Measurable X₀ := ((hXm.max hLm).max measurable_const).const_mul _
  have hbase (ω) : 1 ≤ max (max (X ω) (L ω)) c₁ := hc₁.trans (le_max_right _ _)
  have hbaseX₀ (ω) : max (max (X ω) (L ω)) c₁ ≤ X₀ ω :=
    le_mul_of_one_le_left (by linarith [hbase ω]) hA2
  have hX₀1 (ω) : 1 ≤ X₀ ω := (hbase ω).trans (hbaseX₀ ω)
  have hXle (ω) : X ω ≤ X₀ ω :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (hbaseX₀ ω)
  have hLle (ω) : L ω ≤ X₀ ω :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (hbaseX₀ ω)
  refine ⟨A ^ 2 * θZ, 5 ^ d * K' * Real.sqrt (1 / κ), by positivity, by positivity,
    X₀, hX₀m, hX₀1, IsOsBond.const_mul (by positivity) hZos, ?_⟩
  filter_upwards [hae, hMae] with ω happrox hM
  intro h R hR u hu r hr hrR
  let C := uniqueInfiniteComponent h
  have hr1 : 1 ≤ r := (hX₀1 ω).trans hr
  have hR0 : 0 < R := by linarith [hX₀1 ω]
  have hLR : L ω ≤ R := by linarith [hLle ω, hX₀1 ω]
  have hcard : κ * R ^ d ≤ (componentEuclideanBall C 0 R).card := by
    dsimp [κ, a, L] at *
    exact card_ball_ge_of_clusterCubeDensity_pow C (by positivity) (hM h) hLR
  apply clusterBallVolumeL2_iInf_le_of_orderZeroDecay C hκ hK' hr1 hR0 hcard _ u hu
  intro v hv
  obtain ⟨c, hc⟩ := hdecay C (X ω) (L ω) (hX1 ω) (happrox h)
    (fun t ht => by
      dsimp [κ, a, L] at *
      exact card_ball_ge_of_clusterCubeDensity_pow C (by positivity) (hM h) ht)
    R hR v hv
  exact ⟨c, hc r hr hrR⟩


/-- The mesoscopic inputs share a scale with the prescribed tail exponent. -/
theorem exists_generalMesoscopicInputs_halfPower_fixedExponent [NeZero d] (hd : 2 ≤ d)
    {p : unitInterval} (hpc : criticalProbability d < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {s : ℝ} (hs : 0 < s) (hsden : s ≤ densityScaleExponent d)
    (hsM₁ : s ≤ min ((1 : ℝ) / (2 * (2 * d + ⌈(1 : ℝ)⌉₊ + 1) : ℕ))
      ((d : ℝ) / (d + ⌈(1 : ℝ)⌉₊)))
    (hsM₂ : s ≤ min ((1 : ℝ) / (2 * (2 * d + ⌈(d : ℝ)⌉₊ + 1) : ℕ))
      ((d : ℝ) / (d + ⌈(d : ℝ)⌉₊)))
    (hHA : ∃ θ A α K : ℝ, 0 < θ ∧ 2 ≤ A ∧ 0 < α ∧ 0 ≤ K ∧
      ∃ X : Configuration d → ℝ, Measurable X ∧ (∀ ω, 1 ≤ X ω) ∧ IsOsBond d p X s θ ∧
        ∀ᵐ ω ∂latticeBondLaw d p, ∀ h : HasUniqueInfiniteOpenComponent ω,
          CubeHarmonicApproximationAtHalfPower (uniqueInfiniteComponent h) A α K (X ω)) :
    ∃ θ A α K K₀ K₁ K₂ κ : ℝ,
      0 < θ ∧ 2 ≤ A ∧ 0 < α ∧ α ≤ 1 / 2 ∧
      0 ≤ K ∧ 0 ≤ K₀ ∧ 0 ≤ K₁ ∧ 0 ≤ K₂ ∧ 0 < κ ∧ κ = theta d p / 2 ∧
      ∃ X : Configuration d → ℝ, Measurable X ∧ (∀ ω, 1 ≤ X ω) ∧ IsOsBond d p X s θ ∧
        ∀ᵐ ω ∂latticeBondLaw d p, PartitionEvent ω ∧
          ∀ h : HasUniqueInfiniteOpenComponent ω,
            CubeHarmonicApproximationAtHalfPower (uniqueInfiniteComponent h) A α K (X ω) ∧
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
  obtain ⟨θ₁, A, α, K, hθ₁, hA, hα, hK, X₁, hX₁m, hX₁1, hX₁os, hae₁⟩ := hHA
  obtain ⟨θ₀, K₀, hθ₀, hK₀, X₀, hX₀m, hX₀1, hX₀os, hae₀⟩ :=
    exists_mesoscopicDegreeZero_halfPower_fixedExponent hd hpc hp1 hs hsden hθ₁ hA hα hK
      X₁ hX₁m hX₁1 hX₁os hae₁
  obtain ⟨s₂, K₁, hs₂, hK₁, hs₂eq, M₁, hM₁m, hM₁0, hM₁os, hae₂⟩ :=
    Rigidity.Dirichlet.cubeMinimalScales_with_exponent hd hpc 1 le_rfl
  obtain ⟨s₃, K₂, hs₃, hK₂, hs₃eq, M₂, hM₂m, hM₂0, hM₂os, hae₃⟩ :=
    Rigidity.Dirichlet.cubeMinimalScales_with_exponent hd hpc (d : ℝ) hd1
  have hs₂ge : s ≤ s₂ := by rw [hs₂eq]; exact hsM₁
  have hs₃ge : s ≤ s₃ := by rw [hs₃eq]; exact hsM₂
  have hM₁os' := IsOsBond.mono_exponent hs hs₂ge hM₁m hM₁os
  have hM₂os' := IsOsBond.mono_exponent hs hs₃ge hM₂m hM₂os
  have hθp : 0 < theta d p := theta_pos_of_criticalProbability_lt d p hpc
  obtain ⟨θ₄, hθ₄, hden⟩ := exists_infiniteClusterCount_lower_bound_dimensionExponent hd p hθp
    (cluster_density_concentration d hd p hpc hp1)
  obtain ⟨M₃, hM₃m, hM₃0, hM₃os, hae₄⟩ := hden 0
  have hM₃os' := IsOsBond.mono_exponent hs hsden hM₃m hM₃os
  obtain ⟨θa, hθa, ha⟩ := exists_max_same_exponent hs hθ₁ hθ₀
    hX₁m hX₀m hX₁os hX₀os
  obtain ⟨θb, hθb, hb⟩ := exists_max_same_exponent hs hθa (by positivity)
    (hX₁m.max hX₀m) hM₁m ha hM₁os'
  obtain ⟨θc, hθc, hc⟩ := exists_max_same_exponent hs hθb (by positivity)
    ((hX₁m.max hX₀m).max hM₁m) hM₂m hb hM₂os'
  obtain ⟨θd, hθd, hdmax⟩ := exists_max_same_exponent hs hθc (by positivity)
    (((hX₁m.max hX₀m).max hM₁m).max hM₂m) hM₃m hc hM₃os'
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
  refine ⟨c * θd, A, min α (1 / 2), K, K₀, 9 ^ d * K₁, 9 ^ d * K₂, theta d p / 2,
    by positivity, hA, lt_min hα (by norm_num), min_le_right _ _, hK, hK₀.le, by positivity, by positivity,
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
  · have H : CubeHarmonicApproximationAtHalfPower (uniqueInfiniteComponent h) A (min α (1 / 2)) K (X₁ ω) :=
      (happrox h).mono_exponent hA hK (hX₁1 ω) (min_le_left α (1 / 2))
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
