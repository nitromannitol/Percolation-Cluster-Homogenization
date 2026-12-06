import PercolationClusterHomogenization.Proofs.Conductance.MesoscopicDegreeZeroEnv
import PercolationClusterHomogenization.Proofs.Regularity.GeneralMesoscopicInputs
import PercolationClusterHomogenization.Proofs.Conductance.DensityUniquenessLeOne

/-!
# Common scale for mesoscopic regularity inputs, with conductances

The weighted version of `Proofs/Regularity/GeneralMesoscopicInputs.lean`: a single random scale
controls Lemma 7.1 with conductances (`envCubeHarmonicApproximation_holds`), the order-zero decay
with conductances (`envMesoscopicDegreeZeroAt_holds`), the partition moments
(`cubeMinimalScales_holds`, a statement about the open edges) and the density of the infinite
cluster in quadratically local triadic cubes (`exists_infiniteClusterCount_lower_bound`).

The constants `s, θ, A, α, K, K₀, K₁, K₂, κ` are chosen before the law `P₀` of occupation
probability `𝔭`. The scale is `c max(X₁, X₀, M₁, M₂, M₃)`, `c = 1296 d + 1`, where `X₁` and `X₀`
are the scales of Lemma 7.1 and of the order-zero decay (functions of the environment) and `M₁, M₂,
M₃` are functions of the open edges; the latter are transported to the law of the environment by
`IsOsBond.comp_openEdges` and combined with `IsOs.max_explicit`, and the almost sure statements
by `ae_openEdges`. The proof is that of the unit file with `EnvCubeHarmonicApproximationAt` and
`IsEnvHarmonicInBall` in place of the unit notions.
-/

namespace Rigidity.Conductance

open Finset MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External Rigidity.Proofs.S2 Rigidity.Proofs.Regularity

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- Lemma 7.1 with conductances in the ball form for an exponent gives it for a smaller exponent
(the weighted version of `CubeHarmonicApproximationAt.mono_exponent`). -/
theorem EnvCubeHarmonicApproximationAt.mono_exponent [NeZero d] {ea : Environment d lam}
    {C : OpenComponent (openEdges ea)} {A α α' K X : ℝ}
    (H : EnvCubeHarmonicApproximationAt ea C A α K X)
    (hA : 2 ≤ A) (hK : 0 ≤ K) (hX : 1 ≤ X) (hαα : α' ≤ α) :
    EnvCubeHarmonicApproximationAt ea C A α' K X := by
  intro R hR u hu
  obtain ⟨h1, h2, h3⟩ := H R hR u hu
  have hR0 : 0 ≤ R := le_trans (mul_nonneg (by linarith) (by linarith)) hR
  exact ⟨h1.mono_exponent hX (by linarith) (mul_nonneg (div_nonneg hK hR0)
    (iInf_nonneg_of_nonneg fun _ => Real.sqrt_nonneg _)) hαα, h2, h3⟩

/-- **Common stochastic inputs for mesoscopic regularity, with conductances**, with one scale for
every degree. -/
theorem exists_envGeneralMesoscopicInputs [NeZero d] (hd : 2 ≤ d) (lam : Set.Ioc (0 : ℝ) 1)
    {p : unitInterval} (hpc : criticalProbability d < (p : ℝ)) (hp1 : (p : ℝ) ≤ 1) :
    ∃ s θ A α K K₀ K₁ K₂ κ : ℝ,
      0 < s ∧ 0 < θ ∧ 2 ≤ A ∧ 0 < α ∧ α ≤ 1 ∧
      0 ≤ K ∧ 0 ≤ K₀ ∧ 0 ≤ K₁ ∧ 0 ≤ K₂ ∧ 0 < κ ∧ κ = theta d p / 2 ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀), openProbability P₀ = p →
      ∃ X : Environment d lam → ℝ, Measurable X ∧ (∀ a, 1 ≤ X a) ∧
        IsOs (environmentLaw d lam P₀ h.carried) X s θ ∧
        ∀ᵐ a ∂environmentLaw d lam P₀ h.carried, PartitionEvent (openEdges a) ∧
          ∀ hU : HasUniqueInfiniteOpenComponent (openEdges a),
            EnvCubeHarmonicApproximationAt a (uniqueInfiniteComponent hU) A α K (X a) ∧
            (∀ R : ℝ, 2 * X a ≤ R → ∀ u : uniqueInfiniteComponent hU → ℝ,
              IsEnvHarmonicInBall a (uniqueInfiniteComponent hU) R u →
              ∀ r : ℝ, X a ≤ r → r ≤ R / 2 →
                (⨅ c : ℝ, clusterBallVolumeL2 (uniqueInfiniteComponent hU) r (u - fun _ => c)) ≤
                  K₀ * (r / R) *
                    (⨅ c : ℝ,
                      clusterBallVolumeL2 (uniqueInfiniteComponent hU) R (u - fun _ => c))) ∧
            (∀ R : ℝ, X a ≤ R →
              (∀ y : Vertex d,
                dist (latticeEuclideanEmbedding y) (latticeEuclideanEmbedding (0 : Vertex d)) < R →
                  (3 : ℝ) ^ (partitionCube (openEdges a) y).scale ≤ 9 * Real.sqrt R) ∧
              Real.sqrt d * (9 * Real.sqrt R) ≤ R / 4 ∧
              (∑ y ∈ latticeBallPointsD 0 R,
                (3 : ℝ) ^ (partitionCube (openEdges a) y).scale ≤ K₁ * R ^ d) ∧
              ∑ y ∈ latticeBallPointsD 0 R,
                ((3 : ℝ) ^ (partitionCube (openEdges a) y).scale) ^ d ≤ K₂ * R ^ d) ∧
            (∀ (m : ℕ) (j : Vertex d), X a ≤ 3 ^ m →
              (∀ y ∈ triadicCube d m j, dist (latticeEuclideanEmbedding y)
                (latticeEuclideanEmbedding (0 : Vertex d)) < ((3 : ℝ) ^ m) ^ 2) →
              κ * (3 : ℝ) ^ (d * m) ≤
                (clusterCubePoints (uniqueInfiniteComponent hU) 0 (((3 : ℝ) ^ m) ^ 2) m j).card) :=
                    by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hdpos : (0 : ℝ) < d := by linarith
  obtain ⟨s₁, θ₁, A, α, K, hs₁, hθ₁, hA, hα, hK, hHAP⟩ :=
    envCubeHarmonicApproximation_holds hd lam p hpc hp1
  obtain ⟨s₀, θ₀, K₀, hs₀, hθ₀, hK₀, hDZ⟩ := envMesoscopicDegreeZeroAt_holds hd lam hpc hp1
  obtain ⟨s₂, K₁, hs₂, hK₁, M₁, hM₁m, hM₁0, hM₁os, hae₂⟩ :=
    Rigidity.Dirichlet.cubeMinimalScales_holds hd hpc 1 le_rfl
  obtain ⟨s₃, K₂, hs₃, hK₂, M₂, hM₂m, hM₂0, hM₂os, hae₃⟩ :=
    Rigidity.Dirichlet.cubeMinimalScales_holds hd hpc (d : ℝ) hd1
  have hθp : 0 < theta d p := theta_pos_of_criticalProbability_lt d p hpc
  obtain ⟨s₄, θ₄, hs₄, hθ₄, hden⟩ := exists_infiniteClusterCount_lower_bound hd p hθp
    (cluster_density_concentration_le_one d hd p hpc hp1)
  obtain ⟨M₃, hM₃m, hM₃0, hM₃os, hae₄⟩ := hden 0
  -- the scale of the open edges
  obtain ⟨θa, hθa, ha⟩ := Rigidity.Dirichlet.IsOsBond.exists_max hs₂ hs₃ hK₁ hK₂ hM₁m hM₂m
    hM₁os hM₂os
  obtain ⟨θZ, hθZ, hZos⟩ := Rigidity.Dirichlet.IsOsBond.exists_max (lt_min hs₂ hs₃) hs₄ hθa hθ₄
    (hM₁m.max hM₂m) hM₃m ha hM₃os
  have hZm : Measurable fun ω : Configuration d => max (max (M₁ ω) (M₂ ω)) (M₃ ω) :=
    (hM₁m.max hM₂m).max hM₃m
  have hsZ : 0 < min (min s₂ s₃) s₄ := lt_min (lt_min hs₂ hs₃) hs₄
  let c : ℝ := 1296 * d + 1
  have hc1 : 1 ≤ c := by dsimp [c]; linarith [hd1]
  have hcpos : 0 < c := zero_lt_one.trans_le hc1
  refine ⟨min (min (min s₂ s₃) s₄) (min s₁ s₀),
    c * isOsMaxScale (min (min s₂ s₃) s₄) (min s₁ s₀) θZ (isOsMaxScale s₁ s₀ θ₁ θ₀),
    A, min α 1, K, K₀, 9 ^ d * K₁, 9 ^ d * K₂, theta d p / 2,
    lt_min hsZ (lt_min hs₁ hs₀),
    by have := isOsMaxScale_pos (s := min (min s₂ s₃) s₄) (s' := min s₁ s₀) (θ' := isOsMaxScale s₁
        s₀ θ₁ θ₀) hθZ; positivity,
    hA, lt_min hα one_pos, min_le_right _ _, hK, hK₀.le, by positivity, by positivity,
    by positivity, rfl, fun P₀ h hp => ?_⟩
  subst hp
  obtain ⟨X₁, hX₁m, hX₁1, hX₁os, hae₁⟩ := hHAP P₀ h rfl
  obtain ⟨X₀, hX₀m, hX₀1, hX₀os, hae₀⟩ := hDZ P₀ h rfl
  let Y : Environment d lam → ℝ := fun a =>
    max (max (max (M₁ (openEdges a)) (M₂ (openEdges a))) (M₃ (openEdges a))) (max (X₁ a) (X₀ a))
  have hYm : Measurable Y := (hZm.comp measurable_openEdges).max (hX₁m.max hX₀m)
  have hle₁ (a : Environment d lam) : X₁ a ≤ Y a := (le_max_left _ _).trans (le_max_right _ _)
  have hle₀ (a : Environment d lam) : X₀ a ≤ Y a := (le_max_right _ _).trans (le_max_right _ _)
  have hleM₁ (a : Environment d lam) : M₁ (openEdges a) ≤ Y a :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hleM₂ (a : Environment d lam) : M₂ (openEdges a) ≤ Y a :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hleM₃ (a : Environment d lam) : M₃ (openEdges a) ≤ Y a := (le_max_right _ _).trans
      (le_max_left _ _)
  have hY1 (a : Environment d lam) : 1 ≤ Y a := (hX₁1 a).trans (hle₁ a)
  have hYle (a : Environment d lam) : Y a ≤ c * Y a :=
    le_mul_of_one_le_left (by linarith [hY1 a]) hc1
  refine ⟨fun a => c * Y a, hYm.const_mul c, fun a => (hY1 a).trans (hYle a),
    IsOs.const_mul hcpos
      (IsOs.max_explicit hsZ (lt_min hs₁ hs₀) hθZ (isOsMaxScale_pos hθ₁) (hZm.comp
          measurable_openEdges)
        (hX₁m.max hX₀m) (IsOsBond.comp_openEdges h.carried hZm hZos)
        (IsOs.max_explicit hs₁ hs₀ hθ₁ hθ₀ hX₁m hX₀m hX₁os hX₀os)), ?_⟩
  filter_upwards [hae₁, hae₀, ae_openEdges h.carried hae₂, ae_openEdges h.carried hae₃,
    ae_openEdges h.carried hae₄, ae_openEdges h.carried (partition_estimates hd hpc).1] with
    a happrox hzero hm₁ hm₂ hdensity hP
  have hX₁ : X₁ a ≤ c * Y a := (hle₁ a).trans (hYle a)
  have hX₀ : X₀ a ≤ c * Y a := (hle₀ a).trans (hYle a)
  have hM₁ : M₁ (openEdges a) ≤ c * Y a := (hleM₁ a).trans (hYle a)
  have hM₂ : M₂ (openEdges a) ≤ c * Y a := (hleM₂ a).trans (hYle a)
  have hM₃ : M₃ (openEdges a) ≤ c * Y a := (hleM₃ a).trans (hYle a)
  refine ⟨hP, ?_⟩
  intro hU
  refine ⟨?_, ?_, ?_, ?_⟩
  · have H : EnvCubeHarmonicApproximationAt a (uniqueInfiniteComponent hU) A (min α 1) K (X₁ a) :=
      (happrox hU).mono_exponent hA hK (hX₁1 a) (min_le_left α 1)
    intro R hR u hu
    obtain ⟨happ, hclose, hosc⟩ := H R ((mul_le_mul_of_nonneg_left hX₁ (by linarith)).trans hR) u hu
    exact ⟨happ.mono_scale hX₁, fun r hr hrR => hclose r (hX₁.trans hr) hrR,
      fun r hr hrR c' => hosc r (hX₁.trans hr) hrR c'⟩
  · intro R hR u hu r hr hrR
    exact hzero hU R (by linarith) u hu r (hX₀.trans hr) hrR
  · intro R hR
    have hR1 : 1 ≤ R := (hY1 a).trans ((hYle a).trans hR)
    have ht : (d : ℝ) / (d + d) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    obtain ⟨hsize, hmo₁, hmo₂⟩ := cube_boundsD (ω := openEdges a) (β := (1 / 2 : ℝ)) (t := (d : ℝ))
      (by norm_num) (by norm_num) ht hR1 (hM₁.trans hR) (hM₂.trans hR) (hM₂.trans hR)
      (fun m hm => (hm₁ m hm).1) (fun m hm => (hm₂ m hm).1) (fun m hm => (hm₂ m hm).2)
    have hsize' : ∀ y : Vertex d,
        dist (latticeEuclideanEmbedding y) (latticeEuclideanEmbedding (0 : Vertex d)) < R →
          (3 : ℝ) ^ (partitionCube (openEdges a) y).scale ≤ 9 * Real.sqrt R := by
      intro y hy
      simpa only [Real.sqrt_eq_rpow] using hsize y hy
    have hRd : 1296 * (d : ℝ) ≤ R := by
      have hcY : c ≤ c * Y a := le_mul_of_one_le_right hcpos.le (hY1 a)
      dsimp [c] at hcY
      linarith
    have hsq : 36 * Real.sqrt d ≤ Real.sqrt R := by
      rw [← Real.sqrt_mul_self (by positivity : (0 : ℝ) ≤ 36 * Real.sqrt d)]
      apply Real.sqrt_le_sqrt
      have he : (36 * Real.sqrt d) * (36 * Real.sqrt d) = 1296 * d := by
        rw [show (36 * Real.sqrt d) * (36 * Real.sqrt d) = 1296 * (Real.sqrt d * Real.sqrt d) by
            ring,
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
    have hle := infiniteClusterCount_le_card_clusterCubePoints hU (0 : Vertex d) hj
    exact hcount.trans (by exact_mod_cast hle)

end Rigidity.Conductance
