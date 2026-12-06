import PercolationClusterHomogenization.Proofs.Conductance.OrderZeroEnv
import PercolationClusterHomogenization.Proofs.Conductance.HarmonicApproximationASEnv
import PercolationClusterHomogenization.Proofs.Regularity.GeneralOrderZeroInput
import PercolationClusterHomogenization.Proofs.Conductance.DensityUniquenessLeOne

/-!
# The order-zero decay in every dimension from Lemma 7.1, with conductances

The weighted version of `orderZeroDecay_of_cubeHarmonicApproximation`
(`Proofs/Regularity/GeneralOrderZeroInput.lean`): from Lemma 7.1 with conductances
(`EnvCubeHarmonicApproximation d lam`) and the density of the infinite cluster in cubes, above a
minimal scale `𝒳 ≤ O_s(θ)` for the law of the environment, every `u` `a`-harmonic on `𝒞_∞ ∩ B_R`,
`2 𝒳 ≤ R`, is within `K' (r / R) ‖u‖_{L̲²(𝒞_∞ ∩ B_R)}` of one constant on every `𝒞_∞ ∩ B_r`,
`𝒳 ≤ r ≤ R / 2`.

The proof is that of the unit file with `exists_envCubeOrderZeroDecay`. The constants
`s, θ, K'` are chosen before the law `P₀` (`K'` depends on `d, A, α, K, κ` only); the scale is
`A² max(X, a max(M, 1), c₁)` with `X` the scale of Lemma 7.1 (a function of the environment) and
`M` the scale of the density of the cluster (a function of the open edges, transported by
`IsOsBond.comp_openEdges`), combined with `IsOs.max_explicit`.
-/

namespace Rigidity.Conductance

open Finset MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.External Rigidity.Proofs.S2
open Rigidity.Proofs.Regularity Rigidity.Percolation

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **The order-zero decay with constants, with conductances**, from Lemma 7.1 with conductances in
dimension `d` (the weighted version of `orderZeroDecay_of_cubeHarmonicApproximation`). -/
theorem envOrderZeroDecay_of_cubeHarmonicApproximation [NeZero d] (hd : 2 ≤ d)
    (hHA : EnvCubeHarmonicApproximation d lam) (p : unitInterval)
    (hpc : criticalProbability d < (p : ℝ)) (hp1 : (p : ℝ) ≤ 1) :
    ∃ (s θ C : ℝ), 0 < s ∧ 0 < θ ∧ 0 < C ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀), openProbability P₀ = p →
      ∃ X : Environment d lam → ℝ, Measurable X ∧ (∀ a, 0 ≤ X a) ∧
        IsOs (environmentLaw d lam P₀ h.carried) X s θ ∧
        ∀ᵐ a ∂environmentLaw d lam P₀ h.carried,
          ∃ _h : HasUniqueInfiniteOpenComponent (openEdges a),
            ∀ h' : HasUniqueInfiniteOpenComponent (openEdges a), ∀ R : ℝ, 2 * X a ≤ R →
              ∀ u : uniqueInfiniteComponent h' → ℝ,
                IsEnvHarmonicInBall a (uniqueInfiniteComponent h') R u →
                ∃ c : ℝ, ∀ r : ℝ, X a ≤ r → r ≤ R / 2 →
                  componentBallL2 (uniqueInfiniteComponent h') 0 r (u - fun _ => c) ≤
                    C * (r / R) * componentBallL2 (uniqueInfiniteComponent h') 0 R u := by
  obtain ⟨s₁, θ₁, A, α, K, hs₁, hθ₁, hA, hα, hK, hHAP⟩ := hHA p hpc hp1
  have hθp : 0 < theta d p := Rigidity.Percolation.theta_pos_of_criticalProbability_lt d p hpc
  obtain ⟨s₂, C₂, hs₂, hC₂, hcube⟩ := exists_clusterCubeDensity_of_concentration hd p
    (cluster_density_concentration_le_one d hd p hpc hp1) (3 * Real.sqrt d + 3)
  obtain ⟨M, hMm, hM0, hMos, hMae⟩ := hcube 0
  set a₀ := 6 * Real.sqrt d + 6 with hadef
  have ha0 : 0 < a₀ := by rw [hadef]; positivity
  set κ := theta d p / 2 * (2 / a₀) ^ d with hκdef
  have hκ : 0 < κ := by rw [hκdef]; positivity
  obtain ⟨c₁, K', hc₁, hK', hdecay⟩ :=
    exists_envCubeOrderZeroDecay (d := d) (lam := lam) hA hα hK hκ
  have hA0 : 0 < A := by linarith
  have hc₁0 : 0 < c₁ := lt_of_lt_of_le one_pos hc₁
  -- the minimal scale of the open edges
  have hM1 := IsOsBond.max hs₂ hC₂ (by positivity) hMm measurable_const hMos
    (isOsBond_const (p := p) (d := d) one_pos hs₂)
  have hMa := IsOsBond.const_mul ha0 hM1
  have hMam : Measurable fun ω : Configuration d => a₀ * max (M ω) 1 :=
    (hMm.max measurable_const).const_mul a₀
  have h3 := isOsBond_const (p := p) (d := d) hc₁0 hs₂
  obtain ⟨θZ, hθZ, hZos⟩ := Rigidity.Dirichlet.IsOsBond.exists_max hs₂ hs₂ (by positivity)
    (by positivity) hMam measurable_const hMa h3
  have hZm : Measurable fun ω : Configuration d => max (a₀ * max (M ω) 1) c₁ :=
    hMam.max measurable_const
  have hsZ : 0 < min s₂ s₂ := lt_min hs₂ hs₂
  refine ⟨min (min s₂ s₂) s₁, A ^ 2 * isOsMaxScale (min s₂ s₂) s₁ θZ θ₁, K', lt_min hsZ hs₁,
    by have := isOsMaxScale_pos (s := min s₂ s₂) (s' := s₁) (θ' := θ₁) hθZ; positivity, hK',
    fun P₀ h hp => ?_⟩
  subst hp
  obtain ⟨X, hXm, hX1, hXos, hXae⟩ := hHAP P₀ h rfl
  have hYe : ∀ a : Environment d lam,
      A ^ 2 * max (max (X a) (a₀ * max (M (openEdges a)) 1)) c₁ =
        A ^ 2 * max (max (a₀ * max (M (openEdges a)) 1) c₁) (X a) := fun a => by ac_rfl
  refine ⟨fun a => A ^ 2 * max (max (a₀ * max (M (openEdges a)) 1) c₁) (X a),
    ((hZm.comp measurable_openEdges).max hXm).const_mul _, fun a => ?_,
    IsOs.const_mul (by positivity : (0 : ℝ) < A ^ 2)
      (IsOs.max_explicit hsZ hs₁ hθZ hθ₁ (hZm.comp measurable_openEdges) hXm
        (IsOsBond.comp_openEdges h.carried hZm hZos) hXos), ?_⟩
  · exact mul_nonneg (sq_nonneg _) (hc₁0.le.trans ((le_max_right _ _).trans (le_max_left _ _)))
  have hUae : ∀ᵐ ω ∂latticeBondLaw d (openProbability P₀), ω ∈ uniqueInfiniteComponentEvent d :=
    (ae_iff_measure_eq (measurableSet_uniqueInfiniteComponentEvent d).nullMeasurableSet).2
      (by rw [measure_univ]
          exact supercritical_bond_uniqueness_le_one d hd _ hpc hp1)
  filter_upwards [ae_openEdges h.carried hUae, hXae, ae_openEdges h.carried hMae] with
    a hU hω₁ hω₂
  refine ⟨hU, fun h' => ?_⟩
  have hdens : ∀ t : ℝ, a₀ * max (M (openEdges a)) 1 ≤ t →
      κ * t ^ d ≤ (componentEuclideanBall (uniqueInfiniteComponent h') 0 t).card := by
    intro t ht
    have := card_ball_ge_of_clusterCubeDensity_pow _ (by positivity) (hω₂ h') ht
    rw [hκdef]; exact this
  intro R hR u hu
  rw [← hYe a] at hR ⊢
  exact hdecay (uniqueInfiniteComponent h') (X a) (a₀ * max (M (openEdges a)) 1) (hX1 a)
    (hω₁ h') hdens R hR u hu

end Rigidity.Conductance
