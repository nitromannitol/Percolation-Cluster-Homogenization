import PercolationClusterHomogenization.Proofs.Conductance.OrderZeroInputEnv
import PercolationClusterHomogenization.Proofs.Conductance.HarmonicApproximationHoldsEnv
import PercolationClusterHomogenization.Proofs.Conductance.RegularityHarmonicEnv
import PercolationClusterHomogenization.Proofs.Regularity.GeneralMesoscopicDegreeZero
import PercolationClusterHomogenization.Proofs.Conductance.DensityUniquenessLeOne

/-!
# The order-zero mesoscopic excess on cluster balls, with conductances

The weighted version of `Proofs/Regularity/GeneralMesoscopicDegreeZero.lean`: linear decay of the
order-zero cluster excess for Armstrong and Dario, Lemma 7.3, for `a`-harmonic functions on the
balls of the infinite cluster, from the order-zero decay with conductances
(`envOrderZeroDecay_of_cubeHarmonicApproximation`) and Lemma 7.1 with conductances
(`envCubeHarmonicApproximation_holds`).

Subtracting a constant from an `a`-harmonic function preserves `a`-harmonicity
(`envComponentLaplacian_sub`), which gives the decay of the constant excess from that of the
functions (`envClusterBallVolumeL2_iInf_le_of_orderZeroDecay`). The density of the cluster balls
(`exists_clusterBallDensityAS`) is a statement about the open edges, as in the unit file. The
constants `s, θ, K` are chosen before the law `P₀`; `K = 5^d K' √(1/κ)`.
-/

namespace Rigidity.Conductance

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.External Rigidity.Proofs.S2
open Rigidity.Proofs.Regularity Rigidity.Percolation

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- An order-zero estimate for `a`-harmonic functions gives a corresponding estimate for the
constant excess (the weighted version of `clusterBallVolumeL2_iInf_le_of_orderZeroDecay`). -/
theorem envClusterBallVolumeL2_iInf_le_of_orderZeroDecay {ea : Environment d lam}
    (C : OpenComponent (openEdges ea)) {κ K₁ r R : ℝ} (hκ : 0 < κ) (hK₁ : 0 < K₁)
    (hr1 : 1 ≤ r) (hR0 : 0 < R)
    (hcard : κ * R ^ d ≤ (componentEuclideanBall C 0 R).card)
    (hdecay : ∀ v : C → ℝ, IsEnvHarmonicInBall ea C R v →
      ∃ c : ℝ, componentBallL2 C 0 r (v - fun _ => c) ≤
        K₁ * (r / R) * componentBallL2 C 0 R v)
    (u : C → ℝ) (hu : IsEnvHarmonicInBall ea C R u) :
    (⨅ a : ℝ, clusterBallVolumeL2 C r (u - fun _ => a)) ≤
      (5 : ℝ) ^ d * K₁ * Real.sqrt (1 / κ) * (r / R) *
        (⨅ a : ℝ, clusterBallVolumeL2 C R (u - fun _ => a)) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hfactor : 0 ≤ (5 : ℝ) ^ d * K₁ * Real.sqrt (1 / κ) * (r / R) := by positivity
  rw [Real.mul_iInf_of_nonneg hfactor]
  apply le_ciInf
  intro b
  have hb : IsEnvHarmonicInBall ea C R (u - fun _ => b) := by
    intro x hx hnb
    rw [envComponentLaplacian_sub, hu x hx hnb]
    simp [envComponentLaplacian]
  obtain ⟨c, hcr⟩ := hdecay (u - fun _ => b) hb
  have he : (u - fun _ => b) - (fun _ => c) = u - (fun _ => b + c) := by
    funext x
    simp only [Pi.sub_apply]
    ring
  rw [he] at hcr
  calc
    (⨅ a : ℝ, clusterBallVolumeL2 C r (u - fun _ => a)) ≤
        clusterBallVolumeL2 C r (u - fun _ => b + c) := clusterBallVolumeL2_iInf_le C r u (b + c)
    _ ≤ 5 ^ d * componentBallL2 C 0 r (u - fun _ => b + c) :=
      clusterBallVolumeL2_le_five_pow C hr1 _
    _ ≤ 5 ^ d * (K₁ * (r / R) * componentBallL2 C 0 R (u - fun _ => b)) :=
      mul_le_mul_of_nonneg_left hcr (by positivity)
    _ ≤ 5 ^ d * (K₁ * (r / R) *
        (Real.sqrt (1 / κ) * clusterBallVolumeL2 C R (u - fun _ => b))) := by
      gcongr
      exact componentBallL2_le_of_card_pow C hR0 hκ hcard _
    _ = _ := by ring

/-- The density of the balls of the infinite cluster above a scale `L ≤ O_s(θ)`, a function of the
open edges (the unit statement, which is private in `GeneralMesoscopicDegreeZero.lean`). -/
theorem exists_clusterBallDensityAS [NeZero d] (hd : 2 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < (p : ℝ)) (hp1 : (p : ℝ) ≤ 1) :
    ∃ κ s θ : ℝ, 0 < κ ∧ 0 < s ∧ 0 < θ ∧
      ∃ X : Configuration d → ℝ, Measurable X ∧ (∀ ω, 1 ≤ X ω) ∧ IsOsBond d p X s θ ∧
        ∀ᵐ ω ∂latticeBondLaw d p, ∀ h : HasUniqueInfiniteOpenComponent ω,
          ∀ R : ℝ, X ω ≤ R →
            κ * R ^ d ≤ (componentEuclideanBall (uniqueInfiniteComponent h) 0 R).card := by
  have hθp : 0 < theta d p := Rigidity.Percolation.theta_pos_of_criticalProbability_lt d p hpc
  obtain ⟨s, θ, hs, hθ, hdensity⟩ := exists_clusterCubeDensity_of_concentration hd p
    (cluster_density_concentration_le_one d hd p hpc hp1) (3 * Real.sqrt d + 3)
  obtain ⟨M, hMm, -, hMos, hMae⟩ := hdensity 0
  set a : ℝ := 6 * Real.sqrt d + 6 with hadef
  have ha : 1 ≤ a := by rw [hadef]; linarith [Real.sqrt_nonneg (d : ℝ)]
  have ha0 : 0 < a := one_pos.trans_le ha
  set κ : ℝ := theta d p / 2 * (2 / a) ^ d with hκdef
  have hκ : 0 < κ := by
    rw [hκdef]
    exact mul_pos (div_pos hθp (by norm_num)) (pow_pos (div_pos (by norm_num) ha0) d)
  have hconst := isOsBond_const (d := d) (p := p) one_pos hs
  have hc : (0 : ℝ) < 1 * 3 ^ (1 / s) := by positivity
  have hM1os := IsOsBond.max hs hθ hc hMm measurable_const hMos hconst
  let L : Configuration d → ℝ := fun ω => a * max (M ω) 1
  have hLm : Measurable L := (hMm.max measurable_const).const_mul a
  have hL1 : ∀ ω, 1 ≤ L ω := fun ω =>
    ha.trans (le_mul_of_one_le_right ha0.le (le_max_right _ _))
  have hθL : 0 < a * (max θ (1 * 3 ^ (1 / s)) * (4 : ℝ) ^ (1 / s)) :=
    mul_pos ha0 (mul_pos (hθ.trans_le (le_max_left _ _)) (by positivity))
  refine ⟨κ, s, _, hκ, hs, hθL, L, hLm, hL1, IsOsBond.const_mul ha0 hM1os, ?_⟩
  filter_upwards [hMae] with ω hM
  intro h R hR
  have hR' : (6 * Real.sqrt d + 6) * max (M ω) 1 ≤ R := hR
  rw [hκdef, hadef]
  exact card_ball_ge_of_clusterCubeDensity_pow (uniqueInfiniteComponent h)
    (div_nonneg hθp.le (by norm_num)) (hM h) hR'

/-- **Linear decay of the order-zero cluster excess for Armstrong and Dario, Lemma 7.3, with
conductances.** The constants `s, θ, K` are chosen before the law `P₀` of occupation probability
`𝔭`; the scale `𝒳 ≤ O_s(θ)` is for the law of the environment. -/
theorem envMesoscopicDegreeZeroAt_holds [NeZero d] (hd : 2 ≤ d) (lam : Set.Ioc (0 : ℝ) 1)
    {p : unitInterval} (hpc : criticalProbability d < (p : ℝ)) (hp1 : (p : ℝ) ≤ 1) :
    ∃ s θ K : ℝ, 0 < s ∧ 0 < θ ∧ 0 < K ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀), openProbability P₀ = p →
      ∃ X : Environment d lam → ℝ, Measurable X ∧ (∀ a, 1 ≤ X a) ∧
        IsOs (environmentLaw d lam P₀ h.carried) X s θ ∧
        ∀ᵐ a ∂environmentLaw d lam P₀ h.carried,
          ∀ hU : HasUniqueInfiniteOpenComponent (openEdges a),
          ∀ R : ℝ, 2 * X a ≤ R → ∀ u : uniqueInfiniteComponent hU → ℝ,
            IsEnvHarmonicInBall a (uniqueInfiniteComponent hU) R u →
            ∀ r : ℝ, X a ≤ r → r ≤ R / 2 →
              (⨅ c : ℝ, clusterBallVolumeL2 (uniqueInfiniteComponent hU) r (u - fun _ => c)) ≤
                K * (r / R) *
                  (⨅ c : ℝ,
                    clusterBallVolumeL2 (uniqueInfiniteComponent hU) R (u - fun _ => c)) := by
  obtain ⟨s₁, θ₁, K₁, hs₁, hθ₁, hK₁, hYP⟩ :=
    envOrderZeroDecay_of_cubeHarmonicApproximation hd (envCubeHarmonicApproximation_holds hd lam)
      p hpc hp1
  obtain ⟨κ, s₂, θL, hκ, hs₂, hθL, L, hLm, hL1, hLos, hLae⟩ :=
    exists_clusterBallDensityAS hd hpc hp1
  refine ⟨min s₁ s₂, isOsMaxScale s₁ s₂ θ₁ θL, 5 ^ d * K₁ * Real.sqrt (1 / κ), lt_min hs₁ hs₂,
    isOsMaxScale_pos hθ₁, by positivity, fun P₀ h hp => ?_⟩
  subst hp
  obtain ⟨Y, hYm, hY0, hYos, hYae⟩ := hYP P₀ h rfl
  refine ⟨fun a => max (Y a) (L (openEdges a)), hYm.max (hLm.comp measurable_openEdges),
    fun a => (hL1 _).trans (le_max_right _ _),
    IsOs.max_explicit hs₁ hs₂ hθ₁ hθL hYm (hLm.comp measurable_openEdges) hYos
      (IsOsBond.comp_openEdges h.carried hLm hLos), ?_⟩
  filter_upwards [hYae, ae_openEdges h.carried hLae] with a hY hL
  intro hU R hR u hu r hr hrR
  let C := uniqueInfiniteComponent hU
  have hr1 : 1 ≤ r := (hL1 (openEdges a)).trans ((le_max_right _ _).trans hr)
  have hR0 : 0 < R := by linarith [hL1 (openEdges a), le_max_right (Y a) (L (openEdges a))]
  have hYle : Y a ≤ max (Y a) (L (openEdges a)) := le_max_left _ _
  have hXR : max (Y a) (L (openEdges a)) ≤ R := by
    linarith [hL1 (openEdges a), le_max_right (Y a) (L (openEdges a))]
  have hLle : L (openEdges a) ≤ R := (le_max_right _ _).trans hXR
  have hcard : κ * R ^ d ≤ (componentEuclideanBall C 0 R).card := hL hU R hLle
  obtain ⟨_, hYdecay⟩ := hY
  apply envClusterBallVolumeL2_iInf_le_of_orderZeroDecay C hκ hK₁ hr1 hR0 hcard _ u hu
  intro v hv
  have hYR : 2 * Y a ≤ R := by linarith
  obtain ⟨c, hc⟩ := hYdecay hU R hYR v hv
  exact ⟨c, hc r (hYle.trans hr) hrR⟩

end Rigidity.Conductance
