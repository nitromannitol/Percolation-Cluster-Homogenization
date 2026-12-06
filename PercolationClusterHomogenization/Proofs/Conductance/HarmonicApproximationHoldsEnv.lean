import PercolationClusterHomogenization.Proofs.Conductance.HarmonicApproximationASEnv
import PercolationClusterHomogenization.Proofs.Conductance.HarmonicDistASEnv
import PercolationClusterHomogenization.Proofs.Conductance.CoarseBoundASEnv

/-!
# Lemma 7.1 of Armstrong and Dario in every dimension, with conductances

For `d ≥ 2`, `𝔭_c(d) < 𝔭 < 1` and conductances in `{0} ∪ [λ, 1]`, with no further hypothesis: the
estimates on triadic cubes of the proof of Lemma 7.1 (`envCubeEstimatesAS_holds`: (7.7) from
Theorem 1 with conductances, the comparison (7.8) and the bound of Step 2) and Lemma 7.1 in the form
of the proof of Lemma 7.3 (`envCubeHarmonicApproximation_holds`).

The weighted version of `Proofs/Regularity/GeneralOrderZeroHolds.lean`, with `L = 3 √d`. The scales
of the three estimates are combined as in the unit file: `envCubeCoarseComparisonAS_holds` and
`envCubeCoarseBoundAS_holds` have scales that are functions of the open edges (`IsOsBond`), whose
maximum is transported to the law of the environment by `IsOsBond.comp_openEdges`, and
`envCubeHarmonicDistAS_holds` has a scale for the law of the environment, so that the maximum is
taken with `IsOs.max_explicit` and `s, θ` are explicit and independent of `P₀`. The constants
`C₁, K₂, K₃, α` are those of the three statements (with the factors `λ⁻¹` of their docstrings).
-/

namespace Rigidity.Conductance

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.External Rigidity.Percolation
open Rigidity.Proofs.S2 Rigidity.Proofs.Regularity

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **The estimates on cubes of the proof of Lemma 7.1** with conductances, in dimension `d ≥ 2`,
for `𝔭_c(d) < 𝔭 < 1`, with `L = 3 √d`. -/
theorem envCubeEstimatesAS_holds [NeZero d] (hd : 2 ≤ d) (lam : Set.Ioc (0 : ℝ) 1)
    {prob : unitInterval} (hpc : criticalProbability d < (prob : ℝ))
    (hp1 : (prob : ℝ) < 1) : EnvCubeEstimatesAS d lam prob := by
  have hd0 : 0 < d := by omega
  obtain ⟨s₁, θ₁, C₁, α, hs₁, hθ₁, hC₁, hα, hae₁⟩ := envCubeHarmonicDistAS_holds hd lam hpc hp1
  obtain ⟨s₂, θ₂, K₂, hs₂, hθ₂, hK₂, X₂, hX₂m, hX₂0, hX₂os, hae₂⟩ :=
    envCubeCoarseComparisonAS_holds hd lam hpc hp1
  obtain ⟨s₃, θ₃, K₃, hs₃, hθ₃, hK₃, X₃, hX₃m, hX₃0, hX₃os, hae₃⟩ :=
    envCubeCoarseBoundAS_holds hd lam hpc hp1
  obtain ⟨θ₂₃, hθ₂₃, h23⟩ := Rigidity.Dirichlet.IsOsBond.exists_max hs₂ hs₃ hθ₂ hθ₃ hX₂m hX₃m
    hX₂os hX₃os
  have hsd1 : 1 ≤ Real.sqrt d := by
    rw [Real.le_sqrt (by norm_num) (by positivity), one_pow]; exact_mod_cast hd0
  have hX23m : Measurable fun ω : Configuration d => max (X₂ ω) (X₃ ω) := hX₂m.max hX₃m
  refine ⟨min (min s₂ s₃) s₁, isOsMaxScale (min s₂ s₃) s₁ θ₂₃ θ₁, 3 * Real.sqrt d, C₁, K₂, K₃, α,
    lt_min (lt_min hs₂ hs₃) hs₁, isOsMaxScale_pos hθ₂₃, by linarith, by linarith, hC₁, hK₂, hK₃,
    hα, fun P₀ h hp => ?_⟩
  obtain ⟨X₁, hX₁m, hX₁0, hX₁os, hX₁ae⟩ := hae₁ P₀ h hp
  refine ⟨fun a => max (max (X₂ (openEdges a)) (X₃ (openEdges a))) (X₁ a),
    (hX23m.comp measurable_openEdges).max hX₁m, fun a => (hX₁0 a).trans (le_max_right _ _),
    IsOs.max_explicit (lt_min hs₂ hs₃) hs₁ hθ₂₃ hθ₁ (hX23m.comp measurable_openEdges) hX₁m
      (by subst hp; exact IsOsBond.comp_openEdges h.carried hX23m h23) hX₁os, ?_⟩
  filter_upwards [hX₁ae, hae₂ P₀ h hp, hae₃ P₀ h hp] with a hω₁ hω₂ hω₃ hU R u hu j hj hjR
  have hj1 : X₁ a ≤ 3 ^ j := (le_max_right _ _).trans hj
  have hj2 : X₂ (openEdges a) ≤ 3 ^ j := ((le_max_left _ _).trans (le_max_left _ _)).trans hj
  have hj3 : X₃ (openEdges a) ≤ 3 ^ j := ((le_max_right _ _).trans (le_max_left _ _)).trans hj
  have h3j : (0 : ℝ) ≤ 3 ^ (j + 3) := by positivity
  have hjR1 : Real.sqrt d * 3 ^ (j + 3) ≤ R := by
    have := mul_nonneg (Real.sqrt_nonneg (d : ℝ)) h3j
    linarith
  have hjR4 : Real.sqrt d * 3 ^ (j + 4) ≤ R := by
    rw [pow_succ]; linarith
  exact ⟨hω₁ hU R u hu j hj1 hjR4, hω₂ hU R u hu j hj2 hjR1, hω₃ hU R u hu j hj3 hjR1⟩

/-- **Armstrong–Dario, Lemma 7.1, in dimension `d ≥ 2`, with conductances in `{0} ∪ [λ, 1]`**, with
no hypothesis other than `𝔭_c(d) < 𝔭 < 1`. -/
theorem envCubeHarmonicApproximation_holds [NeZero d] (hd : 2 ≤ d) (lam : Set.Ioc (0 : ℝ) 1) :
    EnvCubeHarmonicApproximation d lam :=
  envCubeHarmonicApproximation_of_cubeEstimates hd
    (fun _ hpc hp1 => envCubeEstimatesAS_holds hd lam hpc hp1)
    fun _ hpc _ => cubePartitionSizeScale_holds hd hpc

end Rigidity.Conductance
