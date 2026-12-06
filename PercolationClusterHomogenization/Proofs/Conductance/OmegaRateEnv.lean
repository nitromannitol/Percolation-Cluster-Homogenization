import PercolationClusterHomogenization.Proofs.Conductance.OmegaRateUnifEnv
import PercolationClusterHomogenization.Proofs.Conductance.OmegaRateLemmasEnv
import PercolationClusterHomogenization.Proofs.Conductance.OmegaBadUnifEnv
import PercolationClusterHomogenization.Proofs.Conductance.OmegaStepOne
import PercolationClusterHomogenization.Proofs.Conductance.OmegaDecayIteration
import PercolationClusterHomogenization.Proofs.Conductance.FlatnessMuExpectEnv
import PercolationClusterHomogenization.Proofs.Conductance.FlatnessNuExpectEnv
import PercolationClusterHomogenization.Proofs.Conductance.TauDefects
import PercolationClusterHomogenization.Proofs.Conductance.AhomIsotropic

/-!
# Lemma 5.9 of Armstrong and Dario in every dimension, with conductances

The weighted version of `Proofs/Cluster/GeneralOmegaRate.lean` (its parts that depend on the
final flatness theorem of `μ`; the rest is in `OmegaRateLemmasEnv.lean`) and of `exists_h59` of
`Proofs/Cluster/GeneralSectionFive.lean`. With `r = 3^{-1/4}`, there are `C` and `N` such that for
`n ≥ N`

`D_n ≤ C rⁿ + C ∑_{l ≤ n} 3^{l - n} τ_l`

(`exists_envCubeOmegaD_le_decay`), with `D_n = envCubeOmegaD h n`, `τ_l = envCubeTau h l`, under
the environment law of `SourceAssumptions`. The term `i` of `D_n` is the expectation of
`envCubeOmegaX` at `p = eᵢ`, `q = ā_n eᵢ`; its bound (`exists_envCubeOmegaD_term_le`) is the unit
one with the weighted inputs: `integral_envCubeOmegaX_le` with the cap scale `⌊n / 4d⌋`, the
flatness errors of `ν` and of `μ` (`exists_lintegral_envCubeNuFlatness_le`,
`exists_lintegral_envCubeMuFlatness_le`), the energy of the differences of the maximizers of `ν`
(`exists_integral_envNuDefectMajorant_le` with the increments of `ν`), the bad event
(`exists_integral_envOmegaBad_le`) and Lemma 5.4 (`exists_lintegral_envCubeMuDefect_le_tau`).
Finally `exists_envH59` states the result in the form `h59` of
`envCubeMuLimit_eq_envAhom_of_decay`, with `σ₉ = 3^{-1/4}` and `ρ₉ = 1/3`.

**Constant changes:** `λ` enters through the weighted inputs, through `envOmegaRateConst`
(deterministic part) and through the Caccioppoli constant of the flatness term, which carries
`λ⁻¹` (`envCaccioppoliFactor_mul_le`): `C_f = 192 d 3^d λ⁻¹ (C_ν σ² + C_μ R_x)` replaces
`192 d 3^d (C_ν σ² + C_μ R_x)`. The structure of the proof is unchanged.
-/

open MeasureTheory Filter Topology LatticeProb LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External Rigidity.Proofs.Cluster
open scoped BigOperators Classical ENNReal Matrix

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **Lemma 5.9 of Armstrong and Dario, uniformly**: `C` and `N` are chosen before `P₀`. -/
theorem exists_envCubeOmegaD_le_decay_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ,
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ n, N ≤ n → envCubeOmegaD h n ≤
      C * (1 / √(√(3 : ℝ))) ^ n +
        C * ∑ l ∈ Finset.range (n + 1), (1 / 3 : ℝ) ^ (n - l) * envCubeTau h l := by
  obtain ⟨K₁, K₂, hK₁, hK₂, N, hT⟩ := exists_envCubeOmegaD_term_le_unif hd hpc
  refine ⟨d * (K₁ + K₂), mul_nonneg (Nat.cast_nonneg d) (add_nonneg hK₁ hK₂), N,
    fun P₀ h hp n hn => ?_⟩
  subst hp
  have hT := hT P₀ h rfl
  set r : ℝ := (1 / √(√(3 : ℝ))) ^ n with hr
  set Sτ : ℝ := ∑ l ∈ Finset.range (n + 1), (1 / 3 : ℝ) ^ (n - l) * envCubeTau h l
    with hSτ
  have hr0 : 0 ≤ r := by positivity
  have hS0 : 0 ≤ Sτ :=
    Finset.sum_nonneg fun l _ => mul_nonneg (by positivity) (envCubeTau_nonneg h l)
  have hterm : ∀ i : Fin d, envCubeNuMean h n (Pi.single i 1) +
      envCubeMuMean h n (envCubeAhomFinite h n *ᵥ Pi.single i 1) -
        (envCubeAhomFinite h n *ᵥ Pi.single i 1) i ≤ (K₁ + K₂) * (r + Sτ) := by
    intro i
    have hi := hT n hn i
    rw [one_div_sqrt_sqrt_three_pow, ← hr, ← hSτ] at hi
    have := mul_nonneg hK₁ hS0
    have := mul_nonneg hK₂ hr0
    linarith
  unfold envCubeOmegaD
  calc ∑ i : Fin d, (envCubeNuMean h n (Pi.single i 1) +
        envCubeMuMean h n (envCubeAhomFinite h n *ᵥ Pi.single i 1) -
          (envCubeAhomFinite h n *ᵥ Pi.single i 1) i)
      ≤ ∑ _i : Fin d, (K₁ + K₂) * (r + Sτ) := Finset.sum_le_sum fun i _ => hterm i
    _ = d * (K₁ + K₂) * r + d * (K₁ + K₂) * Sτ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **Lemma 5.9 of Armstrong and Dario** (display (5.25), every dimension `d ≥ 2`), with
conductances: there are `C` and `N` with `D_n ≤ C 3^{-n/4} + C ∑_{l ≤ n} 3^{l-n} τ_l` for `n ≥ N`.
The printed statement has `3^{-n s}` for some `s(d, 𝔭) > 0`; here `s = 1/4`, written `(1/√√3)ⁿ`. -/
theorem exists_envCubeOmegaD_le_decay [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ n, N ≤ n → envCubeOmegaD h n ≤
      C * (1 / √(√(3 : ℝ))) ^ n +
        C * ∑ l ∈ Finset.range (n + 1), (1 / 3 : ℝ) ^ (n - l) * envCubeTau h l := by
  obtain ⟨C, hC, N, H⟩ :=
    exists_envCubeOmegaD_le_decay_unif (lam := lam) h.two_le h.supercritical
  exact ⟨C, hC, N, H P₀ h rfl⟩

/-- **Lemma 5.9 of Armstrong and Dario in the form `h59`, uniformly**: the constants `C₉`,
`σ₉`, `ρ₉` and `N₉` are chosen before `P₀`. -/
theorem exists_envH59_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ C₉ σ₉ ρ₉ : ℝ, ∃ N₉ : ℕ, 0 ≤ C₉ ∧ 0 ≤ σ₉ ∧ σ₉ < 1 ∧ 0 ≤ ρ₉ ∧ ρ₉ < 1 ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ n, N₉ ≤ n → envCubeOmegaD h n ≤
        C₉ * σ₉ ^ n + C₉ * ∑ l ∈ Finset.range (n + 1), ρ₉ ^ (n - l) * envCubeTau h l := by
  obtain ⟨C, hC, N, hN⟩ := exists_envCubeOmegaD_le_decay_unif (lam := lam) hd hpc
  exact ⟨C, 1 / √(√(3 : ℝ)), 1 / 3, N, hC, by positivity, one_div_sqrt_sqrt_three_lt_one,
    by norm_num, by norm_num, hN⟩

/-- **Lemma 5.9 of Armstrong and Dario in the form `h59`, with conductances**: constants `C₉ ≥ 0`,
`σ₉ = 3^{-1/4}`, `ρ₉ = 1/3` and `N₉` with `D_n ≤ C₉ σ₉ⁿ + C₉ ∑_{l ≤ n} ρ₉^{n-l} τ_l` for
`n ≥ N₉`, the hypothesis `h59` of `envCubeMuLimit_eq_envAhom_of_decay`. -/
theorem exists_envH59 [NeZero d] {P₀ : ProbabilityMeasure ℝ} (h : SourceAssumptions d lam P₀) :
    ∃ C₉ σ₉ ρ₉ : ℝ, ∃ N₉ : ℕ, 0 ≤ C₉ ∧ 0 ≤ σ₉ ∧ σ₉ < 1 ∧ 0 ≤ ρ₉ ∧ ρ₉ < 1 ∧
      ∀ n, N₉ ≤ n → envCubeOmegaD h n ≤
        C₉ * σ₉ ^ n + C₉ * ∑ l ∈ Finset.range (n + 1), ρ₉ ^ (n - l) * envCubeTau h l := by
  obtain ⟨C₉, σ₉, ρ₉, N₉, h1, h2, h3, h4, h5, H⟩ :=
    exists_envH59_unif (lam := lam) h.two_le h.supercritical
  exact ⟨C₉, σ₉, ρ₉, N₉, h1, h2, h3, h4, h5, H P₀ h rfl⟩

end Rigidity.Conductance
