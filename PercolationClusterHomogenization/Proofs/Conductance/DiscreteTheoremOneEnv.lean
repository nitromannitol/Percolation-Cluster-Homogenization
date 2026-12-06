import PercolationClusterHomogenization.Proofs.Conductance.TheoremOneHoldsEnv

/-!
# Theorem 1 with conductances in `{0} ∪ [λ, 1]`: the discrete homogenized solution

The weighted version of `cubeHomogenizationError_holds` and of
`canonicalCubeHomogenizationError_holds` (`Proofs/Dirichlet/GeneralScaleForms.lean`): Armstrong and
Dario, Theorem 1 (AD18.tex:428–455) with the homogenized solution `u_hom` the discrete harmonic
function on the lattice cube `□_m` (the unit statement `CubeHomogenizationError`), for the
conductances in `{0} ∪ [λ, 1]`.

* `EnvCubeHomogenizationError d lam prob p'` is the unit statement with the substitutions of part H:
  the constants `s, α, C` are chosen before the law `P₀` and depend only on `d, λ, 𝔭, p'`; for each
  law with occupation probability `𝔭`, `ā = envAhom h = σ I` with `C⁻¹ ≤ σ ≤ C`; the scale
  `𝒳 ≤ O_s(C)` is for the law of the environment; the hypothesis on `u` is harmonicity for
  `−∇·a∇` on `C_*(□_m)` (`envCubeHarmonic`); `M = cubeGradNorm` is the norm of `∇u 1_{a ≠ 0}`, which
  does not involve the conductances. The discrete homogenized solution has the unit conductances:
  its harmonicity and energy are those of the lattice `ℤ^d`, and `ā` enters only through `σ`.
* `envCubeHomogenizationError_holds` is unconditional (`2 ≤ d`, `𝔭_c(d) < 𝔭`, `p' > 2`). It is
  obtained from the canonical form `EnvCanonicalCubeHomogenizationError` (constants before the law,
  `c ≤ σ ≤ c⁻¹`) at the `c` of `exists_envAhom_unif_bounds`, by taking `C` as the maximum of the
  constant of the canonical form and `c⁻¹`.
* `envCanonicalCubeHomogenizationError_holds` is the unconditional canonical form: with `c` from
  `exists_envAhom_unif_bounds` it is the chain of `envCubeContinuumHomogenizationError_holds`
  (`envMesoscopicConvergence_of_unif`, `envBoundNUnif_of_h59`, `exists_envH59_unif`,
  `envMinimalScalesUnif_holds`).
-/

open MeasureTheory LatticeProb LatticeHC LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External Rigidity.Dirichlet
open scoped Matrix

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **Armstrong and Dario, Theorem 1 (AD18.tex:428–455), conductances in `{0} ∪ [λ, 1]`, with the
discrete homogenized solution.** The statement `EnvCubeContinuumHomogenizationError` with the
continuum solution `u_hom` replaced by a lattice function harmonic for the unit conductances in the
interior of `□_m`, equal to `u` on `C_*(□_m)` outside the interior, with the energy bound (1.14) in
the form `|□_m|⁻¹ ∑_{edges in □_m} |∇u_hom|² ≤ C M²` and the `L²` bound (1.15), `M = cubeGradNorm`.
The constants `s, α, C` are chosen before the law `P₀` and depend only on `d, λ, 𝔭, p'`;
`C⁻¹ ≤ σ ≤ C` for `ā = σ I`; `𝒳 ≤ O_s(C)`. As in the unit statement, the conclusions
`PartitionEvent` and `PartitionResolved` hold above the scale `𝒳`. -/
def EnvCubeHomogenizationError (d : ℕ) [NeZero d] (lam : Set.Ioc (0 : ℝ) 1)
    (prob : unitInterval) (p' : ℝ) : Prop :=
  ∃ s α C : ℝ, 0 < s ∧ 0 < α ∧ 0 < C ∧
    ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀), openProbability P₀ = prob →
    ∃ σ : ℝ, C⁻¹ ≤ σ ∧ σ ≤ C ∧ envAhom h = σ • (1 : Matrix (Fin d) (Fin d) ℝ) ∧
    ∃ X : Environment d lam → ℝ, Measurable X ∧ (∀ a, 0 ≤ X a) ∧
      IsOs (environmentLaw d lam P₀ h.carried) X s C ∧
      ∀ᵐ a ∂environmentLaw d lam P₀ h.carried, ∀ m : ℕ, X a ≤ 3 ^ m →
        PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) ⟨m, 0⟩ ∧
          ∀ u : Vertex d → ℝ,
            (fun x : ↥(crossingClusterVertices (openEdges a) ⟨m, 0⟩) => u x) ∈
              envCubeHarmonic a ⟨m, 0⟩ →
            ∃ uHom : Vertex d → ℝ,
              (∀ x ∈ cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube,
                condLaplacian (constCond fun _ => (1 : ℝ)) uHom x = 0) ∧
              (∀ x ∈ crossingClusterVertices (openEdges a) ⟨m, 0⟩,
                x ∉ cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube → uHom x = u x) ∧
              innerEdgeEnergy (constCond fun _ => (1 : ℝ)) (⟨m, 0⟩ : TriadicCube d).toIntegerCube
                  uHom / ((3 : ℝ) ^ m) ^ d ≤ C * cubeGradNorm (openEdges a) m p' u ^ 2 ∧
              (3 : ℝ) ^ (-(m : ℝ)) *
                  √((∑ x ∈ crossingClusterVertices (openEdges a) ⟨m, 0⟩,
                      (u x - uHom x) ^ 2) / ((3 : ℝ) ^ m) ^ d) ≤
                C * (3 : ℝ) ^ (-(α * m)) * cubeGradNorm (openEdges a) m p' u

/-- The canonical form of Theorem 1 with conductances yields the existential form, given the uniform
bounds `c ≤ σ ≤ c⁻¹` on `ā = σ I`: the constant `C` is the maximum of the constant of the canonical
form and `c⁻¹`. -/
theorem EnvCanonicalCubeHomogenizationError.toEnvCubeHomogenizationError [NeZero d]
    {prob : unitInterval} {p' c : ℝ} (hc : 0 < c) {hd : 0 < d}
    (hσ : ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ σ : ℝ,
        envAhom h = σ • (1 : Matrix (Fin d) (Fin d) ℝ) → c ≤ σ ∧ σ ≤ c⁻¹)
    (hcan : EnvCanonicalCubeHomogenizationError d lam prob p' c hd) :
    EnvCubeHomogenizationError d lam prob p' := by
  obtain ⟨s, α, C, hs, hα, hC, hcan⟩ := hcan
  have hCC : C ≤ max C c⁻¹ := le_max_left _ _
  have hC' : 0 < max C c⁻¹ := lt_of_lt_of_le hC hCC
  refine ⟨s, α, max C c⁻¹, hs, hα, hC', fun P₀ h hp => ?_⟩
  obtain ⟨σ, hσ0, hAσ⟩ := exists_envAhom_eq_smul_one h
  obtain ⟨hcσ, hσc⟩ := hσ P₀ h hp σ hAσ
  refine ⟨σ, ?_, hσc.trans (le_max_right _ _), hAσ, ?_⟩
  · calc (max C c⁻¹)⁻¹ ≤ c := by
          rw [inv_le_comm₀ hC' hc]; exact le_max_right _ _
      _ ≤ σ := hcσ
  obtain ⟨X, hXm, hX0, hXos, hX⟩ := hcan P₀ h hp σ hcσ hσc hAσ
  refine ⟨X, hXm, hX0, IsOs.mono_scale hs hC hCC hXm hXos, ?_⟩
  filter_upwards [hX] with a ha m hm
  obtain ⟨hP, hU, hu⟩ := ha m hm
  refine ⟨hP, hU, fun u hu' => ?_⟩
  obtain ⟨hlap, hbd, he, hl2⟩ := hu u hu'
  refine ⟨_, hlap, hbd, he.trans ?_, hl2.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right hCC (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC
      (Real.rpow_nonneg (by norm_num) _)) (cubeGradNorm_nonneg _ _ _ _)

/-- **The canonical form of Theorem 1 with conductances, unconditional**: there is `c ∈ (0, 1]` with
`c ≤ σ ≤ c⁻¹` whenever `ā = σ I` (for every law with occupation probability `𝔭`), and the canonical
form holds at this `c`. -/
theorem envCanonicalCubeHomogenizationError_holds [NeZero d] (hd : 2 ≤ d)
    (lam : Set.Ioc (0 : ℝ) 1) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) {p' : ℝ} (hp' : 2 < p') :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      (∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
        openProbability P₀ = prob → ∀ σ : ℝ,
          envAhom h = σ • (1 : Matrix (Fin d) (Fin d) ℝ) → c ≤ σ ∧ σ ≤ c⁻¹) ∧
      EnvCanonicalCubeHomogenizationError d lam prob p' c (by omega) := by
  obtain ⟨c, hc, hc1, hσ⟩ := exists_envAhom_unif_bounds (lam := lam) hd hpc
  exact ⟨c, hc, hc1, hσ, envCanonicalCubeHomogenizationError_of_inputs hd hc hc1
    (envMesoscopicConvergence_of_unif hc (envBoundNUnif_of_h59 hd hpc (exists_envH59_unif hd hpc)))
    (envMinimalScalesUnif_holds hd hpc) hp'⟩

/-- **Theorem 1 with conductances in `{0} ∪ [λ, 1]`, with the discrete homogenized solution**
(Armstrong and Dario, Theorem 1, AD18.tex:428–455), for every `𝔭_c(d) < 𝔭` and every exponent
`p' > 2`, with no further hypothesis. -/
theorem envCubeHomogenizationError_holds [NeZero d] (hd : 2 ≤ d)
    (lam : Set.Ioc (0 : ℝ) 1) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) {p' : ℝ} (hp' : 2 < p') :
    EnvCubeHomogenizationError d lam prob p' := by
  obtain ⟨c, hc, -, hσ, hcan⟩ := envCanonicalCubeHomogenizationError_holds hd lam hpc hp'
  exact hcan.toEnvCubeHomogenizationError hc hσ

end Rigidity.Conductance
