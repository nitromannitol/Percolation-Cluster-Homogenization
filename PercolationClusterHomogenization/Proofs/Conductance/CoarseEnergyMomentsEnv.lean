import PercolationClusterHomogenization.Proofs.Conductance.CubeNuEnergyDefect
import PercolationClusterHomogenization.Proofs.Conductance.CubeNuEnergyDefectUnifEnv
import PercolationClusterHomogenization.Proofs.Conductance.CubeNuLowerBoundMean
import PercolationClusterHomogenization.Proofs.Conductance.CubeMuUpperBound
import PercolationClusterHomogenization.Proofs.Cluster.GeneralCoarseEnergyMoments

/-!
# The expected energy of the coarsened maximizers of `ν` with conductances

The weighted version of `Proofs/Cluster/GeneralCoarseEnergyMoments.lean`: Armstrong and Dario,
display (4.25), in expectation, in every dimension `d ≥ 2`. For every `a ≥ 1` there is `C < ∞` such
that for every triadic cube `V` and slope `ξ`,

`E[∑_{x ∈ V} |∇[v(·, V, ξ)]_𝒫|²(x)] ≤ C |ξ|₁² |V|^{1 + 1/a}`

(`exists_lintegral_coarse_envCubeNuSolution_le`), where `v` is the maximizer of the weighted `ν`
(`envCubeNuSolution`, set to zero off the partition event and the resolved cubes) and the
expectation is under the environment law. The gradient of the coarsening is conductance-free, and
the pointwise bound `∑_V |∇[w]_𝒫|² ≤ K² X^{1/a} B(w, w)`, `X = ∑_{z ∈ V} size(z)^{(2d-1)a}`, of
the unit file (`sum_gradNormIn_coarse_sq_le_rpow`) is used as it is for the unweighted energy
`B`. The only changes are in the energy of the maximizer: `B(v, v) ≤ λ⁻¹ B_a(v, v)`
(`lam_mul_cubeForm_le_envForm`) and `B_a(v, v) = 2 |V| ν ≤ 2 d |V| |ξ|₁²` (`envCubeNu_le`), so
`B(v, v) ≤ 2 d λ⁻¹ |ξ|₁² |V|` in place of `(3^d/2) |ξ|₁² |V|`: the constant is
`C = C₃² (2 d λ⁻¹) C_τ^{1/a}` in place of `C₃² (3^d/2) C_τ^{1/a}`. The probabilistic part is the
transfer of the moments of the partition sizes, which are functions of the occupied edges, to the
environment law (`lintegral_ofReal_le_of_ae_le_partitionSizeSum`, used also for the minimizers
of `μ` in `SubcubeCrossingEnv.lean`).
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
  Rigidity.Proofs.Cluster
open scoped BigOperators Classical ENNReal

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **Transfer of an almost sure bound by a power of a moment of the partition sizes, uniformly**
(used for displays (4.24) and (4.25)): `C_τ` is chosen before `P₀`. -/
theorem lintegral_ofReal_le_of_ae_le_partitionSizeSum_unif [NeZero d]
    (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) {a : ℕ} (ha : 1 ≤ a) (τ : ℕ) :
    ∃ Cτ : ℝ, 0 ≤ Cτ ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ (S : Finset (Vertex d)) (M : ℝ), 0 ≤ M →
      ∀ Φ : Environment d lam → ℝ,
      (∀ᵐ x ∂(environmentLaw d lam P₀ h.carried),
        Φ x ≤ M * partitionSizeSum (openEdges x) S τ ^ (1 / (a : ℝ))) →
      ∫⁻ x, ENNReal.ofReal (Φ x) ∂(environmentLaw d lam P₀ h.carried) ≤
        ENNReal.ofReal (M * Cτ ^ (1 / (a : ℝ)) * (S.card : ℝ) ^ (1 / (a : ℝ))) := by
  obtain ⟨θ, hθ, hmom⟩ := exists_integral_sum_stoppingSize_pow_le hd hpc
  set Cτ : ℝ := 2 * (τ.factorial : ℝ) * θ ^ τ with hCτ
  have hCτ0 : 0 ≤ Cτ := by positivity
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  refine ⟨Cτ, hCτ0, fun P₀ h hp S M hM Φ hΦ => ?_⟩
  subst hp
  set μ := environmentLaw d lam P₀ h.carried with hμ
  set X : Environment d lam → ℝ := fun x => partitionSizeSum (openEdges x) S τ with hXdef
  have hXm : Measurable X := (measurable_partitionSizeSum S τ).comp measurable_openEdges
  have hX0 : ∀ x, 0 ≤ X x := fun x => partitionSizeSum_nonneg _ _
  have hint : Integrable (fun ω : Configuration d => partitionSizeSum ω S τ)
      (latticeBondLaw d (openProbability P₀)) := (hmom τ S).1
  have hint2 : ∫ ω, partitionSizeSum ω S τ ∂(latticeBondLaw d (openProbability P₀)) ≤
      Cτ * (S.card : ℝ) := (hmom τ S).2
  have hEX : ∫⁻ x, ENNReal.ofReal (X x) ∂μ ≤ ENNReal.ofReal (Cτ * (S.card : ℝ)) := by
    have hintE := integrable_comp_openEdges h hint
    calc ∫⁻ x, ENNReal.ofReal (X x) ∂μ = ENNReal.ofReal (∫ x, X x ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal (f := X) hintE (ae_of_all _ hX0)).symm
      _ ≤ ENNReal.ofReal (Cτ * (S.card : ℝ)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have := integral_comp_openEdges h hint
          simp only [hXdef]
          rw [this]
          exact hint2
  have hJ := lintegral_ofReal_rpow_le μ hXm hX0 (r := 1 / (a : ℝ)) (by positivity)
    (by rw [div_le_one ha0]; exact_mod_cast ha)
  have hpoint : ∀ᵐ x ∂μ, ENNReal.ofReal (Φ x) ≤
      ENNReal.ofReal M * ENNReal.ofReal (X x ^ (1 / (a : ℝ))) := by
    filter_upwards [hΦ] with x hx
    rw [← ENNReal.ofReal_mul hM]
    exact ENNReal.ofReal_le_ofReal hx
  have hCard : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
  calc ∫⁻ x, ENNReal.ofReal (Φ x) ∂μ
      ≤ ∫⁻ x, ENNReal.ofReal M * ENNReal.ofReal (X x ^ (1 / (a : ℝ))) ∂μ :=
        lintegral_mono_ae hpoint
    _ = ENNReal.ofReal M * ∫⁻ x, ENNReal.ofReal (X x ^ (1 / (a : ℝ))) ∂μ :=
        lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (hXm.pow_const _))
    _ ≤ ENNReal.ofReal M * ENNReal.ofReal (Cτ * (S.card : ℝ)) ^ (1 / (a : ℝ)) := by
        gcongr
        exact hJ.trans (ENNReal.rpow_le_rpow hEX (by positivity))
    _ = ENNReal.ofReal (M * Cτ ^ (1 / (a : ℝ)) * (S.card : ℝ) ^ (1 / (a : ℝ))) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          ← ENNReal.ofReal_mul hM, Real.mul_rpow hCτ0 hCard, mul_assoc]

/-- **Transfer of an almost sure bound by a power of a moment of the partition sizes.** For
`τ` and `a ≥ 1` there is `C_τ` such that, if `Φ ≤ M X^{1/a}` almost surely under the environment
law, with `X = ∑_{z ∈ S} size(z)^τ`, then `E[Φ] ≤ M C_τ^{1/a} |S|^{1/a}` (Jensen's inequality for
the concave power `1/a`, and the moments of the partition sizes under the bond law). -/
theorem lintegral_ofReal_le_of_ae_le_partitionSizeSum [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) {a : ℕ} (ha : 1 ≤ a) (τ : ℕ) :
    ∃ Cτ : ℝ, 0 ≤ Cτ ∧ ∀ (S : Finset (Vertex d)) (M : ℝ), 0 ≤ M →
      ∀ Φ : Environment d lam → ℝ,
      (∀ᵐ x ∂(environmentLaw d lam P₀ h.carried),
        Φ x ≤ M * partitionSizeSum (openEdges x) S τ ^ (1 / (a : ℝ))) →
      ∫⁻ x, ENNReal.ofReal (Φ x) ∂(environmentLaw d lam P₀ h.carried) ≤
        ENNReal.ofReal (M * Cτ ^ (1 / (a : ℝ)) * (S.card : ℝ) ^ (1 / (a : ℝ))) := by
  obtain ⟨Cτ, hCτ0, H⟩ :=
    lintegral_ofReal_le_of_ae_le_partitionSizeSum_unif (lam := lam) h.two_le h.supercritical ha τ
  exact ⟨Cτ, hCτ0, H P₀ h rfl⟩

/-- A maximizer `v(·, U, p)` of `ν(U, p)` for the environment `a` on the partition event and for a
resolved cube, and zero otherwise (the solutions are set to zero for the cubes outside `𝒫_*`). -/
noncomputable def envCubeNuSolution (a : Environment d lam) (U : TriadicCube d)
    (p : Fin d → ℝ) : CubeFun (openEdges a) U :=
  if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) U then
    envCubeNuMaximizer a U p else 0

/-- On the partition event the solution of `ν` is its maximizer. -/
theorem envCubeNuSolution_eq {a : Environment d lam} (hP : PartitionEvent (openEdges a))
    {U : TriadicCube d} (hU : PartitionResolved (openEdges a) U) (p : Fin d → ℝ) :
    envCubeNuSolution a U p = envCubeNuMaximizer a U p := by
  rw [envCubeNuSolution, if_pos ⟨hP, hU⟩]

/-- The unweighted energy of the maximizer of `ν` with conductances:
`B(v, v) ≤ 2 d λ⁻¹ |ξ|₁² |V|`. -/
theorem cubeForm_envCubeNuMaximizer_le (a : Environment d lam) (V : TriadicCube d)
    (ξ : Fin d → ℝ) :
    cubeForm (openEdges a) V (envCubeNuMaximizer a V ξ) (envCubeNuMaximizer a V ξ) ≤
      2 * d * (lam : ℝ)⁻¹ * (∑ i, |ξ i|) ^ 2 * V.latticeVolume := by
  have hlam : 0 < (lam : ℝ) := lam.2.1
  have hvol := V.latticeVolume_pos
  obtain ⟨hv, hvar⟩ := envCubeNuMaximizer_spec a V ξ
  have hν := envCubeNu_mul_latticeVolume_eq a ξ hv hvar
  have hle := envCubeNu_le a V ξ
  have h1 := lam_mul_cubeForm_le_envForm a V (envCubeNuMaximizer a V ξ)
  have h2 := mul_le_mul_of_nonneg_right hle hvol.le
  have h3 : (lam : ℝ) * cubeForm (openEdges a) V (envCubeNuMaximizer a V ξ)
      (envCubeNuMaximizer a V ξ) ≤ 2 * d * (∑ i, |ξ i|) ^ 2 * V.latticeVolume := by
    nlinarith
  rw [← sub_nonneg]
  have h4 : 0 ≤ (lam : ℝ)⁻¹ * (2 * d * (∑ i, |ξ i|) ^ 2 * V.latticeVolume -
      (lam : ℝ) * cubeForm (openEdges a) V (envCubeNuMaximizer a V ξ)
        (envCubeNuMaximizer a V ξ)) :=
    mul_nonneg (inv_nonneg.2 hlam.le) (sub_nonneg.2 h3)
  have e : 2 * d * (lam : ℝ)⁻¹ * (∑ i, |ξ i|) ^ 2 * V.latticeVolume -
      cubeForm (openEdges a) V (envCubeNuMaximizer a V ξ) (envCubeNuMaximizer a V ξ) =
      (lam : ℝ)⁻¹ * (2 * d * (∑ i, |ξ i|) ^ 2 * V.latticeVolume -
        (lam : ℝ) * cubeForm (openEdges a) V (envCubeNuMaximizer a V ξ)
          (envCubeNuMaximizer a V ξ)) := by
    field_simp
  rw [e]
  exact h4

/-- **The expected energy of the coarsened maximizer of `ν`, uniformly** (display (4.25)): `C`
precedes `P₀`. -/
theorem exists_lintegral_coarse_envCubeNuSolution_le_unif [NeZero d]
    (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) {a : ℕ} (ha : 1 ≤ a) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ (V : TriadicCube d) (ξ : Fin d → ℝ),
      ∫⁻ x, ENNReal.ofReal (∑ z ∈ V.toIntegerCube.vertices,
          gradNormIn (nearestNeighborGraph d) V.toIntegerCube.vertices
            (fun y => cubeExtend (openEdges x) V (envCubeNuSolution x V ξ)
              (partitionAnchor (openEdges x) y)) z ^ 2)
          ∂(environmentLaw d lam P₀ h.carried) ≤
        ENNReal.ofReal (C * (∑ i, |ξ i|) ^ 2 * V.latticeVolume *
          V.latticeVolume ^ (1 / (a : ℝ))) := by
  have hd0 : 0 < d := by omega
  have hlam : 0 < (lam : ℝ) := lam.2.1
  obtain ⟨Cτ, hCτ0, hgen⟩ :=
    lintegral_ofReal_le_of_ae_le_partitionSizeSum_unif hd hpc ha ((2 * d - 1) * a)
  set K : ℝ := coarseGradConstant d ^ 2 * (2 * d * (lam : ℝ)⁻¹) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K * Cτ ^ (1 / (a : ℝ)), by positivity, fun P₀ h hp V ξ => ?_⟩
  subst hp
  have hgen := hgen P₀ h rfl
  set P : ℝ := (∑ i, |ξ i|) ^ 2 with hP
  have hP0 : 0 ≤ P := sq_nonneg _
  have hvol := V.latticeVolume_pos
  have hM : 0 ≤ K * P * V.latticeVolume := by positivity
  refine (hgen V.toIntegerCube.vertices (K * P * V.latticeVolume) hM _ ?_).trans (le_of_eq ?_)
  · filter_upwards [ae_partitionEvent_environmentLaw h] with x hPx
    by_cases hV : PartitionResolved (openEdges x) V
    · rw [envCubeNuSolution_eq hPx hV]
      refine (sum_gradNormIn_coarse_sq_le_rpow hd0 hPx hV _ ha).trans ?_
      have hB := cubeForm_envCubeNuMaximizer_le x V ξ
      have hXr : 0 ≤ partitionSizeSum (openEdges x) V.toIntegerCube.vertices ((2 * d - 1) * a) ^
          (1 / (a : ℝ)) := Real.rpow_nonneg (partitionSizeSum_nonneg _ _) _
      calc coarseGradConstant d ^ 2 *
            (partitionSizeSum (openEdges x) V.toIntegerCube.vertices ((2 * d - 1) * a) ^
                (1 / (a : ℝ)) *
              cubeForm (openEdges x) V (envCubeNuMaximizer x V ξ) (envCubeNuMaximizer x V ξ))
          ≤ coarseGradConstant d ^ 2 *
              (partitionSizeSum (openEdges x) V.toIntegerCube.vertices ((2 * d - 1) * a) ^
                (1 / (a : ℝ)) * (2 * d * (lam : ℝ)⁻¹ * P * V.latticeVolume)) := by
            gcongr
        _ = K * P * V.latticeVolume *
            partitionSizeSum (openEdges x) V.toIntegerCube.vertices ((2 * d - 1) * a) ^
              (1 / (a : ℝ)) := by rw [hK]; ring
    · have h0 : envCubeNuSolution x V ξ = 0 := by
        rw [envCubeNuSolution, if_neg fun h' => hV h'.2]
      rw [h0]
      simp only [map_zero, Pi.zero_apply]
      have hz : ∀ y, gradNormIn (nearestNeighborGraph d) V.toIntegerCube.vertices
          (fun _ => (0 : ℝ)) y ^ 2 = 0 := fun y => by simp [gradNormIn]
      simp only [hz, Finset.sum_const_zero]
      have := Real.rpow_nonneg (partitionSizeSum_nonneg (ω := openEdges x)
        V.toIntegerCube.vertices ((2 * d - 1) * a)) (1 / (a : ℝ))
      positivity
  · rw [V.card_toIntegerCube_vertices]
    congr 1
    ring

/-- **The expected energy of the coarsened maximizer of `ν` with conductances** (Armstrong and
Dario, (4.25), in expectation, every dimension `d ≥ 2`): for every `a ≥ 1`,
`E[∑_{x ∈ V} |∇[v(·, V, ξ)]_𝒫|²(x)] ≤ C |ξ|₁² |V| |V|^{1/a}`; the constant is that of the unit
statement with `3^d/2` replaced by `2 d λ⁻¹`. -/
theorem exists_lintegral_coarse_envCubeNuSolution_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) {a : ℕ} (ha : 1 ≤ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : TriadicCube d) (ξ : Fin d → ℝ),
      ∫⁻ x, ENNReal.ofReal (∑ z ∈ V.toIntegerCube.vertices,
          gradNormIn (nearestNeighborGraph d) V.toIntegerCube.vertices
            (fun y => cubeExtend (openEdges x) V (envCubeNuSolution x V ξ)
              (partitionAnchor (openEdges x) y)) z ^ 2)
          ∂(environmentLaw d lam P₀ h.carried) ≤
        ENNReal.ofReal (C * (∑ i, |ξ i|) ^ 2 * V.latticeVolume *
          V.latticeVolume ^ (1 / (a : ℝ))) := by
  obtain ⟨C, hC0, H⟩ :=
    exists_lintegral_coarse_envCubeNuSolution_le_unif (lam := lam) h.two_le h.supercritical ha
  exact ⟨C, hC0, H P₀ h rfl⟩

end Rigidity.Conductance
