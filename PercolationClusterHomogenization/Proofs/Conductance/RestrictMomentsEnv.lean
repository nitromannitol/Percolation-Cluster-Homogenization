import PercolationClusterHomogenization.Proofs.Conductance.RestrictMajorantEnv
import PercolationClusterHomogenization.Proofs.Conductance.CubeNuLowerBoundMean
import PercolationClusterHomogenization.Proofs.Conductance.Integrability
import PercolationClusterHomogenization.Proofs.Cluster.GeneralRestrictMoments

/-!
# Measurable majorants of the quantity of Lemma 5.5 with second moments, with conductances

The weighted version of `Proofs/Cluster/GeneralRestrictMoments.lean`. The majorants of
`envCubeMuRestrictError_le_sizeSum` and `envCubeNuRestrictError_le_sizeSum` are measurable
functions of the open edges through the sizes of the partition cubes, whose moments under the law of
the open edges (`exists_integral_sum_stoppingSize_pow_le`) are transported to the environment law
(`integrable_comp_openEdges`, `integral_comp_openEdges`). Their second moments are at most
`C |q|⁴ |U|²` (`exists_envCubeMuRestrictError_majorant`,
`exists_envCubeNuRestrictError_majorant`). **Constants:** `c = 16 d² (d² C₃²) C₃²` of the unit
majorant of `μ` becomes `16 d² (λ⁻² d² C₃²) C₃²` and `c = 4 d² 3^d C₃²` of `ν` becomes
`16 d³ λ⁻¹ C₃²`, the constants of `envCubeMuRestrictError_le_sizeSum` and
`envCubeNuRestrictError_le_sizeSum`; the rest of the proofs is the unit one.
-/

open MeasureTheory LatticeProb.Percolation Rigidity.Percolation Rigidity.External
  Rigidity.Proofs.Cluster
open scoped BigOperators Classical ENNReal

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **The measurable majorant of Lemma 5.5 for `μ`, uniformly**: `C` is chosen before `P₀`. -/
theorem exists_envCubeMuRestrictError_majorant_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ 
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ (U : TriadicCube d) (n : ℕ), n ≤ U.scale → ∀ q : Fin d → ℝ,
      ∃ M : Environment d lam → ℝ≥0∞, Measurable M ∧
        (∀ᵐ a ∂(environmentLaw d lam P₀ h.carried),
          ENNReal.ofReal (envCubeMuRestrictError a U n q) ≤ M a) ∧
        ∫⁻ a, M a ^ 2 ∂(environmentLaw d lam P₀ h.carried) ≤
          C * ENNReal.ofReal (∑ i, q i ^ 2) ^ 2 * (U.toIntegerCube.vertices.card : ℝ≥0∞) ^ 2 := by
  have hd0 : 0 < d := by omega
  obtain ⟨θ, hθ, hmom⟩ := exists_integral_sum_stoppingSize_pow_le hd hpc
  set c : ℝ := 16 * d ^ 2 * ((lam : ℝ)⁻¹ ^ 2 * (d * d * coarseGradConstant d ^ 2)) *
    coarseGradConstant d ^ 2 with hc
  have hc0 : 0 ≤ c := by
    have : (0 : ℝ) ≤ (lam : ℝ)⁻¹ := inv_nonneg.2 lam.2.1.le
    positivity
  set τ : ℕ := 4 * (2 * d - 1) with hτ
  set Cτ : ℝ := 2 * (τ.factorial : ℝ) * θ ^ τ with hCτ
  have hCτ0 : 0 ≤ Cτ := by positivity
  refine ⟨ENNReal.ofReal (c ^ 2 * Cτ), ENNReal.ofReal_ne_top, fun P₀ h hp U n hn q => ?_⟩
  subst hp
  set P : ℝ := ∑ i, q i ^ 2 with hP
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun i _ => sq_nonneg (q i)
  set N : ℝ := (U.toIntegerCube.vertices.card : ℝ) with hN
  have hNvol : N = U.latticeVolume := U.card_toIntegerCube_vertices
  have hN0 : 0 < N := by rw [hNvol]; exact U.latticeVolume_pos
  set M : Environment d lam → ℝ≥0∞ := fun a => ENNReal.ofReal
    (c * P * partitionSizeSum (openEdges a) U.toIntegerCube.vertices (2 * d - 1) ^ 2 /
      U.latticeVolume) with hMdef
  refine ⟨M, ?_, ?_, ?_⟩
  · exact ENNReal.measurable_ofReal.comp ((measurable_const.mul
      (((measurable_partitionSizeSum _ _).comp measurable_openEdges).pow_const 2)).div_const _)
  · filter_upwards [ae_partitionEvent_environmentLaw h] with a hPa
    exact ENNReal.ofReal_le_ofReal (envCubeMuRestrictError_le_sizeSum hd0 hPa hn q)
  · have hint0 := (hmom τ U.toIntegerCube.vertices).1
    have hint2 := (hmom τ U.toIntegerCube.vertices).2
    have hint := integrable_comp_openEdges h hint0
    have hpt : ∀ a, M a ^ 2 ≤ ENNReal.ofReal ((c * P / N) ^ 2 * N ^ 3 *
        ∑ x ∈ U.toIntegerCube.vertices,
          TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) x ^ τ) := by
      intro a
      rw [hMdef]
      dsimp only
      rw [← ENNReal.ofReal_pow (by
        have := partitionSizeSum_nonneg (ω := openEdges a) U.toIntegerCube.vertices (2 * d - 1)
        have := U.latticeVolume_pos
        positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h4 := partitionSizeSum_pow_four_le (openEdges a) U.toIntegerCube.vertices (2 * d - 1)
      rw [← hNvol]
      have e : (c * P * partitionSizeSum (openEdges a) U.toIntegerCube.vertices
          (2 * d - 1) ^ 2 / N) ^ 2 = (c * P / N) ^ 2 *
            partitionSizeSum (openEdges a) U.toIntegerCube.vertices (2 * d - 1) ^ 4 := by
        ring
      rw [e]
      have hcp : 0 ≤ (c * P / N) ^ 2 := sq_nonneg _
      calc (c * P / N) ^ 2 * partitionSizeSum (openEdges a) U.toIntegerCube.vertices
            (2 * d - 1) ^ 4
          ≤ (c * P / N) ^ 2 * (N ^ 3 * partitionSizeSum (openEdges a)
              U.toIntegerCube.vertices (4 * (2 * d - 1))) := mul_le_mul_of_nonneg_left h4 hcp
        _ = (c * P / N) ^ 2 * N ^ 3 * ∑ x ∈ U.toIntegerCube.vertices,
              TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) x ^ τ := by
            rw [partitionSizeSum]
            ring
    set μ := environmentLaw d lam P₀ h.carried with hμ
    calc ∫⁻ a, M a ^ 2 ∂μ
        ≤ ∫⁻ a, ENNReal.ofReal ((c * P / N) ^ 2 * N ^ 3 * ∑ x ∈ U.toIntegerCube.vertices,
            TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) x ^ τ) ∂μ :=
          lintegral_mono hpt
      _ = ENNReal.ofReal (∫ a, (c * P / N) ^ 2 * N ^ 3 * ∑ x ∈ U.toIntegerCube.vertices,
            TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) x ^ τ ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
            (ae_of_all _ fun a => mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ =>
              pow_nonneg (TriadicCube.stoppingSize_nonneg _ _) _))).symm
      _ ≤ ENNReal.ofReal ((c * P / N) ^ 2 * N ^ 3 * (Cτ * N)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left
            ((integral_comp_openEdges h hint0).le.trans hint2) (by positivity)
      _ = ENNReal.ofReal (c ^ 2 * Cτ) * ENNReal.ofReal P ^ 2 *
            (U.toIntegerCube.vertices.card : ℝ≥0∞) ^ 2 := by
          have e : (c * P / N) ^ 2 * N ^ 3 * (Cτ * N) = c ^ 2 * Cτ * P ^ 2 * N ^ 2 := by
            field_simp
          rw [e, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_pow hP0, ENNReal.ofReal_pow hN0.le, hN, ENNReal.ofReal_natCast]

/-- **A measurable majorant of the quantity of Lemma 5.5 for `μ` with conductances and a second
moment**: `E[M²] ≤ C |q|⁴ |U|²`. -/
theorem exists_envCubeMuRestrictError_majorant [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (U : TriadicCube d) (n : ℕ), n ≤ U.scale → ∀ q : Fin d → ℝ,
      ∃ M : Environment d lam → ℝ≥0∞, Measurable M ∧
        (∀ᵐ a ∂(environmentLaw d lam P₀ h.carried),
          ENNReal.ofReal (envCubeMuRestrictError a U n q) ≤ M a) ∧
        ∫⁻ a, M a ^ 2 ∂(environmentLaw d lam P₀ h.carried) ≤
          C * ENNReal.ofReal (∑ i, q i ^ 2) ^ 2 * (U.toIntegerCube.vertices.card : ℝ≥0∞) ^ 2 := by
  obtain ⟨C, hC, H⟩ :=
    exists_envCubeMuRestrictError_majorant_unif (lam := lam) h.two_le h.supercritical
  exact ⟨C, hC, H P₀ h rfl⟩


/-- **The measurable majorant of Lemma 5.5 for `ν`, uniformly**: `C` is chosen before `P₀`. -/
theorem exists_envCubeNuRestrictError_majorant_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ 
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ (U : TriadicCube d) (n : ℕ), n ≤ U.scale → ∀ ξ : Fin d → ℝ,
      ∃ M : Environment d lam → ℝ≥0∞, Measurable M ∧
        (∀ᵐ a ∂(environmentLaw d lam P₀ h.carried),
          ENNReal.ofReal (envCubeNuRestrictError a U n ξ) ≤ M a) ∧
        ∫⁻ a, M a ^ 2 ∂(environmentLaw d lam P₀ h.carried) ≤
          C * ENNReal.ofReal ((∑ i, |ξ i|) ^ 2) ^ 2 *
            (U.toIntegerCube.vertices.card : ℝ≥0∞) ^ 2 := by
  have hd0 : 0 < d := by omega
  obtain ⟨θ, hθ, hmom⟩ := exists_integral_sum_stoppingSize_pow_le hd hpc
  set c : ℝ := 16 * d ^ 3 * (lam : ℝ)⁻¹ * coarseGradConstant d ^ 2 with hc
  have hc0 : 0 ≤ c := by
    have : (0 : ℝ) ≤ (lam : ℝ)⁻¹ := inv_nonneg.2 lam.2.1.le
    positivity
  set τ : ℕ := 2 * (2 * d - 1) with hτ
  set Cτ : ℝ := 2 * (τ.factorial : ℝ) * θ ^ τ with hCτ
  have hCτ0 : 0 ≤ Cτ := by positivity
  refine ⟨ENNReal.ofReal (c ^ 2 * Cτ), ENNReal.ofReal_ne_top, fun P₀ h hp U n hn ξ => ?_⟩
  subst hp
  set P : ℝ := (∑ i, |ξ i|) ^ 2 with hP
  have hP0 : 0 ≤ P := sq_nonneg _
  set N : ℝ := (U.toIntegerCube.vertices.card : ℝ) with hN
  have hN0 : 0 < N := by
    rw [hN, U.card_toIntegerCube_vertices]
    exact U.latticeVolume_pos
  set M : Environment d lam → ℝ≥0∞ := fun a => ENNReal.ofReal
    (c * P * partitionSizeSum (openEdges a) U.toIntegerCube.vertices (2 * d - 1)) with hMdef
  refine ⟨M, ?_, ?_, ?_⟩
  · exact ENNReal.measurable_ofReal.comp (measurable_const.mul
      ((measurable_partitionSizeSum _ _).comp measurable_openEdges))
  · filter_upwards [ae_partitionEvent_environmentLaw h] with a hPa
    exact ENNReal.ofReal_le_ofReal (envCubeNuRestrictError_le_sizeSum hd0 hPa hn ξ)
  · have hint0 := (hmom τ U.toIntegerCube.vertices).1
    have hint2 := (hmom τ U.toIntegerCube.vertices).2
    have hint := integrable_comp_openEdges h hint0
    have hpt : ∀ a, M a ^ 2 ≤ ENNReal.ofReal ((c * P) ^ 2 * N *
        ∑ x ∈ U.toIntegerCube.vertices,
          TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) x ^ τ) := by
      intro a
      rw [hMdef]
      dsimp only
      rw [← ENNReal.ofReal_pow (by
        have := partitionSizeSum_nonneg (ω := openEdges a) U.toIntegerCube.vertices (2 * d - 1)
        positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 := partitionSizeSum_pow_two_le (openEdges a) U.toIntegerCube.vertices (2 * d - 1)
      have hcp : 0 ≤ (c * P) ^ 2 := sq_nonneg _
      calc (c * P * partitionSizeSum (openEdges a) U.toIntegerCube.vertices (2 * d - 1)) ^ 2
          = (c * P) ^ 2 *
            partitionSizeSum (openEdges a) U.toIntegerCube.vertices (2 * d - 1) ^ 2 := by ring
        _ ≤ (c * P) ^ 2 * (N * partitionSizeSum (openEdges a) U.toIntegerCube.vertices
            (2 * (2 * d - 1))) := mul_le_mul_of_nonneg_left h2 hcp
        _ = (c * P) ^ 2 * N * ∑ x ∈ U.toIntegerCube.vertices,
              TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) x ^ τ := by
            rw [partitionSizeSum]
            ring
    set μ := environmentLaw d lam P₀ h.carried with hμ
    calc ∫⁻ a, M a ^ 2 ∂μ
        ≤ ∫⁻ a, ENNReal.ofReal ((c * P) ^ 2 * N * ∑ x ∈ U.toIntegerCube.vertices,
            TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) x ^ τ) ∂μ :=
          lintegral_mono hpt
      _ = ENNReal.ofReal (∫ a, (c * P) ^ 2 * N * ∑ x ∈ U.toIntegerCube.vertices,
            TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) x ^ τ ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
            (ae_of_all _ fun a => mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ =>
              pow_nonneg (TriadicCube.stoppingSize_nonneg _ _) _))).symm
      _ ≤ ENNReal.ofReal ((c * P) ^ 2 * N * (Cτ * N)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left
            ((integral_comp_openEdges h hint0).le.trans hint2) (by positivity)
      _ = ENNReal.ofReal (c ^ 2 * Cτ) * ENNReal.ofReal P ^ 2 *
            (U.toIntegerCube.vertices.card : ℝ≥0∞) ^ 2 := by
          have e : (c * P) ^ 2 * N * (Cτ * N) = c ^ 2 * Cτ * P ^ 2 * N ^ 2 := by ring
          rw [e, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_pow hP0, ENNReal.ofReal_pow hN0.le, hN, ENNReal.ofReal_natCast]

/-- **A measurable majorant of the quantity of Lemma 5.5 for `ν` with conductances and a second
moment**: `E[M²] ≤ C |ξ|₁⁴ |U|²`. -/
theorem exists_envCubeNuRestrictError_majorant [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (U : TriadicCube d) (n : ℕ), n ≤ U.scale → ∀ ξ : Fin d → ℝ,
      ∃ M : Environment d lam → ℝ≥0∞, Measurable M ∧
        (∀ᵐ a ∂(environmentLaw d lam P₀ h.carried),
          ENNReal.ofReal (envCubeNuRestrictError a U n ξ) ≤ M a) ∧
        ∫⁻ a, M a ^ 2 ∂(environmentLaw d lam P₀ h.carried) ≤
          C * ENNReal.ofReal ((∑ i, |ξ i|) ^ 2) ^ 2 *
            (U.toIntegerCube.vertices.card : ℝ≥0∞) ^ 2 := by
  obtain ⟨C, hC, H⟩ :=
    exists_envCubeNuRestrictError_majorant_unif (lam := lam) h.two_le h.supercritical
  exact ⟨C, hC, H P₀ h rfl⟩


end Rigidity.Conductance
