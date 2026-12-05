import PercolationClusterHomogenization.Proofs.Conductance.CubeNuLowerBoundMean
import PercolationClusterHomogenization.Proofs.Conductance.CubeMuUpperBound

/-!
# The expectation of `-μ` on resolved triadic cubes with conductances

The weighted analogue of `Proofs/Percolation/GeneralDim/CubeMuMoment.lean`. By the upper bound
`-μ(U, q) ≤ d C₃² λ⁻¹ |q|₁² |U|⁻¹ ∑_{z ∈ C_*(U)} s_z^{2d-2}` (Lemma 4.4, `neg_envCubeMu_le`) and
the moments of the partition sizes, which are functions of the occupied edges and so have the unit
law under `latticeBondLaw d (openProbability P₀)` (`integral_comp_openEdges`),

`E[-μ(U, q); partition event, U resolved] ≤ C |q|₁²`

uniformly in the triadic cube `U` (Armstrong and Dario, (4.16), in expectation). The only change
with respect to the unit statement is the constant, `C = d C₃² λ⁻¹ M` in place of `d C₃² M`, where
the factor `λ⁻¹` comes from `neg_envCubeMu_le`.
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped Classical ENNReal

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **Expectation of `-μ` with conductances** (Armstrong and Dario, Lemma 4.4 and (4.16), in
expectation): the unit statement under the environment law, with the constant multiplied by
`λ⁻¹`. -/
theorem exists_lintegral_neg_envCubeMu_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : TriadicCube d) (q : Fin d → ℝ),
      ∫⁻ a, (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) U then
          ENNReal.ofReal (-envCubeMu a U q) else 0) ∂(environmentLaw d lam P₀ h.carried) ≤
        ENNReal.ofReal (C * (∑ i, |q i|) ^ 2) := by
  have hd := h.two_le
  have hpc := h.supercritical
  have hd0 : 0 < d := by omega
  have hlam : 0 < (lam : ℝ) := lam.2.1
  obtain ⟨θ, hθ, hmom⟩ := exists_integral_sum_stoppingSize_pow_le hd hpc
  set M := 2 * ((2 * (d - 1)).factorial : ℝ) * θ ^ (2 * (d - 1))
  have hM : 0 ≤ M := by positivity
  refine ⟨d * coarseGradConstant d ^ 2 * (lam : ℝ)⁻¹ * M, by positivity, fun U q => ?_⟩
  set μ := environmentLaw d lam P₀ h.carried
  have hvol := U.latticeVolume_pos
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = d * coarseGradConstant d ^ 2 * (lam : ℝ)⁻¹ * (∑ i, |q i|) ^ 2 /
      U.latticeVolume := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨f, hf⟩ : ∃ f : Configuration d → ℝ, f = fun ω => ∑ z ∈ U.toIntegerCube.vertices,
      TriadicCube.stoppingSize (TriadicCube.goodCubes ω) z ^ (2 * (d - 1)) := ⟨_, rfl⟩
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => by
    rw [hf]; exact Finset.sum_nonneg fun z _ => pow_nonneg (stoppingSize_nonneg _ _) _
  have hfi : Integrable f (latticeBondLaw d (openProbability P₀)) := by
    rw [hf]; exact (hmom (2 * (d - 1)) _).1
  have hfb : ∫ ω, f ω ∂(latticeBondLaw d (openProbability P₀)) ≤ M * U.latticeVolume := by
    rw [hf]
    refine ((hmom (2 * (d - 1)) _).2).trans (le_of_eq ?_)
    rw [U.card_toIntegerCube_vertices]
  have hfi' : Integrable (fun a : Environment d lam => f (openEdges a)) μ :=
    integrable_comp_openEdges h hfi
  have hfb' : ∫ a : Environment d lam, f (openEdges a) ∂μ ≤ M * U.latticeVolume := by
    rw [integral_comp_openEdges h hfi]
    exact hfb
  have hpoint : ∀ a : Environment d lam,
      (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) U then
        ENNReal.ofReal (-envCubeMu a U q) else 0) ≤ ENNReal.ofReal (K * f (openEdges a)) := by
    intro a
    split_ifs with hU
    · apply ENNReal.ofReal_le_ofReal
      have h1 := neg_envCubeMu_le hd0 hU.1 hU.2 q
      have hC1 : ∑ z ∈ crossingClusterVertices (openEdges a) U,
          ((3 : ℝ) ^ (partitionCube (openEdges a) z).scale) ^ (2 * (d - 1)) ≤
            f (openEdges a) := by
        rw [hf]
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun z _ _ => by positivity).trans (le_of_eq (Finset.sum_congr rfl fun z _ => ?_))
        rw [stoppingSize_goodCubes_eq hU.1 z]
      have h2 : d * coarseGradConstant d ^ 2 * (lam : ℝ)⁻¹ * (∑ i, |q i|) ^ 2 *
          (∑ z ∈ crossingClusterVertices (openEdges a) U,
            ((3 : ℝ) ^ (partitionCube (openEdges a) z).scale) ^ (2 * (d - 1))) /
              U.latticeVolume ≤ K * f (openEdges a) := by
        rw [hK, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hC1 (by positivity))
          hvol.le
      exact h1.trans h2
    · exact bot_le
  calc ∫⁻ a, (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) U then
        ENNReal.ofReal (-envCubeMu a U q) else 0) ∂μ
      ≤ ∫⁻ a, ENNReal.ofReal (K * f (openEdges a)) ∂μ := lintegral_mono hpoint
    _ = ENNReal.ofReal (∫ a, K * f (openEdges a) ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal (hfi'.const_mul K)
          (ae_of_all _ fun a => mul_nonneg hK0 (hf0 _))).symm
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [integral_const_mul]
        have h' := mul_le_mul_of_nonneg_left hfb' hK0
        have e : K * (M * U.latticeVolume) =
            d * coarseGradConstant d ^ 2 * (lam : ℝ)⁻¹ * M * (∑ i, |q i|) ^ 2 := by
          rw [hK]
          field_simp
        linarith only [h', e]

end Rigidity.Conductance
