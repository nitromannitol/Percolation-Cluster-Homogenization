import PercolationClusterHomogenization.Proofs.Conductance.CubeMuConvergence
import PercolationClusterHomogenization.Proofs.Conductance.UniformMomentsEnv
import PercolationClusterHomogenization.Proofs.Conductance.UniformSubaddEnv

/-!
# Uniform approximate monotonicity of `-μ` with conductances

The constants are chosen from `d`, `λ`, a fixed `prob : unitInterval` with
`criticalProbability d < prob` and `2 ≤ d`, before the law `P₀` (carried by `{0} ∪ [λ, 1]`, with
`openProbability P₀ = prob`) is given. Each statement is the one of the weighted library with the
quantifiers reordered; the proofs are those of the originals, with the unit lemmas applied at `prob`
first and `openProbability P₀ = prob` substituted once `P₀` is introduced.

Here: `exists_lintegral_neg_envCubeMu_le_of_scale_le_unif`, from the uniform subadditivity error
and the uniform approximate stationarity.
-/

open MeasureTheory Filter Topology LatticeProb LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External
open scoped Classical ENNReal Matrix

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **Uniform approximate monotonicity of `-μ`** (constants before `P₀`). -/
theorem exists_lintegral_neg_envCubeMu_le_of_scale_le_unif [NeZero d]
    (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ (U V : TriadicCube d),
      V.scale ≤ U.scale → ∀ q : Fin d → ℝ,
      ∫⁻ a, (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) U then
          ENNReal.ofReal (-envCubeMu a U q) else 0) ∂(environmentLaw d lam P₀ h.carried) ≤
        ∫⁻ a, (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V then
          ENNReal.ofReal (-envCubeMu a V q) else 0) ∂(environmentLaw d lam P₀ h.carried) +
        C * ENNReal.ofReal ((∑ i, |q i|) ^ 2 *
          (1 / √(√((3 : ℝ) ^ V.scale)) + Real.exp (-c * (3 : ℝ) ^ V.scale))) := by
  have hd0 : 0 < d := by omega
  obtain ⟨C₁, hC₁, hsub⟩ := exists_lintegral_sum_envCubeMu_subcubes_sub_le_unif hd hpc
  obtain ⟨C₂, hC₂, c, hc, hstat⟩ := exists_lintegral_neg_envCubeMu_le_of_scale_eq_unif hd hpc
  refine ⟨ENNReal.ofReal C₁ + C₂, by finiteness, c, hc, fun P₀ h hp U V hVU q => ?_⟩
  subst hp
  have hsub := hsub P₀ h rfl
  have hstat := hstat P₀ h rfl
  set μ := environmentLaw d lam P₀ h.carried with hμ
  have hvol := U.latticeVolume_pos
  set n := V.scale with hn
  set S := U.toIntegerCube.vertices with hS
  have hpt : ∀ a : Environment d lam,
      (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) U then
        ENNReal.ofReal (-envCubeMu a U q) else 0) ≤
      ENNReal.ofReal (1 / U.latticeVolume) *
        ((if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) U then
          ENNReal.ofReal (∑ x ∈ S,
            (if PartitionResolved (openEdges a) (triadicCubeAt n x) then
              envCubeMu a (triadicCubeAt n x) q else 0) - envCubeMu a U q * U.latticeVolume)
          else 0) +
        ∑ x ∈ S, (if PartitionEvent (openEdges a) ∧
              PartitionResolved (openEdges a) (triadicCubeAt n x) then
            ENNReal.ofReal (-envCubeMu a (triadicCubeAt n x) q) else 0)) := by
    intro a
    by_cases hU : PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) U
    · rw [if_pos hU, if_pos hU]
      have hnn : ∀ x ∈ S, 0 ≤ -(if PartitionResolved (openEdges a) (triadicCubeAt n x)
          then envCubeMu a (triadicCubeAt n x) q else 0) := fun x _ => by
        split_ifs with hx
        · exact neg_nonneg.2 (envCubeMu_nonpos hd0 hU.1 hx q)
        · simp
      have hsum : ENNReal.ofReal (-∑ x ∈ S,
          (if PartitionResolved (openEdges a) (triadicCubeAt n x) then
            envCubeMu a (triadicCubeAt n x) q else 0)) =
          ∑ x ∈ S, (if PartitionEvent (openEdges a) ∧
              PartitionResolved (openEdges a) (triadicCubeAt n x) then
            ENNReal.ofReal (-envCubeMu a (triadicCubeAt n x) q) else 0) := by
        rw [← Finset.sum_neg_distrib, ENNReal.ofReal_sum_of_nonneg hnn]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : PartitionResolved (openEdges a) (triadicCubeAt n x)
        · rw [if_pos hx, if_pos ⟨hU.1, hx⟩]
        · rw [if_neg hx, if_neg fun h' => hx h'.2, neg_zero, ENNReal.ofReal_zero]
      rw [← hsum]
      set T := ∑ x ∈ S, (if PartitionResolved (openEdges a) (triadicCubeAt n x) then
        envCubeMu a (triadicCubeAt n x) q else 0)
      calc ENNReal.ofReal (-envCubeMu a U q)
          = ENNReal.ofReal (1 / U.latticeVolume *
              ((T - envCubeMu a U q * U.latticeVolume) + -T)) := by
            congr 1
            field_simp
            ring
        _ = ENNReal.ofReal (1 / U.latticeVolume) *
            ENNReal.ofReal ((T - envCubeMu a U q * U.latticeVolume) + -T) :=
            ENNReal.ofReal_mul (by positivity)
        _ ≤ ENNReal.ofReal (1 / U.latticeVolume) *
            (ENNReal.ofReal (T - envCubeMu a U q * U.latticeVolume) + ENNReal.ofReal (-T)) :=
            mul_le_mul' le_rfl ENNReal.ofReal_add_le
    · rw [if_neg hU]
      exact zero_le
  have hcard : ((S.card : ℕ) : ℝ≥0∞) = ENNReal.ofReal U.latticeVolume := by
    rw [← U.card_toIntegerCube_vertices, ENNReal.ofReal_natCast]
  have hinv : ENNReal.ofReal (1 / U.latticeVolume) * ENNReal.ofReal U.latticeVolume = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hvol.ne', ENNReal.ofReal_one]
  set s := (∑ i, |q i|) ^ 2 with hs
  have hs0 : 0 ≤ s := by positivity
  set A := ∫⁻ a, (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V then
    ENNReal.ofReal (-envCubeMu a V q) else 0) ∂μ
  have hX : ENNReal.ofReal (C₁ * s * U.latticeVolume / √(√((3 : ℝ) ^ n))) =
      ENNReal.ofReal U.latticeVolume * (ENNReal.ofReal C₁ *
        ENNReal.ofReal (s / √(√((3 : ℝ) ^ n)))) := by
    rw [← ENNReal.ofReal_mul hC₁, ← ENNReal.ofReal_mul hvol.le]
    congr 1
    ring
  have hXZ : ENNReal.ofReal (s * (1 / √(√((3 : ℝ) ^ n)) + Real.exp (-c * (3 : ℝ) ^ n))) =
      ENNReal.ofReal (s / √(√((3 : ℝ) ^ n))) +
        ENNReal.ofReal (s * Real.exp (-c * (3 : ℝ) ^ n)) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have hmeas : ∀ x ∈ S, Measurable fun a : Environment d lam =>
      (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) (triadicCubeAt n x) then
        ENNReal.ofReal (-envCubeMu a (triadicCubeAt n x) q) else 0) :=
    fun x _ => measurable_envCubeMu_indicator _ q
  calc ∫⁻ a, (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) U then
        ENNReal.ofReal (-envCubeMu a U q) else 0) ∂μ
      ≤ ∫⁻ a, ENNReal.ofReal (1 / U.latticeVolume) *
        ((if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) U then
          ENNReal.ofReal (∑ x ∈ S,
            (if PartitionResolved (openEdges a) (triadicCubeAt n x) then
              envCubeMu a (triadicCubeAt n x) q else 0) - envCubeMu a U q * U.latticeVolume)
          else 0) +
        ∑ x ∈ S, (if PartitionEvent (openEdges a) ∧
              PartitionResolved (openEdges a) (triadicCubeAt n x) then
            ENNReal.ofReal (-envCubeMu a (triadicCubeAt n x) q) else 0)) ∂μ :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (1 / U.latticeVolume) *
        (∫⁻ a, (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) U then
          ENNReal.ofReal (∑ x ∈ S,
            (if PartitionResolved (openEdges a) (triadicCubeAt n x) then
              envCubeMu a (triadicCubeAt n x) q else 0) - envCubeMu a U q * U.latticeVolume)
          else 0) ∂μ +
        ∑ x ∈ S, ∫⁻ a, (if PartitionEvent (openEdges a) ∧
              PartitionResolved (openEdges a) (triadicCubeAt n x) then
            ENNReal.ofReal (-envCubeMu a (triadicCubeAt n x) q) else 0) ∂μ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_right _ (Finset.measurable_sum _ hmeas), lintegral_finsetSum _ hmeas]
    _ ≤ ENNReal.ofReal (1 / U.latticeVolume) *
        (ENNReal.ofReal (C₁ * s * U.latticeVolume / √(√((3 : ℝ) ^ n))) +
          ∑ _x ∈ S, (A + C₂ * ENNReal.ofReal (s * Real.exp (-c * (3 : ℝ) ^ n)))) := by
        gcongr with x hx
        · exact hsub U n hVU q
        · exact hstat V (triadicCubeAt n x) (scale_triadicCubeAt n x).symm q
    _ = (ENNReal.ofReal (1 / U.latticeVolume) * ENNReal.ofReal U.latticeVolume) *
        (ENNReal.ofReal C₁ * ENNReal.ofReal (s / √(√((3 : ℝ) ^ n))) +
          (A + C₂ * ENNReal.ofReal (s * Real.exp (-c * (3 : ℝ) ^ n)))) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard, hX]
        ring
    _ = A + (ENNReal.ofReal C₁ * ENNReal.ofReal (s / √(√((3 : ℝ) ^ n))) +
          C₂ * ENNReal.ofReal (s * Real.exp (-c * (3 : ℝ) ^ n))) := by
        rw [hinv, one_mul]
        ring
    _ ≤ A + (ENNReal.ofReal C₁ + C₂) * ENNReal.ofReal (s * (1 / √(√((3 : ℝ) ^ n)) +
          Real.exp (-c * (3 : ℝ) ^ n))) := by
        rw [hXZ, add_mul, mul_add, mul_add]
        gcongr
        · exact le_self_add
        · exact le_add_self

end Rigidity.Conductance
