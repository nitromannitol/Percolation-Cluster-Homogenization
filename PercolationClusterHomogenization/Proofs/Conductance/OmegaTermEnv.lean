import PercolationClusterHomogenization.Proofs.Conductance.OmegaIntegralEnv
import PercolationClusterHomogenization.Proofs.Conductance.CubeNuMonotone
import PercolationClusterHomogenization.Proofs.Conductance.CubeNuLowerBoundMean
import PercolationClusterHomogenization.Proofs.Conductance.MinimalSet
import PercolationClusterHomogenization.Proofs.Cluster.GeneralOmegaTerm

/-!
# The expectations of the error terms of the proof of Lemma 5.9, with conductances

The weighted version of `Proofs/Cluster/GeneralOmegaTerm.lean`. The probabilistic inputs of the
unit file (`exists_exceptional_error_le`, `exists_measure_omegaBad_le`,
`exists_integral_sum_stoppingSize_pow_le`) concern the Bernoulli law of the occupied edges only, and
are transported to the law of the environment through `openEdges` (`environmentLaw_map_openEdges`,
`environmentLaw_exceptionalMajorant`, `integral_comp_openEdges`).

* `exists_integral_envNuDefectMajorant_le`: `E[M_ν] ≤ |□_{n+1}| (E[ν(□_n, p)] - E[ν(□_{n+1}, p)]
  + C |p|₁² 3^{-n/2})`, with the constant `3^d/2 · C` instead of `3^d/4 · C`;
* `exists_measure_envOmegaBad_le` (in `OmegaBadUnifEnv`): the bad event has probability at most
  `C 9^{-n}` (the unit bound
  transported);
* `exists_integral_envOmegaBad_le` (in `OmegaBadUnifEnv`): its contribution to a term of `D_n` is at
  most
  `C (1 + |p|₁² + |q · p| + |q|²) 3^{-n}`; the bounds `ν ≤ d |p|₁²` (`envCubeNu_le`) and
  `-μ ≤ λ⁻¹ Λ |q|²` (`neg_envCubeMu_le_envCubeMuBound_mul`) replace the unit ones, so the constant
  is `d C_B + C_B + λ⁻¹ K_μ (C_B + M_θ)` instead of `3^d C_B + C_B + K_μ (C_B + M_θ)`.
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
  Rigidity.Proofs.Cluster
open scoped BigOperators Classical ENNReal

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **The expectation of the subadditivity majorant of `D^ν_n`, uniformly** (proof of Lemma 5.9):
`C` is chosen before `P₀`. -/
theorem exists_integral_envNuDefectMajorant_le_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ (n : ℕ) (p' : Fin d → ℝ),
      ∫ a, envNuDefectMajorant a n p' ∂(environmentLaw d lam P₀ h.carried) ≤
        (⟨n + 1, 0⟩ : TriadicCube d).latticeVolume * (envCubeNuMean h n p' -
          envCubeNuMean h (n + 1) p' + C * (∑ i, |p' i|) ^ 2 / √3 ^ n) := by
  obtain ⟨C, hC, herr⟩ := exists_exceptional_error_le hd hpc
  refine ⟨3 ^ d / 2 * C, by positivity, fun P₀ h hp n p' => ?_⟩
  subst hp
  set μ := environmentLaw d lam P₀ h.carried with hμ
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_environmentLaw (d := d) h.carried
  set U : TriadicCube d := ⟨n + 1, 0⟩ with hU
  set t := √3 ^ n with ht
  have ht0 : 0 < t := by positivity
  have hvol := U.latticeVolume_pos
  have hmeas : ∀ x, MeasurableSet {a : Environment d lam | ExceptionalMajorant (openEdges a) n x} :=
    fun x => (measurableSet_exceptionalMajorant n x).preimage measurable_openEdges
  have hInd : ∀ x, Integrable ({a : Environment d lam |
      ExceptionalMajorant (openEdges a) n x}.indicator (1 : Environment d lam → ℝ)) μ := fun x =>
    (integrable_const (1 : ℝ)).indicator (hmeas x)
  have hcard : (fun a : Environment d lam =>
      ((U.toIntegerCube.vertices.filter (ExceptionalMajorant (openEdges a) n)).card : ℝ)) =
      fun a => ∑ x ∈ U.toIntegerCube.vertices,
        {a' : Environment d lam | ExceptionalMajorant (openEdges a') n x}.indicator 1 a := by
    funext a
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : ExceptionalMajorant (openEdges a) n x
    · rw [if_pos hx, Set.indicator_of_mem
        (show a ∈ {a' | ExceptionalMajorant (openEdges a') n x} from hx), Pi.one_apply]
    · rw [if_neg hx, Set.indicator_of_notMem
        (show a ∉ {a' | ExceptionalMajorant (openEdges a') n x} from hx)]
  have hGint := integrable_card_filter_exceptionalMajorant_env h U n
  have hGval : ∫ a, ((U.toIntegerCube.vertices.filter
        (ExceptionalMajorant (openEdges a) n)).card : ℝ) ∂μ =
      ∑ x ∈ U.toIntegerCube.vertices,
        (latticeBondLaw d (openProbability P₀) {ω | ExceptionalMajorant ω n x}).toReal := by
    rw [hcard, integral_finsetSum _ fun x _ => hInd x]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_indicator_one (hmeas x), measureReal_def, environmentLaw_exceptionalMajorant]
  have hint_s : Integrable (fun a => ∑ x ∈ U.toIntegerCube.vertices,
      envCubeNu a (triadicCubeAt n x) p') μ :=
    integrable_finsetSum _ fun x _ => integrable_envCubeNu h.carried _ p'
  have hS : ∫ a, ∑ x ∈ U.toIntegerCube.vertices, envCubeNu a (triadicCubeAt n x) p' ∂μ =
      U.latticeVolume * envCubeNuMean h n p' := by
    rw [integral_finsetSum _ fun x _ => integrable_envCubeNu h.carried _ p',
      Finset.sum_congr rfl fun x _ => integral_envCubeNu_eq_of_scale_eq h.carried
        (U := ⟨n, 0⟩) (scale_triadicCubeAt n x).symm p', Finset.sum_const, nsmul_eq_mul,
      U.card_toIntegerCube_vertices]
    rfl
  have hint_U : Integrable (fun a => envCubeNu a U p' * U.latticeVolume) μ :=
    (integrable_envCubeNu h.carried U p').mul_const _
  have hK0 : 0 ≤ 3 ^ d / 2 * (∑ i, |p' i|) ^ 2 := by positivity
  have hint_G : Integrable (fun a => 3 ^ d / 2 * (∑ i, |p' i|) ^ 2 *
      (t * ((U.toIntegerCube.vertices.filter (ExceptionalMajorant (openEdges a) n)).card : ℝ) +
        U.latticeVolume / t)) μ :=
    ((hGint.const_mul t).add (integrable_const _)).const_mul _
  have hval : ∫ a, envNuDefectMajorant a n p' ∂μ = U.latticeVolume * envCubeNuMean h n p' -
      envCubeNuMean h (n + 1) p' * U.latticeVolume + 3 ^ d / 2 * (∑ i, |p' i|) ^ 2 *
        (t * ∑ x ∈ U.toIntegerCube.vertices,
          (latticeBondLaw d (openProbability P₀) {ω | ExceptionalMajorant ω n x}).toReal +
          U.latticeVolume / t) := by
    have hsU : Integrable (fun a => ∑ x ∈ U.toIntegerCube.vertices,
        envCubeNu a (triadicCubeAt n x) p' - envCubeNu a U p' * U.latticeVolume) μ :=
      hint_s.sub hint_U
    have e1 : ∫ a, envNuDefectMajorant a n p' ∂μ =
        ∫ a, (∑ x ∈ U.toIntegerCube.vertices, envCubeNu a (triadicCubeAt n x) p' -
          envCubeNu a U p' * U.latticeVolume) ∂μ +
        ∫ a, 3 ^ d / 2 * (∑ i, |p' i|) ^ 2 *
          (t * ((U.toIntegerCube.vertices.filter (ExceptionalMajorant (openEdges a) n)).card : ℝ) +
            U.latticeVolume / t) ∂μ := by
      unfold envNuDefectMajorant
      exact integral_add hsU hint_G
    have e2 : ∫ a, (∑ x ∈ U.toIntegerCube.vertices, envCubeNu a (triadicCubeAt n x) p' -
          envCubeNu a U p' * U.latticeVolume) ∂μ =
        ∫ a, ∑ x ∈ U.toIntegerCube.vertices, envCubeNu a (triadicCubeAt n x) p' ∂μ -
          ∫ a, envCubeNu a U p' * U.latticeVolume ∂μ := integral_sub hint_s hint_U
    have e3 : ∫ a, envCubeNu a U p' * U.latticeVolume ∂μ =
        envCubeNuMean h (n + 1) p' * U.latticeVolume := integral_mul_const _ _
    have e4 : ∫ a, 3 ^ d / 2 * (∑ i, |p' i|) ^ 2 *
        (t * ((U.toIntegerCube.vertices.filter (ExceptionalMajorant (openEdges a) n)).card : ℝ) +
          U.latticeVolume / t) ∂μ = 3 ^ d / 2 * (∑ i, |p' i|) ^ 2 *
        (t * ∑ x ∈ U.toIntegerCube.vertices,
          (latticeBondLaw d (openProbability P₀) {ω | ExceptionalMajorant ω n x}).toReal +
          U.latticeVolume / t) := by
      rw [integral_const_mul]
      congr 1
      have e5 : ∫ a, (t * ((U.toIntegerCube.vertices.filter
            (ExceptionalMajorant (openEdges a) n)).card : ℝ) + U.latticeVolume / t) ∂μ =
          ∫ a, t * ((U.toIntegerCube.vertices.filter
            (ExceptionalMajorant (openEdges a) n)).card : ℝ) ∂μ +
            ∫ _a, U.latticeVolume / t ∂μ :=
        integral_add (hGint.const_mul t) (integrable_const _)
      rw [e5, integral_const_mul, hGval]
      simp
    rw [e1, e2, e3, e4, hS]
  rw [hval]
  have hb := herr U n (by change n ≤ n + 1; omega)
  have hK := mul_le_mul_of_nonneg_left hb hK0
  have e1 : 3 ^ d / 2 * (∑ i, |p' i|) ^ 2 * (t * ∑ x ∈ U.toIntegerCube.vertices,
      (latticeBondLaw d (openProbability P₀) {ω | ExceptionalMajorant ω n x}).toReal +
        U.latticeVolume / t) =
      U.latticeVolume * (3 ^ d / 2 * (∑ i, |p' i|) ^ 2 *
        (t * (∑ x ∈ U.toIntegerCube.vertices,
          (latticeBondLaw d (openProbability P₀) {ω | ExceptionalMajorant ω n x}).toReal) /
            U.latticeVolume + 1 / t)) := by
    field_simp
  rw [e1]
  have := mul_le_mul_of_nonneg_left hK hvol.le
  have e2 : U.latticeVolume * (3 ^ d / 2 * (∑ i, |p' i|) ^ 2 * (C / t)) =
      U.latticeVolume * (3 ^ d / 2 * C * (∑ i, |p' i|) ^ 2 / t) := by ring
  rw [e2] at this
  nlinarith

/-- **The expectation of the subadditivity majorant of `D^ν_n` with conductances.** -/
theorem exists_integral_envNuDefectMajorant_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (p' : Fin d → ℝ),
      ∫ a, envNuDefectMajorant a n p' ∂(environmentLaw d lam P₀ h.carried) ≤
        (⟨n + 1, 0⟩ : TriadicCube d).latticeVolume * (envCubeNuMean h n p' -
          envCubeNuMean h (n + 1) p' + C * (∑ i, |p' i|) ^ 2 / √3 ^ n) := by
  obtain ⟨C, hC, H⟩ :=
    exists_integral_envNuDefectMajorant_le_unif (lam := lam) h.two_le h.supercritical
  exact ⟨C, hC, H P₀ h rfl⟩

/-- The event that some vertex of `□_{n+1}` has a partition cube of scale larger than
`⌊n / 4d⌋`, made measurable for the law of the environment. -/
def envOmegaBad (d : ℕ) (lam : Set.Ioc (0 : ℝ) 1) {P₀ : ProbabilityMeasure ℝ}
    (hP₀ : (P₀ : Measure ℝ) (conductanceValues lam)ᶜ = 0) (n : ℕ) : Set (Environment d lam) :=
  toMeasurable (environmentLaw d lam P₀ hP₀)
    {a : Environment d lam | ¬ PartitionSizeLe (openEdges a) ⟨n + 1, 0⟩ (omegaCap d n)}

/-- The bad event of `ω` is measurable. -/
theorem measurableSet_envOmegaBad (d : ℕ) (lam : Set.Ioc (0 : ℝ) 1) {P₀ : ProbabilityMeasure ℝ}
    (hP₀ : (P₀ : Measure ℝ) (conductanceValues lam)ᶜ = 0) (n : ℕ) :
    MeasurableSet (envOmegaBad d lam hP₀ n) :=
  measurableSet_toMeasurable _ _

end Rigidity.Conductance
