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
* `exists_measure_envOmegaBad_le`: the bad event has probability at most `C 9^{-n}` (the unit bound
  transported);
* `exists_integral_envOmegaBad_le`: its contribution to a term of `D_n` is at most
  `C (1 + |p|₁² + |q · p| + |q|²) 3^{-n}`; the bounds `ν ≤ d |p|₁²` (`envCubeNu_le`) and
  `-μ ≤ λ⁻¹ Λ |q|²` (`neg_envCubeMu_le_envCubeMuBound_mul`) replace the unit ones, so the constant
  is `d C_B + C_B + λ⁻¹ K_μ (C_B + M_θ)` instead of `3^d C_B + C_B + K_μ (C_B + M_θ)`.
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
  Rigidity.Proofs.Cluster
open scoped BigOperators Classical ENNReal

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **The expectation of the subadditivity majorant of `D^ν_n` with conductances.** -/
theorem exists_integral_envNuDefectMajorant_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (p' : Fin d → ℝ),
      ∫ a, envNuDefectMajorant a n p' ∂(environmentLaw d lam P₀ h.carried) ≤
        (⟨n + 1, 0⟩ : TriadicCube d).latticeVolume * (envCubeNuMean h n p' -
          envCubeNuMean h (n + 1) p' + C * (∑ i, |p' i|) ^ 2 / √3 ^ n) := by
  obtain ⟨C, hC, herr⟩ := exists_exceptional_error_le h.two_le h.supercritical
  refine ⟨3 ^ d / 2 * C, by positivity, fun n p' => ?_⟩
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

/-- The event that some vertex of `□_{n+1}` has a partition cube of scale larger than
`⌊n / 4d⌋`, made measurable for the law of the environment. -/
def envOmegaBad (d : ℕ) (lam : Set.Ioc (0 : ℝ) 1) {P₀ : ProbabilityMeasure ℝ}
    (hP₀ : (P₀ : Measure ℝ) (conductanceValues lam)ᶜ = 0) (n : ℕ) : Set (Environment d lam) :=
  toMeasurable (environmentLaw d lam P₀ hP₀)
    {a : Environment d lam | ¬ PartitionSizeLe (openEdges a) ⟨n + 1, 0⟩ (omegaCap d n)}

theorem measurableSet_envOmegaBad (d : ℕ) (lam : Set.Ioc (0 : ℝ) 1) {P₀ : ProbabilityMeasure ℝ}
    (hP₀ : (P₀ : Measure ℝ) (conductanceValues lam)ᶜ = 0) (n : ℕ) :
    MeasurableSet (envOmegaBad d lam hP₀ n) :=
  measurableSet_toMeasurable _ _

/-- **The bad event of the proof of Lemma 5.9 is rare with conductances**: `P[E_n] ≤ C 9^{-n}`. -/
theorem exists_measure_envOmegaBad_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (environmentLaw d lam P₀ h.carried (envOmegaBad d lam h.carried n)).toReal ≤ C / 9 ^ n := by
  obtain ⟨C, hC, hB⟩ := exists_measure_omegaBad_le h.two_le h.supercritical
  refine ⟨C, hC, fun n => ?_⟩
  haveI := isProbabilityMeasure_environmentLaw (d := d) h.carried
  have h1 : environmentLaw d lam P₀ h.carried (envOmegaBad d lam h.carried n) ≤
      latticeBondLaw d (openProbability P₀) (omegaBad (openProbability P₀) d n) := by
    rw [envOmegaBad, measure_toMeasurable, omegaBad, measure_toMeasurable]
    have := Measure.le_map_apply (μ := environmentLaw d lam P₀ h.carried)
      (measurable_openEdges (d := d) (lam := lam)).aemeasurable
      {ω : Configuration d | ¬ PartitionSizeLe ω ⟨n + 1, 0⟩ (omegaCap d n)}
    rw [environmentLaw_map_openEdges h.carried] at this
    exact this
  exact (ENNReal.toReal_mono (measure_ne_top _ _) h1).trans (hB n)

/-- **The contribution of the bad event to a term of `D_n` with conductances.** -/
theorem exists_integral_envOmegaBad_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (p' q : Fin d → ℝ),
      ∫ a, (envOmegaBad d lam h.carried n).indicator
          (fun a => envCubeNu a ⟨n, 0⟩ p' +
            (if PartitionEvent (openEdges a) ∧
                PartitionResolved (openEdges a) (⟨n, 0⟩ : TriadicCube d) then
              -envCubeMu a ⟨n, 0⟩ q else 0) + |∑ i, q i * p' i|) a
          ∂(environmentLaw d lam P₀ h.carried) ≤
        C * (1 + (∑ i, |p' i|) ^ 2 + |∑ i, q i * p' i| + ∑ i, q i ^ 2) / 3 ^ n := by
  have hd := h.two_le
  have hd0 : 0 < d := by omega
  obtain ⟨CB, hCB, hB⟩ := exists_measure_envOmegaBad_le h
  obtain ⟨θ, hθ, hmom⟩ := exists_integral_sum_stoppingSize_pow_le hd h.supercritical
  have hlam : (0 : ℝ) < lam := lam.2.1
  set m := 4 * (d - 1) with hm
  set Kμ : ℝ := d * d * coarseGradConstant d ^ 2 with hKμ
  have hKμ0 : 0 ≤ Kμ := by positivity
  set Kl : ℝ := (lam : ℝ)⁻¹ * Kμ with hKl
  have hKl0 : 0 ≤ Kl := by positivity
  set Mθ : ℝ := 2 * (m.factorial : ℝ) * θ ^ m with hMθ
  have hMθ0 : 0 ≤ Mθ := by positivity
  refine ⟨d * CB + CB + Kl * (CB + Mθ), by positivity, fun n p' q => ?_⟩
  set μ := environmentLaw d lam P₀ h.carried with hμ
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_environmentLaw (d := d) h.carried
  set V : TriadicCube d := ⟨n, 0⟩ with hV
  set E := envOmegaBad d lam h.carried n with hE
  have hEm : MeasurableSet E := measurableSet_envOmegaBad d lam h.carried n
  set T : ℝ := (3 : ℝ) ^ n with hT
  have hT0 : 0 < T := by positivity
  have hvol := V.latticeVolume_pos
  set c : ℝ := d * (∑ i, |p' i|) ^ 2 + |∑ i, q i * p' i| with hc
  have hc0 : 0 ≤ c := by positivity
  set Q : ℝ := (∑ i, q i ^ 2) * Kl / V.latticeVolume with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set S : Environment d lam → ℝ := fun a => ∑ z ∈ V.toIntegerCube.vertices,
    TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) z ^ m with hSdef
  obtain ⟨hSint0, hSle0⟩ := hmom m V.toIntegerCube.vertices
  have hSint : Integrable S μ := integrable_comp_openEdges h hSint0
  have hSle : ∫ a, S a ∂μ ≤ Mθ * V.latticeVolume := by
    rw [hSdef, integral_comp_openEdges h hSint0]
    rw [V.card_toIntegerCube_vertices] at hSle0
    exact hSle0
  set F : Environment d lam → ℝ := fun a => E.indicator (fun _ => c) a +
    Q * (T * V.latticeVolume * E.indicator (fun _ => (1 : ℝ)) a + S a / T) with hFdef
  have hFint : Integrable F μ :=
    ((integrable_const c).indicator hEm).add ((((integrable_const (1 : ℝ)).indicator
      hEm).const_mul _).add (hSint.div_const _) |>.const_mul Q)
  set Y : Environment d lam → ℝ := fun a => envCubeNu a V p' +
    (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V then
      -envCubeMu a V q else 0) + |∑ i, q i * p' i| with hYdef
  have hYint : Integrable Y μ := ((integrable_envCubeNu h.carried _ p').add
    (integrable_neg_envCubeMu_indicator h _ q)).add (integrable_const _)
  have hle : ∀ a, E.indicator Y a ≤ F a := by
    intro a
    have hS0 : 0 ≤ S a := Finset.sum_nonneg fun z _ =>
      pow_nonneg (TriadicCube.stoppingSize_nonneg _ _) _
    by_cases ha : a ∈ E
    · simp only [hFdef, hYdef, Set.indicator_of_mem ha]
      have hν := envCubeNu_le a V p'
      have hμb : (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V
          then -envCubeMu a V q else 0) ≤ Q * (T * V.latticeVolume + S a / T) := by
        split_ifs with hh
        · refine (neg_envCubeMu_le_envCubeMuBound_mul hd0 hh.1 hh.2 q).trans ?_
          unfold envCubeMuBound cubeMuBound
          have hpt : ∀ z ∈ V.toIntegerCube.vertices,
              TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) z ^ (2 * (d - 1)) ≤
                T + TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) z ^ m / T := by
            intro z _
            have h1 := indicator_mul_le_of_pos (pow_nonneg
              (TriadicCube.stoppingSize_nonneg (TriadicCube.goodCubes (openEdges a)) z)
              (2 * (d - 1))) hT0 zero_le_one le_rfl
            rw [← pow_mul, show 2 * (d - 1) * 2 = m by rw [hm]; ring] at h1
            linarith
          have hsum := Finset.sum_le_sum hpt
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            V.card_toIntegerCube_vertices, ← Finset.sum_div] at hsum
          have e : (lam : ℝ)⁻¹ * (d * d * coarseGradConstant d ^ 2 *
              (∑ z ∈ V.toIntegerCube.vertices,
                TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) z ^ (2 * (d - 1))) /
                V.latticeVolume) * ∑ i, q i ^ 2 =
              (∑ i, q i ^ 2) * Kl / V.latticeVolume *
                (∑ z ∈ V.toIntegerCube.vertices,
                  TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) z ^
                    (2 * (d - 1))) := by
            rw [hKl, hKμ]
            ring
          rw [e]
          refine mul_le_mul_of_nonneg_left (hsum.trans (le_of_eq ?_)) hQ0
          rw [hSdef]
          ring
        · positivity
      have : Q * (T * V.latticeVolume + S a / T) =
          Q * (T * V.latticeVolume * 1 + S a / T) := by ring
      have hdν : envCubeNu a V p' ≤ d * (∑ i, |p' i|) ^ 2 := hν
      linarith
    · simp only [hFdef, Set.indicator_of_notMem ha]
      positivity
  have hmono := integral_mono (hYint.indicator hEm) hFint hle
  have hFval : ∫ a, F a ∂μ = c * (μ E).toReal +
      Q * (T * V.latticeVolume * (μ E).toReal + (∫ a, S a ∂μ) / T) := by
    have hI1 : Integrable (fun a => T * V.latticeVolume * E.indicator (fun _ => (1 : ℝ)) a) μ :=
      ((integrable_const (1 : ℝ)).indicator hEm).const_mul _
    have hI2 : Integrable (fun a => S a / T) μ := hSint.div_const _
    have e1 : ∫ a, F a ∂μ = ∫ a, E.indicator (fun _ => c) a ∂μ +
        ∫ a, Q * (T * V.latticeVolume * E.indicator (fun _ => (1 : ℝ)) a + S a / T) ∂μ := by
      rw [hFdef]
      exact integral_add ((integrable_const c).indicator hEm) ((hI1.add hI2).const_mul Q)
    have e2 : ∫ a, (T * V.latticeVolume * E.indicator (fun _ => (1 : ℝ)) a + S a / T) ∂μ =
        ∫ a, T * V.latticeVolume * E.indicator (fun _ => (1 : ℝ)) a ∂μ + ∫ a, S a / T ∂μ :=
      integral_add hI1 hI2
    rw [e1, integral_const_mul, e2, integral_const_mul, integral_div,
      integral_indicator_const _ hEm, integral_indicator_const _ hEm]
    simp only [smul_eq_mul, mul_one]
    rw [mul_comm c]
    rfl
  rw [hFval] at hmono
  refine hmono.trans ?_
  have hPE := hB n
  have hPE0 : 0 ≤ (μ E).toReal := ENNReal.toReal_nonneg
  have h9 : (9 : ℝ) ^ n = T * T := by rw [hT, ← mul_pow]; norm_num
  have hpq0 : 0 ≤ |∑ i, q i * p' i| := abs_nonneg _
  have hq0 : 0 ≤ ∑ i, q i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hp0 : 0 ≤ (∑ i, |p' i|) ^ 2 := sq_nonneg _
  -- the three contributions
  have hA : c * (μ E).toReal ≤ (d * CB + CB) * (1 + (∑ i, |p' i|) ^ 2 +
      |∑ i, q i * p' i| + ∑ i, q i ^ 2) / T := by
    have h1 : (μ E).toReal ≤ CB / T := by
      refine hPE.trans ?_
      rw [h9, div_le_div_iff₀ (by positivity) hT0]
      nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3) :
        (1 : ℝ) ≤ T) hCB]
    have h2 : c ≤ (d + 1) * (1 + (∑ i, |p' i|) ^ 2 + |∑ i, q i * p' i| + ∑ i, q i ^ 2) := by
      rw [hc]
      have : (0 : ℝ) ≤ d := by positivity
      nlinarith
    calc c * (μ E).toReal ≤ ((d + 1) * (1 + (∑ i, |p' i|) ^ 2 + |∑ i, q i * p' i| +
          ∑ i, q i ^ 2)) * (CB / T) := mul_le_mul h2 h1 hPE0 (by positivity)
      _ = _ := by ring
  have hBq : Q * (T * V.latticeVolume * (μ E).toReal + (∫ a, S a ∂μ) / T) ≤
      Kl * (CB + Mθ) * (∑ i, q i ^ 2) / T := by
    have h1 : T * V.latticeVolume * (μ E).toReal ≤ V.latticeVolume * CB / T := by
      have := mul_le_mul_of_nonneg_left hPE (by positivity : 0 ≤ T * V.latticeVolume)
      calc T * V.latticeVolume * (μ E).toReal ≤ T * V.latticeVolume * (CB / 9 ^ n) := this
        _ = V.latticeVolume * CB / T := by rw [h9]; field_simp
    have h2 : (∫ a, S a ∂μ) / T ≤ Mθ * V.latticeVolume / T :=
      div_le_div_of_nonneg_right hSle hT0.le
    calc Q * (T * V.latticeVolume * (μ E).toReal + (∫ a, S a ∂μ) / T)
        ≤ Q * (V.latticeVolume * CB / T + Mθ * V.latticeVolume / T) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) hQ0
      _ = Kl * (CB + Mθ) * (∑ i, q i ^ 2) / T := by
          rw [hQ]
          field_simp
  have hC : Kl * (CB + Mθ) * (∑ i, q i ^ 2) / T ≤ Kl * (CB + Mθ) *
      (1 + (∑ i, |p' i|) ^ 2 + |∑ i, q i * p' i| + ∑ i, q i ^ 2) / T := by
    have : 0 ≤ Kl * (CB + Mθ) := by positivity
    gcongr
    linarith
  have e : (d * CB + CB + Kl * (CB + Mθ)) *
      (1 + (∑ i, |p' i|) ^ 2 + |∑ i, q i * p' i| + ∑ i, q i ^ 2) / 3 ^ n =
      (d * CB + CB) * (1 + (∑ i, |p' i|) ^ 2 + |∑ i, q i * p' i| + ∑ i, q i ^ 2) / T +
        Kl * (CB + Mθ) * (1 + (∑ i, |p' i|) ^ 2 + |∑ i, q i * p' i| + ∑ i, q i ^ 2) / T := by
    rw [hT]
    ring
  rw [e]
  linarith

end Rigidity.Conductance
