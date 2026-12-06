import PercolationClusterHomogenization.Proofs.Conductance.OmegaTermEnv

/-!
# The bad event of the proof of Lemma 5.9, with conductances, uniformly in the law

The bad event `envOmegaBad` (defined in `OmegaTermEnv`) is rare and its contribution to a term of
`D_n` is small (`exists_measure_envOmegaBad_le`, `exists_integral_envOmegaBad_le`). The uniform
versions `_unif` choose the constants before the law `P₀` (carried by `{0} ∪ [λ, 1]` with
`openProbability P₀ = prob`); the statements with `h : SourceAssumptions d lam P₀` are their
corollaries.
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
  Rigidity.Proofs.Cluster
open scoped BigOperators Classical ENNReal

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **The bad event of the proof of Lemma 5.9 is rare, uniformly**: `C` is chosen before `P₀`. -/
theorem exists_measure_envOmegaBad_le_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ n : ℕ,
      (environmentLaw d lam P₀ h.carried (envOmegaBad d lam h.carried n)).toReal ≤ C / 9 ^ n := by
  obtain ⟨C, hC, hB⟩ := exists_measure_omegaBad_le hd hpc
  refine ⟨C, hC, fun P₀ h hp n => ?_⟩
  subst hp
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

/-- **The bad event of the proof of Lemma 5.9 is rare with conductances**: `P[E_n] ≤ C 9^{-n}`. -/
theorem exists_measure_envOmegaBad_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (environmentLaw d lam P₀ h.carried (envOmegaBad d lam h.carried n)).toReal ≤ C / 9 ^ n := by
  obtain ⟨C, hC, H⟩ :=
    exists_measure_envOmegaBad_le_unif (lam := lam) h.two_le h.supercritical
  exact ⟨C, hC, H P₀ h rfl⟩

/-- The pointwise bound used for the contribution of the bad event: on the bad event, the integrand
is at most `c` plus `Q (T |□_n| + S / T)`, and it vanishes outside the bad event. -/
theorem envOmegaBad_indicator_le {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1} (hd0 : 0 < d) (n : ℕ)
    (p' q : Fin d → ℝ) (E : Set (Environment d lam)) (a : Environment d lam) :
    E.indicator (fun a => envCubeNu a ⟨n, 0⟩ p' +
        (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) (⟨n, 0⟩ : TriadicCube d)
          then -envCubeMu a ⟨n, 0⟩ q else 0) + |∑ i, q i * p' i|) a ≤
      E.indicator (fun _ => d * (∑ i, |p' i|) ^ 2 + |∑ i, q i * p' i|) a +
        (∑ i, q i ^ 2) * ((lam : ℝ)⁻¹ * (d * d * coarseGradConstant d ^ 2)) /
            (⟨n, 0⟩ : TriadicCube d).latticeVolume *
          ((3 : ℝ) ^ n * (⟨n, 0⟩ : TriadicCube d).latticeVolume *
              E.indicator (fun _ => (1 : ℝ)) a +
            (∑ z ∈ (⟨n, 0⟩ : TriadicCube d).toIntegerCube.vertices,
              TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) z ^ (4 * (d - 1))) /
              (3 : ℝ) ^ n) := by
  have hlam : (0 : ℝ) < lam := lam.2.1
  set m := 4 * (d - 1) with hm
  set Kμ : ℝ := d * d * coarseGradConstant d ^ 2 with hKμ
  have hKμ0 : 0 ≤ Kμ := by positivity
  set Kl : ℝ := (lam : ℝ)⁻¹ * Kμ with hKl
  have hKl0 : 0 ≤ Kl := by positivity
  set V : TriadicCube d := ⟨n, 0⟩ with hV
  set T : ℝ := (3 : ℝ) ^ n with hT
  have hT0 : 0 < T := by positivity
  have hvol := V.latticeVolume_pos
  set c : ℝ := d * (∑ i, |p' i|) ^ 2 + |∑ i, q i * p' i| with hc
  have hc0 : 0 ≤ c := by positivity
  set Q : ℝ := (∑ i, q i ^ 2) * Kl / V.latticeVolume with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set S : Environment d lam → ℝ := fun a => ∑ z ∈ V.toIntegerCube.vertices,
    TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) z ^ m with hSdef
  set F : Environment d lam → ℝ := fun a => E.indicator (fun _ => c) a +
    Q * (T * V.latticeVolume * E.indicator (fun _ => (1 : ℝ)) a + S a / T) with hFdef
  set Y : Environment d lam → ℝ := fun a => envCubeNu a V p' +
    (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V then
      -envCubeMu a V q else 0) + |∑ i, q i * p' i| with hYdef
  have hle : E.indicator Y a ≤ F a := by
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
  exact hle

/-- **The contribution of the bad event to a term of `D_n`, uniformly** (proof of Lemma 5.9): `C` is
chosen before `P₀`. -/
theorem exists_integral_envOmegaBad_le_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ (n : ℕ) (p' q : Fin d → ℝ),
      ∫ a, (envOmegaBad d lam h.carried n).indicator
          (fun a => envCubeNu a ⟨n, 0⟩ p' +
            (if PartitionEvent (openEdges a) ∧
                PartitionResolved (openEdges a) (⟨n, 0⟩ : TriadicCube d) then
              -envCubeMu a ⟨n, 0⟩ q else 0) + |∑ i, q i * p' i|) a
          ∂(environmentLaw d lam P₀ h.carried) ≤
        C * (1 + (∑ i, |p' i|) ^ 2 + |∑ i, q i * p' i| + ∑ i, q i ^ 2) / 3 ^ n := by
  have hd0 : 0 < d := by omega
  obtain ⟨CB, hCB, hB⟩ := exists_measure_envOmegaBad_le_unif hd hpc
  obtain ⟨θ, hθ, hmom⟩ := exists_integral_sum_stoppingSize_pow_le hd hpc
  have hlam : (0 : ℝ) < lam := lam.2.1
  set m := 4 * (d - 1) with hm
  set Kμ : ℝ := d * d * coarseGradConstant d ^ 2 with hKμ
  have hKμ0 : 0 ≤ Kμ := by positivity
  set Kl : ℝ := (lam : ℝ)⁻¹ * Kμ with hKl
  have hKl0 : 0 ≤ Kl := by positivity
  set Mθ : ℝ := 2 * (m.factorial : ℝ) * θ ^ m with hMθ
  have hMθ0 : 0 ≤ Mθ := by positivity
  refine ⟨d * CB + CB + Kl * (CB + Mθ), by positivity, fun P₀ h hp n p' q => ?_⟩
  subst hp
  have hB := hB P₀ h rfl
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
  have hle : ∀ a, E.indicator Y a ≤ F a := fun a => envOmegaBad_indicator_le hd0 n p' q E a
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
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) this) hT0.le
  have e : (d * CB + CB + Kl * (CB + Mθ)) *
      (1 + (∑ i, |p' i|) ^ 2 + |∑ i, q i * p' i| + ∑ i, q i ^ 2) / 3 ^ n =
      (d * CB + CB) * (1 + (∑ i, |p' i|) ^ 2 + |∑ i, q i * p' i| + ∑ i, q i ^ 2) / T +
        Kl * (CB + Mθ) * (1 + (∑ i, |p' i|) ^ 2 + |∑ i, q i * p' i| + ∑ i, q i ^ 2) / T := by
    rw [hT]
    ring
  rw [e]
  linarith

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
  obtain ⟨C, hC, H⟩ :=
    exists_integral_envOmegaBad_le_unif (lam := lam) h.two_le h.supercritical
  exact ⟨C, hC, H P₀ h rfl⟩

end Rigidity.Conductance
