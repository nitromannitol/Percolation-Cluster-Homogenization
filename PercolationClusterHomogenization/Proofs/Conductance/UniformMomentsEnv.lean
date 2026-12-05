import PercolationClusterHomogenization.Proofs.Conductance.CubeMuConvergence
import PercolationClusterHomogenization.Proofs.Conductance.CubeNuMonotone

/-!
# Uniform moment and stationarity inputs for `μ` and `ν` with conductances

The constants are chosen from `d`, `λ`, a fixed `prob : unitInterval` with
`criticalProbability d < prob` and `2 ≤ d`, before the law `P₀` (carried by `{0} ∪ [λ, 1]`, with
`openProbability P₀ = prob`) is given. Each statement is the one of the weighted library with the
quantifiers reordered; the proofs are those of the originals, with the unit lemmas applied at `prob`
first and `openProbability P₀ = prob` substituted once `P₀` is introduced.

Here: `exists_lintegral_neg_envCubeMu_le_unif`, `exists_measure_not_envCubeStatGood_le_unif`,
`exists_envCubeMuStat_localization_unif`, `exists_lintegral_neg_envCubeMu_le_of_scale_eq_unif`
and `exists_integral_envCubeNu_le_of_scale_le_unif`.
-/

open MeasureTheory Filter Topology LatticeProb LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External
open scoped Classical ENNReal Matrix

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **Uniform expectation of `-μ`**: the constant `C` is chosen before `P₀`. -/
theorem exists_lintegral_neg_envCubeMu_le_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ (U : TriadicCube d) (q : Fin d → ℝ),
      ∫⁻ a, (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) U then
          ENNReal.ofReal (-envCubeMu a U q) else 0) ∂(environmentLaw d lam P₀ h.carried) ≤
        ENNReal.ofReal (C * (∑ i, |q i|) ^ 2) := by
  have hd0 : 0 < d := by omega
  have hlam : 0 < (lam : ℝ) := lam.2.1
  obtain ⟨θ, hθ, hmom⟩ := exists_integral_sum_stoppingSize_pow_le hd hpc
  set M := 2 * ((2 * (d - 1)).factorial : ℝ) * θ ^ (2 * (d - 1))
  have hM : 0 ≤ M := by positivity
  refine ⟨d * coarseGradConstant d ^ 2 * (lam : ℝ)⁻¹ * M, by positivity, fun P₀ h hp U q => ?_⟩
  subst hp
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

/-- **Uniform good event of the stationary version**: the constants are chosen before `P₀`. -/
theorem exists_measure_not_envCubeStatGood_le_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ V : TriadicCube d,
      environmentLaw d lam P₀ h.carried {a | ¬ CubeStatGood (openEdges a) V} ≤
        2 * C * ENNReal.ofReal (Real.exp (-c * (3 : ℝ) ^ V.scale)) := by
  obtain ⟨C, hC, c, hc, hbad⟩ := exists_measure_not_cubeStatGood_le hd hpc
  refine ⟨C, hC, c, hc, fun P₀ h hp V => ?_⟩
  subst hp
  refine le_trans ?_ (hbad V)
  calc environmentLaw d lam P₀ h.carried {a | ¬ CubeStatGood (openEdges a) V}
      ≤ (environmentLaw d lam P₀ h.carried).map openEdges {ω | ¬ CubeStatGood ω V} :=
        Measure.le_map_apply measurable_openEdges.aemeasurable _
    _ = _ := by rw [environmentLaw_map_openEdges h.carried]

/-- **Uniform localization of `μ` by the stationary version** (constants before `P₀`). -/
theorem exists_envCubeMuStat_localization_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ (V : TriadicCube d) (q : Fin d → ℝ),
      ∫⁻ a, envCubeMuStat V q a ∂(environmentLaw d lam P₀ h.carried) ≤
        ∫⁻ a, (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V then
          ENNReal.ofReal (-envCubeMu a V q) else 0) ∂(environmentLaw d lam P₀ h.carried) +
        C * ENNReal.ofReal ((∑ i, |q i|) ^ 2 * Real.exp (-c * (3 : ℝ) ^ V.scale)) ∧
      ∫⁻ a, (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V then
          ENNReal.ofReal (-envCubeMu a V q) else 0) ∂(environmentLaw d lam P₀ h.carried) ≤
        ∫⁻ a, envCubeMuStat V q a ∂(environmentLaw d lam P₀ h.carried) +
        C * ENNReal.ofReal ((∑ i, |q i|) ^ 2 * Real.exp (-c * (3 : ℝ) ^ V.scale)) := by
  have hd0 : 0 < d := by omega
  have hlam : 0 < (lam : ℝ) := lam.2.1
  obtain ⟨C, hC, c, hc, hbad⟩ := exists_measure_not_envCubeStatGood_le_unif hd hpc
  set A : ℝ := d * coarseGradConstant d ^ 2 * (lam : ℝ)⁻¹ with hA
  have hA0 : 0 ≤ A := by positivity
  set M : ℝ := (max 1 (2 * ((2 * d : ℕ) + 1) / c)) ^ (2 * d) with hM
  refine ⟨ENNReal.ofReal (A * M) * (2 * C), by finiteness, c / 2, by positivity,
    fun P₀ h hp V q => ?_⟩
  subst hp
  have hbad := hbad P₀ h rfl
  set B := {a : Environment d lam | ¬ CubeStatGood (openEdges a) V} with hBdef
  have hB : MeasurableSet B :=
    (measurable_openEdges (measurableSet_cubeStatGood V)).compl
  set s := (∑ i, |q i|) ^ 2 with hs
  have hs0 : 0 ≤ s := by positivity
  set K : ℝ≥0∞ := ENNReal.ofReal (A * s * V.latticeVolume ^ 2) with hK
  have hKe : K * environmentLaw d lam P₀ h.carried B ≤
      ENNReal.ofReal (A * M) * (2 * C) *
        ENNReal.ofReal (s * Real.exp (-(c / 2) * (3 : ℝ) ^ V.scale)) := by
    refine (mul_le_mul' le_rfl (hbad V)).trans ?_
    have hpoly := latticeVolume_sq_mul_exp_le d hc V
    rw [← hM] at hpoly
    have hAB : A * s * V.latticeVolume ^ 2 * Real.exp (-c * (3 : ℝ) ^ V.scale) ≤
        A * M * (s * Real.exp (-(c / 2) * (3 : ℝ) ^ V.scale)) := by
      calc A * s * V.latticeVolume ^ 2 * Real.exp (-c * (3 : ℝ) ^ V.scale)
          = A * s * (V.latticeVolume ^ 2 * Real.exp (-c * (3 : ℝ) ^ V.scale)) := by ring
        _ ≤ A * s * (M * Real.exp (-(c / 2) * (3 : ℝ) ^ V.scale)) :=
            mul_le_mul_of_nonneg_left hpoly (by positivity)
        _ = A * M * (s * Real.exp (-(c / 2) * (3 : ℝ) ^ V.scale)) := by ring
    calc K * (2 * C * ENNReal.ofReal (Real.exp (-c * (3 : ℝ) ^ V.scale)))
        = 2 * C * ENNReal.ofReal (A * s * V.latticeVolume ^ 2 *
            Real.exp (-c * (3 : ℝ) ^ V.scale)) := by
          rw [hK, ENNReal.ofReal_mul (p := A * s * V.latticeVolume ^ 2) (by positivity)]
          ring
      _ ≤ 2 * C * ENNReal.ofReal (A * M * (s * Real.exp (-(c / 2) * (3 : ℝ) ^ V.scale))) :=
          mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hAB)
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity)]
          ring
  have hle : ∀ a, envCubeMuStat V q a ≤ K := fun a => envCubeMu_indicator_le hd0 _ q _
  refine ⟨?_, ?_⟩
  · refine (lintegral_le_lintegral_add_of_le_off _ hB hle fun a ha => ?_).trans
      (add_le_add le_rfl hKe)
    simp only [B, Set.mem_setOf_eq, not_not] at ha
    exact (envCubeMuStat_eq_of_good ha q).le
  · refine (lintegral_le_lintegral_add_of_le_off _ hB (envCubeMu_indicator_le hd0 V q)
      fun a ha => ?_).trans (add_le_add le_rfl hKe)
    simp only [B, Set.mem_setOf_eq, not_not] at ha
    exact (envCubeMuStat_eq_of_good ha q).ge

/-- **Uniform approximate stationarity of `μ`** (constants before `P₀`). -/
theorem exists_lintegral_neg_envCubeMu_le_of_scale_eq_unif [NeZero d]
    (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ (V W : TriadicCube d),
      V.scale = W.scale → ∀ q : Fin d → ℝ,
      ∫⁻ a, (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) W then
          ENNReal.ofReal (-envCubeMu a W q) else 0) ∂(environmentLaw d lam P₀ h.carried) ≤
        ∫⁻ a, (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V then
          ENNReal.ofReal (-envCubeMu a V q) else 0) ∂(environmentLaw d lam P₀ h.carried) +
        C * ENNReal.ofReal ((∑ i, |q i|) ^ 2 * Real.exp (-c * (3 : ℝ) ^ V.scale)) := by
  obtain ⟨C, hC, c, hc, hloc⟩ := exists_envCubeMuStat_localization_unif hd hpc
  refine ⟨2 * C, by finiteness, c, hc, fun P₀ h hp V W hVW q => ?_⟩
  subst hp
  have hloc := hloc P₀ h rfl
  have hstat : ∫⁻ a, envCubeMuStat W q a ∂(environmentLaw d lam P₀ h.carried) =
      ∫⁻ a, envCubeMuStat V q a ∂(environmentLaw d lam P₀ h.carried) := by
    rw [lintegral_envCubeMuStat_eq, lintegral_envCubeMuStat_eq,
      TriadicCube.atOrigin_eq_of_scale_eq hVW]
  have h1 := (hloc W q).2
  have h2 := (hloc V q).1
  rw [← hVW] at h1
  calc _ ≤ _ := h1
    _ = ∫⁻ a, envCubeMuStat V q a ∂(environmentLaw d lam P₀ h.carried) +
        C * ENNReal.ofReal ((∑ i, |q i|) ^ 2 * Real.exp (-c * (3 : ℝ) ^ V.scale)) := by
        rw [hstat]
    _ ≤ _ := by
        refine (add_le_add h2 le_rfl).trans (le_of_eq ?_)
        ring

/-- **Uniform approximate monotonicity of `E[ν]`** (constants before `P₀`). -/
theorem exists_integral_envCubeNu_le_of_scale_le_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ (U V : TriadicCube d) (p : Fin d → ℝ),
      V.scale ≤ U.scale →
      ∫ a, envCubeNu a U p ∂(environmentLaw d lam P₀ h.carried) ≤
        ∫ a, envCubeNu a V p ∂(environmentLaw d lam P₀ h.carried) +
          C * (∑ i, |p i|) ^ 2 / √3 ^ V.scale := by
  obtain ⟨C₁, c₁, C₂, hC₁, hc₁, hC₂, hsum⟩ :=
    exists_sum_measure_exceptionalMajorant_le hd hpc
  set C₃ := (Nat.factorial 1 : ℝ) / (c₁ / 2) ^ 1
  have hC₃ : 0 ≤ C₃ := by positivity
  refine ⟨3 ^ d / 2 * (C₁ * C₃ + C₂ + 1), by positivity, fun P₀ h hp U V p hn => ?_⟩
  subst hp
  set n := V.scale
  set t := √3 ^ n with ht
  have ht0 : 0 < t := by positivity
  have ht2 : t ^ 2 = (3 : ℝ) ^ n := by
    rw [ht, ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have h1 := integral_envCubeNu_le_of_scale_le_aux h hn p ht0
  have hb := hsum U n hn
  have hvol := U.latticeVolume_pos
  have hexp : (3 : ℝ) ^ n * Real.exp (-c₁ * (3 : ℝ) ^ n) ≤ C₃ := by
    have h2 := pow_mul_exp_neg_le 1 hc₁ (by positivity : (0 : ℝ) ≤ 3 ^ n)
    rw [pow_one] at h2
    have h3 : Real.exp (-(c₁ / 2) * (3 : ℝ) ^ n) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 < c₁ / 2 * (3 : ℝ) ^ n := by positivity
      linarith)
    calc (3 : ℝ) ^ n * Real.exp (-c₁ * (3 : ℝ) ^ n)
        ≤ C₃ * Real.exp (-(c₁ / 2) * (3 : ℝ) ^ n) := h2
      _ ≤ C₃ * 1 := mul_le_mul_of_nonneg_left h3 hC₃
      _ = C₃ := mul_one _
  have hratio : t * (∑ x ∈ U.toIntegerCube.vertices,
      (latticeBondLaw d (openProbability P₀) {ω | ExceptionalMajorant ω n x}).toReal) /
        U.latticeVolume + 1 / t ≤ (C₁ * C₃ + C₂ + 1) / t := by
    have h4 : t * (∑ x ∈ U.toIntegerCube.vertices,
        (latticeBondLaw d (openProbability P₀) {ω | ExceptionalMajorant ω n x}).toReal) /
          U.latticeVolume ≤ t * (C₁ * Real.exp (-c₁ * (3 : ℝ) ^ n) + C₂ / (3 : ℝ) ^ n) := by
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ ht0.le
      rw [div_le_iff₀ hvol]
      linarith
    have h5 : t * (C₁ * Real.exp (-c₁ * (3 : ℝ) ^ n) + C₂ / (3 : ℝ) ^ n) ≤
        (C₁ * C₃ + C₂) / t := by
      rw [le_div_iff₀ ht0]
      have e : t * (C₁ * Real.exp (-c₁ * (3 : ℝ) ^ n) + C₂ / (3 : ℝ) ^ n) * t =
          C₁ * ((3 : ℝ) ^ n * Real.exp (-c₁ * (3 : ℝ) ^ n)) + C₂ := by
        rw [show t * (C₁ * Real.exp (-c₁ * (3 : ℝ) ^ n) + C₂ / (3 : ℝ) ^ n) * t =
          t ^ 2 * (C₁ * Real.exp (-c₁ * (3 : ℝ) ^ n) + C₂ / (3 : ℝ) ^ n) by ring, ht2]
        field_simp
      rw [e]
      have := mul_le_mul_of_nonneg_left hexp hC₁
      linarith
    have e2 : (C₁ * C₃ + C₂) / t + 1 / t = (C₁ * C₃ + C₂ + 1) / t := by ring
    linarith
  have hK0 : 0 ≤ 3 ^ d / 2 * (∑ i, |p i|) ^ 2 := by positivity
  calc ∫ a, envCubeNu a U p ∂(environmentLaw d lam P₀ h.carried)
      ≤ ∫ a, envCubeNu a V p ∂(environmentLaw d lam P₀ h.carried) +
          3 ^ d / 2 * (∑ i, |p i|) ^ 2 *
          (t * (∑ x ∈ U.toIntegerCube.vertices,
            (latticeBondLaw d (openProbability P₀) {ω | ExceptionalMajorant ω n x}).toReal) /
              U.latticeVolume + 1 / t) := h1
    _ ≤ ∫ a, envCubeNu a V p ∂(environmentLaw d lam P₀ h.carried) +
          3 ^ d / 2 * (∑ i, |p i|) ^ 2 * ((C₁ * C₃ + C₂ + 1) / t) := by gcongr
    _ = _ := by ring

end Rigidity.Conductance
