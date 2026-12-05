import PercolationClusterHomogenization.Proofs.Conductance.CubeMuConvergence
import PercolationClusterHomogenization.Proofs.Conductance.CubeNuMonotone

/-!
# Uniform versions of the moment and monotonicity inputs for `μ` and `ν` with conductances

Each constant-carrying theorem below restates a theorem of the weighted library with the
quantifiers reordered: the constants are chosen from `d`, `λ`, a fixed `prob : unitInterval` with
`criticalProbability d < prob` and the hypothesis `2 ≤ d`, before the law `P₀` (carried by
`{0} ∪ [λ, 1]`, with `openProbability P₀ = prob`) is given. The proofs are those of the original
statements: the unit lemmas are applied at `prob` first, and the equation
`openProbability P₀ = prob` is substituted once `P₀` is introduced. Non-existential lemmas
(`integral_envCubeNu_le_of_scale_le_aux`, `envCubeMuStat_eq_of_good`, ...) are reused as they are.

The statements correspond to
`exists_lintegral_neg_envCubeMu_le`, `exists_measure_not_envCubeStatGood_le`,
`exists_envCubeMuStat_localization`, `exists_lintegral_neg_envCubeMu_le_of_scale_eq`,
`exists_lintegral_sum_envCubeMu_subcubes_sub_le`, `exists_lintegral_neg_envCubeMu_le_of_scale_le`
and `exists_integral_envCubeNu_le_of_scale_le`.
-/

open MeasureTheory Filter Topology LatticeProb LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External
open scoped Classical ENNReal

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

/-- **Uniform expected error in the subadditivity of `μ`** (constants before `P₀`). -/
theorem exists_lintegral_sum_envCubeMu_subcubes_sub_le_unif [NeZero d]
    (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ (U : TriadicCube d) (n : ℕ), n ≤ U.scale →
      ∀ q : Fin d → ℝ,
      ∫⁻ a, (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) U then
          ENNReal.ofReal (∑ x ∈ U.toIntegerCube.vertices,
              (if PartitionResolved (openEdges a) (triadicCubeAt n x) then
                envCubeMu a (triadicCubeAt n x) q else 0) -
            envCubeMu a U q * U.latticeVolume) else 0) ∂(environmentLaw d lam P₀ h.carried) ≤
        ENNReal.ofReal (C * (∑ i, |q i|) ^ 2 * U.latticeVolume / √(√((3 : ℝ) ^ n))) := by
  have hd0 : 0 < d := by omega
  obtain ⟨θ, hθ, hmom⟩ := exists_integral_sum_stoppingSize_pow_le hd hpc
  obtain ⟨C₁, c₁, C₂, hC₁, hc₁, hC₂, hEM⟩ := exists_sum_measure_exceptionalMajorant_le hd hpc
  set M₁ : ℝ := 2 * ((2 * (d - 1)).factorial : ℝ) * θ ^ (2 * (d - 1)) with hM₁
  set M₄ : ℝ := 2 * ((2 * (2 * d)).factorial : ℝ) * θ ^ (2 * (2 * d)) with hM₄
  set M' : ℝ := M₄ + C₁ / c₁ + C₂ with hM'
  set K := envMuSubaddConst d lam with hK
  have hK0 : 0 ≤ K := envMuSubaddConst_nonneg d lam
  have hM₁0 : 0 ≤ M₁ := by positivity
  have hM₄0 : 0 ≤ M₄ := by positivity
  have hM'0 : 0 ≤ M' := by positivity
  refine ⟨K * (M₁ + M') / 2, by positivity, fun P₀ h hp U n hn q => ?_⟩
  subst hp
  set μ := latticeBondLaw d (openProbability P₀) with hμ
  set S := U.toIntegerCube.vertices with hSdef
  have hcard : (S.card : ℝ) = U.latticeVolume := U.card_toIntegerCube_vertices
  have hvol := U.latticeVolume_pos
  set Qs := (∑ i, |q i|) ^ 2 with hQs
  have hQs0 : 0 ≤ Qs := by positivity
  set X := √((3 : ℝ) ^ n) with hXdef
  set Y := √X with hYdef
  have hX : 0 < X := Real.sqrt_pos.2 (by positivity)
  have hY : 0 < Y := Real.sqrt_pos.2 hX
  have hXY : X = Y ^ 2 := (Real.sq_sqrt hX.le).symm
  have h3X : (3 : ℝ) ^ n = X ^ 2 := (Real.sq_sqrt (by positivity)).symm
  set t := 1 / Y with ht
  have ht0 : 0 < t := by positivity
  set lm := 1 / X with hlm
  have hlm0 : 0 < lm := by positivity
  -- measurability and integrability
  have hsm := measurable_stoppingSize_goodCubes (d := d)
  have hEMm : ∀ z, MeasurableSet {ω : Configuration d | ExceptionalMajorant ω n z} :=
    fun z => measurableSet_exceptionalMajorant n z
  have hA_int : Integrable (fun ω => partitionSizeSum ω S (2 * (d - 1))) μ := (hmom _ S).1
  have hA_le : ∫ ω, partitionSizeSum ω S (2 * (d - 1)) ∂μ ≤ M₁ * U.latticeVolume := by
    rw [← hcard]; exact (hmom _ S).2
  have hA4_int : Integrable (fun ω => partitionSizeSum ω S (2 * (2 * d))) μ := (hmom _ S).1
  have hA4_le : ∫ ω, partitionSizeSum ω S (2 * (2 * d)) ∂μ ≤ M₄ * U.latticeVolume := by
    rw [← hcard]; exact (hmom _ S).2
  have hind_int : ∀ z, Integrable
      ({ω : Configuration d | ExceptionalMajorant ω n z}.indicator 1) μ :=
    fun z => (integrable_const (1 : ℝ)).indicator (hEMm z)
  have hE_int : Integrable (fun ω => ∑ z ∈ S,
      {ω' : Configuration d | ExceptionalMajorant ω' n z}.indicator (1 : Configuration d → ℝ) ω)
      μ := integrable_finsetSum _ fun z _ => hind_int z
  have hE_eq : ∫ ω, (∑ z ∈ S, {ω' : Configuration d | ExceptionalMajorant ω' n z}.indicator
      (1 : Configuration d → ℝ) ω) ∂μ =
      ∑ z ∈ S, (μ {ω : Configuration d | ExceptionalMajorant ω n z}).toReal := by
    rw [integral_finsetSum _ fun z _ => hind_int z]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [integral_indicator_one (hEMm z), measureReal_def]
  have hE_le : ∑ z ∈ S, (μ {ω : Configuration d | ExceptionalMajorant ω n z}).toReal ≤
      U.latticeVolume * (C₁ * Real.exp (-c₁ * X ^ 2) + C₂ / X ^ 2) := by
    rw [← h3X]; exact hEM U n hn
  have hind01 : ∀ ω z, 0 ≤ {ω' : Configuration d | ExceptionalMajorant ω' n z}.indicator
      (1 : Configuration d → ℝ) ω ∧ {ω' : Configuration d | ExceptionalMajorant ω' n z}.indicator
      (1 : Configuration d → ℝ) ω ≤ 1 := by
    intro ω z
    by_cases h : ω ∈ {ω' : Configuration d | ExceptionalMajorant ω' n z}
    · rw [Set.indicator_of_mem h]; simp
    · rw [Set.indicator_of_notMem h]; simp
  -- Young's inequality for the exceptional sum
  have hB_pt : ∀ ω, exceptionalSizeSum ω S n ≤
      (lm * partitionSizeSum ω S (2 * (2 * d)) + (∑ z ∈ S,
        {ω' : Configuration d | ExceptionalMajorant ω' n z}.indicator
          (1 : Configuration d → ℝ) ω) / lm) / 2 := by
    intro ω
    unfold exceptionalSizeSum partitionSizeSum
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_le_sum fun z _ => ?_
    set a := TriadicCube.stoppingSize (TriadicCube.goodCubes ω) z ^ (2 * d)
    set b := {ω' : Configuration d | ExceptionalMajorant ω' n z}.indicator
      (1 : Configuration d → ℝ) ω
    have hb2 : b ^ 2 = b := by
      rcases hind01 ω z with ⟨h0, h1⟩
      by_cases h : ω ∈ {ω' : Configuration d | ExceptionalMajorant ω' n z}
      · simp only [b, Set.indicator_of_mem h, Pi.one_apply, one_pow]
      · simp only [b, Set.indicator_of_notMem h, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow]
    have ha2 : TriadicCube.stoppingSize (TriadicCube.goodCubes ω) z ^ (2 * (2 * d)) = a ^ 2 := by
      rw [← pow_mul, mul_comm (2 * d) 2]
    have h := two_mul_mul_le_add_div hlm0 a b
    rw [hb2] at h
    rw [ha2]
    linarith
  have hB_meas : Measurable fun ω => exceptionalSizeSum ω S n := by
    unfold exceptionalSizeSum
    exact Finset.measurable_sum _ fun z _ =>
      ((hsm z).pow_const _).mul (measurable_one.indicator (hEMm z))
  have hB_nonneg : ∀ ω, 0 ≤ exceptionalSizeSum ω S n := fun ω =>
    Finset.sum_nonneg fun z _ => mul_nonneg (pow_nonneg (stoppingSize_goodCubes_nonneg ω z) _)
      (hind01 ω z).1
  have hB_int : Integrable (fun ω => exceptionalSizeSum ω S n) μ := by
    refine (hA4_int.const_mul (lm / 2) |>.add (hE_int.const_mul (1 / (2 * lm)))).mono'
      hB_meas.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hB_nonneg ω)]
    refine (hB_pt ω).trans (le_of_eq ?_)
    simp only [Pi.add_apply]
    field_simp
  have hB_le : ∫ ω, exceptionalSizeSum ω S n ∂μ ≤ U.latticeVolume * M' / X := by
    have h1 : ∫ ω, exceptionalSizeSum ω S n ∂μ ≤ ∫ ω, (lm / 2 * partitionSizeSum ω S (2 * (2 * d)) +
        1 / (2 * lm) * ∑ z ∈ S, {ω' : Configuration d | ExceptionalMajorant ω' n z}.indicator
          (1 : Configuration d → ℝ) ω) ∂μ := by
      refine integral_mono hB_int ((hA4_int.const_mul _).add (hE_int.const_mul _)) fun ω => ?_
      refine (hB_pt ω).trans (le_of_eq ?_)
      field_simp
    rw [integral_add (hA4_int.const_mul _) (hE_int.const_mul _), integral_const_mul,
      integral_const_mul, hE_eq] at h1
    have hxe : X * (C₁ * Real.exp (-c₁ * X ^ 2) + C₂ / X ^ 2) ≤ (C₁ / c₁ + C₂) / X := by
      have h2 := mul_exp_neg_mul_sq_le hc₁ hX
      have e1 : X * (C₁ * Real.exp (-c₁ * X ^ 2) + C₂ / X ^ 2) =
          C₁ * (X * Real.exp (-c₁ * X ^ 2)) + C₂ / X := by field_simp
      have e2 : (C₁ / c₁ + C₂) / X = C₁ * (1 / (c₁ * X)) + C₂ / X := by field_simp
      rw [e1, e2]
      have := mul_le_mul_of_nonneg_left h2 hC₁
      linarith
    calc ∫ ω, exceptionalSizeSum ω S n ∂μ
        ≤ lm / 2 * ∫ ω, partitionSizeSum ω S (2 * (2 * d)) ∂μ +
          1 / (2 * lm) * ∑ z ∈ S, (μ {ω : Configuration d | ExceptionalMajorant ω n z}).toReal :=
          h1
      _ ≤ lm / 2 * (M₄ * U.latticeVolume) +
          1 / (2 * lm) * (U.latticeVolume * (C₁ * Real.exp (-c₁ * X ^ 2) + C₂ / X ^ 2)) := by
          gcongr
      _ = U.latticeVolume * (M₄ / X + X * (C₁ * Real.exp (-c₁ * X ^ 2) + C₂ / X ^ 2)) / 2 := by
          rw [hlm]
          field_simp
      _ ≤ U.latticeVolume * (M₄ / X + (C₁ / c₁ + C₂) / X) / 2 := by gcongr
      _ ≤ U.latticeVolume * M' / X := by
          rw [hM']
          have : U.latticeVolume * (M₄ / X + (C₁ / c₁ + C₂) / X) / 2 =
              U.latticeVolume * (M₄ + C₁ / c₁ + C₂) / X / 2 := by
            field_simp
            ring
          rw [this]
          have h0 : 0 ≤ U.latticeVolume * (M₄ + C₁ / c₁ + C₂) / X := by positivity
          linarith

  -- the pointwise bound on the environment
  have hpt : ∀ a : Environment d lam, (if PartitionEvent (openEdges a) ∧
      PartitionResolved (openEdges a) U then
      ENNReal.ofReal (∑ x ∈ U.toIntegerCube.vertices,
          (if PartitionResolved (openEdges a) (triadicCubeAt n x) then
            envCubeMu a (triadicCubeAt n x) q else 0) -
        envCubeMu a U q * U.latticeVolume) else 0) ≤
      ENNReal.ofReal (K * Qs * (t * partitionSizeSum (openEdges a) S (2 * (d - 1)) +
        exceptionalSizeSum (openEdges a) S n / t) / 2) := by
    intro a
    split_ifs with hh
    · apply ENNReal.ofReal_le_ofReal
      refine (sum_envCubeMu_subcubes_sub_le hd0 hh.1 hh.2 hn q ht0).trans (le_of_eq ?_)
      unfold partitionSizeSum exceptionalSizeSum
      congr 4
      · exact Finset.sum_congr rfl fun z _ => by rw [stoppingSize_goodCubes_eq hh.1 z]
      · refine Finset.sum_congr rfl fun z _ => ?_
        rw [stoppingSize_goodCubes_eq hh.1 z]
        by_cases hz : ExceptionalMajorant (openEdges a) n z
        · rw [if_pos hz, Set.indicator_of_mem
            (show openEdges a ∈ {ω' | ExceptionalMajorant ω' n z} from hz), Pi.one_apply]
        · rw [if_neg hz, Set.indicator_of_notMem
            (show openEdges a ∉ {ω' | ExceptionalMajorant ω' n z} from hz)]
    · exact zero_le
  have hf_int : Integrable (fun ω => K * Qs * (t * partitionSizeSum ω S (2 * (d - 1)) +
      exceptionalSizeSum ω S n / t) / 2) μ :=
    (((hA_int.const_mul t).add (hB_int.div_const t)).const_mul (K * Qs)).div_const 2
  have hf0 : ∀ ω, 0 ≤ K * Qs * (t * partitionSizeSum ω S (2 * (d - 1)) +
      exceptionalSizeSum ω S n / t) / 2 := fun ω => by
    have hA0 : 0 ≤ partitionSizeSum ω S (2 * (d - 1)) := Finset.sum_nonneg fun z _ =>
      pow_nonneg (stoppingSize_goodCubes_nonneg ω z) _
    have := hB_nonneg ω
    positivity
  have hf_int' := integrable_comp_openEdges h hf_int
  calc _ ≤ ∫⁻ a, ENNReal.ofReal (K * Qs * (t * partitionSizeSum (openEdges a) S (2 * (d - 1)) +
        exceptionalSizeSum (openEdges a) S n / t) / 2) ∂(environmentLaw d lam P₀ h.carried) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (∫ a, K * Qs * (t * partitionSizeSum (openEdges a) S (2 * (d - 1)) +
        exceptionalSizeSum (openEdges a) S n / t) / 2 ∂(environmentLaw d lam P₀ h.carried)) :=
        (ofReal_integral_eq_lintegral_ofReal hf_int' (ae_of_all _ fun a => hf0 _)).symm
    _ = ENNReal.ofReal (∫ ω, K * Qs * (t * partitionSizeSum ω S (2 * (d - 1)) +
        exceptionalSizeSum ω S n / t) / 2 ∂μ) :=
        congrArg ENNReal.ofReal (integral_comp_openEdges h hf_int)
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [integral_div, integral_const_mul, integral_add (hA_int.const_mul t)
          (hB_int.div_const t), integral_const_mul, integral_div]
        calc K * Qs * (t * ∫ ω, partitionSizeSum ω S (2 * (d - 1)) ∂μ +
              (∫ ω, exceptionalSizeSum ω S n ∂μ) / t) / 2
            ≤ K * Qs * (t * (M₁ * U.latticeVolume) + U.latticeVolume * M' / X / t) / 2 := by
              gcongr
          _ = K * (M₁ + M') / 2 * Qs * U.latticeVolume / Y := by
              rw [ht, hXY]
              field_simp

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
