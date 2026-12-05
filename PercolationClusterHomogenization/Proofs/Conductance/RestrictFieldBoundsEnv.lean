import PercolationClusterHomogenization.Proofs.Conductance.RestrictFieldEnv
import PercolationClusterHomogenization.Proofs.Conductance.RestrictQuadCoarsenEnv

/-!
# Lemma 5.5 for the pairings with a bounded field, with conductances: expectation

The weighted version of the probabilistic part of `Proofs/Cluster/GeneralRestrictField.lean`, for
the minimizers of the weighted `μ` (the only case used by `GeneralOneVarEst.lean`), continuing
`RestrictFieldEnv.lean`. By the Cauchy–Schwarz inequality
(`cubeRestrictFieldError_le_energy`) the quantity is at most `G²` times the majorant of
`envCubeMuRestrictError_le_sizeSum` (`envCubeMuRestrictFieldError_le_sizeSum`), whose second moment
is `O(G⁴ |q|⁴ |U|²)` under the environment law (`exists_envCubeMuRestrictFieldError_majorant`);
the bad event has probability `O(3^{-(4d+1) n})` and Lemma 5.4 with conductances bounds the weighted
energy of the differences. Hence for `2d ≤ n < m ≤ 2n` and `|g| ≤ G`,
`E[envCubeMuRestrictFieldError(□_m, n, q, g)] ≤ C G² |q|² (∑_{k=n}^{m-1} τ_k + 3^{-n/4})`,
`τ_k = envCubeTau h k` (`exists_lintegral_envCubeMuRestrictFieldError_le`), under the environment
law. **Constant changes:** as in `RestrictFieldEnv.lean`, `Λ₀` becomes `λ⁻¹ Λ₀` and the majorant
constant carries `λ⁻²`; the constants of Lemma 5.4 are those of `TauDefects.lean`.
-/

open MeasureTheory LatticeProb.Percolation Rigidity.Percolation Rigidity.External
  Rigidity.Proofs.Cluster Rigidity.Proofs.Cluster.GeneralDim
open scoped BigOperators Classical ENNReal

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **A majorant of the quantity of Lemma 5.5 for a field and the weighted minimizers of `μ` by
the partition sizes**: it is at most `G²` times the majorant
`16 d² (λ⁻² d² K²) K² |q|² S(U)² / |U|` of the quantity for the directions. -/
theorem envCubeMuRestrictFieldError_le_sizeSum (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d} {n : ℕ} (hn : n ≤ U.scale)
    (q : Fin d → ℝ) {g : Vertex d → Fin d → ℝ} {G : ℝ} (hg : ∀ x i, |g x i| ≤ G) :
    envCubeMuRestrictFieldError a U n q g ≤
      G ^ 2 * (16 * d ^ 2 * ((lam : ℝ)⁻¹ ^ 2 * (d * d * coarseGradConstant d ^ 2)) *
        coarseGradConstant d ^ 2 * (∑ i, q i ^ 2) *
          partitionSizeSum (openEdges a) U.toIntegerCube.vertices (2 * d - 1) ^ 2 /
            U.latticeVolume) := by
  have hlam : (0 : ℝ) ≤ (lam : ℝ)⁻¹ := inv_nonneg.2 lam.2.1.le
  set c := 2 * ((lam : ℝ)⁻¹ ^ 2 * (d * d * coarseGradConstant d ^ 2)) *
    coarseGradConstant d ^ 2 * (∑ i, q i ^ 2) with hc
  have hc0 : 0 ≤ c := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (q i)
    positivity
  set S := partitionSizeSum (openEdges a) U.toIntegerCube.vertices (2 * d - 1) with hS
  have h := cubeRestrictFieldError_le_energy (ω := openEdges a) hn hg (envCubeMuMinimizer a U q)
    (fun V => envCubeMuMinimizer a V q)
  have hU := sum_gradNormIn_coarse_envCubeMuMinimizer_le hd hP U q
  have hV : ∑ V ∈ U.subcubesAt n, ∑ x ∈ V.toIntegerCube.vertices,
      gradNormIn (nearestNeighborGraph d) V.toIntegerCube.vertices
        (fun x => cubeExtend (openEdges a) V (envCubeMuMinimizer a V q)
          (partitionAnchor (openEdges a) x)) x ^ 2 ≤ c * S ^ 2 := by
    calc ∑ V ∈ U.subcubesAt n, ∑ x ∈ V.toIntegerCube.vertices,
          gradNormIn (nearestNeighborGraph d) V.toIntegerCube.vertices
            (fun x => cubeExtend (openEdges a) V (envCubeMuMinimizer a V q)
              (partitionAnchor (openEdges a) x)) x ^ 2
        ≤ ∑ V ∈ U.subcubesAt n,
            c * partitionSizeSum (openEdges a) V.toIntegerCube.vertices (2 * d - 1) ^ 2 :=
          Finset.sum_le_sum fun V _ => sum_gradNormIn_coarse_envCubeMuMinimizer_le hd hP V q
      _ ≤ ∑ V ∈ U.subcubesAt n,
            c * (partitionSizeSum (openEdges a) V.toIntegerCube.vertices (2 * d - 1) * S) := by
          refine Finset.sum_le_sum fun V hVm => mul_le_mul_of_nonneg_left ?_ hc0
          rw [sq]
          refine mul_le_mul_of_nonneg_left ?_ (partitionSizeSum_nonneg _ _)
          rw [hS, ← sum_subcubesAt_partitionSizeSum hn]
          exact Finset.single_le_sum (f := fun V => partitionSizeSum (openEdges a)
            V.toIntegerCube.vertices (2 * d - 1)) (fun V _ => partitionSizeSum_nonneg _ _) hVm
      _ = c * S ^ 2 := by
          rw [← Finset.mul_sum, ← Finset.sum_mul, sum_subcubesAt_partitionSizeSum hn, ← hS]
          ring
  have hvol := U.latticeVolume_pos
  unfold envCubeMuRestrictFieldError
  refine h.trans ?_
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hS0 : 0 ≤ c * S ^ 2 := by positivity
  rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_div_iff_of_pos_right hvol]
  have e : G ^ 2 * (16 * (d : ℝ) ^ 2 * ((lam : ℝ)⁻¹ ^ 2 * (d * d * coarseGradConstant d ^ 2)) *
      coarseGradConstant d ^ 2 * (∑ i, q i ^ 2) * S ^ 2) =
        4 * d * G ^ 2 * (d * (2 * (c * S ^ 2))) := by
    rw [hc]
    ring
  rw [e]
  have hsum : (∑ x ∈ U.toIntegerCube.vertices, gradNormIn (nearestNeighborGraph d)
      U.toIntegerCube.vertices (fun x => cubeExtend (openEdges a) U (envCubeMuMinimizer a U q)
        (partitionAnchor (openEdges a) x)) x ^ 2 +
      ∑ V ∈ U.subcubesAt n, ∑ x ∈ V.toIntegerCube.vertices, gradNormIn (nearestNeighborGraph d)
        V.toIntegerCube.vertices (fun x => cubeExtend (openEdges a) V (envCubeMuMinimizer a V q)
          (partitionAnchor (openEdges a) x)) x ^ 2) ≤ d * (2 * (c * S ^ 2)) := by
    have h2 : 2 * (c * S ^ 2) ≤ d * (2 * (c * S ^ 2)) := le_mul_of_one_le_left (by positivity) hd1
    linarith
  exact mul_le_mul_of_nonneg_left hsum (by positivity)

/-- **The measurable majorant of Lemma 5.5 for a field and `μ`, uniformly**: `C` precedes `P₀`. -/
theorem exists_envCubeMuRestrictFieldError_majorant_unif [NeZero d]
    (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ 
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ (U : TriadicCube d) (n : ℕ), n ≤ U.scale → ∀ (q : Fin d → ℝ)
      (g : Vertex d → Fin d → ℝ) (G : ℝ), (∀ x i, |g x i| ≤ G) →
      ∃ M : Environment d lam → ℝ≥0∞, Measurable M ∧
        (∀ᵐ a ∂(environmentLaw d lam P₀ h.carried),
          ENNReal.ofReal (envCubeMuRestrictFieldError a U n q g) ≤ M a) ∧
        ∫⁻ a, M a ^ 2 ∂(environmentLaw d lam P₀ h.carried) ≤
          C * ENNReal.ofReal (G ^ 2 * ∑ i, q i ^ 2) ^ 2 *
            (U.toIntegerCube.vertices.card : ℝ≥0∞) ^ 2 := by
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
  refine ⟨ENNReal.ofReal (c ^ 2 * Cτ), ENNReal.ofReal_ne_top, fun P₀ h hp U n hn q g G hg => ?_⟩
  subst hp
  set P : ℝ := G ^ 2 * ∑ i, q i ^ 2 with hP
  have hP0 : 0 ≤ P := mul_nonneg (sq_nonneg G) (Finset.sum_nonneg fun i _ => sq_nonneg (q i))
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
    refine ENNReal.ofReal_le_ofReal
      ((envCubeMuRestrictFieldError_le_sizeSum hd0 hPa hn q hg).trans (le_of_eq ?_))
    rw [hP, hc]
    ring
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

/-- **A measurable majorant of the quantity of Lemma 5.5 for a field and the weighted minimizers
of `μ` with a second moment**: `E[M²] ≤ C G⁴ |q|⁴ |U|²`. -/
theorem exists_envCubeMuRestrictFieldError_majorant [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (U : TriadicCube d) (n : ℕ), n ≤ U.scale → ∀ (q : Fin d → ℝ)
      (g : Vertex d → Fin d → ℝ) (G : ℝ), (∀ x i, |g x i| ≤ G) →
      ∃ M : Environment d lam → ℝ≥0∞, Measurable M ∧
        (∀ᵐ a ∂(environmentLaw d lam P₀ h.carried),
          ENNReal.ofReal (envCubeMuRestrictFieldError a U n q g) ≤ M a) ∧
        ∫⁻ a, M a ^ 2 ∂(environmentLaw d lam P₀ h.carried) ≤
          C * ENNReal.ofReal (G ^ 2 * ∑ i, q i ^ 2) ^ 2 *
            (U.toIntegerCube.vertices.card : ℝ≥0∞) ^ 2 := by
  obtain ⟨C, hC, H⟩ :=
    exists_envCubeMuRestrictFieldError_majorant_unif (lam := lam) h.two_le h.supercritical
  exact ⟨C, hC, H P₀ h rfl⟩


/-- **Lemma 5.5 for the pairings with a bounded field, uniformly**: `C` is chosen before `P₀`. -/
theorem exists_lintegral_envCubeMuRestrictFieldError_le_unif [NeZero d]
    (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ 
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ (n m : ℕ) (q : Fin d → ℝ) (g : Vertex d → Fin d → ℝ) (G : ℝ),
      (∀ x i, |g x i| ≤ G) → 2 * d ≤ n → n < m → m ≤ 2 * n →
      ∫⁻ a, ENNReal.ofReal (envCubeMuRestrictFieldError a ⟨m, 0⟩ n q g)
          ∂(environmentLaw d lam P₀ h.carried) ≤
        ENNReal.ofReal (C * (G ^ 2 * ∑ i, q i ^ 2) *
          (∑ k ∈ Finset.Ico n m, envCubeTau h k + 1 / √(√((3 : ℝ) ^ n)))) := by
  have hd0 : 0 < d := by omega
  have hlam : (0 : ℝ) ≤ (lam : ℝ)⁻¹ := inv_nonneg.2 lam.2.1.le
  obtain ⟨A₀, s, has, hpack⟩ := exists_environmentLaw_cubeRestrictBad_le_unif hd hpc
  obtain ⟨ε, hε, t, ht, hMU⟩ := meyers_rh_uniform_env hd0 lam A₀
  have hp1 : 1 < 1 + ε / 2 := by linarith
  have hpq : (1 + ε / 2).HolderConjugate (1 + ε / 2).conjExponent :=
    Real.HolderConjugate.conjExponent hp1
  set r := (1 + ε / 2).conjExponent with hr
  set τ : ℕ := ⌈((2 * d - 1 : ℕ) : ℝ) * r⌉₊ with hτ
  have hτr : ((2 * d - 1 : ℕ) : ℝ) * r ≤ τ := Nat.le_ceil _
  obtain ⟨Aτ, hAτ, htK⟩ := hpack τ
  obtain ⟨K, hK, hMβ⟩ := htK t ht
  obtain ⟨CM, hCM, hMey⟩ := hMU K hK
  obtain ⟨Cb, hCb, hbad⟩ := hMβ 2 (4 * d + 1)
  obtain ⟨CD, hCD, hdef⟩ := exists_lintegral_envCubeMuDefect_le_tau_unif hd hpc
  obtain ⟨Cmj, hCmj, hmaj⟩ := exists_envCubeMuRestrictFieldError_majorant_unif hd hpc
  set Λ₀ := (lam : ℝ)⁻¹ * restrictOffBadConst d (Aτ ^ (1 / r)) CM (1 + ε / 2) with hΛ₀def
  have hΛ₀ : 0 ≤ Λ₀ :=
    mul_nonneg hlam (restrictOffBadConst_nonneg (Real.rpow_nonneg hAτ _) hCM)
  set Ccs : ℝ := ((Cmj * Cb) ^ (1 / 2 : ℝ)).toReal with hCcs
  have hCcs0 : 0 ≤ Ccs := ENNReal.toReal_nonneg
  refine ⟨Λ₀ * CD + Ccs, by positivity, fun P₀ h hp n m q g G hg hn hnm hmn => ?_⟩
  subst hp
  set μ := environmentLaw d lam P₀ h.carried with hμ
  have hae := (ae_partitionEvent_environmentLaw h).and (has P₀ h rfl)
  have hdef := hdef P₀ h rfl
  have hmaj := hmaj P₀ h rfl
  have hbad := hbad P₀ h rfl
  set U : TriadicCube d := ⟨m, 0⟩ with hU
  have hUs : U.scale = m := rfl
  obtain ⟨M, hMm, hMle, hM2⟩ := hmaj U n hnm.le q g G hg
  set P := ∑ i, q i ^ 2 with hPdef
  set T := ∑ k ∈ Finset.Ico n m, envCubeTau h k + 1 / √(√((3 : ℝ) ^ n)) with hTdef
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun i _ => sq_nonneg (q i)
  have hGP0 : 0 ≤ G ^ 2 * P := mul_nonneg (sq_nonneg G) hP0
  have hT1 : (3 : ℝ) ^ (-(n : ℝ) / 4) ≤ T := by
    rw [three_rpow_neg_div_four_eq]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun k _ => envCubeTau_nonneg h k)
  have hT0 : 0 ≤ T := le_trans (by positivity) hT1
  have hvol := U.latticeVolume_pos
  set Bd : Set (Environment d lam) := {a | openEdges a ∈ cubeRestrictBad s t K τ Aτ U n} with hBd
  set f : Environment d lam → ℝ≥0∞ := fun a =>
    ENNReal.ofReal (G ^ 2 * Λ₀ * (envCubeMuDefect a U n q / U.latticeVolume)) with hfdef
  have hgood : ∀ᵐ a ∂μ, a ∉ Bd →
      ENNReal.ofReal (envCubeMuRestrictFieldError a U n q g) ≤ f a := by
    filter_upwards [hae] with a ⟨hP, hs⟩ ha
    have hMey' : EnvMeyersOn a A₀ ε t K CM := fun U₀ u n' x₀ s' => hMey a U₀ u n' x₀ s'
    exact ENNReal.ofReal_le_ofReal (envCubeMuRestrictFieldError_le_of_not_mem_cubeRestrictBad hd0
      hpq hτr hCM hAτ hMey' hP hs hn hnm ha q hg)
  have hsplit := lintegral_le_add_sqrt_measure μ
    (fun a => ENNReal.ofReal (envCubeMuRestrictFieldError a U n q g)) f M Bd hMm hgood hMle
  refine hsplit.trans ?_
  have h1 : ∫⁻ a, f a ∂μ ≤ ENNReal.ofReal (Λ₀ * CD * (G ^ 2 * P) * T) := by
    have hpt : ∀ a, f a = ENNReal.ofReal (G ^ 2 * Λ₀ / U.latticeVolume) *
        ENNReal.ofReal (envCubeMuDefect a U n q) := fun a => by
      simp only [hfdef]
      rw [← ENNReal.ofReal_mul (div_nonneg (mul_nonneg (sq_nonneg G) hΛ₀) hvol.le)]
      congr 1
      ring
    rw [lintegral_congr hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ENNReal.ofReal (G ^ 2 * Λ₀ / U.latticeVolume) *
          ∫⁻ a, ENNReal.ofReal (envCubeMuDefect a U n q) ∂μ
        ≤ ENNReal.ofReal (G ^ 2 * Λ₀ / U.latticeVolume) *
            ENNReal.ofReal (U.latticeVolume * (CD * P * T)) :=
          mul_le_mul_of_nonneg_left (hdef n m q hnm.le) zero_le
      _ = ENNReal.ofReal (Λ₀ * CD * (G ^ 2 * P) * T) := by
          rw [← ENNReal.ofReal_mul (div_nonneg (mul_nonneg (sq_nonneg G) hΛ₀) hvol.le)]
          congr 1
          field_simp
  have h2 : (∫⁻ a, M a ^ 2 ∂μ) ^ (1 / 2 : ℝ) * μ Bd ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Ccs * (G ^ 2 * P) * (3 : ℝ) ^ (-(n : ℝ) / 4)) := by
    refine le_trans ?_ (sqrt_cubeBadTerm_le hCmj hCb hGP0 (by rw [hUs]; exact hmn))
    exact mul_le_mul' (ENNReal.rpow_le_rpow hM2 (by norm_num))
      (ENNReal.rpow_le_rpow (hbad U n hn hnm hmn) (by norm_num))
  calc ∫⁻ a, f a ∂μ + (∫⁻ a, M a ^ 2 ∂μ) ^ (1 / 2 : ℝ) * μ Bd ^ (1 / 2 : ℝ)
      ≤ ENNReal.ofReal (Λ₀ * CD * (G ^ 2 * P) * T) +
          ENNReal.ofReal (Ccs * (G ^ 2 * P) * (3 : ℝ) ^ (-(n : ℝ) / 4)) :=
        add_le_add h1 h2
    _ = ENNReal.ofReal (Λ₀ * CD * (G ^ 2 * P) * T +
          Ccs * (G ^ 2 * P) * (3 : ℝ) ^ (-(n : ℝ) / 4)) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ ENNReal.ofReal ((Λ₀ * CD + Ccs) * (G ^ 2 * P) * T) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h3 : Ccs * (G ^ 2 * P) * (3 : ℝ) ^ (-(n : ℝ) / 4) ≤ Ccs * (G ^ 2 * P) * T :=
          mul_le_mul_of_nonneg_left hT1 (by positivity)
        nlinarith

/-- **Lemma 5.5 of Armstrong and Dario for the pairings with a bounded field, with conductances**
(the form used in Step 3 of the proof of Lemma 5.7, every dimension `d ≥ 2`): for
`2d ≤ n < m ≤ 2n` and a field `g` with `|g| ≤ G`,
`E[envCubeMuRestrictFieldError(□_m, n, q, g)] ≤ C G² |q|² (∑_{k=n}^{m-1} τ_k + 3^{-n/4})`. -/
theorem exists_lintegral_envCubeMuRestrictFieldError_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n m : ℕ) (q : Fin d → ℝ) (g : Vertex d → Fin d → ℝ) (G : ℝ),
      (∀ x i, |g x i| ≤ G) → 2 * d ≤ n → n < m → m ≤ 2 * n →
      ∫⁻ a, ENNReal.ofReal (envCubeMuRestrictFieldError a ⟨m, 0⟩ n q g)
          ∂(environmentLaw d lam P₀ h.carried) ≤
        ENNReal.ofReal (C * (G ^ 2 * ∑ i, q i ^ 2) *
          (∑ k ∈ Finset.Ico n m, envCubeTau h k + 1 / √(√((3 : ℝ) ^ n)))) := by
  obtain ⟨C, hC, H⟩ :=
    exists_lintegral_envCubeMuRestrictFieldError_le_unif (lam := lam) h.two_le h.supercritical
  exact ⟨C, hC, H P₀ h rfl⟩


end Rigidity.Conductance
