import PercolationClusterHomogenization.Proofs.Conductance.OmegaBoundEnv
import PercolationClusterHomogenization.Proofs.Conductance.OmegaMeasurableEnv
import PercolationClusterHomogenization.Proofs.Conductance.MuQuadratic
import PercolationClusterHomogenization.Proofs.Conductance.Integrability
import PercolationClusterHomogenization.Proofs.Cluster.GeneralOmegaIntegral

/-!
# The expectation of the pointwise bound of the proof of Lemma 5.9, with conductances

The weighted version of `Proofs/Cluster/GeneralOmegaIntegral.lean`. Let
`X = ν(□_n, p) + 1{P, □_n res} (-μ(□_n, q)) - q · p` (`envCubeOmegaX`), whose expectation under the
law of the environment is the term of `D_n` (`envCubeOmegaD`). Let `Bad` be a measurable set
containing the event that some vertex of `□_{n+1}` has a partition cube of scale larger than `ℓ`.
Almost surely `X` is bounded by the pointwise bound of `envCubeNu_sub_envCubeMu_le_of_sizeLe` off
`Bad` and by the nonnegative terms on `Bad`; this gives the bound of `E[X]` of
`integral_envCubeOmegaX_le`, in which the constants are those of `OmegaBoundEnv.lean`.

The generic lemma `integral_le_add_of_le_add` (an integral bounded through an integrable majorant
and a lower integral) of the unit file is reused. The inputs are the integrability of `ν`
(`integrable_envCubeNu`) and of `1{P, V res} (-μ)` (`integrable_neg_envCubeMu_indicator`), the
measurability of the flatness errors (`OmegaMeasurableEnv.lean`) and the almost sure existence of
the partition (`ae_partitionEvent_environmentLaw`).
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
  Rigidity.Proofs.Cluster
open scoped BigOperators Classical ENNReal

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- The integrand of a term of `D_n` with conductances. -/
noncomputable def envCubeOmegaX (a : Environment d lam) (n : ℕ) (p' q : Fin d → ℝ) : ℝ :=
  envCubeNu a ⟨n, 0⟩ p' +
    (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) (⟨n, 0⟩ : TriadicCube d)
      then -envCubeMu a ⟨n, 0⟩ q else 0) - ∑ i, q i * p' i

/-- The variable `X` of the bound on `ω` is integrable. -/
theorem integrable_envCubeOmegaX [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (n : ℕ) (p' q : Fin d → ℝ) :
    Integrable (fun a => envCubeOmegaX a n p' q) (environmentLaw d lam P₀ h.carried) :=
  ((integrable_envCubeNu h.carried _ p').add (integrable_neg_envCubeMu_indicator h _ q)).sub
    (integrable_const _)

/-- The exceptional count as a function of the environment is integrable. -/
theorem integrable_card_filter_exceptionalMajorant_env [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (U : TriadicCube d) (n : ℕ) :
    Integrable (fun a : Environment d lam =>
      ((U.toIntegerCube.vertices.filter (ExceptionalMajorant (openEdges a) n)).card : ℝ))
      (environmentLaw d lam P₀ h.carried) := by
  haveI := isProbabilityMeasure_environmentLaw (d := d) h.carried
  have e : (fun a : Environment d lam =>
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
  rw [e]
  exact integrable_finsetSum _ fun x _ => (integrable_const (1 : ℝ)).indicator
    ((measurableSet_exceptionalMajorant n x).preimage measurable_openEdges)

/-- The majorant of the defects of `ν` is integrable. -/
theorem integrable_envNuDefectMajorant [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (n : ℕ) (p' : Fin d → ℝ) :
    Integrable (fun a => envNuDefectMajorant a n p') (environmentLaw d lam P₀ h.carried) := by
  unfold envNuDefectMajorant
  refine ((integrable_finsetSum _ fun x _ => integrable_envCubeNu h.carried _ p').sub
    ((integrable_envCubeNu h.carried _ p').mul_const _)).add ?_
  exact (((integrable_card_filter_exceptionalMajorant_env h _ n).const_mul _).add
    (integrable_const _)).const_mul _

/-- A nonnegative measurable function with finite lower integral is integrable. -/
theorem integrable_of_lintegral_le_env {μ : Measure (Environment d lam)}
    {f : Environment d lam → ℝ} (hm : Measurable f) (h0 : ∀ a, 0 ≤ f a) {b : ℝ}
    (hb : ∫⁻ a, ENNReal.ofReal (f a) ∂μ ≤ ENNReal.ofReal b) : Integrable f μ := by
  have hfin : ∫⁻ a, ENNReal.ofReal (f a) ∂μ ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb
  have h := integrable_toReal_of_lintegral_ne_top hm.ennreal_ofReal.aemeasurable hfin
  exact h.congr (ae_of_all _ fun a => ENNReal.toReal_ofReal (h0 a))

/-- **The expectation of the pointwise bound with conductances** (proof of Lemma 5.9, every
dimension `d ≥ 2`). -/
theorem integral_envCubeOmegaX_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) {n ℓ : ℕ} (hn : 1 ≤ n) (hℓ : ℓ ≤ n)
    (p' q ξ : Fin d → ℝ) {bv bu bD : ℝ}
    (hbv0 : 0 ≤ bv) (hbu0 : 0 ≤ bu) (hbD0 : 0 ≤ bD)
    (hFv : ∫⁻ a, ENNReal.ofReal (cubeFlatnessError ⟨n + 1, 0⟩
        (fun x => cubeExtend (openEdges a) ⟨n + 1, 0⟩ (envCubeNuSolution a ⟨n + 1, 0⟩ p')
          (partitionAnchor (openEdges a) x)) ξ) ∂(environmentLaw d lam P₀ h.carried) ≤
      ENNReal.ofReal bv)
    (hFu : ∫⁻ a, ENNReal.ofReal (cubeFlatnessError ⟨n + 1, 0⟩
        (fun x => cubeExtend (openEdges a) ⟨n + 1, 0⟩ (envCubeMuMinimizer a ⟨n + 1, 0⟩ q)
          (partitionAnchor (openEdges a) x)) ξ) ∂(environmentLaw d lam P₀ h.carried) ≤
      ENNReal.ofReal bu)
    (hDμ : ∫⁻ a, ENNReal.ofReal (envCubeMuDefect a ⟨n + 1, 0⟩ n q)
        ∂(environmentLaw d lam P₀ h.carried) ≤ ENNReal.ofReal bD) :
    ∫ a, envCubeOmegaX a n p' q ∂(environmentLaw d lam P₀ h.carried) ≤
      envOmegaConst d lam n ℓ p' q +
        3 * (∫ a, envNuDefectMajorant a n p' ∂(environmentLaw d lam P₀ h.carried)) /
          (⟨n, 0⟩ : TriadicCube d).latticeVolume +
        envCaccioppoliFactor d lam n * (4 * (⟨n + 1, 0⟩ : TriadicCube d).latticeVolume *
          (bv + bu)) +
        ∫ a, (toMeasurable (environmentLaw d lam P₀ h.carried)
            {a : Environment d lam | ¬ PartitionSizeLe (openEdges a) ⟨n + 1, 0⟩ ℓ}).indicator
          (fun a => envCubeNu a ⟨n, 0⟩ p' +
            (if PartitionEvent (openEdges a) ∧
                PartitionResolved (openEdges a) (⟨n, 0⟩ : TriadicCube d) then
              -envCubeMu a ⟨n, 0⟩ q else 0) + |∑ i, q i * p' i|) a
          ∂(environmentLaw d lam P₀ h.carried) +
        3 * bD / (⟨n, 0⟩ : TriadicCube d).latticeVolume := by
  have hd := h.two_le
  have hd0 : 0 < d := by omega
  set μ := environmentLaw d lam P₀ h.carried with hμ
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_environmentLaw (d := d) h.carried
  set V : TriadicCube d := ⟨n, 0⟩ with hV
  set U : TriadicCube d := ⟨n + 1, 0⟩ with hU
  set Bad := toMeasurable μ {a : Environment d lam | ¬ PartitionSizeLe (openEdges a) U ℓ}
    with hBad
  have hBadm : MeasurableSet Bad := measurableSet_toMeasurable _ _
  set Fv : Environment d lam → ℝ := fun a => cubeFlatnessError U (fun x =>
    cubeExtend (openEdges a) U (envCubeNuSolution a U p') (partitionAnchor (openEdges a) x)) ξ
    with hFvdef
  set Fu : Environment d lam → ℝ := fun a => cubeFlatnessError U (fun x =>
    cubeExtend (openEdges a) U (envCubeMuMinimizer a U q) (partitionAnchor (openEdges a) x)) ξ
    with hFudef
  have hF0 : ∀ (w : Vertex d → ℝ), 0 ≤ cubeFlatnessError U w ξ := fun w =>
    mul_nonneg (inv_nonneg.2 U.latticeVolume_pos.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hFvi : Integrable Fv μ := integrable_of_lintegral_le_env
    (measurable_cubeFlatnessError_envCubeNuSolution hd0 U p' ξ) (fun a => hF0 _) hFv
  have hFui : Integrable Fu μ := integrable_of_lintegral_le_env
    (measurable_cubeFlatnessError_envCubeMuMinimizer hd0 U q ξ) (fun a => hF0 _) hFu
  set Y : Environment d lam → ℝ := fun a => envCubeNu a V p' +
    (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V then
      -envCubeMu a V q else 0) + |∑ i, q i * p' i| with hYdef
  have hYi : Integrable Y μ := ((integrable_envCubeNu h.carried _ p').add
    (integrable_neg_envCubeMu_indicator h _ q)).add (integrable_const _)
  set c₀ := envOmegaConst d lam n ℓ p' q with hc₀
  set K := envCaccioppoliFactor d lam n with hK
  have hK0 : 0 ≤ K := envCaccioppoliFactor_nonneg d lam n
  set A : Environment d lam → ℝ := fun a => c₀ +
    3 * envNuDefectMajorant a n p' / V.latticeVolume +
    K * (4 * U.latticeVolume * (Fv a + Fu a)) + Bad.indicator Y a with hAdef
  set B : Environment d lam → ℝ := fun a => 3 * envCubeMuDefect a U n q / V.latticeVolume
    with hBdef
  have hvolV := V.latticeVolume_pos
  have hc00 : 0 ≤ c₀ := envOmegaConst_nonneg d lam n ℓ p' q
  have hAi : Integrable A μ := by
    refine (((integrable_const c₀).add (((integrable_envNuDefectMajorant h n p').const_mul
      3).div_const _)).add (((hFvi.add hFui).const_mul _).const_mul K)).add
      (hYi.indicator hBadm)
  have hle : ∀ᵐ a ∂μ, envCubeOmegaX a n p' q ≤ A a + B a := by
    filter_upwards [ae_partitionEvent_environmentLaw h] with a hP
    by_cases ha : a ∈ Bad
    · have hMν : 0 ≤ envNuDefectMajorant a n p' :=
        (envCubeNuDefect_nonneg _ _ _ _).trans (envCubeNuDefect_le_envNuDefectMajorant hd0 hP n p')
      have hD0 : 0 ≤ envCubeMuDefect a U n q := envCubeMuDefect_nonneg _ _ _ _
      simp only [hAdef, hBdef, Set.indicator_of_mem ha, hYdef]
      unfold envCubeOmegaX
      have h1 : 0 ≤ 3 * envNuDefectMajorant a n p' / V.latticeVolume := by positivity
      have h2 : 0 ≤ K * (4 * U.latticeVolume * (Fv a + Fu a)) := by
        have := hF0 (fun x => cubeExtend (openEdges a) U (envCubeNuSolution a U p')
          (partitionAnchor (openEdges a) x))
        have := hF0 (fun x => cubeExtend (openEdges a) U (envCubeMuMinimizer a U q)
          (partitionAnchor (openEdges a) x))
        have := U.latticeVolume_pos
        positivity
      have h3 : 0 ≤ 3 * envCubeMuDefect a U n q / V.latticeVolume := by positivity
      have h4 := neg_abs_le (∑ i, q i * p' i)
      linarith
    · have hS : PartitionSizeLe (openEdges a) U ℓ := by
        by_contra hc
        exact ha (subset_toMeasurable _ _ hc)
      have hb := envCubeNu_sub_envCubeMu_le_of_sizeLe hd0 hn hℓ hS p' q ξ
      have hVres : PartitionResolved (openEdges a) V := hS.resolved (by
        intro x hx
        rw [mem_vertices_originCube_iff] at hx ⊢
        intro i
        have h1 := hx i
        have h2 : (3 : ℤ) ^ n ≤ 3 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
        linarith) hℓ
      simp only [hAdef, hBdef, Set.indicator_of_notMem ha, add_zero]
      unfold envCubeOmegaX
      rw [if_pos ⟨hP, hVres⟩]
      have e : 3 * (envNuDefectMajorant a n p' + envCubeMuDefect a U n q) / V.latticeVolume =
          3 * envNuDefectMajorant a n p' / V.latticeVolume +
            3 * envCubeMuDefect a U n q / V.latticeVolume := by ring
      rw [e] at hb
      linarith
  have hB : ∫⁻ a, ENNReal.ofReal (B a) ∂μ ≤ ENNReal.ofReal (3 * bD / V.latticeVolume) := by
    have hpt : ∀ a, ENNReal.ofReal (B a) =
        ENNReal.ofReal (3 / V.latticeVolume) * ENNReal.ofReal (envCubeMuDefect a U n q) := by
      intro a
      rw [← ENNReal.ofReal_mul (by positivity), hBdef]
      congr 1
      ring
    rw [lintegral_congr hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_of_nonneg_left hDμ zero_le).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  refine (integral_le_add_of_le_add (integrable_envCubeOmegaX h n p' q) hAi hle
    (by positivity) hB).trans ?_
  have hint : ∫ a, A a ∂μ = c₀ + 3 * (∫ a, envNuDefectMajorant a n p' ∂μ) / V.latticeVolume +
      K * (4 * U.latticeVolume * (∫ a, Fv a ∂μ + ∫ a, Fu a ∂μ)) +
      ∫ a, Bad.indicator Y a ∂μ := by
    have hM3 : Integrable (fun a => 3 * envNuDefectMajorant a n p' / V.latticeVolume) μ :=
      ((integrable_envNuDefectMajorant h n p').const_mul 3).div_const _
    have hFK : Integrable (fun a => K * (4 * U.latticeVolume * (Fv a + Fu a))) μ :=
      ((hFvi.add hFui).const_mul _).const_mul K
    have e1 : ∫ a, A a ∂μ = ∫ a, (c₀ + 3 * envNuDefectMajorant a n p' / V.latticeVolume +
        K * (4 * U.latticeVolume * (Fv a + Fu a))) ∂μ + ∫ a, Bad.indicator Y a ∂μ := by
      rw [hAdef]
      exact integral_add (((integrable_const c₀).add hM3).add hFK) (hYi.indicator hBadm)
    have e2 : ∫ a, (c₀ + 3 * envNuDefectMajorant a n p' / V.latticeVolume +
        K * (4 * U.latticeVolume * (Fv a + Fu a))) ∂μ =
        ∫ a, (c₀ + 3 * envNuDefectMajorant a n p' / V.latticeVolume) ∂μ +
          ∫ a, K * (4 * U.latticeVolume * (Fv a + Fu a)) ∂μ :=
      integral_add ((integrable_const c₀).add hM3) hFK
    have e3 : ∫ a, (c₀ + 3 * envNuDefectMajorant a n p' / V.latticeVolume) ∂μ =
        ∫ _a, c₀ ∂μ + ∫ a, 3 * envNuDefectMajorant a n p' / V.latticeVolume ∂μ :=
      integral_add (integrable_const c₀) hM3
    have e4 : ∫ a, 3 * envNuDefectMajorant a n p' / V.latticeVolume ∂μ =
        3 * (∫ a, envNuDefectMajorant a n p' ∂μ) / V.latticeVolume := by
      rw [integral_div, integral_const_mul]
    have e5 : ∫ a, K * (4 * U.latticeVolume * (Fv a + Fu a)) ∂μ =
        K * (4 * U.latticeVolume * (∫ a, Fv a ∂μ + ∫ a, Fu a ∂μ)) := by
      rw [integral_const_mul, integral_const_mul, integral_add hFvi hFui]
    have e6 : ∫ _a, c₀ ∂μ = c₀ := by simp
    rw [e1, e2, e3, e4, e5, e6]
  rw [hint]
  have hv : ∫ a, Fv a ∂μ ≤ bv := integral_le_of_lintegral_le_ofReal (fun a => hF0 _)
    (measurable_cubeFlatnessError_envCubeNuSolution hd0 U p' ξ) hbv0 hFv
  have hu : ∫ a, Fu a ∂μ ≤ bu := integral_le_of_lintegral_le_ofReal (fun a => hF0 _)
    (measurable_cubeFlatnessError_envCubeMuMinimizer hd0 U q ξ) hbu0 hFu
  have h4U : 0 ≤ 4 * U.latticeVolume := by have := U.latticeVolume_pos; positivity
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hv hu) h4U) hK0
  linarith

end Rigidity.Conductance
