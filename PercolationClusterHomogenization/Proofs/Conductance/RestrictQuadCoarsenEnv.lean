import PercolationClusterHomogenization.Proofs.Conductance.RestrictOffBadEnv
import PercolationClusterHomogenization.Proofs.Conductance.RestrictMomentsEnv
import PercolationClusterHomogenization.Proofs.Conductance.RHPartitionEnv
import PercolationClusterHomogenization.Proofs.Conductance.RHMeyersEnv
import PercolationClusterHomogenization.Proofs.Conductance.TauDefects
import PercolationClusterHomogenization.Proofs.Cluster.GeneralRestrictQuadCoarsen

/-!
# Lemma 5.5 of Armstrong and Dario in every dimension, with conductances

The weighted version of `Proofs/Cluster/GeneralRestrictQuadCoarsen.lean`. For environments with
the source assumptions (`SourceAssumptions d lam P₀`, `d ≥ 2`, supercritical) there is `C` such
that for `2d ≤ n < m ≤ 2n` and every slope

`E[N⁻¹ ∑_V ∑ᵢ (|V|⁻¹ (⟨eᵢ, ∇[u(·, □_m, q)]_𝒫⟩_V - ⟨eᵢ, ∇[u(·, V, q)]_𝒫⟩_V))²]
  ≤ C |q|² (∑_{k=n}^{m-1} τ_k + 3^{-n/4})`

for the minimizers of the weighted `μ` (`exists_lintegral_envCubeMuRestrictError_le`) and for the
maximizers of the weighted `ν` at the slopes `ā⁻¹ q`, `ā = envCubeAhom h`
(`exists_lintegral_envCubeNuRestrictError_le`), with `τ_k = envCubeTau h k`, under the environment
law. The proof is the unit one with the weighted ingredients:

* off the bad event (a set of configurations, so a function of the open edges), the quantity is at
  most `λ⁻¹ Λ₀ D^env_n(□_m)/|□_m|` (`envCubeMuRestrictError_le_of_not_mem_cubeRestrictBad`), the
  Meyers estimate being `meyers_rh_uniform_env` for the partition `𝓡` of `rhGoodLam`
  (`exists_environmentLaw_cubeRestrictBad_le`), and the expectation of the weighted energy of the
  differences is bounded by `exists_lintegral_envCubeMuDefect_le_tau` (Lemma 5.4 with conductances);
* on the bad event the Cauchy–Schwarz inequality with the measurable majorant of second moment
  (`exists_envCubeMuRestrictError_majorant`) and the bad event probability
  (`C 3^{-(4d+1)n}`, transported to the environment law) gives at most `C |q|² 3^{-n/4}`, through
  the unit `sqrt_cubeBadTerm_le` and `lintegral_le_add_sqrt_measure`.

**Constant changes:** the constant `Λ₀` of the unit statement becomes `λ⁻¹ Λ₀`; the majorant
constants and the constants of Lemma 5.4 are those of `RestrictMomentsEnv.lean` and
`TauDefects.lean`; the numbers `ε`, `t`, `K`, `C_M` come from `meyers_rh_uniform_env` for `λ`.
-/

open MeasureTheory LatticeProb.Percolation Rigidity.Percolation Rigidity.External
  Rigidity.Proofs.Cluster Rigidity.Proofs.Cluster.GeneralDim
open scoped BigOperators Classical ENNReal Matrix

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **Lemma 5.5 for `μ`, uniformly**: `C` is chosen before `P₀`. -/
theorem exists_lintegral_envCubeMuRestrictError_le_unif [NeZero d]
    (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ 
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ (n m : ℕ) (q : Fin d → ℝ), 2 * d ≤ n → n < m → m ≤ 2 * n →
      ∫⁻ a, ENNReal.ofReal (envCubeMuRestrictError a ⟨m, 0⟩ n q)
          ∂(environmentLaw d lam P₀ h.carried) ≤
        ENNReal.ofReal (C * (∑ i, q i ^ 2) *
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
  obtain ⟨Cmj, hCmj, hmaj⟩ := exists_envCubeMuRestrictError_majorant_unif hd hpc
  set Λ₀ := (lam : ℝ)⁻¹ * restrictOffBadConst d (Aτ ^ (1 / r)) CM (1 + ε / 2) with hΛ₀def
  have hΛ₀ : 0 ≤ Λ₀ :=
    mul_nonneg hlam (restrictOffBadConst_nonneg (Real.rpow_nonneg hAτ _) hCM)
  set Ccs : ℝ := ((Cmj * Cb) ^ (1 / 2 : ℝ)).toReal with hCcs
  have hCcs0 : 0 ≤ Ccs := ENNReal.toReal_nonneg
  refine ⟨Λ₀ * CD + Ccs, by positivity, fun P₀ h hp n m q hn hnm hmn => ?_⟩
  subst hp
  set μ := environmentLaw d lam P₀ h.carried with hμ
  have hae := (ae_partitionEvent_environmentLaw h).and (has P₀ h rfl)
  have hdef := hdef P₀ h rfl
  have hmaj := hmaj P₀ h rfl
  have hbad := hbad P₀ h rfl
  set U : TriadicCube d := ⟨m, 0⟩ with hU
  have hUs : U.scale = m := rfl
  obtain ⟨M, hMm, hMle, hM2⟩ := hmaj U n hnm.le q
  set P := ∑ i, q i ^ 2 with hPdef
  set T := ∑ k ∈ Finset.Ico n m, envCubeTau h k + 1 / √(√((3 : ℝ) ^ n)) with hTdef
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun i _ => sq_nonneg (q i)
  have hT1 : (3 : ℝ) ^ (-(n : ℝ) / 4) ≤ T := by
    rw [three_rpow_neg_div_four_eq]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun k _ => envCubeTau_nonneg h k)
  have hT0 : 0 ≤ T := le_trans (by positivity) hT1
  have hvol := U.latticeVolume_pos
  set Bd : Set (Environment d lam) := {a | openEdges a ∈ cubeRestrictBad s t K τ Aτ U n} with hBd
  set g : Environment d lam → ℝ≥0∞ := fun a =>
    ENNReal.ofReal (Λ₀ * (envCubeMuDefect a U n q / U.latticeVolume)) with hgdef
  have hgood : ∀ᵐ a ∂μ, a ∉ Bd →
      ENNReal.ofReal (envCubeMuRestrictError a U n q) ≤ g a := by
    filter_upwards [hae] with a ⟨hP, hs⟩ ha
    have hMey' : EnvMeyersOn a A₀ ε t K CM := fun U₀ u n' x₀ s' => hMey a U₀ u n' x₀ s'
    have := envCubeMuRestrictError_le_of_not_mem_cubeRestrictBad hd0 hpq hτr hCM hAτ hMey' hP hs
      hn hnm ha q
    exact ENNReal.ofReal_le_ofReal this
  have hsplit := lintegral_le_add_sqrt_measure μ
    (fun a => ENNReal.ofReal (envCubeMuRestrictError a U n q)) g M Bd hMm hgood hMle
  refine hsplit.trans ?_
  have h1 : ∫⁻ a, g a ∂μ ≤ ENNReal.ofReal (Λ₀ * CD * P * T) := by
    have hpt : ∀ a, g a = ENNReal.ofReal (Λ₀ / U.latticeVolume) *
        ENNReal.ofReal (envCubeMuDefect a U n q) := fun a => by
      simp only [hgdef]
      rw [← ENNReal.ofReal_mul (div_nonneg hΛ₀ hvol.le)]
      congr 1
      ring
    rw [lintegral_congr hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ENNReal.ofReal (Λ₀ / U.latticeVolume) *
          ∫⁻ a, ENNReal.ofReal (envCubeMuDefect a U n q) ∂μ
        ≤ ENNReal.ofReal (Λ₀ / U.latticeVolume) *
            ENNReal.ofReal (U.latticeVolume * (CD * P * T)) :=
          mul_le_mul_of_nonneg_left (hdef n m q hnm.le) zero_le
      _ = ENNReal.ofReal (Λ₀ * CD * P * T) := by
          rw [← ENNReal.ofReal_mul (div_nonneg hΛ₀ hvol.le)]
          congr 1
          field_simp
  have h2 : (∫⁻ a, M a ^ 2 ∂μ) ^ (1 / 2 : ℝ) * μ Bd ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Ccs * P * (3 : ℝ) ^ (-(n : ℝ) / 4)) := by
    refine le_trans ?_ (sqrt_cubeBadTerm_le hCmj hCb hP0 (by rw [hUs]; exact hmn))
    exact mul_le_mul' (ENNReal.rpow_le_rpow hM2 (by norm_num))
      (ENNReal.rpow_le_rpow (hbad U n hn hnm hmn) (by norm_num))
  calc ∫⁻ a, g a ∂μ + (∫⁻ a, M a ^ 2 ∂μ) ^ (1 / 2 : ℝ) * μ Bd ^ (1 / 2 : ℝ)
      ≤ ENNReal.ofReal (Λ₀ * CD * P * T) + ENNReal.ofReal (Ccs * P * (3 : ℝ) ^ (-(n : ℝ) / 4)) :=
        add_le_add h1 h2
    _ = ENNReal.ofReal (Λ₀ * CD * P * T + Ccs * P * (3 : ℝ) ^ (-(n : ℝ) / 4)) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ ENNReal.ofReal ((Λ₀ * CD + Ccs) * P * T) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h3 : Ccs * P * (3 : ℝ) ^ (-(n : ℝ) / 4) ≤ Ccs * P * T :=
          mul_le_mul_of_nonneg_left hT1 (by positivity)
        nlinarith

/-- **Lemma 5.5 of Armstrong and Dario for `μ` with conductances** (display (5.12), first term,
every dimension `d ≥ 2`): for `2d ≤ n < m ≤ 2n`,
`E[envCubeMuRestrictError(□_m, n, q)] ≤ C |q|² (∑_{k=n}^{m-1} τ_k + 3^{-n/4})`. -/
theorem exists_lintegral_envCubeMuRestrictError_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n m : ℕ) (q : Fin d → ℝ), 2 * d ≤ n → n < m → m ≤ 2 * n →
      ∫⁻ a, ENNReal.ofReal (envCubeMuRestrictError a ⟨m, 0⟩ n q)
          ∂(environmentLaw d lam P₀ h.carried) ≤
        ENNReal.ofReal (C * (∑ i, q i ^ 2) *
          (∑ k ∈ Finset.Ico n m, envCubeTau h k + 1 / √(√((3 : ℝ) ^ n)))) := by
  obtain ⟨C, hC, H⟩ :=
    exists_lintegral_envCubeMuRestrictError_le_unif (lam := lam) h.two_le h.supercritical
  exact ⟨C, hC, H P₀ h rfl⟩


/-- **Lemma 5.5 for `ν`, uniformly**: `C` is chosen before `P₀`. -/
theorem exists_lintegral_envCubeNuRestrictError_le_unif [NeZero d]
    (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ 
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ (n m : ℕ) (q : Fin d → ℝ), 2 * d ≤ n → n < m → m ≤ 2 * n →
      ∫⁻ a, ENNReal.ofReal (envCubeNuRestrictError a ⟨m, 0⟩ n ((envCubeAhom h)⁻¹ *ᵥ q))
          ∂(environmentLaw d lam P₀ h.carried) ≤
        ENNReal.ofReal (C * (∑ i, q i ^ 2) *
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
  obtain ⟨CD, hCD, hdef⟩ := exists_lintegral_envCubeNuDefect_le_tau_unif hd hpc
  obtain ⟨Cmj, hCmj, hmaj⟩ := exists_envCubeNuRestrictError_majorant_unif hd hpc
  obtain ⟨σlo, σhi, hσlo, hσb⟩ := envCubeAhom_bounds_unif (lam := lam) hd hpc
  set Λ₀ := (lam : ℝ)⁻¹ * restrictOffBadConst d (Aτ ^ (1 / r)) CM (1 + ε / 2) with hΛ₀def
  have hΛ₀ : 0 ≤ Λ₀ :=
    mul_nonneg hlam (restrictOffBadConst_nonneg (Real.rpow_nonneg hAτ _) hCM)
  set Ccs : ℝ := ((Cmj * Cb) ^ (1 / 2 : ℝ)).toReal with hCcs
  have hCcs0 : 0 ≤ Ccs := ENNReal.toReal_nonneg
  refine ⟨Λ₀ * CD + Ccs * ((d / σlo) ^ 2 * d), by positivity, fun P₀ h hp n m q hn hnm hmn => ?_⟩
  subst hp
  set μ := environmentLaw d lam P₀ h.carried with hμ
  set B := (envCubeAhom h)⁻¹ with hB
  set SB := ∑ i, ∑ j, |B i j| with hSB
  have hSB0 : 0 ≤ SB := by positivity
  have hSBle : SB ≤ d / σlo :=
    sum_sum_abs_envCubeAhom_inv_le h hσlo (fun σ hσ => (hσb P₀ h rfl σ hσ).1)
  have hae := (ae_partitionEvent_environmentLaw h).and (has P₀ h rfl)
  have hdef := hdef P₀ h rfl
  have hmaj := hmaj P₀ h rfl
  have hbad := hbad P₀ h rfl
  set U : TriadicCube d := ⟨m, 0⟩ with hU
  have hUs : U.scale = m := rfl
  set ξ := B *ᵥ q with hξ
  obtain ⟨M, hMm, hMle, hM2⟩ := hmaj U n hnm.le ξ
  set P := ∑ i, q i ^ 2 with hPdef
  set Q := (∑ i, |ξ i|) ^ 2 with hQdef
  set T := ∑ k ∈ Finset.Ico n m, envCubeTau h k + 1 / √(√((3 : ℝ) ^ n)) with hTdef
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun i _ => sq_nonneg (q i)
  have hQ0 : 0 ≤ Q := sq_nonneg _
  have hQP : Q ≤ SB ^ 2 * d * P := by
    have h1 := sum_abs_mulVec_le B q
    have h2 := sq_sum_abs_le_card_mul q
    have h3 : (0 : ℝ) ≤ ∑ i, |ξ i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    have h4 : Q ≤ (SB * ∑ i, |q i|) ^ 2 := pow_le_pow_left₀ h3 h1 2
    calc Q ≤ (SB * ∑ i, |q i|) ^ 2 := h4
      _ = SB ^ 2 * (∑ i, |q i|) ^ 2 := by ring
      _ ≤ SB ^ 2 * (d * P) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = SB ^ 2 * d * P := by ring
  have hQP' : Q ≤ (d / σlo) ^ 2 * d * P := by
    have hs : SB ^ 2 ≤ (d / σlo) ^ 2 := pow_le_pow_left₀ hSB0 hSBle 2
    have : 0 ≤ (d : ℝ) * P := by positivity
    nlinarith
  have hT1 : (3 : ℝ) ^ (-(n : ℝ) / 4) ≤ T := by
    rw [three_rpow_neg_div_four_eq]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun k _ => envCubeTau_nonneg h k)
  have hT0 : 0 ≤ T := le_trans (by positivity) hT1
  have hvol := U.latticeVolume_pos
  set Bd : Set (Environment d lam) := {a | openEdges a ∈ cubeRestrictBad s t K τ Aτ U n} with hBd
  set g : Environment d lam → ℝ≥0∞ := fun a =>
    ENNReal.ofReal (Λ₀ * (envCubeNuDefect a U n ξ / U.latticeVolume)) with hgdef
  have hgood : ∀ᵐ a ∂μ, a ∉ Bd →
      ENNReal.ofReal (envCubeNuRestrictError a U n ξ) ≤ g a := by
    filter_upwards [hae] with a ⟨hP, hs⟩ ha
    have hMey' : EnvMeyersOn a A₀ ε t K CM := fun U₀ u n' x₀ s' => hMey a U₀ u n' x₀ s'
    have := envCubeNuRestrictError_le_of_not_mem_cubeRestrictBad hd0 hpq hτr hCM hAτ hMey' hP hs
      hn hnm ha ξ
    exact ENNReal.ofReal_le_ofReal this
  have hsplit := lintegral_le_add_sqrt_measure μ
    (fun a => ENNReal.ofReal (envCubeNuRestrictError a U n ξ)) g M Bd hMm hgood hMle
  refine hsplit.trans ?_
  have h1 : ∫⁻ a, g a ∂μ ≤ ENNReal.ofReal (Λ₀ * CD * P * T) := by
    have hpt : ∀ a, g a = ENNReal.ofReal (Λ₀ / U.latticeVolume) *
        ENNReal.ofReal (envCubeNuDefect a U n ξ) := fun a => by
      simp only [hgdef]
      rw [← ENNReal.ofReal_mul (div_nonneg hΛ₀ hvol.le)]
      congr 1
      ring
    rw [lintegral_congr hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ENNReal.ofReal (Λ₀ / U.latticeVolume) *
          ∫⁻ a, ENNReal.ofReal (envCubeNuDefect a U n ξ) ∂μ
        ≤ ENNReal.ofReal (Λ₀ / U.latticeVolume) *
            ENNReal.ofReal (U.latticeVolume * (CD * P * T)) :=
          mul_le_mul_of_nonneg_left (hdef n m q hnm.le) zero_le
      _ = ENNReal.ofReal (Λ₀ * CD * P * T) := by
          rw [← ENNReal.ofReal_mul (div_nonneg hΛ₀ hvol.le)]
          congr 1
          field_simp
  have h2 : (∫⁻ a, M a ^ 2 ∂μ) ^ (1 / 2 : ℝ) * μ Bd ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Ccs * Q * (3 : ℝ) ^ (-(n : ℝ) / 4)) := by
    refine le_trans ?_ (sqrt_cubeBadTerm_le hCmj hCb hQ0 (by rw [hUs]; exact hmn))
    exact mul_le_mul' (ENNReal.rpow_le_rpow hM2 (by norm_num))
      (ENNReal.rpow_le_rpow (hbad U n hn hnm hmn) (by norm_num))
  calc ∫⁻ a, g a ∂μ + (∫⁻ a, M a ^ 2 ∂μ) ^ (1 / 2 : ℝ) * μ Bd ^ (1 / 2 : ℝ)
      ≤ ENNReal.ofReal (Λ₀ * CD * P * T) + ENNReal.ofReal (Ccs * Q * (3 : ℝ) ^ (-(n : ℝ) / 4)) :=
        add_le_add h1 h2
    _ = ENNReal.ofReal (Λ₀ * CD * P * T + Ccs * Q * (3 : ℝ) ^ (-(n : ℝ) / 4)) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ ENNReal.ofReal ((Λ₀ * CD + Ccs * ((d / σlo) ^ 2 * d)) * P * T) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h3 : Ccs * Q * (3 : ℝ) ^ (-(n : ℝ) / 4) ≤ Ccs * ((d / σlo) ^ 2 * d * P) * T :=
          mul_le_mul (mul_le_mul_of_nonneg_left hQP' hCcs0) hT1 (by positivity) (by positivity)
        nlinarith

/-- **Lemma 5.5 of Armstrong and Dario for `ν` with conductances** (display (5.12), second term,
every dimension `d ≥ 2`, at the slopes `ā⁻¹ q`, `ā = envCubeAhom h`): for `2d ≤ n < m ≤ 2n`,
`E[envCubeNuRestrictError(□_m, n, ā⁻¹ q)] ≤ C |q|² (∑_{k=n}^{m-1} τ_k + 3^{-n/4})`. -/
theorem exists_lintegral_envCubeNuRestrictError_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n m : ℕ) (q : Fin d → ℝ), 2 * d ≤ n → n < m → m ≤ 2 * n →
      ∫⁻ a, ENNReal.ofReal (envCubeNuRestrictError a ⟨m, 0⟩ n ((envCubeAhom h)⁻¹ *ᵥ q))
          ∂(environmentLaw d lam P₀ h.carried) ≤
        ENNReal.ofReal (C * (∑ i, q i ^ 2) *
          (∑ k ∈ Finset.Ico n m, envCubeTau h k + 1 / √(√((3 : ℝ) ^ n)))) := by
  obtain ⟨C, hC, H⟩ :=
    exists_lintegral_envCubeNuRestrictError_le_unif (lam := lam) h.two_le h.supercritical
  exact ⟨C, hC, H P₀ h rfl⟩


end Rigidity.Conductance
