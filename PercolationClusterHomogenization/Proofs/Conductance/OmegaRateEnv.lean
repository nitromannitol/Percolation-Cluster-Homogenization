import PercolationClusterHomogenization.Proofs.Conductance.OmegaRateLemmasEnv
import PercolationClusterHomogenization.Proofs.Conductance.OmegaBadUnifEnv
import PercolationClusterHomogenization.Proofs.Conductance.OmegaStepOne
import PercolationClusterHomogenization.Proofs.Conductance.OmegaDecayIteration
import PercolationClusterHomogenization.Proofs.Conductance.FlatnessMuExpectEnv
import PercolationClusterHomogenization.Proofs.Conductance.FlatnessNuExpectEnv
import PercolationClusterHomogenization.Proofs.Conductance.TauDefects
import PercolationClusterHomogenization.Proofs.Conductance.AhomIsotropic

/-!
# Lemma 5.9 of Armstrong and Dario in every dimension, with conductances

The weighted version of `Proofs/Cluster/GeneralOmegaRate.lean` (its parts that depend on the
final flatness theorem of `μ`; the rest is in `OmegaRateLemmasEnv.lean`) and of `exists_h59` of
`Proofs/Cluster/GeneralSectionFive.lean`. With `r = 3^{-1/4}`, there are `C` and `N` such that for
`n ≥ N`

`D_n ≤ C rⁿ + C ∑_{l ≤ n} 3^{l - n} τ_l`

(`exists_envCubeOmegaD_le_decay`), with `D_n = envCubeOmegaD h n`, `τ_l = envCubeTau h l`, under
the environment law of `SourceAssumptions`. The term `i` of `D_n` is the expectation of
`envCubeOmegaX` at `p = eᵢ`, `q = ā_n eᵢ`; its bound (`exists_envCubeOmegaD_term_le`) is the unit
one with the weighted inputs: `integral_envCubeOmegaX_le` with the cap scale `⌊n / 4d⌋`, the
flatness errors of `ν` and of `μ` (`exists_lintegral_envCubeNuFlatness_le`,
`exists_lintegral_envCubeMuFlatness_le`), the energy of the differences of the maximizers of `ν`
(`exists_integral_envNuDefectMajorant_le` with the increments of `ν`), the bad event
(`exists_integral_envOmegaBad_le`) and Lemma 5.4 (`exists_lintegral_envCubeMuDefect_le_tau`).
Finally `exists_envH59` states the result in the form `h59` of
`envCubeMuLimit_eq_envAhom_of_decay`, with `σ₉ = 3^{-1/4}` and `ρ₉ = 1/3`.

**Constant changes:** `λ` enters through the weighted inputs, through `envOmegaRateConst`
(deterministic part) and through the Caccioppoli constant of the flatness term, which carries
`λ⁻¹` (`envCaccioppoliFactor_mul_le`): `C_f = 192 d 3^d λ⁻¹ (C_ν σ² + C_μ R_x)` replaces
`192 d 3^d (C_ν σ² + C_μ R_x)`. The structure of the proof is unchanged.
-/

open MeasureTheory Filter Topology LatticeProb LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External Rigidity.Proofs.Cluster
open scoped BigOperators Classical ENNReal Matrix

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **The term `i` of `D_n`, uniformly**: `K₁`, `K₂` and `N` are chosen before `P₀`. -/
theorem exists_envCubeOmegaD_term_le_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧ ∃ N : ℕ,
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ n, N ≤ n → ∀ i : Fin d,
      envCubeNuMean h n (Pi.single i 1) +
          envCubeMuMean h n (envCubeAhomFinite h n *ᵥ Pi.single i 1) -
          (envCubeAhomFinite h n *ᵥ Pi.single i 1) i ≤
        K₁ * (1 / √(√((3 : ℝ) ^ n))) +
          K₂ * ∑ l ∈ Finset.range (n + 1), (1 / 3 : ℝ) ^ (n - l) * envCubeTau h l := by
  have hd0 : 0 < d := by omega
  have hl : (0 : ℝ) < lam := lam.2.1
  obtain ⟨c₀, C₀, hc₀, -, N₁, hN₁⟩ := exists_envCubeAhomInvFinite_bounds_unif hd hpc
  obtain ⟨N₂, hN₂⟩ := exists_envCubeAhomInvFinite_mul_envCubeAhomFinite_unif hd hpc
  obtain ⟨σlo, σhi, hσlo, hσb⟩ := envCubeAhom_bounds_unif (lam := lam) hd hpc
  obtain ⟨Cv, hCv, hFv⟩ := exists_lintegral_envCubeNuFlatness_le_unif hd hpc
  obtain ⟨Cu, hCu, hFu⟩ := exists_lintegral_envCubeMuFlatness_le_unif hd hpc
  obtain ⟨CD, hCD, hDμ⟩ := exists_lintegral_envCubeMuDefect_le_tau_unif hd hpc
  obtain ⟨CM, hCM, hM⟩ := exists_integral_envNuDefectMajorant_le_unif hd hpc
  obtain ⟨C2, hC2, hinc⟩ := exists_envCubeNuIncrement_le_unif hd hpc
  obtain ⟨CBad, hCBad, hBad⟩ := exists_integral_envOmegaBad_le_unif hd hpc
  set Rx : ℝ := 1 / (4 * c₀ ^ 2) with hRx
  have hRx0 : 0 ≤ Rx := by positivity
  set R : ℝ := √(d * Rx) with hR
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  set W₀ : ℝ := R + R + 1 + Rx with hW₀
  set Cfu : ℝ := 192 * d * 3 ^ d * (lam : ℝ)⁻¹ * (Cv * σhi ^ 2 + Cu * Rx) with hCfu
  have hCf0u : 0 ≤ Cfu := mul_nonneg (by positivity)
    (add_nonneg (mul_nonneg hCv (sq_nonneg σhi)) (mul_nonneg hCu hRx0))
  set K₁u : ℝ := envOmegaRateConst d lam * W₀ + 3 * 3 ^ d * (d * σhi ^ 2 * C2 + CM) + Cfu +
    CBad * (2 + R + Rx) + 3 * 3 ^ d * CD * Rx with hK₁u
  set K₂u : ℝ := 3 * 3 ^ d * (d * σhi ^ 2) + Cfu + 3 * 3 ^ d * CD * Rx with hK₂u
  have hRC0 : 0 ≤ envOmegaRateConst d lam := envOmegaRateConst_nonneg d lam
  have hW₀0 : 0 ≤ W₀ := by rw [hW₀]; linarith
  have hk3 : 0 ≤ 3 * 3 ^ d * CD * Rx := mul_nonneg (mul_nonneg (by positivity) hCD) hRx0
  have hK₁0u : 0 ≤ K₁u := by
    have t1 := mul_nonneg hRC0 hW₀0
    have t2 : 0 ≤ 3 * 3 ^ d * ((d : ℝ) * σhi ^ 2 * C2 + CM) :=
      mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by positivity) hC2) hCM)
    have t4 : 0 ≤ CBad * (2 + R + Rx) := mul_nonneg hCBad (by linarith)
    rw [hK₁u]
    linarith
  have hK₂0u : 0 ≤ K₂u := by
    have t1 : 0 ≤ 3 * 3 ^ d * ((d : ℝ) * σhi ^ 2) := by positivity
    rw [hK₂u]
    linarith
  refine ⟨K₁u, K₂u, hK₁0u, hK₂0u, max (max N₁ N₂) 1, fun P₀ h hp n hn i => ?_⟩
  subst hp
  have hN₁ := hN₁ P₀ h rfl
  have hN₂ := hN₂ P₀ h rfl
  have hFv := hFv P₀ h rfl
  have hFu := hFu P₀ h rfl
  have hDμ := hDμ P₀ h rfl
  have hM := hM P₀ h rfl
  have hinc := hinc P₀ h rfl
  have hBad := hBad P₀ h rfl
  obtain ⟨σ, hσ, hA⟩ := exists_envCubeAhom_eq_smul_one h
  have hσ2 : σ ^ 2 ≤ σhi ^ 2 := by
    have := (hσb P₀ h rfl σ hA).2
    nlinarith
  set Cf : ℝ := 192 * d * 3 ^ d * (lam : ℝ)⁻¹ * (Cv * σ ^ 2 + Cu * Rx) with hCf
  have hCf0 : 0 ≤ Cf := mul_nonneg (by positivity)
    (add_nonneg (mul_nonneg hCv (sq_nonneg σ)) (mul_nonneg hCu hRx0))
  set K₁ : ℝ := envOmegaRateConst d lam * W₀ + 3 * 3 ^ d * (d * σ ^ 2 * C2 + CM) + Cf +
    CBad * (2 + R + Rx) + 3 * 3 ^ d * CD * Rx with hK₁
  set K₂ : ℝ := 3 * 3 ^ d * (d * σ ^ 2) + Cf + 3 * 3 ^ d * CD * Rx with hK₂
  have hK₁0 : 0 ≤ K₁ := by
    have t1 := mul_nonneg hRC0 hW₀0
    have t2 : 0 ≤ 3 * 3 ^ d * ((d : ℝ) * σ ^ 2 * C2 + CM) :=
      mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by positivity) hC2) hCM)
    have t4 : 0 ≤ CBad * (2 + R + Rx) := mul_nonneg hCBad (by linarith)
    rw [hK₁]
    linarith
  have hK₂0 : 0 ≤ K₂ := by
    have t1 : 0 ≤ 3 * 3 ^ d * ((d : ℝ) * σ ^ 2) := by positivity
    rw [hK₂]
    linarith
  have hK₁le : K₁ ≤ K₁u := by
    have e : K₁u - K₁ = (3 * 3 ^ d * d * C2 + 192 * d * 3 ^ d * (lam : ℝ)⁻¹ * Cv) *
        (σhi ^ 2 - σ ^ 2) := by
      rw [hK₁u, hK₁, hCfu, hCf]
      ring
    have : 0 ≤ (3 * 3 ^ d * d * C2 + 192 * d * 3 ^ d * (lam : ℝ)⁻¹ * Cv) *
        (σhi ^ 2 - σ ^ 2) := mul_nonneg (by positivity) (sub_nonneg.2 hσ2)
    linarith
  have hK₂le : K₂ ≤ K₂u := by
    have e : K₂u - K₂ = (3 * 3 ^ d * d + 192 * d * 3 ^ d * (lam : ℝ)⁻¹ * Cv) *
        (σhi ^ 2 - σ ^ 2) := by
      rw [hK₂u, hK₂, hCfu, hCf]
      ring
    have : 0 ≤ (3 * 3 ^ d * d + 192 * d * 3 ^ d * (lam : ℝ)⁻¹ * Cv) *
        (σhi ^ 2 - σ ^ 2) := mul_nonneg (by positivity) (sub_nonneg.2 hσ2)
    linarith
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_right hK₁le (by positivity : (0 : ℝ) ≤ 1 / √(√((3 : ℝ) ^ n))))
    (mul_le_mul_of_nonneg_right hK₂le (Finset.sum_nonneg fun l _ =>
      mul_nonneg (by positivity) (envCubeTau_nonneg h l))))
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  obtain ⟨hinv, -⟩ := hN₂ n (le_of_max_le_right (le_of_max_le_left hn))
  have hb := hN₁ n (le_of_max_le_left (le_of_max_le_left hn))
  set e : Fin d → ℝ := Pi.single i 1 with he
  set x : Fin d → ℝ := envCubeAhomFinite h n *ᵥ e with hx
  set V : TriadicCube d := ⟨n, 0⟩ with hV
  set U : TriadicCube d := ⟨n + 1, 0⟩ with hU
  have hVv := V.latticeVolume_pos
  have hUV : U.latticeVolume = 3 ^ d * V.latticeVolume := latticeVolume_succ_eq n
  set r : ℝ := 1 / √(√((3 : ℝ) ^ n)) with hr
  have hr0 : 0 ≤ r := by positivity
  set Sτ : ℝ := ∑ l ∈ Finset.range (n + 1), (1 / 3 : ℝ) ^ (n - l) * envCubeTau h l
    with hSτ
  have hτn : envCubeTau h n ≤ Sτ := envCubeTau_le_sum h n
  have hτ0 : 0 ≤ envCubeTau h n := envCubeTau_nonneg h n
  -- the slopes
  have hsq : ∑ j, x j ^ 2 ≤ Rx := sum_sq_mulVec_single_le_of_le hc₀ (fun q => (hb q).1) hinv i
  have hx1 : ∑ j, |x j| ≤ R := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    have h1 := sq_sum_abs_le_card_mul x
    have h2 := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℝ) d)
    linarith
  have hxi : |x i| ≤ R :=
    (Finset.single_le_sum (f := fun j => |x j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ i)).trans hx1
  have he1 : ∑ j, |e j| = 1 := sum_abs_single_eq i
  have hxe : ∑ j, x j * e j = x i := sum_mul_single_eq i x
  have hsu : envCubeAhomInvFinite h n *ᵥ x = e := by
    rw [hx, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  set q' : Fin d → ℝ := σ • e with hq'
  have hsv : (envCubeAhom h)⁻¹ *ᵥ q' = e := by
    rw [hA, inv_smul_one_eq hσ.ne', Matrix.smul_mulVec, Matrix.one_mulVec, hq', smul_smul,
      inv_mul_cancel₀ hσ.ne', one_smul]
  have hq'2 : ∑ j, q' j ^ 2 = σ ^ 2 := by
    simp only [hq', Pi.smul_apply, smul_eq_mul, mul_pow]
    rw [← Finset.mul_sum, sum_sq_single_eq, mul_one]
  -- the integrated bound
  have hFv' := hFv n q'
  rw [hsv, hq'2] at hFv'
  have hFu' := hFu n x
  rw [hsu] at hFu'
  have hD := hDμ n (n + 1) x (Nat.le_succ n)
  set Z : ℝ := (3 : ℝ) ^ (-(n : ℝ) / 4) +
    ((3 : ℝ) ^ n)⁻¹ * ∑ k ∈ Finset.range (n + 1), (3 : ℝ) ^ k * envCubeTau h k with hZ
  have hZ' : Z = r + Sτ := by
    rw [hZ, three_rpow_neg_div_four_eq, inv_three_pow_mul_sum_three_pow_eq]
  have hZ0 : 0 ≤ Z := by
    rw [hZ']
    exact add_nonneg hr0 (Finset.sum_nonneg fun l _ => mul_nonneg (by positivity)
      (envCubeTau_nonneg h l))
  have hx20 : 0 ≤ ∑ j, x j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set bD : ℝ := U.latticeVolume * (CD * (∑ j, x j ^ 2) *
    (∑ k ∈ Finset.Ico n (n + 1), envCubeTau h k + 1 / √(√((3 : ℝ) ^ n)))) with hbD
  have hIco : ∑ k ∈ Finset.Ico n (n + 1), envCubeTau h k = envCubeTau h n := by
    rw [Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty, zero_add]
  have hbD0 : 0 ≤ bD := by
    rw [hbD, hIco]
    exact mul_nonneg U.latticeVolume_pos.le (mul_nonneg (mul_nonneg hCD hx20)
      (add_nonneg hτ0 (by positivity)))
  have h90 : (0 : ℝ) ≤ 9 ^ n := by positivity
  have hbv0 : 0 ≤ Cv * σ ^ 2 * (9 : ℝ) ^ n * Z :=
    mul_nonneg (mul_nonneg (mul_nonneg hCv (sq_nonneg σ)) h90) hZ0
  have hbu0 : 0 ≤ Cu * (∑ j, x j ^ 2) * (9 : ℝ) ^ n * Z :=
    mul_nonneg (mul_nonneg (mul_nonneg hCu hx20) h90) hZ0
  have main := integral_envCubeOmegaX_le h (ℓ := omegaCap d n) hn1 (omegaCap_le d n) e x e
    hbv0 hbu0 hbD0 hFv' hFu' hD
  have hX : ∫ a, envCubeOmegaX a n e x ∂(environmentLaw d lam P₀ h.carried) =
      envCubeNuMean h n e + envCubeMuMean h n x - x i := by
    have hI1 : Integrable (fun a => envCubeNu a ⟨n, 0⟩ e +
        (if PartitionEvent (openEdges a) ∧
            PartitionResolved (openEdges a) (⟨n, 0⟩ : TriadicCube d) then
          -envCubeMu a ⟨n, 0⟩ x else 0)) (environmentLaw d lam P₀ h.carried) :=
      (integrable_envCubeNu h.carried _ e).add (integrable_neg_envCubeMu_indicator h _ x)
    have e1 : ∫ a, envCubeOmegaX a n e x ∂(environmentLaw d lam P₀ h.carried) =
        ∫ a, (envCubeNu a ⟨n, 0⟩ e +
          (if PartitionEvent (openEdges a) ∧
              PartitionResolved (openEdges a) (⟨n, 0⟩ : TriadicCube d) then
            -envCubeMu a ⟨n, 0⟩ x else 0)) ∂(environmentLaw d lam P₀ h.carried) -
          ∫ _a, (∑ j, x j * e j) ∂(environmentLaw d lam P₀ h.carried) :=
      integral_sub hI1 (integrable_const _)
    have e2 : ∫ a, (envCubeNu a ⟨n, 0⟩ e +
        (if PartitionEvent (openEdges a) ∧
            PartitionResolved (openEdges a) (⟨n, 0⟩ : TriadicCube d) then
          -envCubeMu a ⟨n, 0⟩ x else 0)) ∂(environmentLaw d lam P₀ h.carried) =
        ∫ a, envCubeNu a ⟨n, 0⟩ e ∂(environmentLaw d lam P₀ h.carried) +
        ∫ a, (if PartitionEvent (openEdges a) ∧
            PartitionResolved (openEdges a) (⟨n, 0⟩ : TriadicCube d) then
          -envCubeMu a ⟨n, 0⟩ x else 0) ∂(environmentLaw d lam P₀ h.carried) :=
      integral_add (integrable_envCubeNu h.carried _ e) (integrable_neg_envCubeMu_indicator h _ x)
    rw [e1, e2, integral_neg_envCubeMu_indicator_eq_envCubeMuMean h n x, integral_const, hxe]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    rfl
  rw [hX] at main
  -- the deterministic part
  have h1 : envOmegaConst d lam n (omegaCap d n) e x ≤ envOmegaRateConst d lam * W₀ * r := by
    refine (envOmegaConst_le hd0 hn1 e x).trans ?_
    rw [he1, hxe, one_pow, mul_one]
    have hW : ∑ j, |x j| + |x i| + 1 + ∑ j, x j ^ 2 ≤ W₀ := by
      rw [hW₀]
      linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW hRC0) hr0
  -- the majorant of the energy of the differences of the maximizers of `ν`
  have h2 : 3 * (∫ a, envNuDefectMajorant a n e ∂(environmentLaw d lam P₀ h.carried)) /
      V.latticeVolume ≤
      3 * 3 ^ d * (d * σ ^ 2) * envCubeTau h n + 3 * 3 ^ d * (d * σ ^ 2 * C2 + CM) * r := by
    have hMn : ∫ a, envNuDefectMajorant a n e ∂(environmentLaw d lam P₀ h.carried) ≤
        U.latticeVolume *
        (envCubeNuMean h n e - envCubeNuMean h (n + 1) e + CM / √3 ^ n) := by
      have h := hM n e
      rw [he1, one_pow, mul_one] at h
      exact h
    have hi := hinc n q'
    rw [hsv, hq'2] at hi
    have hντ : envCubeNuTau h n ≤ envCubeTau h n := by
      unfold envCubeTau
      linarith [envCubeMuTau_nonneg h n]
    have hs3 : 1 / √3 ^ n ≤ r := one_div_sqrt_three_pow_le n
    have hinc' : envCubeNuMean h n e - envCubeNuMean h (n + 1) e ≤
        d * σ ^ 2 * envCubeTau h n + d * σ ^ 2 * C2 * r := by
      have hi' : envCubeNuMean h n e - envCubeNuMean h (n + 1) e ≤
          d * σ ^ 2 * (envCubeNuTau h n + C2 / √3 ^ n) := hi
      have hC2r : C2 / √3 ^ n ≤ C2 * r := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hs3 hC2
      have hds : 0 ≤ (d : ℝ) * σ ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left (add_le_add hντ hC2r) hds
      linarith
    have hCMr : CM / √3 ^ n ≤ CM * r := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hs3 hCM
    rw [div_le_iff₀ hVv]
    calc 3 * ∫ a, envNuDefectMajorant a n e ∂(environmentLaw d lam P₀ h.carried)
        ≤ 3 * (U.latticeVolume *
            (envCubeNuMean h n e - envCubeNuMean h (n + 1) e + CM / √3 ^ n)) := by
          linarith
      _ ≤ 3 * (U.latticeVolume * (d * σ ^ 2 * envCubeTau h n + d * σ ^ 2 * C2 * r +
            CM * r)) := by
          have hin : envCubeNuMean h n e - envCubeNuMean h (n + 1) e + CM / √3 ^ n ≤
              d * σ ^ 2 * envCubeTau h n + d * σ ^ 2 * C2 * r + CM * r := by linarith
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hin U.latticeVolume_pos.le)
            (by norm_num)
      _ = (3 * 3 ^ d * (d * σ ^ 2) * envCubeTau h n +
            3 * 3 ^ d * (d * σ ^ 2 * C2 + CM) * r) * V.latticeVolume := by
          rw [hUV]
          ring
  -- the flatness errors
  have h3 : envCaccioppoliFactor d lam n * (4 * U.latticeVolume *
      (Cv * σ ^ 2 * (9 : ℝ) ^ n * Z + Cu * (∑ j, x j ^ 2) * (9 : ℝ) ^ n * Z)) ≤ Cf * (r + Sτ) := by
    have hKU := envCaccioppoliFactor_mul_le (d := d) (lam := lam) hn1
    have h9 : ((3 : ℝ) ^ n) ^ 2 = 9 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h9] at hKU
    have h90 : (0 : ℝ) < 9 ^ n := by positivity
    have e : envCaccioppoliFactor d lam n * (4 * U.latticeVolume *
        (Cv * σ ^ 2 * (9 : ℝ) ^ n * Z + Cu * (∑ j, x j ^ 2) * (9 : ℝ) ^ n * Z)) =
        4 * (envCaccioppoliFactor d lam n * U.latticeVolume) * (9 : ℝ) ^ n *
          (Cv * σ ^ 2 + Cu * ∑ j, x j ^ 2) * Z := by ring
    rw [e, ← hZ']
    have hin : Cv * σ ^ 2 + Cu * ∑ j, x j ^ 2 ≤ Cv * σ ^ 2 + Cu * Rx := by
      have := mul_le_mul_of_nonneg_left hsq hCu
      linarith
    have hin0 : 0 ≤ Cv * σ ^ 2 + Cu * ∑ j, x j ^ 2 :=
      add_nonneg (mul_nonneg hCv (sq_nonneg σ)) (mul_nonneg hCu hx20)
    have hc0 : (0 : ℝ) ≤ 4 * (48 * d * 3 ^ d / ((lam : ℝ) * 9 ^ n)) * (9 : ℝ) ^ n := by
      positivity
    calc 4 * (envCaccioppoliFactor d lam n * U.latticeVolume) * (9 : ℝ) ^ n *
          (Cv * σ ^ 2 + Cu * ∑ j, x j ^ 2) * Z
        ≤ 4 * (48 * d * 3 ^ d / ((lam : ℝ) * 9 ^ n)) * (9 : ℝ) ^ n *
          (Cv * σ ^ 2 + Cu * Rx) * Z := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hKU (by norm_num)) h90.le) hin hin0 hc0) hZ0
      _ = Cf * Z := by
          rw [hCf]
          field_simp
          ring
  -- the bad event
  have h4 : ∫ a, (toMeasurable (environmentLaw d lam P₀ h.carried) {a : Environment d lam |
        ¬ PartitionSizeLe (openEdges a) ⟨n + 1, 0⟩ (omegaCap d n)}).indicator
      (fun a => envCubeNu a ⟨n, 0⟩ e +
        (if PartitionEvent (openEdges a) ∧
            PartitionResolved (openEdges a) (⟨n, 0⟩ : TriadicCube d) then
          -envCubeMu a ⟨n, 0⟩ x else 0) + |∑ j, x j * e j|) a
      ∂(environmentLaw d lam P₀ h.carried) ≤ CBad * (2 + R + Rx) * r := by
    refine (hBad n e x).trans ?_
    rw [he1, hxe, one_pow]
    have hw : 1 + 1 + |x i| + ∑ j, x j ^ 2 ≤ 2 + R + Rx := by linarith
    have h3n : 1 / (3 : ℝ) ^ n ≤ r := by
      rw [hr]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have h1 : (1 : ℝ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
      have a : √((3 : ℝ) ^ n) ≤ 3 ^ n :=
        Real.sqrt_le_iff.2 ⟨by positivity, le_self_pow₀ h1 two_ne_zero⟩
      exact (Real.sqrt_le_sqrt a).trans a
    rw [div_eq_mul_one_div]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hw hCBad) h3n (by positivity)
      (mul_nonneg hCBad (by linarith))
  -- the energy of the differences of the minimizers of `μ`
  have h5 : 3 * bD / V.latticeVolume ≤ 3 * 3 ^ d * CD * Rx * (envCubeTau h n + r) := by
    rw [hbD, hIco, ← hr, hUV, div_le_iff₀ hVv]
    have : 0 ≤ envCubeTau h n + r := add_nonneg hτ0 hr0
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq this)
      (by positivity : (0 : ℝ) ≤ 3 * 3 ^ d * CD * V.latticeVolume)
    linarith
  -- assembly
  have hm := main.trans (add_le_add (add_le_add (add_le_add (add_le_add h1 h2) h3) h4) h5)
  have hk1 : 0 ≤ 3 * 3 ^ d * ((d : ℝ) * σ ^ 2) := by positivity
  have t1 := mul_le_mul_of_nonneg_left hτn hk1
  have t2 := mul_le_mul_of_nonneg_left hτn hk3
  rw [hK₁, hK₂]
  linarith

/-- **The term `i` of `D_n`** (proof of Lemma 5.9, every dimension `d ≥ 2`), with conductances:
`E[ν(□_n, eᵢ)] + E[-μ(□_n, ā_n eᵢ)] - (ā_n eᵢ)ᵢ ≤ K₁ 3^{-n/4} + K₂ ∑_{l ≤ n} 3^{l-n} τ_l`.
The constants depend on `λ` through the inputs, through `envOmegaRateConst` and through the
Caccioppoli constant `192 d 3^d λ⁻¹ (C_ν σ² + C_μ R)`. -/
theorem exists_envCubeOmegaD_term_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧ ∃ N : ℕ, ∀ n, N ≤ n → ∀ i : Fin d,
      envCubeNuMean h n (Pi.single i 1) +
          envCubeMuMean h n (envCubeAhomFinite h n *ᵥ Pi.single i 1) -
          (envCubeAhomFinite h n *ᵥ Pi.single i 1) i ≤
        K₁ * (1 / √(√((3 : ℝ) ^ n))) +
          K₂ * ∑ l ∈ Finset.range (n + 1), (1 / 3 : ℝ) ^ (n - l) * envCubeTau h l := by
  obtain ⟨K₁, K₂, hK₁, hK₂, N, H⟩ :=
    exists_envCubeOmegaD_term_le_unif (lam := lam) h.two_le h.supercritical
  exact ⟨K₁, K₂, hK₁, hK₂, N, H P₀ h rfl⟩


/-- **Lemma 5.9 of Armstrong and Dario, uniformly**: `C` and `N` are chosen before `P₀`. -/
theorem exists_envCubeOmegaD_le_decay_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ,
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ n, N ≤ n → envCubeOmegaD h n ≤
      C * (1 / √(√(3 : ℝ))) ^ n +
        C * ∑ l ∈ Finset.range (n + 1), (1 / 3 : ℝ) ^ (n - l) * envCubeTau h l := by
  obtain ⟨K₁, K₂, hK₁, hK₂, N, hT⟩ := exists_envCubeOmegaD_term_le_unif hd hpc
  refine ⟨d * (K₁ + K₂), mul_nonneg (Nat.cast_nonneg d) (add_nonneg hK₁ hK₂), N,
    fun P₀ h hp n hn => ?_⟩
  subst hp
  have hT := hT P₀ h rfl
  set r : ℝ := (1 / √(√(3 : ℝ))) ^ n with hr
  set Sτ : ℝ := ∑ l ∈ Finset.range (n + 1), (1 / 3 : ℝ) ^ (n - l) * envCubeTau h l
    with hSτ
  have hr0 : 0 ≤ r := by positivity
  have hS0 : 0 ≤ Sτ :=
    Finset.sum_nonneg fun l _ => mul_nonneg (by positivity) (envCubeTau_nonneg h l)
  have hterm : ∀ i : Fin d, envCubeNuMean h n (Pi.single i 1) +
      envCubeMuMean h n (envCubeAhomFinite h n *ᵥ Pi.single i 1) -
        (envCubeAhomFinite h n *ᵥ Pi.single i 1) i ≤ (K₁ + K₂) * (r + Sτ) := by
    intro i
    have hi := hT n hn i
    rw [one_div_sqrt_sqrt_three_pow, ← hr, ← hSτ] at hi
    have := mul_nonneg hK₁ hS0
    have := mul_nonneg hK₂ hr0
    linarith
  unfold envCubeOmegaD
  calc ∑ i : Fin d, (envCubeNuMean h n (Pi.single i 1) +
        envCubeMuMean h n (envCubeAhomFinite h n *ᵥ Pi.single i 1) -
          (envCubeAhomFinite h n *ᵥ Pi.single i 1) i)
      ≤ ∑ _i : Fin d, (K₁ + K₂) * (r + Sτ) := Finset.sum_le_sum fun i _ => hterm i
    _ = d * (K₁ + K₂) * r + d * (K₁ + K₂) * Sτ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **Lemma 5.9 of Armstrong and Dario** (display (5.25), every dimension `d ≥ 2`), with
conductances: there are `C` and `N` with `D_n ≤ C 3^{-n/4} + C ∑_{l ≤ n} 3^{l-n} τ_l` for `n ≥ N`.
The printed statement has `3^{-n s}` for some `s(d, 𝔭) > 0`; here `s = 1/4`, written `(1/√√3)ⁿ`. -/
theorem exists_envCubeOmegaD_le_decay [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ n, N ≤ n → envCubeOmegaD h n ≤
      C * (1 / √(√(3 : ℝ))) ^ n +
        C * ∑ l ∈ Finset.range (n + 1), (1 / 3 : ℝ) ^ (n - l) * envCubeTau h l := by
  obtain ⟨C, hC, N, H⟩ :=
    exists_envCubeOmegaD_le_decay_unif (lam := lam) h.two_le h.supercritical
  exact ⟨C, hC, N, H P₀ h rfl⟩


/-- **Lemma 5.9 of Armstrong and Dario in the form `h59`, uniformly**: the constants `C₉`, `σ₉`, `ρ₉`
and `N₉` are chosen before `P₀`. -/
theorem exists_envH59_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ C₉ σ₉ ρ₉ : ℝ, ∃ N₉ : ℕ, 0 ≤ C₉ ∧ 0 ≤ σ₉ ∧ σ₉ < 1 ∧ 0 ≤ ρ₉ ∧ ρ₉ < 1 ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ n, N₉ ≤ n → envCubeOmegaD h n ≤
        C₉ * σ₉ ^ n + C₉ * ∑ l ∈ Finset.range (n + 1), ρ₉ ^ (n - l) * envCubeTau h l := by
  obtain ⟨C, hC, N, hN⟩ := exists_envCubeOmegaD_le_decay_unif (lam := lam) hd hpc
  exact ⟨C, 1 / √(√(3 : ℝ)), 1 / 3, N, hC, by positivity, one_div_sqrt_sqrt_three_lt_one,
    by norm_num, by norm_num, hN⟩

/-- **Lemma 5.9 of Armstrong and Dario in the form `h59`, with conductances**: constants `C₉ ≥ 0`,
`σ₉ = 3^{-1/4}`, `ρ₉ = 1/3` and `N₉` with `D_n ≤ C₉ σ₉ⁿ + C₉ ∑_{l ≤ n} ρ₉^{n-l} τ_l` for
`n ≥ N₉`, the hypothesis `h59` of `envCubeMuLimit_eq_envAhom_of_decay`. -/
theorem exists_envH59 [NeZero d] {P₀ : ProbabilityMeasure ℝ} (h : SourceAssumptions d lam P₀) :
    ∃ C₉ σ₉ ρ₉ : ℝ, ∃ N₉ : ℕ, 0 ≤ C₉ ∧ 0 ≤ σ₉ ∧ σ₉ < 1 ∧ 0 ≤ ρ₉ ∧ ρ₉ < 1 ∧
      ∀ n, N₉ ≤ n → envCubeOmegaD h n ≤
        C₉ * σ₉ ^ n + C₉ * ∑ l ∈ Finset.range (n + 1), ρ₉ ^ (n - l) * envCubeTau h l := by
  obtain ⟨C₉, σ₉, ρ₉, N₉, h1, h2, h3, h4, h5, H⟩ :=
    exists_envH59_unif (lam := lam) h.two_le h.supercritical
  exact ⟨C₉, σ₉, ρ₉, N₉, h1, h2, h3, h4, h5, H P₀ h rfl⟩

end Rigidity.Conductance
