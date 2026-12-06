import PercolationClusterHomogenization.Proofs.Conductance.OmegaSupRateEnv
import PercolationClusterHomogenization.Proofs.Conductance.AhomInvUnifEnv

/-!
# Lemma 5.10 of Armstrong and Dario, display (5.42), with conductances, given the bound of
Lemma 5.9

Tail of `OmegaSupRateEnv.lean` (the weighted analogue of the end of
`Proofs/Cluster/GeneralOmegaSupRate.lean`). For every `n`, `ρ(□_n)` is almost surely below an
integrable majorant `Φ` with `E[Φ] ≤ C rⁿ` (`exists_envCubeRho_majorant_of_decay`), in the
`_of_decay` form: the inputs are `C₉ σ₉ ρ₉ N₉` and the bound `h59` of Lemma 5.9; the constants
`C`, `r` are explicit in the constants of the inputs (`K₁ l₁` of
`exists_sum_integral_envCubeOmega_single_le_of_decay`, the moment constants `C₁ C₂ θ`, the
norm `S = ∑ |ā⁻¹ᵢⱼ|`, `c = ∑ⱼ eⱼ · ā⁻¹ eⱼ`).

λ change: the constant `d³ S (1 + d + C₁/2 + 3^d (1 + d C₂))` of the unit statement is
`d³ S (1 + d + C₁/2 + 2 d (1 + 3^d λ⁻¹ C₂))`, from `envCubeComparisonError_le`.
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped BigOperators Classical ENNReal Matrix

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1} {P₀ : ProbabilityMeasure ℝ}

/-- The environment law of a source assumption. -/
local notation "envP " h:max => environmentLaw _ _ _ (SourceAssumptions.carried h)

/-- **Lemma 5.10 of Armstrong and Dario, uniformly in the law** (display (5.42), every dimension
`d ≥ 2`, given the bound of Lemma 5.9): `C` and `r < 1` are chosen before the law. -/
theorem exists_envCubeRho_majorant_of_decay_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ))
    {C₉ σ₉ ρ₉ : ℝ} {N₉ : ℕ}
    (hC₉ : 0 ≤ C₉) (hσ₉ : 0 ≤ σ₉) (hσ₉1 : σ₉ < 1) (hρ₉ : 0 ≤ ρ₉) (hρ₉1 : ρ₉ < 1) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ r < 1 ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → (∀ n, N₉ ≤ n → envCubeOmegaD h n ≤
        C₉ * σ₉ ^ n + C₉ * ∑ l ∈ Finset.range (n + 1), ρ₉ ^ (n - l) * envCubeTau h l) →
      ∀ n : ℕ, ∃ Φ : Environment d lam → ℝ,
      Integrable Φ (envP h) ∧ (∀ᵐ a ∂(envP h), envCubeRho h a ⟨n, 0⟩ ≤ Φ a) ∧
      ∫ a, Φ a ∂(envP h) ≤ C * r ^ n := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hlam : 0 < (lam : ℝ) := lam.2.1
  have hli : 0 ≤ (lam : ℝ)⁻¹ := inv_nonneg.2 hlam.le
  obtain ⟨K₁, l₁, hK₁, hl₁0, hl₁1, hω⟩ :=
    exists_sum_integral_envCubeOmega_single_le_of_decay_unif hd hpc hC₉ hσ₉ hσ₉1 hρ₉ hρ₉1
      (N₉ := N₉)
  obtain ⟨C₁, hC₁, hFS⟩ := exists_integral_faceSizeSqSum_le hd hpc
  obtain ⟨C₂, hC₂, hmar⟩ := exists_integral_sum_margin_le hd hpc
  obtain ⟨θ, hθ, hmom⟩ := exists_integral_sum_stoppingSize_pow_le hd hpc
  obtain ⟨s₀, hs₀, hinvs⟩ := exists_envCubeAhom_inv_scalar_unif (lam := lam) hd hpc
  obtain ⟨C₃, hC₃⟩ : ∃ C₃ : ℝ, C₃ = 2 * ((d + 1).factorial : ℝ) * θ ^ (d + 1) := ⟨_, rfl⟩
  have hC₃0 : 0 ≤ C₃ := by rw [hC₃]; positivity
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = d * s₀ := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hSdef]; positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = d * s₀ := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hs3 : 1 < √(3 : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = max l₁ (√(3 : ℝ))⁻¹ := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact lt_max_of_lt_left hl₁0
  have hr1 : r < 1 := by rw [hr]; exact max_lt hl₁1 (inv_lt_one_of_one_lt₀ hs3)
  refine ⟨d * K₁ + d ^ 3 * S * (1 + d + C₁ / 2 + 2 * d * (1 + 3 ^ d * (lam : ℝ)⁻¹ * C₂)) +
    d * c * C₃, r, by positivity, hr0, hr1, fun P₀ h hp h59 n => ?_⟩
  haveI := isProbabilityMeasure_environmentLaw (d := d) h.carried
  obtain ⟨t, ht0, hts, htA⟩ := hinvs P₀ h hp
  have hω' := hω P₀ h hp h59
  subst hp
  have hSS : ∑ i : Fin d, ∑ j : Fin d, |((envCubeAhom h)⁻¹) i j| ≤ S := by
    rw [htA, sum_sum_abs_smul_one ht0.le, hSdef]
    exact mul_le_mul_of_nonneg_left hts (Nat.cast_nonneg d)
  have hS : ∀ v : Fin d → ℝ, ∑ i, |((envCubeAhom h)⁻¹ *ᵥ v) i| ≤ S * ∑ i, |v i| := fun v =>
    (sum_abs_mulVec_le _ v).trans
      (mul_le_mul_of_nonneg_right hSS (Finset.sum_nonneg fun i _ => abs_nonneg _))
  obtain ⟨ch, hch⟩ : ∃ ch : ℝ, ch = ∑ j : Fin d,
      -(-∑ i, (Pi.single j 1 : Fin d → ℝ) i * ((envCubeAhom h)⁻¹ *ᵥ Pi.single j 1) i) :=
    ⟨_, rfl⟩
  have hchc : ch ≤ c := by
    have hX : ∀ j : Fin d, -(-∑ i, (Pi.single j 1 : Fin d → ℝ) i *
        ((envCubeAhom h)⁻¹ *ᵥ Pi.single j 1) i) = t := fun j => by
      rw [neg_neg, htA, Matrix.smul_mulVec, Matrix.one_mulVec]
      simp [Pi.single_apply]
    rw [hch, Finset.sum_congr rfl fun j _ => hX j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hc]
    exact mul_le_mul_of_nonneg_left hts (Nat.cast_nonneg d)
  set μ := envP h with hμ
  set U : TriadicCube d := ⟨n, 0⟩ with hU
  set L : ℝ := (3 : ℝ) ^ n with hL
  have hL1 : 1 ≤ L := one_le_pow₀ (by norm_num)
  have hL0 : 0 < L := by positivity
  set t : ℝ := √L with ht
  have ht0 : 0 < t := Real.sqrt_pos.2 hL0
  have ht1 : 1 ≤ t := Real.one_le_sqrt.2 hL1
  have htt : t ^ 2 = L := Real.sq_sqrt hL0.le
  have hsize : (U.toIntegerCube.size : ℝ) = L := U.cast_size_toIntegerCube
  have hV : U.latticeVolume = L ^ d := rfl
  have hLd : L ^ d = L ^ (d - 1) * L := by rw [← pow_succ, Nat.sub_add_cancel hd0]
  have hLdm : 0 < L ^ (d - 1) := by positivity
  set u : ℝ := 1 / t with hu
  have hu0 : 0 ≤ u := by positivity
  have hur : u ≤ r ^ n := by
    have e : u = (√(3 : ℝ))⁻¹ ^ n := by rw [hu, ht, hL, sqrt_three_pow, one_div, inv_pow]
    rw [e, hr]
    exact pow_le_pow_left₀ (by positivity) (le_max_right _ _) n
  have hLu : 1 / L ≤ u := by
    rw [hu, div_le_div_iff₀ hL0 ht0, one_mul, one_mul]
    nlinarith
  have hlr : l₁ ^ n ≤ r ^ n := by
    rw [hr]
    exact pow_le_pow_left₀ hl₁0.le (le_max_left _ _) n
  set a₁ : ℝ := d ^ 3 * S * (1 / L + 2 * d * L ^ (d - 1) / (2 * L ^ d) + 2 * d * u) with ha₁
  set a₂ : ℝ := d ^ 3 * S / (2 * L ^ d) with ha₂
  set a₃ : ℝ := d ^ 3 * S * (2 * d * 3 ^ d * (lam : ℝ)⁻¹) * t / L ^ d with ha₃
  set a₄ : ℝ := d * c / (3 * L) ^ (d + 1) with ha₄
  have ha₂0 : 0 ≤ a₂ := by positivity
  have ha₃0 : 0 ≤ a₃ := by positivity
  have ha₄0 : 0 ≤ a₄ := by positivity
  have hf : ∀ j, Integrable (fun a => envCubeOmega h a U (Pi.single j 1)) μ := fun j =>
    integrable_envCubeOmega h U _
  have hfs : Integrable (fun a => (d : ℝ) * ∑ j, envCubeOmega h a U (Pi.single j 1)) μ :=
    (integrable_finsetSum _ fun j _ => hf j).const_mul _
  obtain ⟨hFSi0, hFSb0⟩ := hFS U
  obtain ⟨hMi0, hMb0⟩ := hmar U
  obtain ⟨hZi0, hZb0⟩ := hmom (d + 1) U.toIntegerCube.vertices
  set Z : Configuration d → ℝ := fun ω => ∑ x ∈ U.toIntegerCube.vertices,
    TriadicCube.stoppingSize (TriadicCube.goodCubes ω) x ^ (d + 1) with hZ
  have hFSi : Integrable (fun a : Environment d lam => faceSizeSqSum (openEdges a) U) μ :=
    integrable_comp_openEdges h (g := fun ω => faceSizeSqSum ω U) hFSi0
  have hMi : Integrable (fun a : Environment d lam => marginSizeSum (openEdges a) U) μ :=
    integrable_comp_openEdges h (g := fun ω => marginSizeSum ω U) hMi0
  have hZi : Integrable (fun a : Environment d lam => Z (openEdges a)) μ :=
    integrable_comp_openEdges h (g := Z) hZi0
  have hFSb : ∫ a : Environment d lam, faceSizeSqSum (openEdges a) U ∂μ ≤
      C₁ * (U.toIntegerCube.size : ℝ) ^ (d - 1) := by
    rw [integral_comp_openEdges h (g := fun ω => faceSizeSqSum ω U) hFSi0]
    exact hFSb0
  have hMb : ∫ a : Environment d lam, marginSizeSum (openEdges a) U ∂μ ≤
      C₂ * L ^ (d - 1) := by
    rw [integral_comp_openEdges h (g := fun ω => marginSizeSum ω U) hMi0]
    exact hMb0
  have hZb : ∫ a : Environment d lam, Z (openEdges a) ∂μ ≤ C₃ * L ^ d := by
    rw [integral_comp_openEdges h (g := Z) hZi0]
    have h' := hZb0
    rw [U.card_toIntegerCube_vertices, hV, ← hC₃] at h'
    exact h'
  have hI1 : Integrable (fun a => (d : ℝ) * ∑ j, envCubeOmega h a U (Pi.single j 1) + a₁) μ :=
    hfs.add (integrable_const _)
  have hI2 : Integrable (fun a => (d : ℝ) * ∑ j, envCubeOmega h a U (Pi.single j 1) + a₁ +
      a₂ * faceSizeSqSum (openEdges a) U) μ := hI1.add (hFSi.const_mul _)
  have hI3 : Integrable (fun a => (d : ℝ) * ∑ j, envCubeOmega h a U (Pi.single j 1) + a₁ +
      a₂ * faceSizeSqSum (openEdges a) U + a₃ * marginSizeSum (openEdges a) U) μ :=
    hI2.add (hMi.const_mul _)
  refine ⟨fun a => (d : ℝ) * ∑ j, envCubeOmega h a U (Pi.single j 1) + a₁ +
      a₂ * faceSizeSqSum (openEdges a) U + a₃ * marginSizeSum (openEdges a) U +
      a₄ * ∑ x ∈ U.toIntegerCube.vertices,
        TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) x ^ (d + 1),
    hI3.add (hZi.const_mul _), ?_, ?_⟩
  · filter_upwards [ae_partitionEvent_environmentLaw h] with a hP
    have hY := envCubeComparisonError_le a U
    have hYe : (d : ℝ) ^ 3 * S * (1 / (3 : ℝ) ^ U.scale + (2 * d *
        (U.toIntegerCube.size : ℝ) ^ (d - 1) + faceSizeSqSum (openEdges a) U) /
          (2 * U.latticeVolume) + 2 * d * (1 / √((3 : ℝ) ^ U.scale) + √((3 : ℝ) ^ U.scale) *
          (3 ^ d * (lam : ℝ)⁻¹ * marginSizeSum (openEdges a) U / U.latticeVolume))) =
        a₁ + a₂ * faceSizeSqSum (openEdges a) U + a₃ * marginSizeSum (openEdges a) U := by
      rw [hsize]
      change (d : ℝ) ^ 3 * S * (1 / L + (2 * d * L ^ (d - 1) + faceSizeSqSum (openEdges a) U) /
        (2 * L ^ d) + 2 * d * (1 / t + t * (3 ^ d * (lam : ℝ)⁻¹ *
          marginSizeSum (openEdges a) U / L ^ d))) = _
      rw [ha₁, ha₂, ha₃, hu]
      ring
    have hYle : (d : ℝ) ^ 3 * S * envCubeComparisonError a U ≤
        a₁ + a₂ * faceSizeSqSum (openEdges a) U + a₃ * marginSizeSum (openEdges a) U := by
      rw [← hYe]
      exact mul_le_mul_of_nonneg_left hY (by positivity)
    have hZ0 : 0 ≤ a₄ * ∑ x ∈ U.toIntegerCube.vertices,
        TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) x ^ (d + 1) :=
      mul_nonneg ha₄0 (Finset.sum_nonneg fun x _ => pow_nonneg (stoppingSize_nonneg _ _) _)
    by_cases hres : PartitionResolved (openEdges a) U
    · have h1 := envCubeRho_le_of_resolved h hP hres hS0 hS
      linarith
    · have hnot : ¬ (PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) U) :=
        fun h' => hres h'.2
      have h1 := envCubeRho_le_zero_of_not h hnot
      have hZ1 := one_le_sum_size_div_of_not_resolved hP hres
      have hZe : ∑ x ∈ U.toIntegerCube.vertices,
          (TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) x /
            (3 * 3 ^ U.scale)) ^ (d + 1) =
          (∑ x ∈ U.toIntegerCube.vertices,
            TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) x ^ (d + 1)) /
              (3 * L) ^ (d + 1) := by
        rw [Finset.sum_div]
        simp only [div_pow]
        rfl
      have hfo : (d : ℝ) * ∑ j, envCubeOmega h a U (Pi.single j 1) = -(d * ch) := by
        rw [Finset.sum_congr rfl fun j _ => envCubeOmega_eq_of_not h hnot (Pi.single j 1), hch]
        simp only [neg_neg, Finset.sum_neg_distrib]
        ring
      have hY0 : 0 ≤ a₁ + a₂ * faceSizeSqSum (openEdges a) U +
          a₃ * marginSizeSum (openEdges a) U :=
        (mul_nonneg (by positivity) (envCubeComparisonError_nonneg a U)).trans hYle
      have hdc : d * c ≤ a₄ * ∑ x ∈ U.toIntegerCube.vertices,
          TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) x ^ (d + 1) := by
        have e : a₄ * ∑ x ∈ U.toIntegerCube.vertices,
            TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) x ^ (d + 1) =
            d * c * ((∑ x ∈ U.toIntegerCube.vertices,
              TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) x ^ (d + 1)) /
                (3 * L) ^ (d + 1)) := by
          rw [ha₄]
          ring
        rw [e]
        refine le_mul_of_one_le_right (by positivity) ?_
        rw [← hZe]
        exact hZ1
      have hdch : (d : ℝ) * ch ≤ d * c := mul_le_mul_of_nonneg_left hchc (Nat.cast_nonneg d)
      linarith
  · rw [integral_add hI3 (hZi.const_mul _), integral_add hI2 (hMi.const_mul _),
      integral_add hI1 (hFSi.const_mul _), integral_add hfs (integrable_const _), integral_const,
      probReal_univ, one_smul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_finsetSum _ fun j _ => hf j]
    have h1 := hω' n
    have h2 : a₂ * ∫ a, faceSizeSqSum (openEdges a) U ∂μ ≤ a₂ * (C₁ * L ^ (d - 1)) := by
      rw [← hsize]
      exact mul_le_mul_of_nonneg_left hFSb ha₂0
    have h3 : a₃ * ∫ a, marginSizeSum (openEdges a) U ∂μ ≤ a₃ * (C₂ * L ^ (d - 1)) :=
      mul_le_mul_of_nonneg_left hMb ha₃0
    have h4 := mul_le_mul_of_nonneg_left hZb ha₄0
    have hT1 : a₁ ≤ d ^ 3 * S * (1 + d + 2 * d) * u := by
      have hq : 2 * d * L ^ (d - 1) / (2 * L ^ d) = d * (1 / L) := by
        rw [hLd]
        field_simp
      rw [ha₁, hq]
      have k1 := mul_le_mul_of_nonneg_left hLu (Nat.cast_nonneg d)
      have k : 1 / L + d * (1 / L) + 2 * d * u ≤ (1 + d + 2 * d) * u := by linarith
      exact (mul_le_mul_of_nonneg_left k (by positivity : (0 : ℝ) ≤ d ^ 3 * S)).trans_eq
        (by ring)
    have hT2 : a₂ * (C₁ * L ^ (d - 1)) ≤ d ^ 3 * S * (C₁ / 2) * u := by
      have e : a₂ * (C₁ * L ^ (d - 1)) = d ^ 3 * S * (C₁ / 2) * (1 / L) := by
        rw [ha₂, hLd]
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left hLu (by positivity)
    have hT3 : a₃ * (C₂ * L ^ (d - 1)) =
        d ^ 3 * S * (2 * d * 3 ^ d * (lam : ℝ)⁻¹ * C₂) * u := by
      have htL : t / L = u := by
        rw [hu, ← htt]
        field_simp
      rw [ha₃, hLd, ← htL]
      field_simp
    have hT4 : a₄ * (C₃ * L ^ d) ≤ d * c * C₃ * u := by
      have e : a₄ * (C₃ * L ^ d) = d * c * C₃ * (1 / L) * (L ^ (d + 1) / (3 * L) ^ (d + 1)) := by
        rw [ha₄, pow_succ L d]
        field_simp
      have hk : L ^ (d + 1) / (3 * L) ^ (d + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact pow_le_pow_left₀ hL0.le (by linarith) _
      rw [e]
      have hdc0 : 0 ≤ d * c * C₃ * (1 / L) := by positivity
      calc d * c * C₃ * (1 / L) * (L ^ (d + 1) / (3 * L) ^ (d + 1))
          ≤ d * c * C₃ * (1 / L) * 1 := mul_le_mul_of_nonneg_left hk hdc0
        _ ≤ d * c * C₃ * u := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left hLu (by positivity)
    have hK : (d : ℝ) * (K₁ * l₁ ^ n) ≤ d * K₁ * r ^ n := by
      have := mul_le_mul_of_nonneg_left hlr (by positivity : (0 : ℝ) ≤ d * K₁)
      linarith
    have hfinal : (d : ℝ) * ∑ j, ∫ a, envCubeOmega h a U (Pi.single j 1) ∂μ ≤ d * (K₁ * l₁ ^ n) :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg d)
    have hur' : (d ^ 3 * S * (1 + d + C₁ / 2 + 2 * d * (1 + 3 ^ d * (lam : ℝ)⁻¹ * C₂)) +
        d * c * C₃) * u ≤ (d ^ 3 * S * (1 + d + C₁ / 2 + 2 * d *
          (1 + 3 ^ d * (lam : ℝ)⁻¹ * C₂)) + d * c * C₃) * r ^ n :=
      mul_le_mul_of_nonneg_left hur (by positivity)
    linarith [hfinal, hK, hT1, h2, hT2, h3, hT3, h4, hT4, hur']


/-- **Lemma 5.10 of Armstrong and Dario** (display (5.42), every dimension `d ≥ 2`, given the bound
of Lemma 5.9): there are `C` and `r < 1` such that for every `n`, `ρ(□_n)` is almost surely below
an integrable `Φ` with `E[Φ] ≤ C rⁿ`. -/
theorem exists_envCubeRho_majorant_of_decay [NeZero d] (h : SourceAssumptions d lam P₀)
    {C₉ σ₉ ρ₉ : ℝ} {N₉ : ℕ} (hC₉ : 0 ≤ C₉)
    (hσ₉ : 0 ≤ σ₉) (hσ₉1 : σ₉ < 1) (hρ₉ : 0 ≤ ρ₉) (hρ₉1 : ρ₉ < 1)
    (h59 : ∀ n, N₉ ≤ n → envCubeOmegaD h n ≤
      C₉ * σ₉ ^ n + C₉ * ∑ l ∈ Finset.range (n + 1), ρ₉ ^ (n - l) * envCubeTau h l) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ r < 1 ∧ ∀ n : ℕ, ∃ Φ : Environment d lam → ℝ,
      Integrable Φ (envP h) ∧ (∀ᵐ a ∂(envP h), envCubeRho h a ⟨n, 0⟩ ≤ Φ a) ∧
      ∫ a, Φ a ∂(envP h) ≤ C * r ^ n := by
  obtain ⟨C, r, hC, hr0, hr1, hN⟩ :=
    exists_envCubeRho_majorant_of_decay_unif (lam := lam) h.two_le h.supercritical
      hC₉ hσ₉ hσ₉1 hρ₉ hρ₉1 (N₉ := N₉)
  exact ⟨C, r, hC, hr0, hr1, fun n => hN P₀ h rfl h59 n⟩

end Rigidity.Conductance
