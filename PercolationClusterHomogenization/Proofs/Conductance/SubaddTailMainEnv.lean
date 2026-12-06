import PercolationClusterHomogenization.Proofs.Conductance.SubaddGoodEnv
import PercolationClusterHomogenization.Proofs.Conductance.OmegaRateLemmasEnv
import PercolationClusterHomogenization.Proofs.Conductance.SIUpgradeEnv
import PercolationClusterHomogenization.Proofs.Conductance.AhomInvUnifEnv
import PercolationClusterHomogenization.Proofs.Cluster.GeneralSubaddTailMain

/-!
# Proposition 5.2 with conductances: stretched-exponential tails

The weighted version of `Proofs/Cluster/GeneralSubaddTailMain.lean`, in the form given the decay
`h59` of Lemma 5.9 (`_of_decay`; all constants are explicit inputs). For the cubes `□_m` at the
origin, the probability under the environment law that `envCubeSubaddGood h a □_m K κ` fails is at
most `K' exp(-c (3^m)^s)` (`exists_envCubeSubaddGood_tail_of_decay`): on the event of Lemma 5.11
(`exists_envCubeRho_tail_of_decay`) the partition cubes of `□_m` have scale at most `ℓ`, `ρ(□_m)` is
small, and `envCubeSubaddGood_of_sizeLe` gives the bounds. The term estimates of the unit file
(`pow_mul_pow_sq_le`, `lemma511_terms_le`, `minimalset_bound_le`, `measure_le_of_lt_six`) do not
involve the conductances and are used as they are.

The constants that change with the conductances (`λ` is the conductance lower bound, `κ` the rate
of the good event):

* the polynomial bound of the threshold has `A_T = 2 (e - 1) (C + 1) (1 + (d S² d + λ⁻¹ d² K² + 1))
  + d (m_λ (1 + 8 d e) / 2 + 3^d/2 S² (8 d e + 1))`, `m_λ = envMuSubaddConst d lam`
  (`envThreshold_le`);
* the comparison cap has `A_y = envCapConst d lam` in place of `1 + 2 d + 2 · 3^d √(4 d² e)`
  (`envComparisonCap_mul_le`);
* the bound of `-μ` has `A_Λ = λ⁻¹ d² K²` in place of `d² K²`.
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped BigOperators Classical ENNReal Matrix

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1} {P₀ : ProbabilityMeasure ℝ}

/-- The environment law of a source assumption. -/
local notation "envP " h:max => environmentLaw _ _ _ (SourceAssumptions.carried h)

/-- The threshold of Lemma 5.11 is at most `A_T w^{2d+1} ρⁿ`, `w = 3^ℓ`, with conductances. -/
theorem envThreshold_le (d : ℕ) (lam : Set.Ioc (0 : ℝ) 1) {C r ρ S : ℝ} {n ℓ : ℕ} (hC : 0 ≤ C)
    (hr0 : 0 ≤ r) (hrρ : r ≤ ρ) (h3ρ : (√(3 : ℝ))⁻¹ ≤ ρ) :
    2 * (Real.exp 1 - 1) * (C + 1) * (1 + envCubeRhoCap d lam S ℓ) * r ^ n +
        envRhoSubaddConst d lam S ℓ * (1 / √((3 : ℝ) ^ n)) ≤
      (2 * (Real.exp 1 - 1) * (C + 1) *
          (1 + (d * S ^ 2 * d + (lam : ℝ)⁻¹ * (d * d * coarseGradConstant d ^ 2) + 1)) +
        d * (envMuSubaddConst d lam * (1 + 8 * d * Real.exp 1) / 2 +
          3 ^ d / 2 * S ^ 2 * (8 * d * Real.exp 1 + 1))) *
        (((3 : ℝ) ^ ℓ) ^ (2 * d + 1) * ρ ^ n) := by
  set w : ℝ := (3 : ℝ) ^ ℓ with hw
  have hw1 : 1 ≤ w := one_le_pow₀ (by norm_num)
  have hli : 0 ≤ (lam : ℝ)⁻¹ := inv_nonneg.2 lam.2.1.le
  set A_c : ℝ := d * S ^ 2 * d + (lam : ℝ)⁻¹ * (d * d * coarseGradConstant d ^ 2) + 1 with hAc
  set A_s : ℝ := d * (envMuSubaddConst d lam * (1 + 8 * d * Real.exp 1) / 2 +
    3 ^ d / 2 * S ^ 2 * (8 * d * Real.exp 1 + 1)) with hAs
  have he1 : 0 ≤ Real.exp 1 - 1 := by
    have := Real.add_one_le_exp 1
    linarith
  have hρ0 : 0 ≤ ρ := hr0.trans hrρ
  have hAc0 : 0 ≤ A_c := by positivity
  have k1 : 1 + envCubeRhoCap d lam S ℓ ≤ (1 + A_c) * w ^ (2 * d + 1) := by
    have h1 := envCubeRhoCap_le d lam S ℓ
    have h2 : w ^ (2 * d) ≤ w ^ (2 * d + 1) := pow_le_pow_right₀ hw1 (by omega)
    have h3 : 1 ≤ w ^ (2 * d + 1) := one_le_pow₀ hw1
    have := mul_le_mul_of_nonneg_left h2 hAc0
    nlinarith
  have k2 : envRhoSubaddConst d lam S ℓ ≤ A_s * w ^ (2 * d + 1) := envRhoSubaddConst_le d lam S ℓ
  have k3 : r ^ n ≤ ρ ^ n := pow_le_pow_left₀ hr0 hrρ n
  have k4 : 1 / √((3 : ℝ) ^ n) ≤ ρ ^ n := by
    rw [one_div_sqrt_three_pow_eq]
    exact pow_le_pow_left₀ (by positivity) h3ρ n
  have hCs0 := envRhoSubaddConst_nonneg d lam (S := S) ℓ
  have hcap0 : 0 ≤ 1 + envCubeRhoCap d lam S ℓ := (envCubeRhoCap_pos d lam S ℓ).le.trans
    (by linarith)
  have hE : 0 ≤ 2 * (Real.exp 1 - 1) * (C + 1) := by positivity
  have hW : 0 ≤ 2 * (Real.exp 1 - 1) * (C + 1) * ((1 + A_c) * w ^ (2 * d + 1)) :=
    mul_nonneg hE (mul_nonneg (by linarith) (by positivity))
  have t1 : 2 * (Real.exp 1 - 1) * (C + 1) * (1 + envCubeRhoCap d lam S ℓ) * r ^ n ≤
      2 * (Real.exp 1 - 1) * (C + 1) * ((1 + A_c) * w ^ (2 * d + 1)) * ρ ^ n :=
    mul_le_mul (mul_le_mul_of_nonneg_left k1 hE) k3 (pow_nonneg hr0 n) hW
  have hAs0 : 0 ≤ A_s := by
    have := envMuSubaddConst_nonneg d lam
    positivity
  have t2 : envRhoSubaddConst d lam S ℓ * (1 / √((3 : ℝ) ^ n)) ≤ A_s * w ^ (2 * d + 1) * ρ ^ n :=
    mul_le_mul k2 k4 (by positivity) (mul_nonneg hAs0 (by positivity))
  have e : (2 * (Real.exp 1 - 1) * (C + 1) * (1 + A_c) + A_s) * (w ^ (2 * d + 1) * ρ ^ n) =
      2 * (Real.exp 1 - 1) * (C + 1) * ((1 + A_c) * w ^ (2 * d + 1)) * ρ ^ n +
        A_s * w ^ (2 * d + 1) * ρ ^ n := by ring
  rw [e]
  linarith

/-- The comparison error of `□_m` on the event of small partition cubes is at most
`A_y 3^{dℓ} ρⁿ`, `A_y = envCapConst d lam`, for `n ≤ m` and `ρ ≥ 3^{-1/2}`. -/
theorem envComparisonCap_mul_le (hd : 0 < d) (lam : Set.Ioc (0 : ℝ) 1) {ρ : ℝ} {m n ℓ : ℕ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (h3ρ : (√(3 : ℝ))⁻¹ ≤ ρ) (hnm : n ≤ m) :
    envComparisonCap d lam ℓ * (1 / √((3 : ℝ) ^ m)) ≤
      envCapConst d lam * (((3 : ℝ) ^ ℓ) ^ d * ρ ^ n) := by
  have h1 := envComparisonCap_le hd lam ℓ
  have h2 : 1 / √((3 : ℝ) ^ m) ≤ ρ ^ n := by
    rw [one_div_sqrt_three_pow_eq]
    exact (pow_le_pow_left₀ (by positivity) h3ρ m).trans (pow_le_pow_of_le_one hρ0.le hρ1 hnm)
  have hc0 := envCapConst_nonneg d lam
  calc envComparisonCap d lam ℓ * (1 / √((3 : ℝ) ^ m)) ≤
        envCapConst d lam * ((3 : ℝ) ^ ℓ) ^ d * ρ ^ n :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = _ := by ring

/-- **Proposition 5.2 of Armstrong and Dario with conductances, uniformly in the law** (every
dimension, given the decay `h59` of Lemma 5.9): the constants `K`, `κ`, `s`, `c`, `K'` are chosen
before the law. -/
theorem exists_envCubeSubaddGood_tail_of_decay_unif [NeZero d] (hd : 2 ≤ d)
    {prob : unitInterval} (hpc : criticalProbability d < (prob : ℝ))
    {C₉ σ₉ ρ₉ : ℝ} {N₉ : ℕ}
    (hC₉ : 0 ≤ C₉) (hσ₉ : 0 ≤ σ₉) (hσ₉1 : σ₉ < 1) (hρ₉ : 0 ≤ ρ₉) (hρ₉1 : ρ₉ < 1) :
    ∃ K κ s c K' : ℝ, 0 ≤ K ∧ 0 < κ ∧ κ < 1 ∧ 0 < s ∧ s ≤ 1 ∧ 0 < c ∧ 0 ≤ K' ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → (∀ n, N₉ ≤ n → envCubeOmegaD h n ≤
        C₉ * σ₉ ^ n + C₉ * ∑ l ∈ Finset.range (n + 1), ρ₉ ^ (n - l) * envCubeTau h l) →
      ∀ m : ℕ, (envP h) {a | ¬ envCubeSubaddGood h a ⟨m, 0⟩ K κ} ≤
        ENNReal.ofReal (K' * Real.exp (-c * ((3 : ℝ) ^ m) ^ s)) := by
  have hd0 : 0 < d := by omega
  have hlam : 0 < (lam : ℝ) := lam.2.1
  have hli : 0 ≤ (lam : ℝ)⁻¹ := inv_nonneg.2 hlam.le
  obtain ⟨C, r, hC, hr13, hr1, a, ha, C₂, hC₂, c, hc, htail⟩ :=
    exists_envCubeRho_tail_of_decay_unif hd hpc hC₉ hσ₉ hσ₉1 hρ₉ hρ₉1 (N₉ := N₉)
  obtain ⟨s₀, hs₀, hinvs⟩ := exists_envCubeAhom_inv_scalar_unif (lam := lam) hd hpc
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = d * s₀ := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hSdef]; positivity
  have hs3 : 1 < √(3 : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr13
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = max r (√(3 : ℝ))⁻¹ := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; exact lt_max_of_lt_left hr0
  have hρ1 : ρ < 1 := by rw [hρ]; exact max_lt hr1 (inv_lt_one_of_one_lt₀ hs3)
  have hrρ : r ≤ ρ := by rw [hρ]; exact le_max_left _ _
  have h3ρ : (√(3 : ℝ))⁻¹ ≤ ρ := by rw [hρ]; exact le_max_right _ _
  have hρi : 1 < ρ⁻¹ := (one_lt_inv₀ hρ0).2 hρ1
  obtain ⟨D₀, hD₀⟩ := pow_unbounded_of_one_lt ((9 : ℝ) ^ (4 * d + 1)) hρi
  obtain ⟨D, hDdef⟩ : ∃ D : ℕ, D = D₀ + 2 := ⟨_, rfl⟩
  have hD2 : 2 ≤ D := by omega
  have hDpos : 0 < D := by omega
  have hD : (9 : ℝ) ^ (4 * d + 1) ≤ ρ⁻¹ ^ D :=
    hD₀.le.trans (pow_le_pow_right₀ hρi.le (by omega))
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = √(√ρ) := ⟨_, rfl⟩
  have hl0 : 0 < l := by rw [hl]; exact Real.sqrt_pos.2 (Real.sqrt_pos.2 hρ0)
  have hl4 : l ^ 4 = ρ := by
    rw [hl, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt hρ0.le]
  have hl1 : l < 1 := by
    by_contra h
    have := pow_le_pow_left₀ zero_le_one (not_lt.1 h) 4
    rw [one_pow, hl4] at this
    linarith
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = √l := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; exact Real.sqrt_pos.2 hl0
  have hκ2 : κ ^ 2 = l := by rw [hκ]; exact Real.sq_sqrt hl0.le
  have hκ1 : κ < 1 := by
    by_contra h
    have := pow_le_pow_left₀ zero_le_one (not_lt.1 h) 2
    rw [one_pow, hκ2] at this
    linarith
  have hmu0 := envMuSubaddConst_nonneg d lam
  have he1 : 0 ≤ Real.exp 1 - 1 := by
    have := Real.add_one_le_exp 1
    linarith
  obtain ⟨A_T, hAT⟩ : ∃ A_T : ℝ, A_T = 2 * (Real.exp 1 - 1) * (C + 1) *
      (1 + (d * S ^ 2 * d + (lam : ℝ)⁻¹ * (d * d * coarseGradConstant d ^ 2) + 1)) +
      d * (envMuSubaddConst d lam * (1 + 8 * d * Real.exp 1) / 2 +
        3 ^ d / 2 * S ^ 2 * (8 * d * Real.exp 1 + 1)) := ⟨_, rfl⟩
  obtain ⟨A_y, hAy⟩ : ∃ A_y : ℝ, A_y = envCapConst d lam := ⟨_, rfl⟩
  obtain ⟨A_Λ, hAΛ⟩ : ∃ A_Λ : ℝ, A_Λ = (lam : ℝ)⁻¹ * (d * d * coarseGradConstant d ^ 2) :=
    ⟨_, rfl⟩
  have hAT0 : 0 ≤ A_T := by rw [hAT]; positivity
  have hAy0 : 0 ≤ A_y := by rw [hAy]; exact envCapConst_nonneg d lam
  have hAΛ0 : 0 ≤ A_Λ := by rw [hAΛ]; positivity
  obtain ⟨A₃, hA₃⟩ : ∃ A₃ : ℝ, A₃ = A_T + d * A_y * S + d / 2 * (2 * d * A_y * S +
      √(4 * d * (A_Λ + 1) * (A_T + A_y * S))) := ⟨_, rfl⟩
  have hA₃0 : 0 ≤ A₃ := by rw [hA₃]; positivity
  obtain ⟨c', hc'⟩ : ∃ c' : ℝ, c' = min (a / 2) (min (c / 2) (1 / 729)) := ⟨_, rfl⟩
  have hc'0 : 0 < c' := by
    rw [hc']
    exact lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hc'a : c' ≤ a / 2 := by rw [hc']; exact min_le_left _ _
  have hc'c : c' ≤ c / 2 := by rw [hc']; exact (min_le_right _ _).trans (min_le_left _ _)
  have hc'7 : c' ≤ 1 / 729 := by rw [hc']; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = 2 * (((2 * d * D).factorial : ℝ) * (2 / a) ^ (2 * d * D)) +
      2 * C₂.toReal * (((2 * d * D).factorial : ℝ) * (2 / c) ^ (2 * d * D)) + 27 ^ d :=
    ⟨_, rfl⟩
  have hK₀0 : 0 ≤ K₀ := by rw [hK₀]; positivity
  have hs1 : 1 / (2 * (D : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (2 : ℝ) ≤ D := by exact_mod_cast hD2
    linarith
  refine ⟨A₃ / κ, κ, 1 / (2 * (D : ℝ)), c', K₀ + Real.exp (c' * 3 ^ 6), by positivity,
    hκ0, hκ1, by positivity, hs1, hc'0, by positivity, fun P₀ h hp h59 m => ?_⟩
  obtain ⟨t, ht0, hts, htA⟩ := hinvs P₀ h hp
  have hSS : ∑ i : Fin d, ∑ j : Fin d, |((envCubeAhom h)⁻¹) i j| ≤ S := by
    rw [htA, sum_sum_abs_smul_one ht0.le, hSdef]
    exact mul_le_mul_of_nonneg_left hts (Nat.cast_nonneg d)
  have hSb : ∀ v : Fin d → ℝ, ∑ i, |((envCubeAhom h)⁻¹ *ᵥ v) i| ≤ S * ∑ i, |v i| := fun v =>
    (sum_abs_mulVec_le _ v).trans
      (mul_le_mul_of_nonneg_right hSS (Finset.sum_nonneg fun i _ => abs_nonneg _))
  by_cases hm : m < 6
  · exact measure_le_of_lt_six _ hc'0 hK₀0 hDpos hm
  have hm6 : 6 ≤ m := not_lt.1 hm
  have hnm : m / 2 ≤ m := Nat.div_le_self m 2
  have hTb := envThreshold_le d lam (S := S) (n := m / 2) (ℓ := m / 2 / D) hC hr0.le hrρ h3ρ
  rw [← hAT] at hTb
  have hYb := envComparisonCap_mul_le (d := d) (ℓ := m / 2 / D) hd0 lam hρ0 hρ1.le h3ρ hnm
  rw [← hAy] at hYb
  have hΛb : (lam : ℝ)⁻¹ * (d * d * coarseGradConstant d ^ 2 *
      ((3 : ℝ) ^ (m / 2 / D)) ^ (2 * (d - 1))) ≤ A_Λ * ((3 : ℝ) ^ (m / 2 / D)) ^ (2 * d) := by
    rw [hAΛ]
    have hw : ((3 : ℝ) ^ (m / 2 / D)) ^ (2 * (d - 1)) ≤ ((3 : ℝ) ^ (m / 2 / D)) ^ (2 * d) :=
      three_pow_pow_le_pow (by omega)
    calc _ = (lam : ℝ)⁻¹ * (d * d * coarseGradConstant d ^ 2) *
          ((3 : ℝ) ^ (m / 2 / D)) ^ (2 * (d - 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hw (by positivity)
  have hXb := pow_mul_pow_sq_le (d := d) (n := m / 2) hρ0 hρ1.le hD hl4
  have hcap := envCubeRhoCap_pos d lam S (m / 2 / D)
  have hsub0 := envRhoSubaddConst_nonneg d lam (S := S) (m / 2 / D)
  have hT0 : 0 ≤ 2 * (Real.exp 1 - 1) * (C + 1) * (1 + envCubeRhoCap d lam S (m / 2 / D)) *
      r ^ (m / 2) + envRhoSubaddConst d lam S (m / 2 / D) * (1 / √((3 : ℝ) ^ (m / 2))) := by
    positivity
  have hneed := minimalset_bound_le hd0 hS0 (one_le_pow₀ (by norm_num)) hρ0.le hl0.le hl1.le hT0
    hTb (mul_nonneg (envComparisonCap_nonneg d lam _) (by positivity)) hYb hΛb hAT0 hAy0 hAΛ0 hXb
  rw [← hA₃] at hneed
  have hlm : l ^ (m / 2) ≤ κ ^ m / κ := by
    rw [← hκ2, ← pow_mul, le_div_iff₀ hκ0, ← pow_succ]
    exact pow_le_pow_of_le_one hκ0.le hκ1.le (by omega)
  have hB : A₃ * l ^ (m / 2) ≤ A₃ / κ * κ ^ m := by
    calc A₃ * l ^ (m / 2) ≤ A₃ * (κ ^ m / κ) := mul_le_mul_of_nonneg_left hlm hA₃0
      _ = A₃ / κ * κ ^ m := by ring
  have hm' : m / 2 + 3 + (m - m / 2 - 3) = m := by omega
  have hsub : {a : Environment d lam | ¬ envCubeSubaddGood h a ⟨m, 0⟩ (A₃ / κ) κ} ⊆
      {w : Environment d lam | ¬ (PartitionSizeLe (openEdges w)
          ⟨m / 2 + 3 + (m - m / 2 - 3), 0⟩ (m / 2 / D) ∧
        envCubeRho h w ⟨m / 2 + 3 + (m - m / 2 - 3), 0⟩ ≤
          2 * (Real.exp 1 - 1) * (C + 1) * (1 + envCubeRhoCap d lam S (m / 2 / D)) *
            r ^ (m / 2) +
            envRhoSubaddConst d lam S (m / 2 / D) * (1 / √((3 : ℝ) ^ (m / 2))))} := by
    intro w hw hgood
    apply hw
    rw [show (⟨m, 0⟩ : TriadicCube d) = ⟨m / 2 + 3 + (m - m / 2 - 3), 0⟩ by rw [hm']]
    refine envCubeSubaddGood_of_sizeLe h hd0 hgood.1 ((Nat.div_le_self (m / 2) D).trans
      (by change m / 2 ≤ m / 2 + 3 + (m - m / 2 - 3); omega)) hS0 hSb hgood.2 ?_
    rw [show (⟨m / 2 + 3 + (m - m / 2 - 3), 0⟩ : TriadicCube d).scale = m from hm']
    exact hneed.trans hB
  refine (measure_mono hsub).trans ((htail P₀ h hp h59 hSb (m / 2) (m - m / 2 - 3) (m / 2 / D)
    (Nat.div_le_self _ _)).trans ?_)
  have hC₂' : (2 : ℝ≥0∞) * C₂ = ENNReal.ofReal (2 * C₂.toReal) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hC₂]
    norm_num
  rw [hC₂', ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := lemma511_terms_le (d := d) (C₂' := 2 * C₂.toReal) (r := r) ha hc (by positivity)
    hc'a hc'c hc'7 hr13 hd hD2 hm6
  rw [← hK₀] at h
  have hE : 0 ≤ Real.exp (c' * 3 ^ 6) * Real.exp (-c' * ((3 : ℝ) ^ m) ^ (1 / (2 * (D : ℝ)))) :=
    by positivity
  calc _ ≤ K₀ * Real.exp (-c' * ((3 : ℝ) ^ m) ^ (1 / (2 * (D : ℝ)))) := by
        convert h using 2
    _ ≤ (K₀ + Real.exp (c' * 3 ^ 6)) * Real.exp (-c' * ((3 : ℝ) ^ m) ^ (1 / (2 * (D : ℝ)))) := by
        rw [add_mul]
        linarith


/-- **Proposition 5.2 of Armstrong and Dario with conductances** (every dimension, given the decay
`h59` of Lemma 5.9, stretched-exponential tails on the cubes at the origin): there are `K`,
`κ < 1`, `s`, `c > 0` and `K'` with
`P[¬ envCubeSubaddGood h · □_m K κ] ≤ K' exp(-c (3^m)^s)` for every `m`. -/
theorem exists_envCubeSubaddGood_tail_of_decay [NeZero d] (h : SourceAssumptions d lam P₀)
    {C₉ σ₉ ρ₉ : ℝ} {N₉ : ℕ} (hC₉ : 0 ≤ C₉)
    (hσ₉ : 0 ≤ σ₉) (hσ₉1 : σ₉ < 1) (hρ₉ : 0 ≤ ρ₉) (hρ₉1 : ρ₉ < 1)
    (h59 : ∀ n, N₉ ≤ n → envCubeOmegaD h n ≤
      C₉ * σ₉ ^ n + C₉ * ∑ l ∈ Finset.range (n + 1), ρ₉ ^ (n - l) * envCubeTau h l) :
    ∃ K κ s c K' : ℝ, 0 ≤ K ∧ 0 < κ ∧ κ < 1 ∧ 0 < s ∧ s ≤ 1 ∧ 0 < c ∧ 0 ≤ K' ∧
      ∀ m : ℕ, (envP h) {a | ¬ envCubeSubaddGood h a ⟨m, 0⟩ K κ} ≤
        ENNReal.ofReal (K' * Real.exp (-c * ((3 : ℝ) ^ m) ^ s)) := by
  obtain ⟨K, κ, s, c, K', hK, hκ0, hκ1, hs0, hs1, hc, hK', hN⟩ :=
    exists_envCubeSubaddGood_tail_of_decay_unif (lam := lam) h.two_le h.supercritical
      hC₉ hσ₉ hσ₉1 hρ₉ hρ₉1 (N₉ := N₉)
  exact ⟨K, κ, s, c, K', hK, hκ0, hκ1, hs0, hs1, hc, hK', fun m => hN P₀ h rfl h59 m⟩

end Rigidity.Conductance
