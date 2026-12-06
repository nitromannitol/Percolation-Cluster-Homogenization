import PercolationClusterHomogenization.Proofs.Conductance.OmegaTermEnv
import PercolationClusterHomogenization.Proofs.Conductance.TauIncrements
import PercolationClusterHomogenization.Proofs.Conductance.TauIncrementsTwo
import PercolationClusterHomogenization.Proofs.Cluster.GeneralOmegaRate

/-!
# The preliminaries of Lemma 5.9 with conductances

The parts of `Proofs/Cluster/GeneralOmegaRate.lean` that do not use the final flatness theorem of
`μ`. The conductance-free statements of the unit file (`latticeVolume_succ_eq`,
`three_terms_le`, `inv_three_pow_mul_sum_three_pow_eq`, `sum_abs_single_eq`, `sum_sq_single_eq`,
`sum_mul_single_eq`) are reused by import. The new statements, with the changes in `λ`:

* `envCaccioppoliFactor_mul_le`: `K_n |□_{n+1}| ≤ 48 d 3^d / (λ 9ⁿ)` (the unit bound divided
  by `λ`);
* `caccioppoli_term_le_of_coeffs`: the Caccioppoli term of the deterministic part with free
  coefficients `A`, `B` in place of `3^d` and `4 K_μ`, and a free constant `M` in place of
  `48 d 3^d` (the unit `caccioppoli_term_le` is the case `A = 3^d`, `B = 4 K_μ`);
* `envComparisonCap_le`: `Yc(ℓ) ≤ C_cap(λ) 3^{ℓ d}` with
  `C_cap(λ) = 1 + 2 d + 4 d (3^d λ⁻¹ 4 d e)^{1/2}`;
* `envOmegaConst_le`: the deterministic part is at most `C(λ) (|q|₁|p|₁ + |q · p| + |p|₁² + |q|²)
  3^{-n/4}` with `C(λ) = 1 + C_cap(λ) + 96 C₂² d 3^d λ⁻¹ (4 d λ⁻¹ + 4 K_μ λ⁻²)`
  (`envOmegaRateConst`; the unit constant is the case `λ = 1`, up to the form of `C_cap`);
* `envCubeTau_le_sum`: `τ_n ≤ ∑_{l ≤ n} 3^{l-n} τ_l`;
* `integral_neg_envCubeMu_indicator_eq_envCubeMuMean`.
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
  Rigidity.Proofs.Cluster
open scoped BigOperators Classical ENNReal

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- `K_n |□_{n+1}| ≤ 48 d 3^d / (λ 9ⁿ)`. -/
theorem envCaccioppoliFactor_mul_le {n : ℕ} (hn : 1 ≤ n) :
    envCaccioppoliFactor d lam n * (⟨n + 1, 0⟩ : TriadicCube d).latticeVolume ≤
      48 * d * 3 ^ d / ((lam : ℝ) * ((3 : ℝ) ^ n) ^ 2) := by
  unfold envCaccioppoliFactor
  rw [latticeVolume_succ_eq]
  have hlam : (0 : ℝ) < lam := lam.2.1
  set L : ℝ := (3 : ℝ) ^ n with hL
  have hL3 : 3 ≤ L := by
    have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hn
    rwa [pow_one] at this
  have hV := (⟨n, 0⟩ : TriadicCube d).latticeVolume_pos
  have hL1 : 0 < L - 1 := by linarith
  have e : 12 * (d : ℝ) / ((lam : ℝ) * (L - 1) ^ 2 * (⟨n, 0⟩ : TriadicCube d).latticeVolume) *
      (3 ^ d * (⟨n, 0⟩ : TriadicCube d).latticeVolume) =
      12 * d * 3 ^ d / ((lam : ℝ) * (L - 1) ^ 2) := by
    field_simp
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 : L ^ 2 ≤ 4 * (L - 1) ^ 2 := by nlinarith
  have : (0 : ℝ) ≤ 12 * d * 3 ^ d * lam := by positivity
  nlinarith

/-- The Caccioppoli term of the deterministic part, with free coefficients. -/
theorem caccioppoli_term_le_of_coeffs {K Uv w L P Q2 M cc A B : ℝ} {d : ℕ}
    (hKU : K * Uv ≤ M / L ^ 2) (hL : 0 < L) (hw1 : 1 ≤ w) (hw4 : w ^ (4 * d) ≤ L)
    (hQ2 : 0 ≤ Q2) (hM : 0 ≤ M) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    K * 2 * (cc ^ 2 * w ^ (2 * d) * (A * Uv * P ^ 2 + B * Q2 * (Uv * w ^ (2 * d - 1)))) ≤
      2 * cc ^ 2 * M * (A + B) * (P ^ 2 + Q2) * (1 / L) := by
  have hwa : w ^ (2 * d) ≤ w ^ (4 * d) := pow_le_pow_right₀ hw1 (by omega)
  have hwb : w ^ (2 * d) * w ^ (2 * d - 1) ≤ w ^ (4 * d) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hw1 (by omega)
  have e : K * 2 * (cc ^ 2 * w ^ (2 * d) *
      (A * Uv * P ^ 2 + B * Q2 * (Uv * w ^ (2 * d - 1)))) =
      2 * cc ^ 2 * (K * Uv) *
        (A * P ^ 2 * w ^ (2 * d) + B * Q2 * (w ^ (2 * d) * w ^ (2 * d - 1))) := by
    ring
  have hin : A * P ^ 2 * w ^ (2 * d) + B * Q2 * (w ^ (2 * d) * w ^ (2 * d - 1)) ≤
      (A + B) * (P ^ 2 + Q2) * L := by
    have h1 : A * P ^ 2 * w ^ (2 * d) ≤ A * P ^ 2 * L :=
      mul_le_mul_of_nonneg_left (hwa.trans hw4) (by positivity)
    have h2 : B * Q2 * (w ^ (2 * d) * w ^ (2 * d - 1)) ≤ B * Q2 * L :=
      mul_le_mul_of_nonneg_left (hwb.trans hw4) (by positivity)
    have h3 : 0 ≤ A * Q2 * L := by positivity
    have h4 : 0 ≤ B * P ^ 2 * L := by positivity
    have e2 : (A + B) * (P ^ 2 + Q2) * L =
        A * P ^ 2 * L + B * Q2 * L + (A * Q2 * L + B * P ^ 2 * L) := by ring
    rw [e2]
    linarith
  rw [e]
  have hin0 : 0 ≤ A * P ^ 2 * w ^ (2 * d) + B * Q2 * (w ^ (2 * d) * w ^ (2 * d - 1)) := by
    positivity
  calc 2 * cc ^ 2 * (K * Uv) * (A * P ^ 2 * w ^ (2 * d) +
        B * Q2 * (w ^ (2 * d) * w ^ (2 * d - 1)))
      ≤ 2 * cc ^ 2 * (M / L ^ 2) * ((A + B) * (P ^ 2 + Q2) * L) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hKU (by positivity)) hin hin0 ?_
        positivity
    _ = 2 * cc ^ 2 * M * (A + B) * (P ^ 2 + Q2) * (1 / L) := by
        field_simp

/-- The constant of the comparison cap. -/
noncomputable def envCapConst (d : ℕ) (lam : Set.Ioc (0 : ℝ) 1) : ℝ :=
  1 + 2 * d + 4 * d * √(3 ^ d * (lam : ℝ)⁻¹ * (4 * d * Real.exp 1))

/-- The cap constant is nonnegative. -/
theorem envCapConst_nonneg (d : ℕ) (lam : Set.Ioc (0 : ℝ) 1) : 0 ≤ envCapConst d lam := by
  unfold envCapConst
  have : (0 : ℝ) < lam := lam.2.1
  positivity

/-- `Yc(ℓ) ≤ C_cap(λ) 3^{ℓ d}`. -/
theorem envComparisonCap_le (hd : 0 < d) (lam : Set.Ioc (0 : ℝ) 1) (ℓ : ℕ) :
    envComparisonCap d lam ℓ ≤ envCapConst d lam * ((3 : ℝ) ^ ℓ) ^ d := by
  unfold envComparisonCap envCapConst
  have hlam : (0 : ℝ) < lam := lam.2.1
  set w : ℝ := (3 : ℝ) ^ ℓ with hw
  have hw1 : 1 ≤ w := one_le_pow₀ (by norm_num)
  have hwd : w ≤ w ^ d := by
    have := three_pow_pow_le_pow (ℓ := ℓ) (show 1 ≤ d by omega)
    rwa [pow_one] at this
  have hwd1 : 1 ≤ w ^ d := one_le_three_pow_pow ℓ d
  have hin : w ^ (2 * (d - 1)) * (d * (Real.exp 1 * (2 * (w + 1)))) ≤
      4 * d * Real.exp 1 * (w ^ d) ^ 2 := by
    have e1 : w ^ (2 * (d - 1)) * w ≤ (w ^ d) ^ 2 := by
      have hk : 2 * (d - 1) + 1 ≤ d * 2 := by omega
      calc w ^ (2 * (d - 1)) * w = w ^ (2 * (d - 1) + 1) := (pow_succ w _).symm
        _ ≤ w ^ (d * 2) := pow_le_pow_right₀ hw1 hk
        _ = (w ^ d) ^ 2 := pow_mul w d 2
    have e2 : w ^ (2 * (d - 1)) * (w + 1) ≤ 2 * (w ^ d) ^ 2 := by
      have : w ^ (2 * (d - 1)) ≤ w ^ (2 * (d - 1)) * w :=
        le_mul_of_one_le_right (by positivity) hw1
      nlinarith
    have := mul_le_mul_of_nonneg_left e2 (by positivity : (0 : ℝ) ≤ 2 * d * Real.exp 1)
    nlinarith
  have hsq : √(3 ^ d * (lam : ℝ)⁻¹ * (w ^ (2 * (d - 1)) *
      (d * (Real.exp 1 * (2 * (w + 1)))))) ≤
      √(3 ^ d * (lam : ℝ)⁻¹ * (4 * d * Real.exp 1)) * w ^ d := by
    calc √(3 ^ d * (lam : ℝ)⁻¹ * (w ^ (2 * (d - 1)) * (d * (Real.exp 1 * (2 * (w + 1))))))
        ≤ √(3 ^ d * (lam : ℝ)⁻¹ * (4 * d * Real.exp 1) * (w ^ d) ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          have h0 : (0 : ℝ) ≤ 3 ^ d * (lam : ℝ)⁻¹ := by positivity
          calc 3 ^ d * (lam : ℝ)⁻¹ * (w ^ (2 * (d - 1)) *
                (d * (Real.exp 1 * (2 * (w + 1)))))
              ≤ 3 ^ d * (lam : ℝ)⁻¹ * (4 * d * Real.exp 1 * (w ^ d) ^ 2) :=
                mul_le_mul_of_nonneg_left hin h0
            _ = _ := by ring
      _ = √(3 ^ d * (lam : ℝ)⁻¹ * (4 * d * Real.exp 1)) * w ^ d := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have k := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 4 * d)
  have k2 := mul_le_mul_of_nonneg_left hwd (by positivity : (0 : ℝ) ≤ 2 * d)
  nlinarith

/-- The constant of the deterministic part. -/
noncomputable def envOmegaRateConst (d : ℕ) (lam : Set.Ioc (0 : ℝ) 1) : ℝ :=
  1 + envCapConst d lam + 2 * coarseningConst d ^ 2 * (48 * d * 3 ^ d * (lam : ℝ)⁻¹) *
    (4 * d * (lam : ℝ)⁻¹ + 4 * (d * d * coarseGradConstant d ^ 2) * ((lam : ℝ)⁻¹) ^ 2)

/-- The constant of the rate of `ω` is nonnegative. -/
theorem envOmegaRateConst_nonneg (d : ℕ) (lam : Set.Ioc (0 : ℝ) 1) :
    0 ≤ envOmegaRateConst d lam := by
  unfold envOmegaRateConst
  have := envCapConst_nonneg d lam
  have : (0 : ℝ) < lam := lam.2.1
  positivity

/-- **The deterministic part of the bound of a term of `D_n` with conductances**, with the cap
scale `⌊n / 4d⌋`. -/
theorem envOmegaConst_le (hd : 0 < d) {n : ℕ} (hn : 1 ≤ n) (p' q : Fin d → ℝ) :
    envOmegaConst d lam n (omegaCap d n) p' q ≤ envOmegaRateConst d lam *
      ((∑ i, |q i|) * (∑ i, |p' i|) + |∑ i, q i * p' i| + (∑ i, |p' i|) ^ 2 + ∑ i, q i ^ 2) *
        (1 / √(√((3 : ℝ) ^ n))) := by
  have hlam : (0 : ℝ) < lam := lam.2.1
  set ℓ := omegaCap d n with hℓ
  set L : ℝ := (3 : ℝ) ^ n with hL
  have hL3 : 3 ≤ L := by
    have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hn
    rwa [pow_one] at this
  have hL0 : 0 < L := by linarith
  set s : ℝ := √(√L) with hs
  have hsq : √L ^ 2 = L := Real.sq_sqrt hL0.le
  have hs2 : s ^ 2 = √L := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hs4 : s ^ 4 = L := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2, hsq]
  have hs0 : 0 < s := Real.sqrt_pos.2 (Real.sqrt_pos.2 hL0)
  have hs1 : 1 ≤ s := by
    by_contra h
    push Not at h
    have : s ^ 4 < 1 := pow_lt_one₀ hs0.le h (by norm_num)
    linarith
  set w : ℝ := (3 : ℝ) ^ ℓ with hw
  have hw1 : 1 ≤ w := one_le_pow₀ (by norm_num)
  have hw4 : w ^ (4 * d) ≤ L := by
    rw [hw, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by rw [mul_comm]; exact four_mul_omegaCap_le d n)
  have hwd : w ^ d ≤ s := by
    have h : (w ^ d) ^ 4 ≤ s ^ 4 := by
      rw [← pow_mul, hs4, show d * 4 = 4 * d by ring]
      exact hw4
    exact (pow_le_pow_iff_left₀ (by positivity) hs0.le (by norm_num)).1 h
  set r : ℝ := 1 / s with hr
  have hr0 : 0 ≤ r := by positivity
  have hsr : s * r = 1 := by rw [hr]; field_simp
  have hr1 : r ≤ 1 := by rw [hr, div_le_one hs0]; exact hs1
  have hLr : 1 / L = r ^ 4 := by rw [← hs4, hr, one_div_pow]
  have hsLr : 1 / √L = r ^ 2 := by rw [← hs2, hr, one_div_pow]
  have hr4 : r ^ 4 ≤ r := pow_le_of_le_one hr0 hr1 (by norm_num)
  set P : ℝ := ∑ i, |p' i| with hP
  set Q : ℝ := ∑ i, |q i| with hQ
  set Q2 : ℝ := ∑ i, q i ^ 2 with hQ2
  set A : ℝ := |∑ i, q i * p' i| with hA
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hQ20 : 0 ≤ Q2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hA0 : 0 ≤ A := abs_nonneg _
  set Ccap : ℝ := envCapConst d lam with hCcap
  have hCcap0 : 0 ≤ Ccap := envCapConst_nonneg d lam
  set Kμ : ℝ := d * d * coarseGradConstant d ^ 2 with hKμ
  have hKμ0 : 0 ≤ Kμ := by positivity
  set cc : ℝ := coarseningConst d with hcc
  set C3 : ℝ := 2 * cc ^ 2 * (48 * d * 3 ^ d * (lam : ℝ)⁻¹) *
    (4 * d * (lam : ℝ)⁻¹ + 4 * Kμ * ((lam : ℝ)⁻¹) ^ 2) with hC3
  have hC30 : 0 ≤ C3 := by positivity
  -- the first term
  have hT1 : A / L ≤ A * r := by
    rw [div_eq_mul_one_div, hLr]
    exact mul_le_mul_of_nonneg_left hr4 hA0
  -- the second term
  have hT2 : Q * P * envComparisonCap d lam ℓ * (1 / √L) ≤ Ccap * (Q * P) * r := by
    have h1 := envComparisonCap_le hd lam ℓ
    rw [← hw, ← hCcap] at h1
    have h2 : envComparisonCap d lam ℓ * (1 / √L) ≤ Ccap * r := by
      rw [hsLr]
      calc envComparisonCap d lam ℓ * r ^ 2 ≤ Ccap * w ^ d * r ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ Ccap * s * r ^ 2 := by gcongr
        _ = Ccap * r * (s * r) := by ring
        _ = Ccap * r := by rw [hsr, mul_one]
    calc Q * P * envComparisonCap d lam ℓ * (1 / √L)
        = Q * P * (envComparisonCap d lam ℓ * (1 / √L)) := by ring
      _ ≤ Q * P * (Ccap * r) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = Ccap * (Q * P) * r := by ring
  -- the third term
  have hKU := envCaccioppoliFactor_mul_le (d := d) (lam := lam) hn
  rw [← hL] at hKU
  have hKU' : envCaccioppoliFactor d lam n * (⟨n + 1, 0⟩ : TriadicCube d).latticeVolume ≤
      (48 * d * 3 ^ d * (lam : ℝ)⁻¹) / L ^ 2 := by
    refine hKU.trans (le_of_eq ?_)
    field_simp
  have hT3 := caccioppoli_term_le_of_coeffs (cc := cc) (P := P) (A := 4 * d * (lam : ℝ)⁻¹)
    (B := 4 * Kμ * ((lam : ℝ)⁻¹) ^ 2) hKU' hL0 hw1 hw4 hQ20 (by positivity) (by positivity)
    (by positivity)
  rw [← hC3] at hT3
  have hT3' : C3 * (P ^ 2 + Q2) * (1 / L) ≤ C3 * (P ^ 2 + Q2) * r := by
    rw [hLr]
    exact mul_le_mul_of_nonneg_left hr4 (by positivity)
  -- assembly
  unfold envOmegaConst
  rw [← hL, ← hP, ← hQ, ← hQ2, ← hA, ← hw, ← hKμ, ← hcc]
  have hRC : envOmegaRateConst d lam = 1 + Ccap + C3 := by
    rw [envOmegaRateConst, hC3, hCcap, hKμ, hcc]
  rw [hRC]
  have hfin := three_terms_le hA0 (mul_nonneg hQ0 hP0) (add_nonneg (sq_nonneg P) hQ20) hr0
    hCcap0 hC30
  have e : Q * P + A + P ^ 2 + Q2 = Q * P + A + (P ^ 2 + Q2) := by ring
  rw [e]
  linarith

/-- `τ_n ≤ ∑_{l ≤ n} 3^{l-n} τ_l`. -/
theorem envCubeTau_le_sum [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (n : ℕ) :
    envCubeTau h n ≤
      ∑ l ∈ Finset.range (n + 1), (1 / 3 : ℝ) ^ (n - l) * envCubeTau h l := by
  have hh := Finset.single_le_sum
    (f := fun l => (1 / 3 : ℝ) ^ (n - l) * envCubeTau h l)
    (fun l _ => mul_nonneg (by positivity) (envCubeTau_nonneg h l))
    (Finset.self_mem_range_succ n)
  simpa using hh

/-- The expectation of `1{P, □_m res} (-μ(□_m, q))` under the law of the environment is
`envCubeMuMean`. -/
theorem integral_neg_envCubeMu_indicator_eq_envCubeMuMean [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (m : ℕ) (q : Fin d → ℝ) :
    ∫ a, (if PartitionEvent (openEdges a) ∧
        PartitionResolved (openEdges a) (⟨m, 0⟩ : TriadicCube d) then
      -envCubeMu a ⟨m, 0⟩ q else 0) ∂(environmentLaw d lam P₀ h.carried) = envCubeMuMean h m q :=
  integral_neg_envCubeMu_indicator_eq_toReal h ⟨m, 0⟩ q

end Rigidity.Conductance
