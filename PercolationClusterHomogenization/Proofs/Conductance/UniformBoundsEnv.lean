import PercolationClusterHomogenization.Proofs.Conductance.UniformNuLowerEnv
import PercolationClusterHomogenization.Proofs.Conductance.UniformMomentsEnv
import PercolationClusterHomogenization.Proofs.Conductance.UniformMonotoneEnv
import PercolationClusterHomogenization.Proofs.Conductance.FiniteVolumeMatrix
import PercolationClusterHomogenization.Proofs.Cluster.GeneralOmegaRate

/-!
# Uniform bounds on `∑ τ_k` and on `ā_{□_0}⁻¹` with conductances

The constants are chosen from `d`, `λ`, a fixed `prob : unitInterval` with
`criticalProbability d < prob` and `2 ≤ d`, before the law `P₀` (carried by `{0} ∪ [λ, 1]`, with
`openProbability P₀ = prob`) is given.

* `exists_neg_le_envCubeMuIncrement_unif`, `exists_neg_le_envCubeNuIncrement_unif`: the almost
  monotonicity of `E[-μ]` and `E[ν]`.
* `envCubeTau_sum_le_unif`: `∑_{k<K} τ_k ≤ T₀` for every `K`. The explicit bound of
  `summable_envCubeTau` (`sum_range_envCubeTau_le`) is uniform once the constants above, the bounds
  on `E[-μ(□_0, e_i)]` and `E[ν(□_0, σ⁻¹ e_i)]` and `σ ≥ σ_lo` (`envCubeAhom_bounds_unif`) are.
* `abs_envCubeAhomInvFinite_zero_le_unif`: the entries of `ā_{□_0}⁻¹` are at most `A₀`.
-/

open MeasureTheory Filter Topology LatticeProb LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External
open scoped Classical ENNReal Matrix

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **Uniform increments of `E[-μ]`** (display (4.48)), constants before `P₀`. -/
theorem exists_neg_le_envCubeMuIncrement_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ (k : ℕ) (q : Fin d → ℝ),
      -(C * ((∑ i, |q i|) ^ 2 *
        (1 / √(√((3 : ℝ) ^ k)) + Real.exp (-c * (3 : ℝ) ^ k)))) ≤ envCubeMuIncrement h k q := by
  obtain ⟨C, hC, c, hc, hmono⟩ := exists_lintegral_neg_envCubeMu_le_of_scale_le_unif hd hpc
  obtain ⟨C₀, -, hup⟩ := exists_lintegral_neg_envCubeMu_le_unif hd hpc
  refine ⟨C.toReal, ENNReal.toReal_nonneg, c, hc, fun P₀ h hp k q => ?_⟩
  subst hp
  have hmono := hmono P₀ h rfl
  have hup := hup P₀ h rfl
  have hfin : ∫⁻ a, (if PartitionEvent (openEdges a) ∧
      PartitionResolved (openEdges a) (⟨k, 0⟩ : TriadicCube d) then
        ENNReal.ofReal (-envCubeMu a ⟨k, 0⟩ q) else 0) ∂(environmentLaw d lam P₀ h.carried) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hup _ q)
  have h1 := hmono ⟨k + 1, 0⟩ ⟨k, 0⟩ (Nat.le_succ k) q
  have h' := ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨hfin, ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top⟩) h1
  rw [ENNReal.toReal_add hfin (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h'
  unfold envCubeMuIncrement envCubeMuMean
  linarith

/-- **Uniform increments of `E[ν]`**, constants before `P₀`. -/
theorem exists_neg_le_envCubeNuIncrement_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ (k : ℕ) (ξ : Fin d → ℝ),
      -(C * (∑ i, |ξ i|) ^ 2 / √3 ^ k) ≤ envCubeNuIncrement h k ξ := by
  obtain ⟨C, hC, h1⟩ := exists_integral_envCubeNu_le_of_scale_le_unif hd hpc
  refine ⟨C, hC, fun P₀ h hp k ξ => ?_⟩
  subst hp
  have h1 := h1 P₀ h rfl
  have h2 := h1 ⟨k + 1, 0⟩ ⟨k, 0⟩ ξ (Nat.le_succ k)
  unfold envCubeNuIncrement envCubeNuMean
  linarith

/-- **Uniform bound on `E[ν]`**: `E[ν(□_m, ξ)] ≤ d |ξ|₁²`. -/
theorem envCubeNuMean_le [NeZero d] {P₀ : ProbabilityMeasure ℝ} (h : SourceAssumptions d lam P₀)
    (m : ℕ) (ξ : Fin d → ℝ) : envCubeNuMean h m ξ ≤ d * (∑ i, |ξ i|) ^ 2 := by
  haveI := isProbabilityMeasure_environmentLaw (d := d) h.carried
  unfold envCubeNuMean
  calc _ ≤ ∫ _a, (d : ℝ) * (∑ i, |ξ i|) ^ 2 ∂(environmentLaw d lam P₀ h.carried) :=
        integral_mono (integrable_envCubeNu h.carried ⟨m, 0⟩ ξ) (integrable_const _)
          fun a => envCubeNu_le a _ ξ
    _ = _ := by simp

/-- **Uniform bound on `E[-μ]`**: `E[-μ(□_m, q)] ≤ C |q|₁²` with `C` chosen before `P₀`. -/
theorem exists_envCubeMuMean_le_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ (m : ℕ) (q : Fin d → ℝ),
      0 ≤ envCubeMuMean h m q ∧ envCubeMuMean h m q ≤ C * (∑ i, |q i|) ^ 2 := by
  obtain ⟨C, hC, hup⟩ := exists_lintegral_neg_envCubeMu_le_unif hd hpc
  refine ⟨C, hC, fun P₀ h hp m q => ⟨ENNReal.toReal_nonneg, ?_⟩⟩
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hup P₀ h hp ⟨m, 0⟩ q)

/-- **Uniform bound on the entries of `ā_{□_0}⁻¹`.** -/
theorem abs_envCubeAhomInvFinite_zero_le_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ A₀ : ℝ, ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ i j : Fin d, |envCubeAhomInvFinite h 0 i j| ≤ A₀ := by
  obtain ⟨C, hC, hmean⟩ := exists_envCubeMuMean_le_unif hd hpc
  refine ⟨6 * C, fun P₀ h hp i j => ?_⟩
  have hs : ∀ k : Fin d, ∑ l : Fin d, |(Pi.single k 1 : Fin d → ℝ) l| = 1 := sum_abs_single_eq
  have hs2 : (∑ l : Fin d, |(Pi.single i 1 + Pi.single j 1 : Fin d → ℝ) l|) ≤ 2 := by
    calc _ ≤ ∑ l : Fin d, (|(Pi.single i 1 : Fin d → ℝ) l| + |(Pi.single j 1 : Fin d → ℝ) l|) :=
          Finset.sum_le_sum fun l _ => abs_add_le _ _
      _ = 2 := by rw [Finset.sum_add_distrib, hs, hs]; norm_num
  have h0 : 0 ≤ ∑ l : Fin d, |(Pi.single i 1 + Pi.single j 1 : Fin d → ℝ) l| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsq : (∑ l : Fin d, |(Pi.single i 1 + Pi.single j 1 : Fin d → ℝ) l|) ^ 2 ≤ 4 := by
    nlinarith
  obtain ⟨a1, a2⟩ := hmean P₀ h hp 0 (Pi.single i 1 + Pi.single j 1)
  obtain ⟨b1, b2⟩ := hmean P₀ h hp 0 (Pi.single i 1)
  obtain ⟨c1, c2⟩ := hmean P₀ h hp 0 (Pi.single j 1)
  rw [hs] at b2
  rw [hs] at c2
  have a3 := mul_le_mul_of_nonneg_left hsq hC
  simp only [envCubeAhomInvFinite, slopePolar]
  rw [abs_le]
  constructor <;> nlinarith

/-- **The partial sums of `τ_k`**, explicitly: the bound used to prove `summable_envCubeTau`,
in terms of the constants of the almost monotonicity of `E[-μ]` and `E[ν]`. -/
theorem sum_range_envCubeTau_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) {C₀ c₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hc₀ : 0 < c₀)
    (hC₁ : 0 ≤ C₁)
    (hlowμ : ∀ (k : ℕ) (q : Fin d → ℝ), -(C₀ * ((∑ i, |q i|) ^ 2 *
      (1 / √(√((3 : ℝ) ^ k)) + Real.exp (-c₀ * (3 : ℝ) ^ k)))) ≤ envCubeMuIncrement h k q)
    (hlowν : ∀ (k : ℕ) (ξ : Fin d → ℝ), -(C₁ * (∑ i, |ξ i|) ^ 2 / √3 ^ k) ≤
      envCubeNuIncrement h k ξ) (K : ℕ) :
    ∑ k ∈ Finset.range K, envCubeTau h k ≤ ∑ i : Fin d,
      (envCubeMuMean h 0 (Pi.single i 1) +
        C₀ * (∑ j, |(Pi.single i 1 : Fin d → ℝ) j|) ^ 2 *
          ((1 + 1 / c₀) * (1 / (1 - 1 / √(√(3 : ℝ))))) +
        (envCubeNuMean h 0 ((envCubeAhom h)⁻¹ *ᵥ Pi.single i 1) +
          C₁ * (∑ j, |((envCubeAhom h)⁻¹ *ᵥ Pi.single i 1) j|) ^ 2 *
            (1 / (1 - 1 / √(√(3 : ℝ)))))) := by
  have hr1 : 1 / √(√(3 : ℝ)) < 1 := one_div_sqrt_sqrt_three_lt_one
  have hr0 : 0 < 1 - 1 / √(√(3 : ℝ)) := by linarith
  set G := 1 / (1 - 1 / √(√(3 : ℝ))) with hG
  have hG0 : 0 ≤ G := by positivity
  set f : Fin d → Fin d → ℝ := fun i => (envCubeAhom h)⁻¹ *ᵥ Pi.single i 1 with hf
  set Aμ : Fin d → ℝ := fun i => (∑ j, |(Pi.single i 1 : Fin d → ℝ) j|) ^ 2 with hAμ
  set Aν : Fin d → ℝ := fun i => (∑ j, |f i j|) ^ 2 with hAν
  suffices H : ∑ k ∈ Finset.range K, envCubeTau h k ≤ ∑ i : Fin d,
      (envCubeMuMean h 0 (Pi.single i 1) + C₀ * Aμ i * ((1 + 1 / c₀) * G) +
        (envCubeNuMean h 0 (f i) + C₁ * Aν i * G)) from H
  have hterm : ∀ k, envCubeTau h k ≤ ∑ i,
      ((envCubeMuIncrement h k (Pi.single i 1) +
          C₀ * (Aμ i * (1 / √(√((3 : ℝ) ^ k)) + Real.exp (-c₀ * (3 : ℝ) ^ k)))) +
        (envCubeNuIncrement h k (f i) + C₁ * Aν i * (1 / √3 ^ k))) := by
    intro k
    unfold envCubeTau envCubeMuTau envCubeNuTau
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => add_le_add ?_ ?_
    · have hh := hlowμ k (Pi.single i 1)
      have h0 : 0 ≤ C₀ * (Aμ i * (1 / √(√((3 : ℝ) ^ k)) + Real.exp (-c₀ * (3 : ℝ) ^ k))) := by
        simp only [hAμ]
        positivity
      have e : C₀ * ((∑ j, |(Pi.single i 1 : Fin d → ℝ) j|) ^ 2 *
          (1 / √(√((3 : ℝ) ^ k)) + Real.exp (-c₀ * (3 : ℝ) ^ k))) =
          C₀ * (Aμ i * (1 / √(√((3 : ℝ) ^ k)) + Real.exp (-c₀ * (3 : ℝ) ^ k))) := rfl
      rw [e] at hh
      exact max_le (by linarith) (by linarith)
    · have hh := hlowν k (f i)
      have h0 : 0 ≤ C₁ * Aν i * (1 / √3 ^ k) := by
        simp only [hAν]
        positivity
      have e : C₁ * (∑ j, |f i j|) ^ 2 / √3 ^ k = C₁ * Aν i * (1 / √3 ^ k) := by
        simp only [hAν]
        ring
      rw [e] at hh
      exact max_le (by linarith) (by linarith)
  refine (Finset.sum_le_sum fun k _ => hterm k).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hμsum : ∑ k ∈ Finset.range K, envCubeMuIncrement h k (Pi.single i 1) ≤
      envCubeMuMean h 0 (Pi.single i 1) := by
    rw [Finset.range_eq_Ico, ← envCubeMuMean_sub_eq_sum h (Nat.zero_le K)]
    have : 0 ≤ envCubeMuMean h K (Pi.single i 1) := ENNReal.toReal_nonneg
    linarith
  have hνsum : ∑ k ∈ Finset.range K, envCubeNuIncrement h k (f i) ≤ envCubeNuMean h 0 (f i) := by
    rw [Finset.range_eq_Ico, ← envCubeNuMean_sub_eq_sum h (Nat.zero_le K)]
    have : 0 ≤ envCubeNuMean h K (f i) := integral_nonneg fun a => envCubeNu_nonneg a _ _
    linarith
  have hAμ0 : 0 ≤ Aμ i := by simp only [hAμ]; positivity
  have hAν0 : 0 ≤ Aν i := by simp only [hAν]; positivity
  have hg := sum_range_one_div_sqrt_sqrt_three_pow_le K
  have hb1 : ∑ k ∈ Finset.range K,
      C₀ * (Aμ i * (1 / √(√((3 : ℝ) ^ k)) + Real.exp (-c₀ * (3 : ℝ) ^ k))) ≤
      C₀ * Aμ i * ((1 + 1 / c₀) * G) := by
    have hk : ∀ k ∈ Finset.range K,
        C₀ * (Aμ i * (1 / √(√((3 : ℝ) ^ k)) + Real.exp (-c₀ * (3 : ℝ) ^ k))) ≤
        C₀ * Aμ i * (1 + 1 / c₀) * (1 / √(√((3 : ℝ) ^ k))) := by
      intro k _
      have h2 := exp_neg_mul_three_pow_le hc₀ k
      have h3 : Aμ i * (1 / √(√((3 : ℝ) ^ k)) + Real.exp (-c₀ * (3 : ℝ) ^ k)) ≤
          Aμ i * ((1 + 1 / c₀) * (1 / √(√((3 : ℝ) ^ k)))) :=
        mul_le_mul_of_nonneg_left (by linarith) hAμ0
      calc _ ≤ C₀ * (Aμ i * ((1 + 1 / c₀) * (1 / √(√((3 : ℝ) ^ k))))) :=
            mul_le_mul_of_nonneg_left h3 hC₀
        _ = _ := by ring
    refine (Finset.sum_le_sum hk).trans ?_
    rw [← Finset.mul_sum]
    have := mul_le_mul_of_nonneg_left hg (by positivity : (0 : ℝ) ≤ C₀ * Aμ i * (1 + 1 / c₀))
    linarith
  have hb2 : ∑ k ∈ Finset.range K, C₁ * Aν i * (1 / √3 ^ k) ≤ C₁ * Aν i * G := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun k _ =>
      one_div_sqrt_three_pow_le k).trans hg) (by positivity)
  linarith

/-- **Uniform bound on the partial sums of `τ_k`** (the uniform form of `summable_envCubeTau`):
`∑_{k < K} τ_k ≤ T₀` for every `K`, with `T₀` chosen before `P₀`. -/
theorem envCubeTau_sum_le_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ T₀ : ℝ, ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ K : ℕ, ∑ k ∈ Finset.range K, envCubeTau h k ≤ T₀ := by
  obtain ⟨σlo, σhi, hσlo, hσ⟩ := envCubeAhom_bounds_unif hd hpc
  obtain ⟨C₀, hC₀, c₀, hc₀, hlowμ⟩ := exists_neg_le_envCubeMuIncrement_unif hd hpc
  obtain ⟨C₁, hC₁, hlowν⟩ := exists_neg_le_envCubeNuIncrement_unif hd hpc
  obtain ⟨Cm, hCm, hmean⟩ := exists_envCubeMuMean_le_unif hd hpc
  have hr1 : 1 / √(√(3 : ℝ)) < 1 := one_div_sqrt_sqrt_three_lt_one
  have hr0 : 0 < 1 - 1 / √(√(3 : ℝ)) := by linarith
  set G := 1 / (1 - 1 / √(√(3 : ℝ))) with hG
  have hG0 : 0 ≤ G := by positivity
  set s : ℝ := σlo⁻¹ with hs
  have hs0 : 0 ≤ s := by positivity
  refine ⟨d * (Cm + C₀ * ((1 + 1 / c₀) * G) + (d * s ^ 2 + C₁ * s ^ 2 * G)), fun P₀ h hp K => ?_⟩
  obtain ⟨σ, hσ0, hσeq⟩ := exists_envCubeAhom_eq_smul_one h
  obtain ⟨hσ1, -⟩ := hσ P₀ h hp σ hσeq
  have hinv : (envCubeAhom h)⁻¹ = σ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hσeq, smul_mul_smul_comm, mul_one, mul_inv_cancel₀ hσ0.ne', one_smul]
  have hσs : σ⁻¹ ≤ s := inv_anti₀ hσlo hσ1
  have hf : ∀ i : Fin d, ∑ j, |((envCubeAhom h)⁻¹ *ᵥ (Pi.single i 1 : Fin d → ℝ)) j| = σ⁻¹ := by
    intro i
    rw [hinv, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hσ0)]
    rw [← Finset.mul_sum, sum_abs_single_eq, mul_one]
  refine (sum_range_envCubeTau_le h hC₀ hc₀ hC₁ (hlowμ P₀ h hp) (hlowν P₀ h hp) K).trans ?_
  rw [← hG]
  refine (Finset.sum_le_sum (g := fun _ : Fin d => Cm + C₀ * ((1 + 1 / c₀) * G) +
    (d * s ^ 2 + C₁ * s ^ 2 * G)) fun i _ => ?_).trans (le_of_eq (by simp; ring))
  have hs1 : ∑ j : Fin d, |(Pi.single i 1 : Fin d → ℝ) j| = 1 := sum_abs_single_eq i
  have m1 := (hmean P₀ h hp 0 (Pi.single i 1)).2
  have n1 := envCubeNuMean_le h 0 ((envCubeAhom h)⁻¹ *ᵥ (Pi.single i 1 : Fin d → ℝ))
  rw [hs1] at m1 ⊢
  rw [hf] at n1 ⊢
  have hσ2 : (σ⁻¹) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (inv_pos.2 hσ0).le hσs 2
  have t1 := mul_le_mul_of_nonneg_left hσ2 hC₁
  have t2 := mul_le_mul_of_nonneg_right t1 hG0
  have t3 : (d : ℝ) * σ⁻¹ ^ 2 ≤ d * s ^ 2 := mul_le_mul_of_nonneg_left hσ2 (by positivity)
  linarith

end Rigidity.Conductance
