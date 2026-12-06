import PercolationClusterHomogenization.Proofs.Conductance.OmegaRateEnv
import PercolationClusterHomogenization.Proofs.Conductance.OmegaBoundUnifEnv

/-!
# Geometric decay of `D_n` and `τ_n` with conductances, uniformly in the law

Lemma 5.10 of Armstrong and Dario with the constants chosen before the law `P₀` (carried by
`{0} ∪ [λ, 1]`, with `openProbability P₀ = prob` for a fixed `prob` above the critical probability):

* `exists_envCubeOmegaD_le_pow_unif`: `D_n ≤ K lⁿ` for `n ≥ N`;
* `exists_envCubeTau_le_pow_unif`: `τ_n ≤ K lⁿ` for `n ≥ N`.

The inputs are Step 1 (`exists_envCubeOmegaD_succ_le_unif`), the lower bound (5.43)
(`exists_neg_le_envCubeOmegaD_unif`), Lemma 5.9 (`exists_envH59_unif`), the uniform bounds of
`OmegaBoundUnifEnv` on `|D_N|` and on the early part of `τ`, and the deterministic iteration with
explicit constants `exists_le_mul_pow_of_omega_iteration_of_ge_unif`.
-/

open MeasureTheory Filter Topology LatticeProb LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External
open scoped ENNReal Classical Matrix

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **Geometric decay of `D_n`, uniformly** (Armstrong and Dario, proof of Lemma 5.10): `K`, `l` and
`N` are chosen before `P₀`. -/
theorem exists_envCubeOmegaD_le_pow_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ K l : ℝ, 0 < l ∧ l < 1 ∧ ∃ N : ℕ,
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ n, N ≤ n → envCubeOmegaD h n ≤ K * l ^ n := by
  obtain ⟨c, hc, C₁, hC₁, N₁, h1⟩ := exists_envCubeOmegaD_succ_le_unif (lam := lam) hd hpc
  obtain ⟨C₂, hC₂, N₂, h2⟩ := exists_neg_le_envCubeOmegaD_unif (lam := lam) hd hpc
  obtain ⟨C₉, σ₉, ρ₉, N₉, hC₉, hσ₉, hσ₉1, hρ₉, hρ₉1, h59⟩ :=
    exists_envH59_unif (lam := lam) hd hpc
  obtain ⟨M₀, hM₀, N₃, hM⟩ := abs_envCubeOmegaD_le_unif (lam := lam) hd hpc
  obtain ⟨T₀, hT⟩ := sum_geom_envCubeTau_le_unif (lam := lam) hd hpc hρ₉ hρ₉1.le
  set r := 1 / √(√(3 : ℝ)) with hrdef
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := one_div_sqrt_sqrt_three_lt_one
  have hρs : √ρ₉ < 1 := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt hρ₉ hρ₉1
  set σ := max (max σ₉ r) √ρ₉ with hσdef
  have hσ1 : σ < 1 := max_lt (max_lt hσ₉1 hr1) hρs
  have hσ0 : 0 ≤ σ := le_max_of_le_left (le_max_of_le_left hσ₉)
  have hσ₉σ : σ₉ ≤ σ := le_max_of_le_left (le_max_left _ _)
  have hrσ : r ≤ σ := le_max_of_le_left (le_max_right _ _)
  have hρσ : √ρ₉ ≤ σ := le_max_right _ _
  set μ := (1 + σ) / 2 with hμdef
  have hσμ : σ < μ := by rw [hμdef]; linarith
  have hμ1 : μ < 1 := by rw [hμdef]; linarith
  have hρμ : ρ₉ ≤ μ ^ 2 := by
    rw [← Real.sq_sqrt hρ₉]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hρσ.trans hσμ.le) 2
  set C := C₁ + C₂ + C₉ with hCdef
  have hC : 0 ≤ C := by positivity
  set N := max N₁ (max N₂ (max N₉ N₃)) with hNdef
  have hσn : ∀ n, 0 ≤ σ ^ n := fun n => pow_nonneg hσ0 n
  have hq : ∀ n, 1 / √(√((3 : ℝ) ^ n)) ≤ σ ^ n := fun n => by
    rw [one_div_sqrt_sqrt_three_pow]
    exact pow_le_pow_left₀ hr0 hrσ n
  have hhq : ∀ n, 1 / √((3 : ℝ) ^ n) ≤ σ ^ n := fun n =>
    (le_of_eq_of_le (by rw [sqrt_pow_eq_pow_sqrt (by norm_num)])
      (one_div_sqrt_three_pow_le n)).trans (hq n)
  have hT₀ : 0 ≤ max T₀ 0 := le_max_right _ _
  obtain ⟨K, l, hl0, hl1, hK⟩ := exists_le_mul_pow_of_omega_iteration_of_ge_unif N hc hC hM₀ hT₀
    hσ0 hσμ hμ1 hρ₉ hρμ
  refine ⟨K, l, hl0, hl1, N, fun P₀ h hp n hn => ?_⟩
  subst hp
  have h1 := h1 P₀ h rfl
  have h2 := h2 P₀ h rfl
  have h59 := h59 P₀ h rfl
  have h1' : ∀ n, N ≤ n → envCubeOmegaD h (n + 1) ≤
      envCubeOmegaD h n - c * envCubeTau h n + C * σ ^ n := fun n hn => by
    have hh := h1 n (le_trans (le_max_left _ _) hn)
    have := mul_le_mul_of_nonneg_left (hq n) hC₁
    have : C₁ * σ ^ n ≤ C * σ ^ n := by
      rw [hCdef]
      nlinarith [hσn n]
    linarith
  have h2' : ∀ n, N ≤ n → -(C * σ ^ n) ≤ envCubeOmegaD h n := fun n hn => by
    have hh := h2 n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
    have := mul_le_mul_of_nonneg_left (hhq n) hC₂
    have : C₂ * σ ^ n ≤ C * σ ^ n := by
      rw [hCdef]
      nlinarith [hσn n]
    linarith
  have h3' : ∀ n, N ≤ n → envCubeOmegaD h n ≤ C * σ ^ n +
      C * ∑ l ∈ Finset.range (n + 1), ρ₉ ^ (n - l) * envCubeTau h l := fun n hn => by
    have hh := h59 n (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_max_right _ _))) hn)
    have hS : 0 ≤ ∑ l ∈ Finset.range (n + 1), ρ₉ ^ (n - l) * envCubeTau h l :=
      Finset.sum_nonneg fun l _ => mul_nonneg (pow_nonneg hρ₉ _) (envCubeTau_nonneg h l)
    have a1 : σ₉ ^ n ≤ σ ^ n := pow_le_pow_left₀ hσ₉ hσ₉σ n
    have a2 : C₉ * σ₉ ^ n ≤ C * σ ^ n := by
      have := mul_le_mul_of_nonneg_left a1 hC₉
      rw [hCdef]
      nlinarith [hσn n]
    have a3 : C₉ * ∑ l ∈ Finset.range (n + 1), ρ₉ ^ (n - l) * envCubeTau h l ≤
        C * ∑ l ∈ Finset.range (n + 1), ρ₉ ^ (n - l) * envCubeTau h l :=
      mul_le_mul_of_nonneg_right (by rw [hCdef]; linarith) hS
    linarith
  have hN3 : N₃ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  exact hK (envCubeOmegaD h) (envCubeTau h) c C le_rfl hC le_rfl (envCubeTau_nonneg h) h1' h2' h3'
    ((hM P₀ h rfl N hN3)) ((hT P₀ h rfl N).trans (le_max_left _ _)) n hn

/-- **Geometric decay of `τ_n`, uniformly** (Armstrong and Dario, proof of Lemma 5.10): `K`, `l` and
`N` are chosen before `P₀`. -/
theorem exists_envCubeTau_le_pow_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ K l : ℝ, 0 < l ∧ l < 1 ∧ ∃ N : ℕ,
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ n, N ≤ n → envCubeTau h n ≤ K * l ^ n := by
  obtain ⟨K₁, l₁, hl₁0, hl₁1, N₁, hD⟩ := exists_envCubeOmegaD_le_pow_unif (lam := lam) hd hpc
  obtain ⟨c, hc, C₁, hC₁, N₂, h1⟩ := exists_envCubeOmegaD_succ_le_unif (lam := lam) hd hpc
  obtain ⟨C₂, hC₂, N₃, h2⟩ := exists_neg_le_envCubeOmegaD_unif (lam := lam) hd hpc
  set r := 1 / √(√(3 : ℝ)) with hrdef
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := one_div_sqrt_sqrt_three_lt_one
  set σ := max l₁ r with hσdef
  have hσ1 : σ < 1 := max_lt hl₁1 hr1
  have hσ0 : 0 < σ := lt_of_lt_of_le hl₁0 (le_max_left _ _)
  have hlσ : l₁ ≤ σ := le_max_left _ _
  have hrσ : r ≤ σ := le_max_right _ _
  have hq : ∀ n, 1 / √(√((3 : ℝ) ^ n)) ≤ σ ^ n := fun n => by
    rw [one_div_sqrt_sqrt_three_pow]
    exact pow_le_pow_left₀ hr0 hrσ n
  have hhq : ∀ n, 1 / √((3 : ℝ) ^ n) ≤ σ ^ n := fun n =>
    (le_of_eq_of_le (by rw [sqrt_pow_eq_pow_sqrt (by norm_num)])
      (one_div_sqrt_three_pow_le n)).trans (hq n)
  refine ⟨(max K₁ 0 + C₂ + C₁) / c, σ, hσ0, hσ1, max N₁ (max N₂ N₃),
    fun P₀ h hp n hn => ?_⟩
  subst hp
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn3 : N₃ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have a1 := h1 P₀ h rfl n hn2
  have a2 := hD P₀ h rfl n hn1
  have a3 := h2 P₀ h rfl (n + 1) (by omega)
  have hσn : 0 ≤ σ ^ n := pow_nonneg hσ0.le n
  have b1 : K₁ * l₁ ^ n ≤ max K₁ 0 * σ ^ n := by
    have : l₁ ^ n ≤ σ ^ n := pow_le_pow_left₀ hl₁0.le hlσ n
    have hl : 0 ≤ l₁ ^ n := pow_nonneg hl₁0.le n
    calc K₁ * l₁ ^ n ≤ max K₁ 0 * l₁ ^ n := mul_le_mul_of_nonneg_right (le_max_left _ _) hl
      _ ≤ max K₁ 0 * σ ^ n := mul_le_mul_of_nonneg_left this (le_max_right _ _)
  have b2 : C₂ * (1 / √((3 : ℝ) ^ (n + 1))) ≤ C₂ * σ ^ n := by
    refine mul_le_mul_of_nonneg_left ((hhq (n + 1)).trans ?_) hC₂
    exact pow_le_pow_of_le_one hσ0.le hσ1.le (Nat.le_succ n)
  have b3 : C₁ * (1 / √(√((3 : ℝ) ^ n))) ≤ C₁ * σ ^ n := mul_le_mul_of_nonneg_left (hq n) hC₁
  have key : c * envCubeTau h n ≤ (max K₁ 0 + C₂ + C₁) * σ ^ n := by
    have : (max K₁ 0 + C₂ + C₁) * σ ^ n = max K₁ 0 * σ ^ n + C₂ * σ ^ n + C₁ * σ ^ n := by
      ring
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith

end Rigidity.Conductance
