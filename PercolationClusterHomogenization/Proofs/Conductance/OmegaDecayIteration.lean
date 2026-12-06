import PercolationClusterHomogenization.Proofs.Conductance.OmegaStepOne
import PercolationClusterHomogenization.Proofs.Conductance.UniformMatrixEnv
import PercolationClusterHomogenization.Proofs.Conductance.OmegaBoundUnifEnv
import PercolationClusterHomogenization.Proofs.Cluster.GeneralOmegaDecayIteration

/-!
# Geometric decay of `D_n` from the decay of `ω`, with conductances

The weighted analogue of `Proofs/Cluster/GeneralOmegaDecayIteration.lean`. By the duality inequality
in expectation (`exists_sum_mul_le_envCubeMuMean_add_envCubeNuMean`),
`eᵢ · ā_{□_n} eᵢ ≤ E[-μ(□_n, ā_{□_n} eᵢ)] + E[ν(□_n, eᵢ)] + C 3^{-n/2}`, so that
`D_n ≥ -C 3^{-n/2}` from some scale on (`exists_neg_le_envCubeOmegaD`, the lower bound of display
(5.43) of Armstrong and Dario). The error term `3^d |q|₁ |ξ|₁² / 2` of the unit duality inequality
is `2 d λ⁻¹ |q|₁ |ξ|₁²` with conductances, so the constant `K₀` of the proof contains `2 d λ⁻¹ R`
in place of `3^d R / 2`; the constant `C` is existentially quantified.

Lemma 5.9 of Armstrong and Dario bounds `D_n` by a geometric error plus the weighted past of `τ`:
`D_n ≤ C (σⁿ + ∑_{l ≤ n} ρ^{n-l} τ_l)`. Combined with the decrease of display (5.45)
(`exists_envCubeOmegaD_succ_le`) and the lower bound (5.43), the iteration for real sequences
`exists_le_mul_pow_of_omega_iteration_of_ge` gives `D_n ≤ K λⁿ` and `τ_n ≤ K λⁿ` with `λ < 1`
(`exists_envCubeOmegaD_le_pow_of_decay`, `exists_envCubeTau_le_pow_of_decay`; Steps 2 and 3 of the
proof of Lemma 5.10), with the bound of Lemma 5.9 as a hypothesis `h59`, stated exactly as in the
unit file with `envCubeOmegaD h` and `envCubeTau h`.
-/

open MeasureTheory Filter Topology LatticeProb LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External
open scoped ENNReal Classical Matrix

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **The lower bound of display (5.43), uniformly**: `C` and `N` are chosen before `P₀`. -/
theorem exists_neg_le_envCubeOmegaD_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ,
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ n, N ≤ n →
      -(C * (1 / √((3 : ℝ) ^ n))) ≤ envCubeOmegaD h n := by
  obtain ⟨c₀, C₀, hc₀, -, N₁, hN₁⟩ := exists_envCubeAhomInvFinite_bounds_unif hd hpc
  obtain ⟨N₂, hN₂⟩ := exists_envCubeAhomInvFinite_mul_envCubeAhomFinite_unif hd hpc
  obtain ⟨C, c, hC, hc, hdual⟩ := exists_sum_mul_le_envCubeMuMean_add_envCubeNuMean_unif hd hpc
  have hlam : 0 < (lam : ℝ) := lam.2.1
  set R := √(d * (1 / (4 * c₀ ^ 2))) with hR
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  set K₀ := R * C + 2 * d * 3 ^ d * R * C + R + 2 * d * (lam : ℝ)⁻¹ * R with hK₀
  set K := K₀ + R * C * (1 / c) with hK
  have hK₀0 : 0 ≤ K₀ := by positivity
  have hK0 : 0 ≤ K := by positivity
  refine ⟨d * K, by positivity, max N₁ N₂, fun P₀ h hp n hn => ?_⟩
  subst hp
  have hN₁ := hN₁ P₀ h rfl
  have hN₂ := hN₂ P₀ h rfl
  have hdual := hdual P₀ h rfl
  obtain ⟨hinv, -⟩ := hN₂ n (le_of_max_le_right hn)
  have hb := hN₁ n (le_of_max_le_left hn)
  set s := 1 / √((3 : ℝ) ^ n) with hs
  have hs0 : 0 ≤ s := by positivity
  have hterm : ∀ i : Fin d, -(K * s) ≤ envCubeNuMean h n (Pi.single i 1) +
      envCubeMuMean h n (envCubeAhomFinite h n *ᵥ Pi.single i 1) -
      (envCubeAhomFinite h n *ᵥ Pi.single i 1) i := by
    intro i
    set x := envCubeAhomFinite h n *ᵥ Pi.single i 1 with hx
    have hsq : ∑ j, x j ^ 2 ≤ 1 / (4 * c₀ ^ 2) :=
      sum_sq_mulVec_single_le_of_le hc₀ (fun q => (hb q).1) hinv i
    have hx1 : ∑ j, |x j| ≤ R := by
      refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
      have h1 := sq_sum_abs_le_card_mul x
      have h2 := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℝ) d)
      linarith
    have hxi : |x i| ≤ R :=
      (Finset.single_le_sum (f := fun j => |x j|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ i)).trans hx1
    have hξ1 : ∑ j, |(Pi.single i 1 : Fin d → ℝ) j| = 1 := by
      rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
      simp
    have hsum : ∑ j, x j * (Pi.single i 1 : Fin d → ℝ) j = x i := by
      rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
      simp
    have hh := hdual x (Pi.single i 1) n
    rw [hsum, hξ1] at hh
    simp only [mul_one, one_pow] at hh
    have hA : (∑ j, |x j|) * C + 2 * d * 3 ^ d * (∑ j, |x j|) * C + |x i| +
        2 * d * (lam : ℝ)⁻¹ * (∑ j, |x j|) ≤ K₀ := by
      rw [hK₀]
      gcongr
    have hB : ((∑ j, |x j|) * C + 2 * d * 3 ^ d * (∑ j, |x j|) * C + |x i| +
        2 * d * (lam : ℝ)⁻¹ * (∑ j, |x j|)) / √((3 : ℝ) ^ n) ≤ K₀ * s := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_right hA hs0
    have he := exp_neg_mul_three_pow_le_one_div_sqrt hc n
    have hE : |x i| * C * Real.exp (-c * (3 : ℝ) ^ n) ≤ R * C * (1 / c * s) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hxi hC) he (Real.exp_pos _).le (by positivity)
    have hKs : K * s = K₀ * s + R * C * (1 / c * s) := by
      rw [hK]
      ring
    linarith
  unfold envCubeOmegaD
  have hsumK : -(d * K * s) = ∑ _i : Fin d, -(K * s) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hsumK]
  exact Finset.sum_le_sum fun i _ => hterm i

/-- **The lower bound of display (5.43)** (Armstrong and Dario, proof of Lemma 5.10, with
conductances): from some scale on, `D_n ≥ -C 3^{-n/2}`. -/
theorem exists_neg_le_envCubeOmegaD [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ n, N ≤ n →
      -(C * (1 / √((3 : ℝ) ^ n))) ≤ envCubeOmegaD h n := by
  obtain ⟨C, hC, N, H⟩ :=
    exists_neg_le_envCubeOmegaD_unif (lam := lam) h.two_le h.supercritical
  exact ⟨C, hC, N, H P₀ h rfl⟩

/-- **Geometric decay of `D_n` from the bound of Lemma 5.9, uniformly in the law** (Armstrong and
Dario, Steps 2 and 3 of the proof of Lemma 5.10): the constants `K`, `l` and the scale `N` depend
on `C₉, σ₉, ρ₉, N₉` and `prob`, not on the law. -/
theorem exists_envCubeOmegaD_le_pow_of_decay_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ))
    {C₉ σ₉ ρ₉ : ℝ} {N₉ : ℕ} (hC₉ : 0 ≤ C₉)
    (hσ₉ : 0 ≤ σ₉) (hσ₉1 : σ₉ < 1) (hρ₉ : 0 ≤ ρ₉) (hρ₉1 : ρ₉ < 1) :
    ∃ K l : ℝ, 0 < l ∧ l < 1 ∧ ∃ N : ℕ,
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → (∀ n, N₉ ≤ n → envCubeOmegaD h n ≤
        C₉ * σ₉ ^ n + C₉ * ∑ l ∈ Finset.range (n + 1), ρ₉ ^ (n - l) * envCubeTau h l) →
      ∀ n, N ≤ n → envCubeOmegaD h n ≤ K * l ^ n := by
  obtain ⟨c, hc, C₁, hC₁, N₁, h1⟩ := exists_envCubeOmegaD_succ_le_unif hd hpc
  obtain ⟨C₂, hC₂, N₂, h2⟩ := exists_neg_le_envCubeOmegaD_unif hd hpc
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
  have hT00 : 0 ≤ max T₀ 0 := le_max_right _ _
  obtain ⟨K, l, hl0, hl1, hK⟩ := exists_le_mul_pow_of_omega_iteration_of_ge_unif N hc hC hM₀
    hT00 hσ0 hσμ hμ1 hρ₉ hρμ
  refine ⟨K, l, hl0, hl1, N, fun P₀ h hp h59 => ?_⟩
  have h1' : ∀ n, N ≤ n → envCubeOmegaD h (n + 1) ≤
      envCubeOmegaD h n - c * envCubeTau h n + C * σ ^ n := fun n hn => by
    have hh := h1 P₀ h hp n (le_trans (le_max_left _ _) hn)
    have := mul_le_mul_of_nonneg_left (hq n) hC₁
    have : C₁ * σ ^ n ≤ C * σ ^ n := by
      rw [hCdef]
      nlinarith [hσn n]
    linarith
  have h2' : ∀ n, N ≤ n → -(C * σ ^ n) ≤ envCubeOmegaD h n := fun n hn => by
    have hh := h2 P₀ h hp n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
    have := mul_le_mul_of_nonneg_left (hhq n) hC₂
    have : C₂ * σ ^ n ≤ C * σ ^ n := by
      rw [hCdef]
      nlinarith [hσn n]
    linarith
  have h3' : ∀ n, N ≤ n → envCubeOmegaD h n ≤ C * σ ^ n +
      C * ∑ l ∈ Finset.range (n + 1), ρ₉ ^ (n - l) * envCubeTau h l := fun n hn => by
    have hh := h59 n ((le_max_left N₉ N₃).trans ((le_max_right N₂ _).trans
      ((le_max_right N₁ _).trans hn)))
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
  have hN3 : N₃ ≤ N := (le_max_right N₉ N₃).trans ((le_max_right N₂ _).trans (le_max_right N₁ _))
  exact hK (envCubeOmegaD h) (envCubeTau h) c C le_rfl hC le_rfl (envCubeTau_nonneg h) h1' h2' h3'
    ((hM P₀ h hp N hN3)) ((hT P₀ h hp N).trans (le_max_left _ _))

/-- **Geometric decay of `D_n` from the bound of Lemma 5.9** (Armstrong and Dario, Steps 2 and 3
of the proof of Lemma 5.10). -/
theorem exists_envCubeOmegaD_le_pow_of_decay [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) {C₉ σ₉ ρ₉ : ℝ} {N₉ : ℕ} (hC₉ : 0 ≤ C₉)
    (hσ₉ : 0 ≤ σ₉) (hσ₉1 : σ₉ < 1) (hρ₉ : 0 ≤ ρ₉) (hρ₉1 : ρ₉ < 1)
    (h59 : ∀ n, N₉ ≤ n → envCubeOmegaD h n ≤
      C₉ * σ₉ ^ n + C₉ * ∑ l ∈ Finset.range (n + 1), ρ₉ ^ (n - l) * envCubeTau h l) :
    ∃ K l : ℝ, 0 < l ∧ l < 1 ∧ ∃ N : ℕ, ∀ n, N ≤ n → envCubeOmegaD h n ≤ K * l ^ n := by
  obtain ⟨K, l, hl0, hl1, N, hN⟩ := exists_envCubeOmegaD_le_pow_of_decay_unif (lam := lam)
    h.two_le h.supercritical hC₉ hσ₉ hσ₉1 hρ₉ hρ₉1 (N₉ := N₉)
  exact ⟨K, l, hl0, hl1, N, hN P₀ h rfl h59⟩

/-- **Geometric decay of `τ_n` from the bound of Lemma 5.9, uniformly in the law** (Armstrong and
Dario, proof of Lemma 5.10): `K`, `l`, `N` depend on `C₉, σ₉, ρ₉, N₉` and `prob`, not on the law,
and `τ_n ≤ K lⁿ` for `n ≥ N`. -/
theorem exists_envCubeTau_le_pow_of_decay_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ))
    {C₉ σ₉ ρ₉ : ℝ} {N₉ : ℕ} (hC₉ : 0 ≤ C₉)
    (hσ₉ : 0 ≤ σ₉) (hσ₉1 : σ₉ < 1) (hρ₉ : 0 ≤ ρ₉) (hρ₉1 : ρ₉ < 1) :
    ∃ K l : ℝ, 0 < l ∧ l < 1 ∧ ∃ N : ℕ,
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → (∀ n, N₉ ≤ n → envCubeOmegaD h n ≤
        C₉ * σ₉ ^ n + C₉ * ∑ l ∈ Finset.range (n + 1), ρ₉ ^ (n - l) * envCubeTau h l) →
      ∀ n, N ≤ n → envCubeTau h n ≤ K * l ^ n := by
  obtain ⟨K₁, l₁, hl₁0, hl₁1, N₁, hD⟩ :=
    exists_envCubeOmegaD_le_pow_of_decay_unif hd hpc hC₉ hσ₉ hσ₉1 hρ₉ hρ₉1 (N₉ := N₉)
  obtain ⟨c, hc, C₁, hC₁, N₂, h1⟩ := exists_envCubeOmegaD_succ_le_unif hd hpc
  obtain ⟨C₂, hC₂, N₃, h2⟩ := exists_neg_le_envCubeOmegaD_unif hd hpc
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
    fun P₀ h hp h59 n hn => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn3 : N₃ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have a1 := h1 P₀ h hp n hn2
  have a2 := hD P₀ h hp h59 n hn1
  have a3 := h2 P₀ h hp (n + 1) (by omega)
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

/-- **Geometric decay of `τ_n` from the bound of Lemma 5.9** (Armstrong and Dario, proof of
Lemma 5.10): `c τ_n ≤ D_n - D_{n+1} + C 3^{-n/4}`. -/
theorem exists_envCubeTau_le_pow_of_decay [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) {C₉ σ₉ ρ₉ : ℝ} {N₉ : ℕ} (hC₉ : 0 ≤ C₉)
    (hσ₉ : 0 ≤ σ₉) (hσ₉1 : σ₉ < 1) (hρ₉ : 0 ≤ ρ₉) (hρ₉1 : ρ₉ < 1)
    (h59 : ∀ n, N₉ ≤ n → envCubeOmegaD h n ≤
      C₉ * σ₉ ^ n + C₉ * ∑ l ∈ Finset.range (n + 1), ρ₉ ^ (n - l) * envCubeTau h l) :
    ∃ K l : ℝ, 0 < l ∧ l < 1 ∧ ∃ N : ℕ, ∀ n, N ≤ n → envCubeTau h n ≤ K * l ^ n := by
  obtain ⟨K, l, hl0, hl1, N, hN⟩ := exists_envCubeTau_le_pow_of_decay_unif (lam := lam)
    h.two_le h.supercritical hC₉ hσ₉ hσ₉1 hρ₉ hρ₉1 (N₉ := N₉)
  exact ⟨K, l, hl0, hl1, N, hN P₀ h rfl h59⟩

end Rigidity.Conductance
