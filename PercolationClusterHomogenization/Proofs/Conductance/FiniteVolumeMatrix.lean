import PercolationClusterHomogenization.Proofs.Conductance.TauDefects
import PercolationClusterHomogenization.Proofs.Conductance.MuDuality
import PercolationClusterHomogenization.Proofs.Conductance.MuQuadratic
import PercolationClusterHomogenization.Proofs.Cluster.GeneralFiniteVolumeMatrix

/-!
# The finite-volume matrices `ā_{□_n}⁻¹` of Armstrong and Dario with conductances

The weighted analogue of the first half of `Proofs/Cluster/GeneralFiniteVolumeMatrix.lean`.
Armstrong and Dario define `ā_{□_n}⁻¹` as the matrix of the quadratic form `q ↦ 2 E[-μ(□_n, q)]`
(display (5.21)). Here `envCubeAhomInvFinite h n` is the polarization matrix
`(E[-μ(□_n, eᵢ + eⱼ)] - E[-μ(□_n, eᵢ)] - E[-μ(□_n, eⱼ)])ᵢⱼ` of `q ↦ E[-μ(□_n, q)]`
(`envCubeMuMean`, on the event that the partition of `openEdges a` exists and resolves `□_n`,
under the law of the environment of `h : SourceAssumptions d lam P₀`), so that
`(1/2) q · ā_{□_n}⁻¹ q = E[-μ(□_n, q)]` (`half_sum_mul_envCubeAhomInvFinite_eq`).

Summing the increments of `E[-μ]` between the scales `n ≤ m` (`TauIncrements`),

`|E[-μ(□_n, q)] - E[-μ(□_m, q)]| ≤ C |q|² (∑_{k=n}^{m-1} τ_k + 3^{-n/4})`
(`exists_abs_envCubeMuMean_sub_le`), and every entry of `ā_{□_m}⁻¹ - ā_{□_n}⁻¹` is at most
`C (∑_{k=n}^{m-1} τ_k + 3^{-n/4})` (`exists_abs_envCubeAhomInvFinite_sub_le`, display (5.24)). The
series `∑ τ_k` converges (`summable_envCubeTau`), the matrices converge to `envCubeAhomInvLimit`
with the rate `∑_{k ≥ n} τ_k + 3^{-n/4}` (`exists_abs_envCubeAhomInvLimit_sub_le`), and from some
scale on `c |q|² ≤ (1/2) q · ā_{□_n}⁻¹ q ≤ C |q|²` (`exists_envCubeAhomInvFinite_bounds`, display
(5.22)). The statements are the unit ones with `(hd, hpc)` replaced by `h`; the constants are
existentially quantified, so the conductances enter only through the weighted inputs (the lower
bound for the limit of `-μ` is `exists_envCubeMuLimit_two_sided`, which uses the isotropy of `ā`).
The pure real-variable lemmas of the unit file (`sum_sq_single_add_single_le`,
`sum_range_one_div_sqrt_sqrt_three_pow_le`, ...) are reused by import.
-/

open MeasureTheory Filter Topology LatticeProb LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External
open scoped ENNReal Classical Matrix

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **The matrix `ā_{□_n}⁻¹`** of Armstrong and Dario (display (5.21)): the polarization matrix of
`q ↦ E[-μ(□_n, q)]`. -/
noncomputable def envCubeAhomInvFinite [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (n : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => slopePolar (envCubeMuMean h n) i j

theorem envCubeAhomInvFinite_symm [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (n : ℕ) (i j : Fin d) :
    envCubeAhomInvFinite h n i j = envCubeAhomInvFinite h n j i :=
  slopePolar_comm _ i j

/-- **Display (5.21)**: `(1/2) q · ā_{□_n}⁻¹ q = E[-μ(□_n, q)]`. -/
theorem half_sum_mul_envCubeAhomInvFinite_eq [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (n : ℕ) (q : Fin d → ℝ) :
    1 / 2 * ∑ i, q i * (envCubeAhomInvFinite h n *ᵥ q) i = envCubeMuMean h n q := by
  rw [isSlopeQuadratic_envCubeMuMean h n q]
  simp only [Matrix.mulVec, dotProduct, envCubeAhomInvFinite, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **The change of `E[-μ]` between two scales, uniformly**: `C` is chosen before `P₀`. -/
theorem exists_abs_envCubeMuMean_sub_le_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ (n m : ℕ) (q : Fin d → ℝ), n ≤ m →
      |envCubeMuMean h n q - envCubeMuMean h m q| ≤
        C * (∑ i, q i ^ 2) * (∑ k ∈ Finset.Ico n m, envCubeTau h k +
          1 / √(√((3 : ℝ) ^ n))) := by
  obtain ⟨C₂, hC₂, c₂, hc₂, hinc⟩ := exists_envCubeMuIncrement_le_unif hd hpc
  obtain ⟨C₀, hC₀, c₀, hc₀, hlow⟩ := exists_neg_le_envCubeMuIncrement_unif hd hpc
  set r := 1 / √(√(3 : ℝ)) with hr
  have hr1 : r < 1 := one_div_sqrt_sqrt_three_lt_one
  have hr0 : 0 < 1 - r := by linarith
  set K := d * (C₂ * (1 + 1 / c₂)) * (1 / (1 - r)) + d * (C₀ * (1 + 1 / c₀)) * (1 / (1 - r))
    with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨d + K, by positivity, fun P₀ h hp n m q hnm => ?_⟩
  subst hp
  have hinc := hinc P₀ h rfl
  have hlow := hlow P₀ h rfl
  set N := ∑ i, q i ^ 2 with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set ρn := 1 / √(√((3 : ℝ) ^ n)) with hρn
  have hρn0 : 0 ≤ ρn := by positivity
  have hτ0 : 0 ≤ ∑ k ∈ Finset.Ico n m, envCubeTau h k :=
    Finset.sum_nonneg fun k _ => envCubeTau_nonneg h k
  have hg := sum_Ico_one_div_sqrt_sqrt_three_pow_le n m
  have hdN : 0 ≤ (d : ℝ) * N := by positivity
  have hQ : (∑ i, |q i|) ^ 2 ≤ d * N := sq_sum_abs_le_card_mul q
  rw [envCubeMuMean_sub_eq_sum h hnm, abs_le]
  constructor
  · have hterm : ∀ k ∈ Finset.Ico n m,
        -(d * N * (C₀ * (1 + 1 / c₀) * (1 / √(√((3 : ℝ) ^ k))))) ≤ envCubeMuIncrement h k q := by
      intro k _
      have h1 := hlow k q
      have h2 := exp_neg_mul_three_pow_le hc₀ k
      have h3 : C₀ * ((∑ i, |q i|) ^ 2 * (1 / √(√((3 : ℝ) ^ k)) + Real.exp (-c₀ * (3 : ℝ) ^ k)))
          ≤ d * N * (C₀ * (1 + 1 / c₀) * (1 / √(√((3 : ℝ) ^ k)))) := by
        have h4 : 1 / √(√((3 : ℝ) ^ k)) + Real.exp (-c₀ * (3 : ℝ) ^ k) ≤
            (1 + 1 / c₀) * (1 / √(√((3 : ℝ) ^ k))) := by linarith
        have h5 : 0 ≤ 1 / √(√((3 : ℝ) ^ k)) + Real.exp (-c₀ * (3 : ℝ) ^ k) := by positivity
        calc C₀ * ((∑ i, |q i|) ^ 2 * (1 / √(√((3 : ℝ) ^ k)) + Real.exp (-c₀ * (3 : ℝ) ^ k)))
            ≤ C₀ * ((d * N) * ((1 + 1 / c₀) * (1 / √(√((3 : ℝ) ^ k))))) := by gcongr
          _ = _ := by ring
      linarith
    have hs := Finset.sum_le_sum hterm
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg (by positivity :
      (0 : ℝ) ≤ C₀ * (1 + 1 / c₀))) hdN
    have k1 : 0 ≤ (d + K) * N * (∑ k ∈ Finset.Ico n m, envCubeTau h k) := by positivity
    have k2 : 0 ≤ (d * (C₂ * (1 + 1 / c₂)) * (1 / (1 - r)) + d) * N * ρn := by positivity
    have e : d * N * (C₀ * (1 + 1 / c₀) * (1 / (1 - r) * ρn)) =
        d * (C₀ * (1 + 1 / c₀)) * (1 / (1 - r)) * N * ρn := by ring
    nlinarith
  · have hterm : ∀ k ∈ Finset.Ico n m, envCubeMuIncrement h k q ≤
        d * N * envCubeTau h k + d * N * (C₂ * (1 + 1 / c₂) * (1 / √(√((3 : ℝ) ^ k)))) := by
      intro k _
      have h1 := hinc k q
      have h2 := exp_neg_mul_three_pow_le hc₂ k
      have h3 : envCubeMuTau h k ≤ envCubeTau h k :=
        le_add_of_nonneg_right (envCubeNuTau_nonneg h k)
      have h4 : C₂ * (1 / √(√((3 : ℝ) ^ k)) + Real.exp (-c₂ * (3 : ℝ) ^ k)) ≤
          C₂ * (1 + 1 / c₂) * (1 / √(√((3 : ℝ) ^ k))) := by
        have := mul_le_mul_of_nonneg_left h2 hC₂
        nlinarith
      have := mul_le_mul_of_nonneg_left (add_le_add h3 h4) hdN
      nlinarith
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg (by positivity :
      (0 : ℝ) ≤ C₂ * (1 + 1 / c₂))) hdN
    have k1 : 0 ≤ K * N * (∑ k ∈ Finset.Ico n m, envCubeTau h k) := by positivity
    have k2 : 0 ≤ (d * (C₀ * (1 + 1 / c₀)) * (1 / (1 - r)) + d) * N * ρn := by positivity
    have e : d * N * (C₂ * (1 + 1 / c₂) * (1 / (1 - r) * ρn)) =
        d * (C₂ * (1 + 1 / c₂)) * (1 / (1 - r)) * N * ρn := by ring
    nlinarith

/-- **The change of `E[-μ]` between two scales**:
`|E[-μ(□_n, q)] - E[-μ(□_m, q)]| ≤ C |q|² (∑_{k=n}^{m-1} τ_k + 3^{-n/4})` for `n ≤ m`. -/
theorem exists_abs_envCubeMuMean_sub_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n m : ℕ) (q : Fin d → ℝ), n ≤ m →
      |envCubeMuMean h n q - envCubeMuMean h m q| ≤
        C * (∑ i, q i ^ 2) * (∑ k ∈ Finset.Ico n m, envCubeTau h k +
          1 / √(√((3 : ℝ) ^ n))) := by
  obtain ⟨C, hC, H⟩ :=
    exists_abs_envCubeMuMean_sub_le_unif (lam := lam) h.two_le h.supercritical
  exact ⟨C, hC, H P₀ h rfl⟩


/-- **Display (5.24), uniformly**: `C` is chosen before `P₀`. -/
theorem exists_abs_envCubeAhomInvFinite_sub_le_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ (n m : ℕ), n ≤ m → ∀ i j : Fin d,
      |envCubeAhomInvFinite h m i j - envCubeAhomInvFinite h n i j| ≤
        C * (∑ k ∈ Finset.Ico n m, envCubeTau h k + 1 / √(√((3 : ℝ) ^ n))) := by
  obtain ⟨C, hC, hh⟩ := exists_abs_envCubeMuMean_sub_le_unif hd hpc
  refine ⟨6 * C, by positivity, fun P₀ h hp n m hnm i j => ?_⟩
  subst hp
  have hh := hh P₀ h rfl
  set T := ∑ k ∈ Finset.Ico n m, envCubeTau h k + 1 / √(√((3 : ℝ) ^ n)) with hT
  have hT0 : 0 ≤ T := add_nonneg (Finset.sum_nonneg fun k _ => envCubeTau_nonneg h k)
    (by positivity)
  have hs : ∀ a : Fin d, ∑ k, (Pi.single a 1 : Fin d → ℝ) k ^ 2 = 1 := fun a => by
    rw [Finset.sum_eq_single a (fun k _ hk => by simp [hk]) (by simp)]
    simp
  have h1 := hh n m (Pi.single i 1 + Pi.single j 1) hnm
  have h2 := hh n m (Pi.single i 1) hnm
  have h3 := hh n m (Pi.single j 1) hnm
  rw [hs] at h2 h3
  have h1' : |envCubeMuMean h n (Pi.single i 1 + Pi.single j 1) -
      envCubeMuMean h m (Pi.single i 1 + Pi.single j 1)| ≤ C * 4 * T :=
    h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sum_sq_single_add_single_le i j) hC) hT0)
  have e : envCubeAhomInvFinite h m i j - envCubeAhomInvFinite h n i j =
      -((envCubeMuMean h n (Pi.single i 1 + Pi.single j 1) -
          envCubeMuMean h m (Pi.single i 1 + Pi.single j 1)) -
        (envCubeMuMean h n (Pi.single i 1) - envCubeMuMean h m (Pi.single i 1)) -
        (envCubeMuMean h n (Pi.single j 1) - envCubeMuMean h m (Pi.single j 1))) := by
    simp only [envCubeAhomInvFinite, slopePolar]
    ring
  rw [e, abs_neg]
  rw [abs_le] at h1' h2 h3 ⊢
  constructor <;> linarith [h1'.1, h1'.2, h2.1, h2.2, h3.1, h3.2]

/-- **Display (5.24)**: every entry of `ā_{□_m}⁻¹ - ā_{□_n}⁻¹` is at
most `C (∑_{k=n}^{m-1} τ_k + 3^{-n/4})`, `n ≤ m`. -/
theorem exists_abs_envCubeAhomInvFinite_sub_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n m : ℕ), n ≤ m → ∀ i j : Fin d,
      |envCubeAhomInvFinite h m i j - envCubeAhomInvFinite h n i j| ≤
        C * (∑ k ∈ Finset.Ico n m, envCubeTau h k + 1 / √(√((3 : ℝ) ^ n))) := by
  obtain ⟨C, hC, H⟩ :=
    exists_abs_envCubeAhomInvFinite_sub_le_unif (lam := lam) h.two_le h.supercritical
  exact ⟨C, hC, H P₀ h rfl⟩


/-- **`τ_k` is summable**: the increments of `E[-μ]` and `E[ν]`
telescope, and their negative parts are summable by the approximate monotonicity. -/
theorem summable_envCubeTau [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) : Summable (envCubeTau h) := by
  obtain ⟨C₀, hC₀, c₀, hc₀, hlowμ⟩ := exists_neg_le_envCubeMuIncrement h
  obtain ⟨C₁, hC₁, hlowν⟩ := exists_neg_le_envCubeNuIncrement h
  have hr1 : 1 / √(√(3 : ℝ)) < 1 := one_div_sqrt_sqrt_three_lt_one
  have hr0 : 0 < 1 - 1 / √(√(3 : ℝ)) := by linarith
  set G := 1 / (1 - 1 / √(√(3 : ℝ))) with hG
  have hG0 : 0 ≤ G := by positivity
  set f : Fin d → Fin d → ℝ := fun i => (envCubeAhom h)⁻¹ *ᵥ Pi.single i 1 with hf
  set Aμ : Fin d → ℝ := fun i => (∑ j, |(Pi.single i 1 : Fin d → ℝ) j|) ^ 2 with hAμ
  set Aν : Fin d → ℝ := fun i => (∑ j, |f i j|) ^ 2 with hAν
  refine summable_of_sum_range_le (fun k => envCubeTau_nonneg h k)
    (c := ∑ i, (envCubeMuMean h 0 (Pi.single i 1) + C₀ * Aμ i * ((1 + 1 / c₀) * G) +
      (envCubeNuMean h 0 (f i) + C₁ * Aν i * G))) fun K => ?_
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

/-- The limit of the matrices `ā_{□_n}⁻¹`: the polarization matrix of `q ↦ lim_n E[-μ(□_n, q)]`. -/
noncomputable def envCubeAhomInvLimit [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => slopePolar (envCubeMuLimit h) i j

theorem tendsto_envCubeAhomInvFinite [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (i j : Fin d) :
    Tendsto (fun n => envCubeAhomInvFinite h n i j) atTop (𝓝 (envCubeAhomInvLimit h i j)) := by
  simp only [envCubeAhomInvFinite, envCubeAhomInvLimit, slopePolar]
  exact ((tendsto_envCubeMuLimit h _).sub (tendsto_envCubeMuLimit h _)).sub
    (tendsto_envCubeMuLimit h _)

/-- **The rate of `ā_{□_n}⁻¹`** (display (5.24) with `m → ∞`): every
entry of `lim ā_{□_m}⁻¹ - ā_{□_n}⁻¹` is at most `C (∑_{k ≥ n} τ_k + 3^{-n/4})`. -/
theorem exists_abs_envCubeAhomInvLimit_sub_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (i j : Fin d),
      |envCubeAhomInvLimit h i j - envCubeAhomInvFinite h n i j| ≤
        C * (∑' k, envCubeTau h (k + n) + 1 / √(√((3 : ℝ) ^ n))) := by
  obtain ⟨C, hC, hh⟩ := exists_abs_envCubeAhomInvFinite_sub_le h
  refine ⟨C, hC, fun n i j => ?_⟩
  have hs : Summable fun k => envCubeTau h (k + n) :=
    (summable_nat_add_iff n).2 (summable_envCubeTau h)
  have hbound : ∀ m, n ≤ m → |envCubeAhomInvFinite h m i j - envCubeAhomInvFinite h n i j| ≤
      C * (∑' k, envCubeTau h (k + n) + 1 / √(√((3 : ℝ) ^ n))) := by
    intro m hnm
    refine (hh n m hnm i j).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hC)
    rw [Finset.sum_Ico_eq_sum_range]
    calc ∑ k ∈ Finset.range (m - n), envCubeTau h (n + k)
        = ∑ k ∈ Finset.range (m - n), envCubeTau h (k + n) :=
          Finset.sum_congr rfl fun k _ => by rw [add_comm]
      _ ≤ ∑' k, envCubeTau h (k + n) :=
          hs.sum_le_tsum _ fun k _ => envCubeTau_nonneg h _
  have ht : Tendsto (fun m => |envCubeAhomInvFinite h m i j - envCubeAhomInvFinite h n i j|) atTop
      (𝓝 |envCubeAhomInvLimit h i j - envCubeAhomInvFinite h n i j|) :=
    ((tendsto_envCubeAhomInvFinite h i j).sub_const _).abs
  exact le_of_tendsto ht (eventually_atTop.2 ⟨n, hbound⟩)

/-- `q ↦ lim E[-μ(□_n, q)]` is quadratic, with matrix `(1/2) lim ā_{□_n}⁻¹`. -/
theorem isSlopeQuadratic_envCubeMuLimit [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) : IsSlopeQuadratic (envCubeMuLimit h) := by
  intro q
  have e : (fun n => envCubeMuMean h n q) = fun n =>
      1 / 2 * ∑ i, ∑ j, q i * q j * envCubeAhomInvFinite h n i j :=
    funext fun n => isSlopeQuadratic_envCubeMuMean h n q
  have hh : Tendsto (fun n => envCubeMuMean h n q) atTop
      (𝓝 (1 / 2 * ∑ i, ∑ j, q i * q j * envCubeAhomInvLimit h i j)) := by
    rw [e]
    exact Tendsto.const_mul _ (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      Tendsto.const_mul _ (tendsto_envCubeAhomInvFinite h i j))
  exact tendsto_nhds_unique (tendsto_envCubeMuLimit h q) hh

/-- **Display (5.22)**: from some scale on,
`c |q|² ≤ (1/2) q · ā_{□_n}⁻¹ q ≤ C |q|²`. -/
theorem exists_envCubeAhomInvFinite_bounds [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∃ N : ℕ, ∀ n, N ≤ n → ∀ q : Fin d → ℝ,
      c * ∑ i, q i ^ 2 ≤ 1 / 2 * ∑ i, q i * (envCubeAhomInvFinite h n *ᵥ q) i ∧
        1 / 2 * ∑ i, q i * (envCubeAhomInvFinite h n *ᵥ q) i ≤ C * ∑ i, q i ^ 2 := by
  obtain ⟨c, C, hc, hC, hlim⟩ := exists_envCubeMuLimit_two_sided h
  obtain ⟨C₀, hC₀, hup⟩ := exists_lintegral_neg_envCubeMu_le h
  have hT : Tendsto (fun n => ∑ i, ∑ j,
      |(envCubeAhomInvFinite h n i j - envCubeAhomInvLimit h i j) / 2|) atTop (𝓝 0) := by
    have hh := tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun i _ =>
      tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun j _ =>
        (((tendsto_envCubeAhomInvFinite h i j).sub_const (envCubeAhomInvLimit h i j)).div_const
          2).abs
    simpa using hh
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hT.eventually (gt_mem_nhds (by positivity :
    (0 : ℝ) < c / 2)))
  refine ⟨c / 2, C₀ * d, by positivity, by positivity, N, fun n hn q => ?_⟩
  rw [half_sum_mul_envCubeAhomInvFinite_eq h n q]
  have hg : IsSlopeQuadratic fun x : Fin d → ℝ => envCubeMuMean h n x - envCubeMuLimit h x :=
    (isSlopeQuadratic_envCubeMuMean h n).sub (isSlopeQuadratic_envCubeMuLimit h)
  have hM : ∀ i j : Fin d,
      slopeMatrix (fun x : Fin d → ℝ => envCubeMuMean h n x - envCubeMuLimit h x) i j =
      (envCubeAhomInvFinite h n i j - envCubeAhomInvLimit h i j) / 2 := by
    intro i j
    simp only [slopeMatrix, slopePolar, envCubeAhomInvFinite, envCubeAhomInvLimit]
    ring
  have habs := hg.abs_le q
  beta_reduce at habs
  simp only [hM] at habs
  have hq0 : 0 ≤ ∑ i, q i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · have h1 := (hlim q).1
    have h2 : |envCubeMuMean h n q - envCubeMuLimit h q| ≤ c / 2 * ∑ i, q i ^ 2 :=
      habs.trans (mul_le_mul_of_nonneg_right (hN n hn).le hq0)
    rw [abs_le] at h2
    linarith [h2.1]
  · have h1 : envCubeMuMean h n q ≤ C₀ * (∑ i, |q i|) ^ 2 :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) (hup ⟨n, 0⟩ q)
    have h2 := sq_sum_abs_le_card_mul q
    have := mul_le_mul_of_nonneg_left h2 hC₀
    nlinarith

end Rigidity.Conductance
