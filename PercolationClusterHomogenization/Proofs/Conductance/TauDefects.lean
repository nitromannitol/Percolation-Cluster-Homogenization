import PercolationClusterHomogenization.Proofs.Conductance.TauIncrements
import PercolationClusterHomogenization.Proofs.Conductance.TauIncrementsTwo
import PercolationClusterHomogenization.Proofs.Conductance.MuEnergyDefect
import PercolationClusterHomogenization.Proofs.Conductance.MuEnergyDefectUnifEnv
import PercolationClusterHomogenization.Proofs.Conductance.CubeNuEnergyDefect
import PercolationClusterHomogenization.Proofs.Conductance.CubeNuEnergyDefectUnifEnv

/-!
# Lemma 5.4 of Armstrong and Dario: the defects of `μ` and `ν` bounded by `τ`, with conductances

The weighted analogue of the second half of `Proofs/Cluster/GeneralTauIncrements.lean`. With the
expected defects of `MuEnergyDefect` (`exists_lintegral_envCubeMuDefect_le`) and
`CubeNuEnergyDefect` (`exists_lintegral_envCubeNuDefect_le`), the telescoping of the increments
(`envCubeMuMean_sub_eq_sum`, `envCubeNuMean_sub_eq_sum`) and display (5.9)
(`exists_envCubeMuIncrement_le`, `exists_envCubeNuIncrement_le`), for `n ≤ m`

`E[|□_m|⁻¹ D_n(□_m, q)] ≤ C |q|² (∑_{k=n}^{m-1} τ_k + 3^{-n/4})`

for `D = D^μ` at the slope `q` (`exists_lintegral_envCubeMuDefect_le_tau`) and for `D = D^ν` at the
slope `ā⁻¹ q` (`exists_lintegral_envCubeNuDefect_le_tau`), `τ_k = envCubeTau h k`. The statements
are the unit ones with `(hd, hpc)` replaced by `h : SourceAssumptions d lam P₀`. The conductances
enter only through the constants, which are existentially quantified: the factor `λ⁻²` of
`envMuSubaddConst` in the defect of `μ`, `3^d / 2` instead of `3^d / 4` in the defect of `ν`, and
the factor `λ⁻¹` in the bounds on the increments.
-/

open MeasureTheory Filter Topology LatticeProb LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External
open scoped ENNReal Classical Matrix

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **Lemma 5.4 for `μ`, uniformly**: `C` is chosen before `P₀`. -/
theorem exists_lintegral_envCubeMuDefect_le_tau_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ (n m : ℕ) (q : Fin d → ℝ), n ≤ m →
      ∫⁻ a, ENNReal.ofReal (envCubeMuDefect a ⟨m, 0⟩ n q)
          ∂(environmentLaw d lam P₀ h.carried) ≤
        ENNReal.ofReal ((⟨m, 0⟩ : TriadicCube d).latticeVolume * (C * (∑ i, q i ^ 2) *
          (∑ k ∈ Finset.Ico n m, envCubeTau h k + 1 / √(√((3 : ℝ) ^ n))))) := by
  obtain ⟨C₁, hC₁, c₁, hc₁, hdef⟩ := exists_lintegral_envCubeMuDefect_le_unif hd hpc
  obtain ⟨C₂, hC₂, c₂, hc₂, hinc⟩ := exists_envCubeMuIncrement_le_unif hd hpc
  set r := 1 / √(√(3 : ℝ)) with hr
  have hr1 : r < 1 := one_div_sqrt_sqrt_three_lt_one
  have hr0 : 0 < 1 - r := by linarith
  set K := d * (C₂ * (1 + 1 / c₂)) * (1 / (1 - r)) + C₁ * d * (1 + 1 / c₁) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨d + K, by positivity, fun P₀ h hp n m q hnm => ?_⟩
  subst hp
  have hdef := hdef P₀ h rfl
  have hinc := hinc P₀ h rfl
  set V := (⟨m, 0⟩ : TriadicCube d).latticeVolume with hV
  have hV0 : 0 < V := TriadicCube.latticeVolume_pos _
  have hD := hdef ⟨m, 0⟩ ⟨n, 0⟩ q hnm
  rw [← envCubeMuMean_eq_integral h n q, ← envCubeMuMean_eq_integral h m q] at hD
  refine hD.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hV0.le))
  change envCubeMuMean h n q - envCubeMuMean h m q + C₁ * (∑ i, |q i|) ^ 2 *
      (1 / √(√((3 : ℝ) ^ n)) + Real.exp (-c₁ * (3 : ℝ) ^ n)) ≤ _
  set N := ∑ i, q i ^ 2 with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set ρn := 1 / √(√((3 : ℝ) ^ n)) with hρn
  have hρn0 : 0 ≤ ρn := by positivity
  have hτ0 : 0 ≤ ∑ k ∈ Finset.Ico n m, envCubeTau h k :=
    Finset.sum_nonneg fun k _ => envCubeTau_nonneg h k
  have hdec : envCubeMuMean h n q - envCubeMuMean h m q ≤
      d * N * (∑ k ∈ Finset.Ico n m, envCubeTau h k) +
        d * N * (C₂ * (1 + 1 / c₂) * (1 / (1 - r) * ρn)) := by
    rw [envCubeMuMean_sub_eq_sum h hnm]
    have hterm : ∀ k ∈ Finset.Ico n m, envCubeMuIncrement h k q ≤
        d * N * envCubeTau h k +
          d * N * (C₂ * (1 + 1 / c₂) * (1 / √(√((3 : ℝ) ^ k)))) := by
      intro k _
      have h1 := hinc k q
      have h2 := exp_neg_mul_three_pow_le hc₂ k
      have h3 : envCubeMuTau h k ≤ envCubeTau h k :=
        le_add_of_nonneg_right (envCubeNuTau_nonneg h k)
      have h4 : C₂ * (1 / √(√((3 : ℝ) ^ k)) + Real.exp (-c₂ * (3 : ℝ) ^ k)) ≤
          C₂ * (1 + 1 / c₂) * (1 / √(√((3 : ℝ) ^ k))) := by
        have := mul_le_mul_of_nonneg_left h2 hC₂
        nlinarith
      have hdN : 0 ≤ (d : ℝ) * N := by positivity
      have := mul_le_mul_of_nonneg_left (add_le_add h3 h4) hdN
      nlinarith
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    have hg := sum_Ico_one_div_sqrt_sqrt_three_pow_le n m
    have hdN : 0 ≤ (d : ℝ) * N := by positivity
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg (by positivity :
      (0 : ℝ) ≤ C₂ * (1 + 1 / c₂))) hdN
    linarith
  have hQ : (∑ i, |q i|) ^ 2 ≤ d * N := sq_sum_abs_le_card_mul q
  have he := exp_neg_mul_three_pow_le hc₁ n
  have herr : C₁ * (∑ i, |q i|) ^ 2 * (ρn + Real.exp (-c₁ * (3 : ℝ) ^ n)) ≤
      C₁ * d * (1 + 1 / c₁) * N * ρn := by
    have h1 : ρn + Real.exp (-c₁ * (3 : ℝ) ^ n) ≤ (1 + 1 / c₁) * ρn := by
      rw [hρn]; linarith
    have h2 : 0 ≤ ρn + Real.exp (-c₁ * (3 : ℝ) ^ n) := by positivity
    calc C₁ * (∑ i, |q i|) ^ 2 * (ρn + Real.exp (-c₁ * (3 : ℝ) ^ n))
        ≤ C₁ * (d * N) * ((1 + 1 / c₁) * ρn) := by gcongr
      _ = C₁ * d * (1 + 1 / c₁) * N * ρn := by ring
  have hfin : d * N * (C₂ * (1 + 1 / c₂) * (1 / (1 - r) * ρn)) + C₁ * d * (1 + 1 / c₁) * N * ρn =
      K * N * ρn := by
    rw [hK]
    ring
  have k1 : 0 ≤ K * N * (∑ k ∈ Finset.Ico n m, envCubeTau h k) := by positivity
  have k2 : 0 ≤ d * N * ρn := by positivity
  nlinarith

/-- **Lemma 5.4 of Armstrong and Dario for `μ`** (display (5.10), first term, with
conductances): for `n ≤ m`,
`E[|□_m|⁻¹ D^μ_n(□_m, q)] ≤ C |q|² (∑_{k=n}^{m-1} τ_k + 3^{-n/4})`. -/
theorem exists_lintegral_envCubeMuDefect_le_tau [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n m : ℕ) (q : Fin d → ℝ), n ≤ m →
      ∫⁻ a, ENNReal.ofReal (envCubeMuDefect a ⟨m, 0⟩ n q)
          ∂(environmentLaw d lam P₀ h.carried) ≤
        ENNReal.ofReal ((⟨m, 0⟩ : TriadicCube d).latticeVolume * (C * (∑ i, q i ^ 2) *
          (∑ k ∈ Finset.Ico n m, envCubeTau h k + 1 / √(√((3 : ℝ) ^ n))))) := by
  obtain ⟨C, hC, H⟩ :=
    exists_lintegral_envCubeMuDefect_le_tau_unif (lam := lam) h.two_le h.supercritical
  exact ⟨C, hC, H P₀ h rfl⟩

/-- **Lemma 5.4 for `ν`, uniformly**: `C` is chosen before `P₀`. -/
theorem exists_lintegral_envCubeNuDefect_le_tau_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ (n m : ℕ) (q : Fin d → ℝ), n ≤ m →
      ∫⁻ a, ENNReal.ofReal (envCubeNuDefect a ⟨m, 0⟩ n ((envCubeAhom h)⁻¹ *ᵥ q))
          ∂(environmentLaw d lam P₀ h.carried) ≤
        ENNReal.ofReal ((⟨m, 0⟩ : TriadicCube d).latticeVolume * (C * (∑ i, q i ^ 2) *
          (∑ k ∈ Finset.Ico n m, envCubeTau h k + 1 / √(√((3 : ℝ) ^ n))))) := by
  obtain ⟨C₁, hC₁, hdef⟩ := exists_lintegral_envCubeNuDefect_le_unif hd hpc
  obtain ⟨C₂, hC₂, hinc⟩ := exists_envCubeNuIncrement_le_unif hd hpc
  obtain ⟨σlo, σhi, hσlo, hσb⟩ := envCubeAhom_bounds_unif (lam := lam) hd hpc
  set Sb : ℝ := d / σlo with hSb
  set r := 1 / √(√(3 : ℝ)) with hr
  have hr1 : r < 1 := one_div_sqrt_sqrt_three_lt_one
  have hr0 : 0 < 1 - r := by linarith
  set K := d * C₂ * (1 / (1 - r)) + C₁ * Sb ^ 2 * d with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨d + K, by positivity, fun P₀ h hp n m q hnm => ?_⟩
  subst hp
  have hdef := hdef P₀ h rfl
  have hinc := hinc P₀ h rfl
  set B := (envCubeAhom h)⁻¹ with hB
  set S := ∑ i, ∑ j, |B i j| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hSle : S ≤ Sb :=
    sum_sum_abs_envCubeAhom_inv_le h hσlo (fun σ hσ => (hσb P₀ h rfl σ hσ).1)
  set V := (⟨m, 0⟩ : TriadicCube d).latticeVolume with hV
  have hV0 : 0 < V := TriadicCube.latticeVolume_pos _
  have hD := hdef ⟨m, 0⟩ ⟨n, 0⟩ (B *ᵥ q) hnm
  refine hD.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hV0.le))
  change envCubeNuMean h n (B *ᵥ q) - envCubeNuMean h m (B *ᵥ q) +
      C₁ * (∑ i, |(B *ᵥ q) i|) ^ 2 / √3 ^ n ≤ _
  set N := ∑ i, q i ^ 2 with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set ρn := 1 / √(√((3 : ℝ) ^ n)) with hρn
  have hρn0 : 0 ≤ ρn := by positivity
  have hτ0 : 0 ≤ ∑ k ∈ Finset.Ico n m, envCubeTau h k :=
    Finset.sum_nonneg fun k _ => envCubeTau_nonneg h k
  have hdec : envCubeNuMean h n (B *ᵥ q) - envCubeNuMean h m (B *ᵥ q) ≤
      d * N * (∑ k ∈ Finset.Ico n m, envCubeTau h k) +
        d * N * (C₂ * (1 / (1 - r) * ρn)) := by
    rw [envCubeNuMean_sub_eq_sum h hnm]
    have hterm : ∀ k ∈ Finset.Ico n m, envCubeNuIncrement h k (B *ᵥ q) ≤
        d * N * envCubeTau h k + d * N * (C₂ * (1 / √(√((3 : ℝ) ^ k)))) := by
      intro k _
      have h1 := hinc k q
      have h3 : envCubeNuTau h k ≤ envCubeTau h k :=
        le_add_of_nonneg_left (envCubeMuTau_nonneg h k)
      have h4 : C₂ / √3 ^ k ≤ C₂ * (1 / √(√((3 : ℝ) ^ k))) := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (one_div_sqrt_three_pow_le k) hC₂
      have hdN : 0 ≤ (d : ℝ) * N := by positivity
      have := mul_le_mul_of_nonneg_left (add_le_add h3 h4) hdN
      nlinarith
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    have hg := sum_Ico_one_div_sqrt_sqrt_three_pow_le n m
    have hdN : 0 ≤ (d : ℝ) * N := by positivity
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg hC₂) hdN
    linarith
  have hBq : (∑ i, |(B *ᵥ q) i|) ^ 2 ≤ S ^ 2 * (d * N) := by
    have h1 := sum_abs_mulVec_le B q
    have h2 := sq_sum_abs_le_card_mul q
    have h0 : 0 ≤ ∑ i, |(B *ᵥ q) i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    calc (∑ i, |(B *ᵥ q) i|) ^ 2 ≤ (S * ∑ i, |q i|) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = S ^ 2 * (∑ i, |q i|) ^ 2 := by ring
      _ ≤ S ^ 2 * (d * N) := mul_le_mul_of_nonneg_left h2 (sq_nonneg S)
  have herr : C₁ * (∑ i, |(B *ᵥ q) i|) ^ 2 / √3 ^ n ≤ C₁ * Sb ^ 2 * d * N * ρn := by
    have h1 := one_div_sqrt_three_pow_le n
    rw [div_eq_mul_one_div]
    calc C₁ * (∑ i, |(B *ᵥ q) i|) ^ 2 * (1 / √3 ^ n) ≤ C₁ * (S ^ 2 * (d * N)) * ρn := by
          gcongr
      _ ≤ C₁ * Sb ^ 2 * d * N * ρn := by
          have hS2 : S ^ 2 ≤ Sb ^ 2 := pow_le_pow_left₀ hS0 hSle 2
          have : 0 ≤ C₁ * d * N * ρn := by positivity
          nlinarith
  have hfin : d * N * (C₂ * (1 / (1 - r) * ρn)) + C₁ * Sb ^ 2 * d * N * ρn = K * N * ρn := by
    rw [hK]
    ring
  have k1 : 0 ≤ K * N * (∑ k ∈ Finset.Ico n m, envCubeTau h k) := by positivity
  have k2 : 0 ≤ d * N * ρn := by positivity
  nlinarith

/-- **Lemma 5.4 of Armstrong and Dario for `ν`** (display (5.10), second term, with conductances,
at the slope `ā⁻¹ q`): for `n ≤ m`,
`E[|□_m|⁻¹ D^ν_n(□_m, ā⁻¹ q)] ≤ C |q|² (∑_{k=n}^{m-1} τ_k + 3^{-n/4})`. -/
theorem exists_lintegral_envCubeNuDefect_le_tau [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n m : ℕ) (q : Fin d → ℝ), n ≤ m →
      ∫⁻ a, ENNReal.ofReal (envCubeNuDefect a ⟨m, 0⟩ n ((envCubeAhom h)⁻¹ *ᵥ q))
          ∂(environmentLaw d lam P₀ h.carried) ≤
        ENNReal.ofReal ((⟨m, 0⟩ : TriadicCube d).latticeVolume * (C * (∑ i, q i ^ 2) *
          (∑ k ∈ Finset.Ico n m, envCubeTau h k + 1 / √(√((3 : ℝ) ^ n))))) := by
  obtain ⟨C, hC, H⟩ :=
    exists_lintegral_envCubeNuDefect_le_tau_unif (lam := lam) h.two_le h.supercritical
  exact ⟨C, hC, H P₀ h rfl⟩

end Rigidity.Conductance
