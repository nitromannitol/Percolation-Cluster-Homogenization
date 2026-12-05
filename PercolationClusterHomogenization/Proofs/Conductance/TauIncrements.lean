import PercolationClusterHomogenization.Proofs.Conductance.MinimalSetBounds
import PercolationClusterHomogenization.Proofs.Conductance.CubeNuMonotone
import PercolationClusterHomogenization.Proofs.Conductance.CubeMuConvergence
import PercolationClusterHomogenization.Proofs.Conductance.CubeNuLimit
import PercolationClusterHomogenization.Proofs.Conductance.MuQuadratic
import PercolationClusterHomogenization.Proofs.Conductance.UniformMonotoneEnv
import PercolationClusterHomogenization.Proofs.Conductance.UniformNuLowerEnv
import PercolationClusterHomogenization.Proofs.Cluster.GeneralTauIncrements

/-!
# The quantity `τ_k` and display (5.9) of Armstrong and Dario with conductances

The weighted analogue of `Proofs/Cluster/GeneralTauIncrements.lean`. Let
`M_k(q) = E[-μ(□_k, q)]` (on the event that the partition of `openEdges a` exists and resolves
`□_k`, `envCubeMuMean`) and `N_k(ξ) = E[ν(□_k, ξ)]` (`envCubeNuMean`), under the law of the
environment of `h : SourceAssumptions d lam P₀`. The increments
`I^μ_k(q) = M_k(q) - M_{k+1}(q)` (`envCubeMuIncrement`) and `I^ν_k(ξ) = N_k(ξ) - N_{k+1}(ξ)`
(`envCubeNuIncrement`) are quadratic forms in the slope (`isSlopeQuadratic_envCubeMuMean`,
`isSlopeQuadratic_envCubeNuMean`), almost nonnegative by the approximate monotonicity of `E[-μ]`
(`exists_neg_le_envCubeMuIncrement`) and of `E[ν]` (`exists_neg_le_envCubeNuIncrement`). The
quantity `τ_k` of Armstrong and Dario (Section 5, before Lemma 5.4) is

`τ_k = ∑ᵢ (I^μ_k(eᵢ))₊ + ∑ᵢ (I^ν_k(ā⁻¹ eᵢ))₊` (`envCubeTau`), with `ā = envCubeAhom h`.

As in the unit case, a nonnegative quadratic form is controlled by its values on a basis, which
gives display (5.9) (`exists_envCubeMuIncrement_le`, `exists_envCubeNuIncrement_le`). The
statements are the unit ones with `(hd, hpc)` replaced by `h`; the conductances enter only through
the constants of the inputs (the factor `λ⁻¹` in the bound of `-μ`, and the constant `3^d / 2`
instead of `3^d / 4` in the monotonicity of `E[ν]`), which are existentially quantified here. The
defects bounded by `τ` are in `TauDefects`.
-/

open MeasureTheory Filter Topology LatticeProb LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External
open scoped ENNReal Classical Matrix

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- `q ↦ E[-μ(□_m, q)]` is quadratic. -/
theorem isSlopeQuadratic_envCubeMuMean [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (m : ℕ) : IsSlopeQuadratic (envCubeMuMean h m) := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have e : envCubeMuMean h m = fun q => ∫ a, (if PartitionEvent (openEdges a) ∧
      PartitionResolved (openEdges a) (⟨m, 0⟩ : TriadicCube d) then
        -envCubeMu a ⟨m, 0⟩ q else 0) ∂(environmentLaw d lam P₀ h.carried) := by
    funext q
    exact envCubeMuMean_eq_integral h m q
  rw [e]
  refine isSlopeQuadratic_integral (fun a => ?_)
    (fun η => integrable_neg_envCubeMu_indicator h _ η)
  by_cases hc : PartitionEvent (openEdges a) ∧
      PartitionResolved (openEdges a) (⟨m, 0⟩ : TriadicCube d)
  · simp only [if_pos hc]
    exact (isSlopeQuadratic_envCubeMu hd0 hc.1 hc.2).neg
  · simp only [if_neg hc]
    exact isSlopeQuadratic_zero

/-- `ξ ↦ E[ν(□_m, ξ)]` is quadratic. -/
theorem isSlopeQuadratic_envCubeNuMean [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (m : ℕ) : IsSlopeQuadratic (envCubeNuMean h m) :=
  isSlopeQuadratic_integral (fun a => isSlopeQuadratic_envCubeNu a _)
    (fun η => integrable_envCubeNu h.carried _ η)

/-- The increment `E[-μ(□_k, q)] - E[-μ(□_{k+1}, q)] = E[μ(□_{k+1}, q)] - E[μ(□_k, q)]`. -/
noncomputable def envCubeMuIncrement [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (k : ℕ) (q : Fin d → ℝ) : ℝ :=
  envCubeMuMean h k q - envCubeMuMean h (k + 1) q

/-- The increment `E[ν(□_k, ξ)] - E[ν(□_{k+1}, ξ)]`. -/
noncomputable def envCubeNuIncrement [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (k : ℕ) (ξ : Fin d → ℝ) : ℝ :=
  envCubeNuMean h k ξ - envCubeNuMean h (k + 1) ξ

/-- The part `∑ᵢ (E[μ(□_{k+1}, eᵢ)] - E[μ(□_k, eᵢ)])₊` of `τ_k` coming from `μ`. -/
noncomputable def envCubeMuTau [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (k : ℕ) : ℝ :=
  ∑ i : Fin d, max (envCubeMuIncrement h k (Pi.single i 1)) 0

/-- The part `∑ᵢ (E[ν(□_k, ā⁻¹ eᵢ)] - E[ν(□_{k+1}, ā⁻¹ eᵢ)])₊` of `τ_k` coming from `ν`. -/
noncomputable def envCubeNuTau [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (k : ℕ) : ℝ :=
  ∑ i : Fin d, max (envCubeNuIncrement h k ((envCubeAhom h)⁻¹ *ᵥ Pi.single i 1)) 0

/-- **The quantity `τ_k` of Armstrong and Dario** (Section 5, before Lemma 5.4), with
conductances. -/
noncomputable def envCubeTau [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (k : ℕ) : ℝ :=
  envCubeMuTau h k + envCubeNuTau h k

theorem envCubeMuTau_nonneg [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (k : ℕ) : 0 ≤ envCubeMuTau h k :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

theorem envCubeNuTau_nonneg [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (k : ℕ) : 0 ≤ envCubeNuTau h k :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

theorem envCubeTau_nonneg [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (k : ℕ) : 0 ≤ envCubeTau h k :=
  add_nonneg (envCubeMuTau_nonneg h k) (envCubeNuTau_nonneg h k)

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

/-- The increments of `E[-μ]` are almost nonnegative ((4.48)), with conductances. -/
theorem exists_neg_le_envCubeMuIncrement [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∀ (k : ℕ) (q : Fin d → ℝ),
      -(C * ((∑ i, |q i|) ^ 2 *
        (1 / √(√((3 : ℝ) ^ k)) + Real.exp (-c * (3 : ℝ) ^ k)))) ≤ envCubeMuIncrement h k q := by
  obtain ⟨C, hC, c, hc, H⟩ := exists_neg_le_envCubeMuIncrement_unif (lam := lam) h.two_le
    h.supercritical
  exact ⟨C, hC, c, hc, H P₀ h rfl⟩

/-- The increments of `E[ν]` are almost nonnegative, with conductances. -/
theorem exists_neg_le_envCubeNuIncrement [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (ξ : Fin d → ℝ),
      -(C * (∑ i, |ξ i|) ^ 2 / √3 ^ k) ≤ envCubeNuIncrement h k ξ := by
  obtain ⟨C, hC, H⟩ := exists_neg_le_envCubeNuIncrement_unif (lam := lam) h.two_le h.supercritical
  exact ⟨C, hC, H P₀ h rfl⟩

/-- **Display (5.9) for `μ`, uniformly**: `C` and `c` are chosen before `P₀`. -/
theorem exists_envCubeMuIncrement_le_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ 
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ (k : ℕ) (q : Fin d → ℝ),
      envCubeMuIncrement h k q ≤ d * (∑ i, q i ^ 2) *
        (envCubeMuTau h k + C * (1 / √(√((3 : ℝ) ^ k)) + Real.exp (-c * (3 : ℝ) ^ k))) := by
  obtain ⟨C, hC, c, hc, hlow⟩ := exists_neg_le_envCubeMuIncrement_unif hd hpc
  refine ⟨d * d * C, by positivity, c, hc, fun P₀ h hp k q => ?_⟩
  subst hp
  have hlow := hlow P₀ h rfl
  set ε := 1 / √(√((3 : ℝ) ^ k)) + Real.exp (-c * (3 : ℝ) ^ k) with hε
  have hε0 : 0 ≤ ε := by positivity
  set G : (Fin d → ℝ) → ℝ := fun x => envCubeMuIncrement h k x + C * ε * d * ∑ i, x i ^ 2
    with hG
  have hGq : IsSlopeQuadratic G :=
    ((isSlopeQuadratic_envCubeMuMean h k).sub (isSlopeQuadratic_envCubeMuMean h (k + 1))).add
      (isSlopeQuadratic_sum_sq.const_mul (C * ε * d))
  have hG0 : ∀ x, 0 ≤ G x := fun x => by
    have h1 := hlow k x
    have h2 := sq_sum_abs_le_card_mul x
    have h3 : C * ((∑ i, |x i|) ^ 2 * ε) ≤ C * ε * d * ∑ i, x i ^ 2 := by
      have := mul_le_mul_of_nonneg_left h2 (mul_nonneg hC hε0)
      nlinarith
    simp only [hG]
    linarith
  have hle := hGq.le_of_nonneg hG0 q
  have hsingle : ∀ i : Fin d, ∑ j, (Pi.single i 1 : Fin d → ℝ) j ^ 2 = 1 := fun i => by
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, sq, zero_mul])
      (by simp)]
    simp
  have hsum : ∑ i, G (Pi.single i 1) ≤ envCubeMuTau h k + d * d * C * ε := by
    simp only [hG, hsingle, mul_one, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have : ∑ i : Fin d, envCubeMuIncrement h k (Pi.single i 1) ≤ envCubeMuTau h k :=
      Finset.sum_le_sum fun i _ => le_max_left _ _
    nlinarith
  have hq0 : 0 ≤ (d : ℝ) * ∑ i, q i ^ 2 := by positivity
  have hGq' : envCubeMuIncrement h k q ≤ G q := by
    simp only [hG]
    have : 0 ≤ C * ε * d * ∑ i, q i ^ 2 := by positivity
    linarith
  calc envCubeMuIncrement h k q ≤ G q := hGq'
    _ ≤ d * (∑ i, q i ^ 2) * ∑ i, G (Pi.single i 1) := hle
    _ ≤ d * (∑ i, q i ^ 2) * (envCubeMuTau h k + d * d * C * ε) :=
        mul_le_mul_of_nonneg_left hsum hq0

/-- **Display (5.9) for `μ`** (with conductances):
`E[μ(□_{k+1}, q)] - E[μ(□_k, q)] ≤ d |q|² (τ^μ_k + C (3^{-k/4} + exp(-c 3ᵏ)))`. -/
theorem exists_envCubeMuIncrement_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∀ (k : ℕ) (q : Fin d → ℝ),
      envCubeMuIncrement h k q ≤ d * (∑ i, q i ^ 2) *
        (envCubeMuTau h k + C * (1 / √(√((3 : ℝ) ^ k)) + Real.exp (-c * (3 : ℝ) ^ k))) := by
  obtain ⟨C, hC, c, hc, H⟩ :=
    exists_envCubeMuIncrement_le_unif (lam := lam) h.two_le h.supercritical
  exact ⟨C, hC, c, hc, H P₀ h rfl⟩

/-- Under a lower bound `σ_lo` on the scalar `σ` with `ā = σ I`, the inverse is `σ⁻¹ I`. -/
theorem envCubeAhom_inv_eq_smul_one [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) {σlo : ℝ}
    (hb : ∀ σ : ℝ, envCubeAhom h = σ • (1 : Matrix (Fin d) (Fin d) ℝ) → σlo ≤ σ) :
    ∃ σ : ℝ, 0 < σ ∧ σlo ≤ σ ∧ (envCubeAhom h)⁻¹ = σ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  obtain ⟨σ, hσ, hA⟩ := exists_envCubeAhom_eq_smul_one h
  refine ⟨σ, hσ, hb σ hA, ?_⟩
  rw [hA]
  refine Matrix.inv_eq_right_inv ?_
  rw [smul_mul_assoc, one_mul, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]

/-- `∑ᵢ |ā⁻¹ eᵢ|² ≤ d / σ_lo²`, from the lower bound `σ_lo > 0` on the scalar `σ` of `ā = σ I`. -/
theorem sum_sq_envCubeAhom_inv_mulVec_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) {σlo : ℝ} (hσlo : 0 < σlo)
    (hb : ∀ σ : ℝ, envCubeAhom h = σ • (1 : Matrix (Fin d) (Fin d) ℝ) → σlo ≤ σ) :
    ∑ i : Fin d, ∑ j, ((envCubeAhom h)⁻¹ *ᵥ (Pi.single i 1 : Fin d → ℝ)) j ^ 2 ≤
      d / σlo ^ 2 := by
  obtain ⟨σ, hσ, hlo, hinv⟩ := envCubeAhom_inv_eq_smul_one h hb
  rw [hinv]
  have e : ∀ i : Fin d, ∑ j, ((σ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ
      (Pi.single i 1 : Fin d → ℝ)) j ^ 2 = σ⁻¹ ^ 2 := fun i => by
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, mul_pow]
    rw [← Finset.mul_sum, sum_sq_single_eq, mul_one]
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [inv_pow, div_eq_mul_inv]
  gcongr

/-- `∑ᵢ ∑ⱼ |(ā⁻¹)ᵢⱼ| ≤ d / σ_lo`, from the lower bound `σ_lo > 0` on the scalar of `ā = σ I`. -/
theorem sum_sum_abs_envCubeAhom_inv_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) {σlo : ℝ} (hσlo : 0 < σlo)
    (hb : ∀ σ : ℝ, envCubeAhom h = σ • (1 : Matrix (Fin d) (Fin d) ℝ) → σlo ≤ σ) :
    ∑ i, ∑ j, |(envCubeAhom h)⁻¹ i j| ≤ d / σlo := by
  obtain ⟨σ, hσ, hlo, hinv⟩ := envCubeAhom_inv_eq_smul_one h hb
  rw [hinv]
  have e : ∀ i : Fin d, ∑ j, |(σ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) i j| = σ⁻¹ := fun i => by
    rw [Finset.sum_eq_single i]
    · simp [abs_of_pos (inv_pos.2 hσ)]
    · intro j _ hj
      simp [Matrix.one_apply_ne (Ne.symm hj)]
    · simp
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [div_eq_mul_inv]
  gcongr

/-- **Display (5.9) for `ν`, uniformly**: `C` is chosen before `P₀`. -/
theorem exists_envCubeNuIncrement_le_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ (k : ℕ) (q : Fin d → ℝ),
      envCubeNuIncrement h k ((envCubeAhom h)⁻¹ *ᵥ q) ≤ d * (∑ i, q i ^ 2) *
        (envCubeNuTau h k + C / √3 ^ k) := by
  obtain ⟨C, hC, hlow⟩ := exists_neg_le_envCubeNuIncrement_unif hd hpc
  obtain ⟨σlo, σhi, hσlo, hσb⟩ := envCubeAhom_bounds_unif (lam := lam) hd hpc
  refine ⟨C * d * (d / σlo ^ 2), by positivity, fun P₀ h hp k q => ?_⟩
  subst hp
  have hlow := hlow P₀ h rfl
  have hS₂le := sum_sq_envCubeAhom_inv_mulVec_le h hσlo (fun σ hσ => (hσb P₀ h rfl σ hσ).1)
  set B := (envCubeAhom h)⁻¹ with hB
  set S₂ := ∑ i : Fin d, ∑ j, (B *ᵥ Pi.single i 1) j ^ 2 with hS₂
  have hS₂0 : 0 ≤ S₂ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  set ε := 1 / √3 ^ k with hε
  have hε0 : 0 ≤ ε := by positivity
  set G : (Fin d → ℝ) → ℝ := fun x => envCubeNuIncrement h k x + C * ε * d * ∑ i, x i ^ 2
    with hG
  have hGq : IsSlopeQuadratic G :=
    ((isSlopeQuadratic_envCubeNuMean h k).sub (isSlopeQuadratic_envCubeNuMean h (k + 1))).add
      (isSlopeQuadratic_sum_sq.const_mul (C * ε * d))
  have hG0 : ∀ x, 0 ≤ G x := fun x => by
    have h1 := hlow k x
    have h2 := sq_sum_abs_le_card_mul x
    have h3 : C * (∑ i, |x i|) ^ 2 / √3 ^ k ≤ C * ε * d * ∑ i, x i ^ 2 := by
      have e : C * (∑ i, |x i|) ^ 2 / √3 ^ k = C * ε * (∑ i, |x i|) ^ 2 := by
        rw [hε]
        ring
      rw [e]
      have := mul_le_mul_of_nonneg_left h2 (mul_nonneg hC hε0)
      nlinarith
    simp only [hG]
    linarith
  have hle := (hGq.comp_mulVec B).le_of_nonneg (fun x => hG0 _) q
  have hsum : ∑ i, G (B *ᵥ Pi.single i 1) ≤ envCubeNuTau h k + C * ε * d * S₂ := by
    simp only [hG, Finset.sum_add_distrib]
    have h1 : ∑ i : Fin d, envCubeNuIncrement h k (B *ᵥ Pi.single i 1) ≤
        envCubeNuTau h k := Finset.sum_le_sum fun i _ => le_max_left _ _
    have e : ∑ i : Fin d, C * ε * d * ∑ j, (B *ᵥ Pi.single i 1) j ^ 2 = C * ε * d * S₂ := by
      rw [hS₂, Finset.mul_sum]
    linarith
  have hq0 : 0 ≤ (d : ℝ) * ∑ i, q i ^ 2 := by positivity
  calc envCubeNuIncrement h k (B *ᵥ q) ≤ G (B *ᵥ q) := by
        simp only [hG]
        have : 0 ≤ C * ε * d * ∑ i, (B *ᵥ q) i ^ 2 := by positivity
        linarith
    _ ≤ d * (∑ i, q i ^ 2) * ∑ i, G (B *ᵥ Pi.single i 1) := hle
    _ ≤ d * (∑ i, q i ^ 2) * (envCubeNuTau h k + C * ε * d * S₂) :=
        mul_le_mul_of_nonneg_left hsum hq0
    _ ≤ d * (∑ i, q i ^ 2) * (envCubeNuTau h k + C * d * (d / σlo ^ 2) / √3 ^ k) := by
        refine mul_le_mul_of_nonneg_left ?_ hq0
        have e : C * ε * d * S₂ = C * d * S₂ / √3 ^ k := by
          rw [hε]
          ring
        have : C * d * S₂ / √3 ^ k ≤ C * d * (d / σlo ^ 2) / √3 ^ k := by gcongr
        linarith

/-- **Display (5.9) for `ν`** (with conductances):
`E[ν(□_k, ā⁻¹ q)] - E[ν(□_{k+1}, ā⁻¹ q)] ≤ d |q|² (τ^ν_k + C 3^{-k/2})`. -/
theorem exists_envCubeNuIncrement_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (q : Fin d → ℝ),
      envCubeNuIncrement h k ((envCubeAhom h)⁻¹ *ᵥ q) ≤ d * (∑ i, q i ^ 2) *
        (envCubeNuTau h k + C / √3 ^ k) := by
  obtain ⟨C, hC, H⟩ := exists_envCubeNuIncrement_le_unif (lam := lam) h.two_le h.supercritical
  exact ⟨C, hC, H P₀ h rfl⟩

theorem envCubeMuMean_sub_eq_sum [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) {n m : ℕ} (hnm : n ≤ m) (q : Fin d → ℝ) :
    envCubeMuMean h n q - envCubeMuMean h m q =
      ∑ k ∈ Finset.Ico n m, envCubeMuIncrement h k q := by
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ m hnm ih =>
    rw [Finset.sum_Ico_succ_top hnm, ← ih]
    unfold envCubeMuIncrement
    ring

theorem envCubeNuMean_sub_eq_sum [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) {n m : ℕ} (hnm : n ≤ m) (ξ : Fin d → ℝ) :
    envCubeNuMean h n ξ - envCubeNuMean h m ξ =
      ∑ k ∈ Finset.Ico n m, envCubeNuIncrement h k ξ := by
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ m hnm ih =>
    rw [Finset.sum_Ico_succ_top hnm, ← ih]
    unfold envCubeNuIncrement
    ring

end Rigidity.Conductance
