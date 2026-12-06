import PercolationClusterHomogenization.Proofs.Conductance.RhoSubadditiveEnv
import PercolationClusterHomogenization.Proofs.Conductance.ConvergenceRateEnv
import PercolationClusterHomogenization.Proofs.Conductance.ConvergenceRateTwo
import PercolationClusterHomogenization.Proofs.Conductance.UniformBoundsEnv
import PercolationClusterHomogenization.Proofs.Conductance.AhomInvUnifEnv
import PercolationClusterHomogenization.Proofs.Conductance.OmegaRateLemmasEnv
import PercolationClusterHomogenization.Proofs.Conductance.Integrability
import PercolationClusterHomogenization.Proofs.Cluster.GeneralOmegaSupRate

/-!
# The rate of `ρ(□_n)`: sums control suprema, with conductances

The weighted analogue of the first half of `Proofs/Cluster/GeneralOmegaSupRate.lean` (Step 4 of
the proof of Lemma 5.10 of Armstrong and Dario). For `ω(U, q) = ν(U, ā⁻¹ q) - μ(U, q) -
q · ā⁻¹ q` (`envCubeOmega`) and `ρ(U) = sup_q |q|⁻² ω(U, q)₊` (`envCubeRho`), `ā = envCubeAhom h`:

* on the partition event and for a resolved cube, `ρ(U) ≤ d ∑ⱼ ω(U, eⱼ) + d³ S Y(U)`, with the
  weighted comparison error `Y = envCubeComparisonError` (`envCubeRho_le_of_resolved`);
* off the resolution of `U`, `ρ(U) = 0` (`envCubeRho_le_zero_of_not`);
* the comparison error is bounded by an affine function of the face and margin sizes
  (`envCubeComparisonError_le`);
* `E[ω(□_n, q)]` is bounded by the weighted means (`integral_envCubeOmega_le`), and `E[ω(□_n, eⱼ)]`
  decays geometrically from the bound of Lemma 5.9
  (`exists_sum_integral_envCubeOmega_single_le_of_decay`, in the `_of_decay` form: the inputs are
  the constants `C₉ σ₉ ρ₉ N₉` and `h59`).

λ changes: the unit comparison error `2 · 3^d √(d M/|U|)` is `4 d √(3^d λ⁻¹ M/|U|)` (it is
`envCubeComparisonError`), so `envCubeComparisonError_le` has `2 d (1/t + t · 3^d λ⁻¹ M/|U|)` in
place of `3^d (1/t + t · d M/|U|)`. Everything else is unchanged; `S` is a hypothesis.
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped BigOperators Classical ENNReal Matrix

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1} {P₀ : ProbabilityMeasure ℝ} {a : Environment d lam}

/-- The environment law of a source assumption. -/
local notation "envP " h:max => environmentLaw _ _ _ (SourceAssumptions.carried h)

/-- **Sums control suprema** (Armstrong and Dario, Step 4 of the proof of Lemma 5.10, every
dimension): on the partition event and for a resolved cube,
`ρ(U) ≤ d ∑ⱼ ω(U, eⱼ) + d³ S Y(U)`. -/
theorem envCubeRho_le_of_resolved [NeZero d] (h : SourceAssumptions d lam P₀)
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d}
    (hU : PartitionResolved (openEdges a) U) {S : ℝ} (hS0 : 0 ≤ S)
    (hS : ∀ v : Fin d → ℝ, ∑ i, |((envCubeAhom h)⁻¹ *ᵥ v) i| ≤ S * ∑ i, |v i|) :
    envCubeRho h a U ≤ d * ∑ j, envCubeOmega h a U (Pi.single j 1) +
      d ^ 3 * S * envCubeComparisonError a U := by
  set K : ℝ := d * S * envCubeComparisonError a U with hK
  have hK0 : 0 ≤ K :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hS0) (envCubeComparisonError_nonneg a U)
  have hg := (isSlopeQuadratic_envCubeOmega h a U).add_mul_sum_sq K
  have hg0 : ∀ q : Fin d → ℝ, 0 ≤ envCubeOmega h a U q + K * ∑ i, q i ^ 2 := fun q => by
    have := neg_le_envCubeOmega h hP hU hS q
    linarith
  have hsingle : ∀ j : Fin d, ∑ i, (Pi.single j 1 : Fin d → ℝ) i ^ 2 = 1 := fun j => by
    rw [Finset.sum_eq_single j (fun i _ hij => by simp [hij]) (by simp)]
    simp
  set T : ℝ := ∑ j, envCubeOmega h a U (Pi.single j 1) + d * K with hT
  have hsum : ∑ j, (envCubeOmega h a U (Pi.single j 1) +
      K * ∑ i, (Pi.single j 1 : Fin d → ℝ) i ^ 2) = T := by
    simp only [hsingle, mul_one, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hT]
  have hT0 : 0 ≤ T := by
    rw [← hsum]
    exact Finset.sum_nonneg fun j _ => hg0 _
  have hB : d * ∑ j, envCubeOmega h a U (Pi.single j 1) + d ^ 3 * S * envCubeComparisonError a U =
      d * T := by
    rw [hT, hK]
    ring
  rw [hB]
  refine envCubeRho_le_of_forall h (mul_nonneg (Nat.cast_nonneg d) hT0) fun q => ?_
  have hle := hg.le_of_nonneg hg0 q
  beta_reduce at hle
  rw [hsum] at hle
  have hq0 : 0 ≤ ∑ i, q i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (q i)
  refine max_le ?_ (mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hT0) hq0)
  nlinarith [mul_nonneg hK0 hq0]

/-- `ā (ā⁻¹ q) = q`. -/
theorem envCubeAhom_mulVec_inv_mulVec [NeZero d] (h : SourceAssumptions d lam P₀) (q : Fin d → ℝ) :
    envCubeAhom h *ᵥ ((envCubeAhom h)⁻¹ *ᵥ q) = q := by
  obtain ⟨σ, hσ, hA⟩ := exists_envCubeAhom_eq_smul_one h
  rw [hA, inv_smul_one_eq hσ.ne', Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]

/-- Off the event that the partition exists and resolves `U`, `ω(U, q) = -q · ā⁻¹ q`. -/
theorem envCubeOmega_eq_of_not [NeZero d] (h : SourceAssumptions d lam P₀) {U : TriadicCube d}
    (hn : ¬ (PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) U))
    (q : Fin d → ℝ) :
    envCubeOmega h a U q = -∑ i, q i * ((envCubeAhom h)⁻¹ *ᵥ q) i := by
  simp only [envCubeOmega, if_neg hn, add_zero, zero_sub]

/-- Off the event that the partition exists and resolves `U`, `ρ(U) = 0`. -/
theorem envCubeRho_le_zero_of_not [NeZero d] (h : SourceAssumptions d lam P₀) {U : TriadicCube d}
    (hn : ¬ (PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) U)) :
    envCubeRho h a U ≤ 0 := by
  refine envCubeRho_le_of_forall h le_rfl fun q => ?_
  rw [zero_mul, envCubeOmega_eq_of_not h hn]
  exact max_le (neg_nonpos.2 (sum_mul_inv_envCubeAhom_mulVec_nonneg h q)) le_rfl

/-- **The comparison error is bounded by an affine function of the face and margin sizes**
(with conductances): `Y(U) ≤ 3^{-n} + (2d 3^{(d-1)n} + ∑_{∂U} size²)/(2|U|) +
2d (3^{-n/2} + 3^{n/2} 3^d λ⁻¹ M(U)/|U|)`, `n` the scale of `U`. -/
theorem envCubeComparisonError_le (a : Environment d lam) (U : TriadicCube d) :
    envCubeComparisonError a U ≤
      1 / (3 : ℝ) ^ U.scale + (2 * d * (U.toIntegerCube.size : ℝ) ^ (d - 1) +
        faceSizeSqSum (openEdges a) U) / (2 * U.latticeVolume) +
      2 * d * (1 / √((3 : ℝ) ^ U.scale) +
        √((3 : ℝ) ^ U.scale) * (3 ^ d * (lam : ℝ)⁻¹ * marginSizeSum (openEdges a) U /
          U.latticeVolume)) := by
  have hV := U.latticeVolume_pos
  have hlam : 0 < (lam : ℝ) := lam.2.1
  have hF0 := faceSizeSum_nonneg (openEdges a) U
  have hFq0 := faceSizeSqSum_nonneg (openEdges a) U
  have hM0 := marginSizeSum_nonneg (openEdges a) U
  set c : ℝ := 2 * d * (U.toIntegerCube.size : ℝ) ^ (d - 1) with hc
  have hc0 : 0 ≤ c := by positivity
  have hF : faceSizeSum (openEdges a) U ≤ (c + faceSizeSqSum (openEdges a) U) / 2 := by
    have h := faceSizeSum_sq_le (openEdges a) U
    rw [← hc] at h
    have h2 : faceSizeSum (openEdges a) U ^ 2 ≤ ((c + faceSizeSqSum (openEdges a) U) / 2) ^ 2 := by
      nlinarith [sq_nonneg (c - faceSizeSqSum (openEdges a) U)]
    exact (sq_le_sq₀ hF0 (by positivity)).1 h2
  set x : ℝ := 3 ^ d * (lam : ℝ)⁻¹ * marginSizeSum (openEdges a) U / U.latticeVolume with hx
  have hx0 : 0 ≤ x := by positivity
  set t : ℝ := √((3 : ℝ) ^ U.scale) with htdef
  have ht : 0 < t := Real.sqrt_pos.2 (by positivity)
  have hsq : 2 * √x ≤ 1 / t + t * x := by
    have h := two_mul_le_one_div_add_mul_sq (s := √x) ht
    rwa [Real.sq_sqrt hx0] at h
  have k1 : faceSizeSum (openEdges a) U / U.latticeVolume ≤
      (c + faceSizeSqSum (openEdges a) U) / (2 * U.latticeVolume) := by
    rw [div_le_div_iff₀ hV (by positivity)]
    nlinarith
  have k2 : 4 * d * √x ≤ 2 * d * (1 / t + t * x) := by
    have h := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 2 * d)
    linarith
  unfold envCubeComparisonError
  rw [← hx]
  linarith

/-- `1{P, U res} ν(U, p)` is integrable under the environment law. -/
theorem integrable_envCubeNu_indicator [NeZero d] (h : SourceAssumptions d lam P₀)
    (U : TriadicCube d) (p : Fin d → ℝ) :
    Integrable (fun a : Environment d lam =>
      if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) U then
        envCubeNu a U p else 0) (envP h) := by
  refine (integrable_envCubeNu h.carried U p).mono'
    ((Measurable.ite (measurableSet_envPartitionEvent_resolved U) (measurable_envCubeNu U _)
      measurable_const).aestronglyMeasurable) (ae_of_all _ fun a => ?_)
  split_ifs
  · rw [Real.norm_eq_abs, abs_of_nonneg (envCubeNu_nonneg _ _ _)]
  · rw [norm_zero]
    exact envCubeNu_nonneg _ _ _

/-- `ω(U, q)` is integrable. -/
theorem integrable_envCubeOmega [NeZero d] (h : SourceAssumptions d lam P₀) (U : TriadicCube d)
    (q : Fin d → ℝ) : Integrable (fun a => envCubeOmega h a U q) (envP h) :=
  ((integrable_envCubeNu_indicator h U _).add
    (integrable_neg_envCubeMu_indicator h U q)).sub (integrable_const _)

/-- `E[ω(□_n, q)] ≤ E[ν(□_n, ā⁻¹ q)] + E[-μ(□_n, q); P, □_n res] - q · ā⁻¹ q`. -/
theorem integral_envCubeOmega_le [NeZero d] (h : SourceAssumptions d lam P₀) (n : ℕ)
    (q : Fin d → ℝ) :
    ∫ a, envCubeOmega h a ⟨n, 0⟩ q ∂(envP h) ≤
      envCubeNuMean h n ((envCubeAhom h)⁻¹ *ᵥ q) + envCubeMuMean h n q -
        ∑ i, q i * ((envCubeAhom h)⁻¹ *ᵥ q) i := by
  haveI := isProbabilityMeasure_environmentLaw (d := d) h.carried
  set E : TriadicCube d := ⟨n, 0⟩ with hE
  have iν := integrable_envCubeNu_indicator h E ((envCubeAhom h)⁻¹ *ᵥ q)
  have iμ := integrable_neg_envCubeMu_indicator h E q
  have hval : ∫ a, envCubeOmega h a E q ∂(envP h) =
      (∫ a, (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) E then
        envCubeNu a E ((envCubeAhom h)⁻¹ *ᵥ q) else 0) ∂(envP h)) +
      (∫ a, (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) E then
        -envCubeMu a E q else 0) ∂(envP h)) - ∑ i, q i * ((envCubeAhom h)⁻¹ *ᵥ q) i := by
    have iνμ : Integrable (fun a : Environment d lam =>
        (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) E then
          envCubeNu a E ((envCubeAhom h)⁻¹ *ᵥ q) else 0) +
        (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) E then
          -envCubeMu a E q else 0)) (envP h) := iν.add iμ
    simp only [envCubeOmega]
    rw [integral_sub iνμ (integrable_const _), integral_add iν iμ, integral_const,
      probReal_univ, one_smul]
  rw [hval, integral_neg_envCubeMu_indicator_eq_envCubeMuMean h n q]
  have hle : ∫ a, (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) E then
      envCubeNu a E ((envCubeAhom h)⁻¹ *ᵥ q) else 0) ∂(envP h) ≤
      envCubeNuMean h n ((envCubeAhom h)⁻¹ *ᵥ q) :=
    integral_mono iν (integrable_envCubeNu h.carried _ _) fun a => by
      dsimp only
      split_ifs
      · exact le_rfl
      · exact envCubeNu_nonneg _ _ _
  linarith

/-- **A uniform bound on `∑ⱼ E[ω(□_m, eⱼ)]`**: by `integral_envCubeOmega_le`, `E[ν] ≤ d |ξ|₁²`,
`E[-μ] ≤ C |q|₁²` (`exists_envCubeMuMean_le_unif`), `ā⁻¹ = t I` with `t ≤ s₀` and `q · ā⁻¹ q ≥ 0`. -/
theorem exists_sum_integral_envCubeOmega_single_le_unif [NeZero d] (hd : 2 ≤ d)
    {prob : unitInterval} (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ U : ℝ, ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ m : ℕ,
      ∑ j, ∫ a, envCubeOmega h a ⟨m, 0⟩ (Pi.single j 1) ∂(envP h) ≤ U := by
  obtain ⟨s₀, hs₀, hinvs⟩ := exists_envCubeAhom_inv_scalar_unif (lam := lam) hd hpc
  obtain ⟨Cm, hCm, hmean⟩ := exists_envCubeMuMean_le_unif (lam := lam) hd hpc
  refine ⟨d * (d * s₀ ^ 2 + Cm), fun P₀ h hp m => ?_⟩
  obtain ⟨t, ht0, hts, htA⟩ := hinvs P₀ h hp
  have hj : ∀ j : Fin d, ∫ a, envCubeOmega h a ⟨m, 0⟩ (Pi.single j 1) ∂(envP h) ≤
      d * s₀ ^ 2 + Cm := fun j => by
    have h1 := integral_envCubeOmega_le h m (Pi.single j 1)
    have h2 := envCubeNuMean_le h m ((envCubeAhom h)⁻¹ *ᵥ Pi.single j 1)
    have hsa : ∑ i, |((envCubeAhom h)⁻¹ *ᵥ (Pi.single j 1 : Fin d → ℝ)) i| = t := by
      rw [htA, Matrix.smul_mulVec, Matrix.one_mulVec]
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht0]
      rw [← Finset.mul_sum, sum_abs_single_eq, mul_one]
    rw [hsa] at h2
    have h3 := (hmean P₀ h hp m (Pi.single j 1)).2
    rw [sum_abs_single_eq, one_pow, mul_one] at h3
    have h4 := sum_mul_inv_envCubeAhom_mulVec_nonneg h (Pi.single j 1)
    have h5 : (d : ℝ) * t ^ 2 ≤ d * s₀ ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le hts 2) (Nat.cast_nonneg d)
    linarith
  calc ∑ j, ∫ a, envCubeOmega h a ⟨m, 0⟩ (Pi.single j 1) ∂(envP h)
      ≤ ∑ _j : Fin d, (d * s₀ ^ 2 + Cm) := Finset.sum_le_sum fun j _ => hj j
    _ = d * (d * s₀ ^ 2 + Cm) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Display (5.4) for `ω`, uniformly in the law**: from the bound of Lemma 5.9,
`∑ⱼ E[ω(□_n, eⱼ)] ≤ K lⁿ` for every `n`, with `K`, `l` chosen before the law. -/
theorem exists_sum_integral_envCubeOmega_single_le_of_decay_unif [NeZero d] (hd : 2 ≤ d)
    {prob : unitInterval} (hpc : criticalProbability d < (prob : ℝ))
    {C₉ σ₉ ρ₉ : ℝ} {N₉ : ℕ}
    (hC₉ : 0 ≤ C₉) (hσ₉ : 0 ≤ σ₉) (hσ₉1 : σ₉ < 1) (hρ₉ : 0 ≤ ρ₉) (hρ₉1 : ρ₉ < 1) :
    ∃ K l : ℝ, 0 ≤ K ∧ 0 < l ∧ l < 1 ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → (∀ n, N₉ ≤ n → envCubeOmegaD h n ≤
        C₉ * σ₉ ^ n + C₉ * ∑ l ∈ Finset.range (n + 1), ρ₉ ^ (n - l) * envCubeTau h l) →
      ∀ n : ℕ, ∑ j, ∫ a, envCubeOmega h a ⟨n, 0⟩ (Pi.single j 1) ∂(envP h) ≤ K * l ^ n := by
  obtain ⟨Kμ, lμ, hKμ, hlμ0, hlμ1, Nμ, hμ⟩ :=
    exists_abs_envCubeMuMean_sub_le_of_decay_unif hd hpc hC₉ hσ₉ hσ₉1 hρ₉ hρ₉1 (N₉ := N₉)
  obtain ⟨Kν, lν, hKν, hlν0, hlν1, Nν, hν⟩ :=
    exists_abs_envCubeNuMean_sub_le_of_decay_unif hd hpc hC₉ hσ₉ hσ₉1 hρ₉ hρ₉1 (N₉ := N₉)
  obtain ⟨s₀, hs₀, hinvs⟩ := exists_envCubeAhom_inv_scalar_unif (lam := lam) hd hpc
  obtain ⟨U, hU⟩ := exists_sum_integral_envCubeOmega_single_le_unif (lam := lam) hd hpc
  set l := max lμ lν with hl
  have hl0 : 0 < l := lt_max_of_lt_left hlμ0
  have hl1 : l < 1 := max_lt hlμ1 hlν1
  set N := max Nμ Nν with hN
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (d : ℝ) * s₀ ^ 2 := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : ℝ, B₀ = ∑ m ∈ Finset.range N, max U 0 := ⟨_, rfl⟩
  have hB₀0 : 0 ≤ B₀ := by
    rw [hB₀]
    exact Finset.sum_nonneg fun _ _ => le_max_right _ _
  refine ⟨d * Kμ + Kν * W + B₀ / l ^ N, l, by positivity, hl0, hl1,
    fun P₀ h hp h59 n => ?_⟩
  obtain ⟨t, ht0, hts, htA⟩ := hinvs P₀ h hp
  set Wh := ∑ j : Fin d, ∑ i, ((envCubeAhom h)⁻¹ *ᵥ Pi.single j 1) i ^ 2 with hWh
  have hWhW : Wh ≤ W := by
    rw [hWh, htA, sum_sum_sq_mulVec_single_smul_one, hW]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le hts 2) (Nat.cast_nonneg d)
  have hlN : 0 < l ^ N := pow_pos hl0 N
  have hA0 : 0 ≤ (d * Kμ + Kν * W) * l ^ n := by positivity
  have hB1 : 0 ≤ B₀ / l ^ N * l ^ n := by positivity
  by_cases hn : N ≤ n
  · have hj : ∀ j : Fin d, ∫ a, envCubeOmega h a ⟨n, 0⟩ (Pi.single j 1) ∂(envP h) ≤
        Kμ * l ^ n +
          Kν * (∑ i, ((envCubeAhom h)⁻¹ *ᵥ Pi.single j 1) i ^ 2) * l ^ n := by
      intro j
      have h1 := integral_envCubeOmega_le h n (Pi.single j 1)
      have h2 := hμ P₀ h hp h59 n (le_of_max_le_left hn) (Pi.single j 1)
      have h3 := hν P₀ h hp h59 n (le_of_max_le_right hn) ((envCubeAhom h)⁻¹ *ᵥ Pi.single j 1)
      rw [envCubeAhom_mulVec_inv_mulVec h] at h3
      rw [sum_sq_single_one, mul_one] at h2
      have hcomm : ∑ i, ((envCubeAhom h)⁻¹ *ᵥ Pi.single j 1) i *
          (Pi.single j 1 : Fin d → ℝ) i =
          ∑ i, (Pi.single j 1 : Fin d → ℝ) i * ((envCubeAhom h)⁻¹ *ᵥ Pi.single j 1) i :=
        Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hcomm] at h3
      have hlμ : lμ ^ n ≤ l ^ n := pow_le_pow_left₀ hlμ0.le (le_max_left _ _) n
      have hlν : lν ^ n ≤ l ^ n := pow_le_pow_left₀ hlν0.le (le_max_right _ _) n
      have a1 := le_abs_self (envCubeMuMean h n (Pi.single j 1) - 1 / 2 *
        ∑ i, (Pi.single j 1 : Fin d → ℝ) i * ((envCubeAhom h)⁻¹ *ᵥ Pi.single j 1) i)
      have a2 := le_abs_self (envCubeNuMean h n ((envCubeAhom h)⁻¹ *ᵥ Pi.single j 1) - 1 / 2 *
        ∑ i, (Pi.single j 1 : Fin d → ℝ) i * ((envCubeAhom h)⁻¹ *ᵥ Pi.single j 1) i)
      have k1 : Kμ * lμ ^ n ≤ Kμ * l ^ n := mul_le_mul_of_nonneg_left hlμ hKμ
      have k2 : Kν * (∑ i, ((envCubeAhom h)⁻¹ *ᵥ Pi.single j 1) i ^ 2) * lν ^ n ≤
          Kν * (∑ i, ((envCubeAhom h)⁻¹ *ᵥ Pi.single j 1) i ^ 2) * l ^ n :=
        mul_le_mul_of_nonneg_left hlν (by positivity)
      linarith
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hj j
    have e : ∑ j : Fin d, (Kμ * l ^ n +
        Kν * (∑ i, ((envCubeAhom h)⁻¹ *ᵥ Pi.single j 1) i ^ 2) * l ^ n) =
        (d * Kμ + Kν * Wh) * l ^ n := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum, hWh]
      ring
    rw [e] at hsum
    have hW1 : (d * Kμ + Kν * Wh) * l ^ n ≤ (d * Kμ + Kν * W) * l ^ n :=
      mul_le_mul_of_nonneg_right (by gcongr) (pow_nonneg hl0.le n)
    nlinarith
  · have hn' : n < N := not_le.1 hn
    have h1 : ∑ j, ∫ a, envCubeOmega h a ⟨n, 0⟩ (Pi.single j 1) ∂(envP h) ≤ B₀ :=
      (hU P₀ h hp n).trans ((le_max_left U 0).trans (hB₀ ▸ Finset.single_le_sum
        (f := fun _ : ℕ => max U 0) (fun _ _ => le_max_right _ _) (Finset.mem_range.2 hn')))
    have h2 : B₀ ≤ B₀ / l ^ N * l ^ n := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlN]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hl0.le hl1.le hn'.le) hB₀0
    nlinarith


/-- **Display (5.4) for `ω`**: from the bound of Lemma 5.9,
`∑ⱼ E[ω(□_n, eⱼ)] ≤ K lⁿ` for every `n`. -/
theorem exists_sum_integral_envCubeOmega_single_le_of_decay [NeZero d]
    (h : SourceAssumptions d lam P₀) {C₉ σ₉ ρ₉ : ℝ} {N₉ : ℕ}
    (hC₉ : 0 ≤ C₉) (hσ₉ : 0 ≤ σ₉) (hσ₉1 : σ₉ < 1) (hρ₉ : 0 ≤ ρ₉) (hρ₉1 : ρ₉ < 1)
    (h59 : ∀ n, N₉ ≤ n → envCubeOmegaD h n ≤
      C₉ * σ₉ ^ n + C₉ * ∑ l ∈ Finset.range (n + 1), ρ₉ ^ (n - l) * envCubeTau h l) :
    ∃ K l : ℝ, 0 ≤ K ∧ 0 < l ∧ l < 1 ∧ ∀ n : ℕ,
      ∑ j, ∫ a, envCubeOmega h a ⟨n, 0⟩ (Pi.single j 1) ∂(envP h) ≤ K * l ^ n := by
  obtain ⟨K, l, hK, hl0, hl1, hN⟩ :=
    exists_sum_integral_envCubeOmega_single_le_of_decay_unif (lam := lam) h.two_le
      h.supercritical hC₉ hσ₉ hσ₉1 hρ₉ hρ₉1 (N₉ := N₉)
  exact ⟨K, l, hK, hl0, hl1, fun n => hN P₀ h rfl h59 n⟩

end Rigidity.Conductance
