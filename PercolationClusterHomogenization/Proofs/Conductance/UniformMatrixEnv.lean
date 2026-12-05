import PercolationClusterHomogenization.Proofs.Conductance.UniformBoundsEnv
import PercolationClusterHomogenization.Proofs.Conductance.FiniteVolumeOmega
import PercolationClusterHomogenization.Proofs.Conductance.MuDuality

/-!
# Display (5.22) with conductances, uniformly in the law `P₀`

The constants `c`, `C` and the scale `N` of `exists_envCubeAhomInvFinite_bounds` are chosen from
`d`, `λ` and a fixed `prob : unitInterval` with `criticalProbability d < prob` before `P₀` (carried
by `{0} ∪ [λ, 1]`, with `openProbability P₀ = prob`) is given. The limit of the unit statement is
replaced by the duality inequality `exists_sum_mul_le_envCubeMuMean_add_envCubeNuMean_unif`
(whose proof is that of the original with the unit lemmas applied at `prob` first), the bound
`E[ν(□_n, ξ)] ≤ d |ξ|₁²` (`envCubeNuMean_le`) and the homogeneity of `q ↦ E[-μ(□_n, q)]`:
for a normalized `q`, the slope `ξ = q / (2 d²)` gives `E[-μ(□_n, q)] ≥ 1 / (8 d²)` for `n ≥ N`.
`exists_envCubeAhomInvFinite_mul_envCubeAhomFinite_unif` is the uniform invertibility.
-/

open MeasureTheory Filter Topology LatticeProb LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External
open scoped Classical ENNReal Matrix

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **The duality inequality in expectation, uniformly**: `C` and `c` are chosen before `P₀`. -/
theorem exists_sum_mul_le_envCubeMuMean_add_envCubeNuMean_unif [NeZero d]
    (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ (q ξ : Fin d → ℝ) (m : ℕ),
      ∑ i, q i * ξ i ≤ envCubeMuMean h m q + envCubeNuMean h m ξ +
        ((∑ i, |q i|) * (∑ i, |ξ i|) * C + 2 * d * 3 ^ d * (∑ i, |q i|) * C +
          |∑ i, q i * ξ i| + 2 * d * (lam : ℝ)⁻¹ * (∑ i, |q i|) * (∑ i, |ξ i|) ^ 2) /
            √((3 : ℝ) ^ m) +
        |∑ i, q i * ξ i| * C * Real.exp (-c * (3 : ℝ) ^ m) := by
  have hd0 : 0 < d := by omega
  obtain ⟨CF, hCF, hfac⟩ := exists_integral_sum_faces_le hd hpc
  obtain ⟨CM, hCM, hmar⟩ := exists_integral_sum_margin_le hd hpc
  obtain ⟨Cr, cr, hcr, hres⟩ := exists_measure_not_resolved_le hd hpc
  refine ⟨max (max CF CM) (max Cr 0), cr, by positivity, hcr, fun P₀ h hp q ξ m => ?_⟩
  subst hp
  set C := max (max CF CM) (max Cr 0) with hCdef
  have hCF' : CF ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCM' : CM ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hCr' : Cr ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  set U : TriadicCube d := ⟨m, 0⟩ with hUdef
  set μ := latticeBondLaw d (openProbability P₀) with hμ
  set ν := environmentLaw d lam P₀ h.carried with hν
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_environmentLaw (d := d) h.carried
  set Q := ∑ i, |q i| with hQ
  set Ξ := ∑ i, |ξ i| with hΞ
  set s := ∑ i, q i * ξ i with hs
  set V := U.latticeVolume with hV
  set R := √((3 : ℝ) ^ m) with hR
  have hlam : 0 < (lam : ℝ) := lam.2.1
  have hV0 : 0 < V := U.latticeVolume_pos
  have hR0 : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hRR : R ^ 2 = (3 : ℝ) ^ m := Real.sq_sqrt (by positivity)
  have hVm : V = ((3 : ℝ) ^ m) ^ d := rfl
  have h3R : R ≤ (3 : ℝ) ^ m := by
    have h1 : (1 : ℝ) ≤ 3 ^ m := one_le_pow₀ (by norm_num)
    rw [hR]
    calc √((3 : ℝ) ^ m) ≤ √((3 : ℝ) ^ m * 3 ^ m) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 3 ^ m := Real.sqrt_mul_self (by positivity)
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hΞ0 : 0 ≤ Ξ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  -- the pointwise inequality, almost surely
  have hae : ∀ᵐ a ∂ν, s ≤ (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) U
      then -envCubeMu a U q else 0) + (1 * envCubeNu a U ξ +
        Q * Ξ / V * faceSizeSum (openEdges a) U +
        2 * d * 3 ^ d * Q * R / V * marginSizeSum (openEdges a) U +
        |s| * (LargePartitionSize U).indicator 1 (openEdges a) +
        (|s| / (3 : ℝ) ^ U.scale + 2 * d * (lam : ℝ)⁻¹ * Q * Ξ ^ 2 / R)) := by
    filter_upwards [ae_partitionEvent_environmentLaw h] with a hP
    exact sum_mul_le_envIndicator hd0 hP U q ξ
  have hi₂ : Integrable (fun ω => faceSizeSum ω U) μ := (hfac U).1
  have hi₃ : Integrable (fun ω => marginSizeSum ω U) μ := (hmar U).1
  have hi₄ : Integrable ((LargePartitionSize U).indicator (1 : Configuration d → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_largePartitionSize U)
  have hint := le_integral_add_of_ae_le (integrable_neg_envCubeMu_indicator h U q)
    (integrable_envCubeNu h.carried U ξ)
    (integrable_comp_openEdges h hi₂) (integrable_comp_openEdges h hi₃)
    (integrable_comp_openEdges h hi₄) _ _ _ _ _ hae
  rw [← envCubeMuMean_eq_integral h m q, one_mul,
    integral_comp_openEdges h hi₂, integral_comp_openEdges h hi₃,
    integral_comp_openEdges h hi₄] at hint
  -- the expectations of the error terms
  have hF : ∫ ω, faceSizeSum ω U ∂μ ≤ C * ((3 : ℝ) ^ m) ^ (d - 1) :=
    (hfac U).2.trans (mul_le_mul_of_nonneg_right hCF' (by positivity))
  have hM : ∫ ω, marginSizeSum ω U ∂μ ≤ C * ((3 : ℝ) ^ m) ^ (d - 1) :=
    (hmar U).2.trans (mul_le_mul_of_nonneg_right hCM' (by positivity))
  have hA : ∫ ω, (LargePartitionSize U).indicator (1 : Configuration d → ℝ) ω ∂μ ≤
      C * Real.exp (-cr * (3 : ℝ) ^ m) := by
    rw [integral_indicator_one (measurableSet_largePartitionSize U), measureReal_def]
    have hsub : LargePartitionSize U ≤ᵐ[μ]
        {ω | ∃ z ∈ U.vertices, U.scale < (partitionCube ω z).scale} := by
      filter_upwards [ae_partitionEvent hd hpc] with ω hP
      rintro ⟨z, hz, hlt⟩
      refine ⟨z, (U.mem_toIntegerCube_vertices z).1 hz, ?_⟩
      rw [stoppingSize_goodCubes_eq hP z] at hlt
      exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 hlt
    have h1 := (measure_mono_ae hsub).trans (hres U)
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rw [ENNReal.toReal_ofReal'] at h2
    exact h2.trans (max_le (mul_le_mul_of_nonneg_right hCr' (Real.exp_pos _).le)
      (by positivity))
  have hVd : ((3 : ℝ) ^ m) ^ (d - 1) / V = 1 / (3 : ℝ) ^ m := by
    rw [hVm]
    have h3 : (0 : ℝ) < 3 ^ m := by positivity
    rw [show ((3 : ℝ) ^ m) ^ d = ((3 : ℝ) ^ m) ^ (d - 1) * 3 ^ m by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]]
    field_simp
  have hcF : Q * Ξ / V * ∫ ω, faceSizeSum ω U ∂μ ≤ Q * Ξ * C / R := by
    calc Q * Ξ / V * ∫ ω, faceSizeSum ω U ∂μ ≤ Q * Ξ / V * (C * ((3 : ℝ) ^ m) ^ (d - 1)) :=
          mul_le_mul_of_nonneg_left hF (by positivity)
      _ = Q * Ξ * C * (((3 : ℝ) ^ m) ^ (d - 1) / V) := by ring
      _ = Q * Ξ * C / (3 : ℝ) ^ m := by rw [hVd]; ring
      _ ≤ Q * Ξ * C / R := div_le_div_of_nonneg_left (by positivity) hR0 h3R
  have hcM : 2 * d * 3 ^ d * Q * R / V * ∫ ω, marginSizeSum ω U ∂μ ≤
      2 * d * 3 ^ d * Q * C / R := by
    calc 2 * d * 3 ^ d * Q * R / V * ∫ ω, marginSizeSum ω U ∂μ
        ≤ 2 * d * 3 ^ d * Q * R / V * (C * ((3 : ℝ) ^ m) ^ (d - 1)) :=
          mul_le_mul_of_nonneg_left hM (by positivity)
      _ = 2 * d * 3 ^ d * Q * C * R * (((3 : ℝ) ^ m) ^ (d - 1) / V) := by ring
      _ = 2 * d * 3 ^ d * Q * C * R / (3 : ℝ) ^ m := by rw [hVd]; ring
      _ = 2 * d * 3 ^ d * Q * C / R := by
          rw [← hRR]
          field_simp
  have hcA : |s| * ∫ ω, (LargePartitionSize U).indicator (1 : Configuration d → ℝ) ω ∂μ ≤
      |s| * C * Real.exp (-cr * (3 : ℝ) ^ m) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hA (abs_nonneg _)
  have hc5 : |s| / (3 : ℝ) ^ U.scale ≤ |s| / R :=
    div_le_div_of_nonneg_left (abs_nonneg _) hR0 h3R
  have hfin : (Q * Ξ * C + 2 * d * 3 ^ d * Q * C + |s| + 2 * d * (lam : ℝ)⁻¹ * Q * Ξ ^ 2) / R =
      Q * Ξ * C / R + 2 * d * 3 ^ d * Q * C / R + |s| / R +
        2 * d * (lam : ℝ)⁻¹ * Q * Ξ ^ 2 / R := by
    field_simp
  have hcA' : |s| * ∫ ω, (LargePartitionSize U).indicator (fun _ => (1 : ℝ)) ω ∂μ ≤
      |s| * C * Real.exp (-cr * (3 : ℝ) ^ m) := hcA
  have hnu : ∫ a, envCubeNu a U ξ ∂ν = envCubeNuMean h m ξ := rfl
  rw [hnu] at hint
  rw [hfin]
  linarith

/-- The error terms of the duality inequality are eventually below any `ε > 0`. -/
theorem exists_nat_error_le {a b c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n, N ≤ n →
      a * (1 / √((3 : ℝ) ^ n)) + b * Real.exp (-c * (3 : ℝ) ^ n) ≤ ε := by
  have h1 := tendsto_one_div_sqrt_three_pow_atTop.const_mul a
  have h2 : Tendsto (fun n : ℕ => Real.exp (-c * (3 : ℝ) ^ n)) atTop (𝓝 0) := by
    simp only [neg_mul]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Tendsto.const_mul_atTop hc (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)))
  have h3 := h1.add (h2.const_mul b)
  simp only [mul_zero, add_zero] at h3
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h3.eventually (gt_mem_nhds hε))
  exact ⟨N, fun n hn => (hN n hn).le⟩

/-- The numerator of the error term of the duality inequality for a normalized slope. -/
theorem duality_numerator_le {d t B C L P : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t) (hB : 0 ≤ B)
    (hBd : B ≤ d) (hC : 0 ≤ C) (hL : 0 ≤ L) (hP : 0 ≤ P) :
    B * (t * B) * C + 2 * d * P * B * C + t + 2 * d * L * B * (t * B) ^ 2 ≤
      d ^ 2 * t * C + 2 * d ^ 2 * P * C + t + 2 * d ^ 4 * L * t ^ 2 := by
  have e1 : B * (t * B) * C ≤ d * (t * d) * C := by gcongr
  have e2 : 2 * d * P * B * C ≤ 2 * d * P * d * C := by gcongr
  have e3 : 2 * d * L * B * (t * B) ^ 2 ≤ 2 * d * L * d * (t * d) ^ 2 := by gcongr
  calc _ ≤ d * (t * d) * C + 2 * d * P * d * C + t + 2 * d * L * d * (t * d) ^ 2 := by linarith
    _ = _ := by ring

/-- A normalized slope has `|q|₁ ≤ d`. -/
theorem sum_abs_le_of_sum_sq_eq_one {q : Fin d → ℝ} (hq : ∑ i, q i ^ 2 = 1) :
    (∑ i, |q i|) ^ 2 ≤ d ∧ ∑ i, |q i| ≤ d := by
  have h1 := sq_sum_abs_le_card_mul q
  rw [hq, mul_one] at h1
  have h0 : 0 ≤ ∑ i, |q i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨h1, ?_⟩
  have hd : (1 : ℝ) ≤ d ∨ (d : ℝ) = 0 := by
    rcases Nat.eq_zero_or_pos d with h | h
    · right; simp [h]
    · left; exact_mod_cast h
  rcases hd with hd | hd
  · nlinarith
  · rw [hd] at h1 ⊢; nlinarith

/-- **The lower bound of (5.22) for a normalized slope**, from the duality inequality. -/
theorem le_envCubeMuMean_of_sum_sq_eq_one [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) {C c : ℝ} (hC : 0 ≤ C) {t : ℝ} (ht : 0 < t)
    (htd : (d : ℝ) ^ 2 * t = 1 / 2) (n : ℕ)
    (hdual : ∀ (q ξ : Fin d → ℝ) (m : ℕ),
      ∑ i, q i * ξ i ≤ envCubeMuMean h m q + envCubeNuMean h m ξ +
        ((∑ i, |q i|) * (∑ i, |ξ i|) * C + 2 * d * 3 ^ d * (∑ i, |q i|) * C +
          |∑ i, q i * ξ i| + 2 * d * (lam : ℝ)⁻¹ * (∑ i, |q i|) * (∑ i, |ξ i|) ^ 2) /
            √((3 : ℝ) ^ m) +
        |∑ i, q i * ξ i| * C * Real.exp (-c * (3 : ℝ) ^ m))
    (hN : (d ^ 2 * t * C + 2 * d ^ 2 * 3 ^ d * C + t + 2 * d ^ 4 * (lam : ℝ)⁻¹ * t ^ 2) *
      (1 / √((3 : ℝ) ^ n)) + t * C * Real.exp (-c * (3 : ℝ) ^ n) ≤ t / 4)
    {q : Fin d → ℝ} (hq : ∑ i, q i ^ 2 = 1) : t / 4 ≤ envCubeMuMean h n q := by
  have hlam : 0 < (lam : ℝ) := lam.2.1
  obtain ⟨hB2, hBd⟩ := sum_abs_le_of_sum_sq_eq_one hq
  have hB0 : 0 ≤ ∑ i, |q i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hΞ : ∑ i, |(t • q) i| = t * ∑ i, |q i| := by
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht, ← Finset.mul_sum]
  have hqξ : ∑ i, q i * (t • q) i = t := by
    have : ∑ i, q i * (t • q) i = t * ∑ i, q i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [this, hq, mul_one]
  have hd1 := hdual q (t • q) n
  have hν := envCubeNuMean_le h n (t • q)
  rw [hqξ, hΞ, abs_of_pos ht] at hd1
  rw [hΞ] at hν
  have hR : 0 < √((3 : ℝ) ^ n) := Real.sqrt_pos.2 (by positivity)
  have hnum := duality_numerator_le (d := (d : ℝ)) (t := t) (B := ∑ i, |q i|) (C := C)
    (L := (lam : ℝ)⁻¹) (P := (3 : ℝ) ^ d) (by positivity) ht.le hB0 hBd hC (by positivity)
    (by positivity)
  have hnum' := div_le_div_of_nonneg_right hnum hR.le
  have e : (d ^ 2 * t * C + 2 * d ^ 2 * 3 ^ d * C + t + 2 * d ^ 4 * (lam : ℝ)⁻¹ * t ^ 2) /
      √((3 : ℝ) ^ n) = (d ^ 2 * t * C + 2 * d ^ 2 * 3 ^ d * C + t +
        2 * d ^ 4 * (lam : ℝ)⁻¹ * t ^ 2) * (1 / √((3 : ℝ) ^ n)) := by ring
  have hν2 : envCubeNuMean h n (t • q) ≤ t / 2 := by
    have h1 : (d : ℝ) * (t * ∑ i, |q i|) ^ 2 ≤ d * (t ^ 2 * d) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB2 (by positivity))
        (by positivity)
    have h2 : (d : ℝ) * (t ^ 2 * d) = t * ((d : ℝ) ^ 2 * t) := by ring
    rw [htd] at h2
    linarith
  linarith

/-- The homogeneity of `q ↦ E[-μ(□_n, q)]`. -/
theorem envCubeMuMean_smul [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (n : ℕ) (r : ℝ) (q : Fin d → ℝ) :
    envCubeMuMean h n (r • q) = r ^ 2 * envCubeMuMean h n q := by
  have hq := isSlopeQuadratic_envCubeMuMean h n
  rw [hq (r • q), hq q]
  have e : ∑ i, ∑ j, (r • q) i * (r • q) j * slopePolar (envCubeMuMean h n) i j =
      r ^ 2 * ∑ i, ∑ j, q i * q j * slopePolar (envCubeMuMean h n) i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [e]
  ring

/-- **Display (5.22), uniformly**: `c |q|² ≤ (1/2) q · ā_{□_n}⁻¹ q ≤ C |q|²` for `n ≥ N`, with
`c`, `C` and `N` chosen before `P₀`. The proof replaces the limit of the unit statement by the
duality inequality at the slope `ξ = t q`, `t = 1 / (2 d²)`, for a normalized `q`. -/
theorem exists_envCubeAhomInvFinite_bounds_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∃ N : ℕ,
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ n, N ≤ n → ∀ q : Fin d → ℝ,
      c * ∑ i, q i ^ 2 ≤ 1 / 2 * ∑ i, q i * (envCubeAhomInvFinite h n *ᵥ q) i ∧
        1 / 2 * ∑ i, q i * (envCubeAhomInvFinite h n *ᵥ q) i ≤ C * ∑ i, q i ^ 2 := by
  obtain ⟨Cm, hCm, hmean⟩ := exists_envCubeMuMean_le_unif hd hpc
  obtain ⟨C, c, hC, hc, hdual⟩ := exists_sum_mul_le_envCubeMuMean_add_envCubeNuMean_unif hd hpc
  have hd0 : 0 < d := by omega
  set t : ℝ := 1 / (2 * (d : ℝ) ^ 2) with ht
  have ht0 : 0 < t := by positivity
  have htd : (d : ℝ) ^ 2 * t = 1 / 2 := by rw [ht]; field_simp
  obtain ⟨N, hN⟩ := exists_nat_error_le
    (a := (d : ℝ) ^ 2 * t * C + 2 * d ^ 2 * 3 ^ d * C + t + 2 * d ^ 4 * (lam : ℝ)⁻¹ * t ^ 2)
    (b := t * C) hc (by positivity : 0 < t / 4)
  refine ⟨1 / (8 * (d : ℝ) ^ 2), Cm * d, by positivity, by positivity, N,
    fun P₀ h hp n hn q => ?_⟩
  have hhalf := half_sum_mul_envCubeAhomInvFinite_eq h n q
  have hsq0 : 0 ≤ ∑ i, q i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [hhalf]
  refine ⟨?_, ?_⟩
  · by_cases hS : ∑ i, q i ^ 2 = 0
    · have hq : ∀ i, q i = 0 := fun i =>
        pow_eq_zero_iff two_ne_zero |>.1
          ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (q j))).1 hS i
            (Finset.mem_univ i))
      have h0 : envCubeMuMean h n q = 0 := by
        have : q = 0 := funext hq
        rw [this]
        have := envCubeMuMean_smul h n 0 0
        simpa using this
      rw [hS, h0, mul_zero]
    have hSpos : 0 < ∑ i, q i ^ 2 := lt_of_le_of_ne hsq0 (Ne.symm hS)
    set r : ℝ := 1 / √(∑ i, q i ^ 2) with hr
    have hr2 : r ^ 2 * ∑ i, q i ^ 2 = 1 := by
      rw [hr, div_pow, Real.sq_sqrt hSpos.le]; field_simp
    have hS' : ∑ i, (r • q) i ^ 2 = 1 := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      exact hr2
    have hge := le_envCubeMuMean_of_sum_sq_eq_one h hC ht0 htd n (hdual P₀ h hp · · ·)
      (hN n hn) hS'
    rw [envCubeMuMean_smul] at hge
    have e : t / 4 = 1 / (8 * (d : ℝ) ^ 2) := by rw [ht]; field_simp; ring
    rw [e] at hge
    have := mul_le_mul_of_nonneg_right hge hSpos.le
    rw [mul_assoc, mul_comm (envCubeMuMean h n q), ← mul_assoc, hr2, one_mul] at this
    exact this
  · have h1 := (hmean P₀ h hp n q).2
    have h2 := sq_sum_abs_le_card_mul q
    have := mul_le_mul_of_nonneg_left h2 hCm
    linarith

/-- **Invertibility of `ā_{□_n}⁻¹`, uniformly**: `N` is chosen before `P₀`. -/
theorem exists_envCubeAhomInvFinite_mul_envCubeAhomFinite_unif [NeZero d] (hd : 2 ≤ d)
    {prob : unitInterval} (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ N : ℕ, ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ n, N ≤ n →
      envCubeAhomInvFinite h n * envCubeAhomFinite h n = 1 ∧
        envCubeAhomFinite h n * envCubeAhomInvFinite h n = 1 := by
  obtain ⟨c, C, hc, -, N, hN⟩ := exists_envCubeAhomInvFinite_bounds_unif hd hpc
  refine ⟨N, fun P₀ h hp n hn => ?_⟩
  have hdet : IsUnit (envCubeAhomInvFinite h n).det := by
    refine isUnit_det_of_le_sum_mul (c := 2 * c) (by positivity) fun q => ?_
    have := (hN P₀ h hp n hn q).1
    linarith
  exact ⟨Matrix.mul_nonsing_inv _ hdet, Matrix.nonsing_inv_mul _ hdet⟩

end Rigidity.Conductance
