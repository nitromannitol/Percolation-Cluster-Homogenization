import PercolationClusterHomogenization.Proofs.Conductance.UniformMomentsEnv
import PercolationClusterHomogenization.Proofs.Conductance.FiniteVolumeMatrix
import PercolationClusterHomogenization.Proofs.Cluster.GeneralOmegaRate

/-!
# Uniform bounds on `σ`, on `∑ τ_k` and on `ā_{□_0}⁻¹` with conductances

For the uniformity in the law `P₀` of Part H, the constants must be chosen from `d`, `λ`, a fixed
`prob : unitInterval` with `criticalProbability d < prob` (and `2 ≤ d`) before `P₀`, which is then
only required to satisfy `SourceAssumptions d lam P₀` and `openProbability P₀ = prob`.

* `envCubeAhom_bounds_unif`: `σ_lo ≤ σ ≤ σ_hi` for every `σ` with `ā = σ I`, with `σ_lo = 2 c`
  from the lower bound of (5.1) (`exists_envCubeAhom_lower_bound_unif`, whose constant `κ/2`
  comes from `exists_le_integral_envCubeNu_unif`) and `σ_hi = 2 d` from `envCubeAhom_bounds`.
* `envCubeTau_sum_le_unif`: `∑_{k<K} τ_k ≤ T₀` for every `K`. The explicit bound of
  `summable_envCubeTau` (`sum_range_envCubeTau_le`) is uniform once the almost-monotonicity
  constants of `E[-μ]` and `E[ν]` are (`exists_neg_le_envCubeMuIncrement_unif`,
  `exists_neg_le_envCubeNuIncrement_unif`), `E[-μ(□_0, e_i)]` and `E[ν(□_0, σ⁻¹ e_i)]` are bounded,
  and `σ ≥ σ_lo`.
* `abs_envCubeAhomInvFinite_zero_le_unif`: the entries of `ā_{□_0}⁻¹` are at most `A₀`.

The proofs of the first two inputs and of `exists_envCubeAhom_lower_bound_unif`,
`exists_le_integral_envCubeNu_unif` are those of the original statements
(`exists_neg_le_envCubeMuIncrement`, `exists_neg_le_envCubeNuIncrement`,
`exists_le_integral_envCubeNu`, `exists_envCubeAhom_lower_bound`) with the unit lemmas applied at
`prob` before `P₀` is introduced.
-/

open MeasureTheory Filter Topology LatticeProb LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External
open scoped Classical ENNReal Matrix

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **Uniform lower bound for `E[ν]`** (constants before `P₀`). -/
theorem exists_le_integral_envCubeNu_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ (U : TriadicCube d) (p : Fin d → ℝ),
      c * ∑ i, p i ^ 2 ≤ ∫ a, envCubeNu a U p ∂(environmentLaw d lam P₀ h.carried) +
        C * (∑ i, |p i|) ^ 2 / √((3 : ℝ) ^ U.scale) := by
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hlam : 0 < (lam : ℝ) := lam.2.1
  have hli : 0 ≤ (lam : ℝ)⁻¹ := inv_nonneg.2 hlam.le
  obtain ⟨θ₁, hθ₁, hmom⟩ := exists_integral_sum_stoppingSize_pow_le hd hpc
  obtain ⟨C₂, hC₂, hfac⟩ := exists_integral_sum_faces_le hd hpc
  obtain ⟨C₃', hC₃', hmar⟩ := exists_integral_sum_margin_le hd hpc
  obtain ⟨C₄, c₄, hc₄, hres⟩ := exists_measure_not_resolved_le hd hpc
  obtain ⟨C₄', hC₄'⟩ : ∃ x : ℝ, x = max C₄ 0 := ⟨_, rfl⟩
  have hC₄'0 : 0 ≤ C₄' := by rw [hC₄']; exact le_max_right _ _
  have hC₄le : C₄ ≤ C₄' := by rw [hC₄']; exact le_max_left _ _
  obtain ⟨M₁, hM₁def⟩ : ∃ x : ℝ,
      x = max (2 * ((2 * (d - 1)).factorial : ℝ) * θ₁ ^ (2 * (d - 1))) 1 := ⟨_, rfl⟩
  have hM₁ : 0 < M₁ := by rw [hM₁def]; exact lt_of_lt_of_le one_pos (le_max_right _ _)
  have hM₁le : 2 * ((2 * (d - 1)).factorial : ℝ) * θ₁ ^ (2 * (d - 1)) ≤ M₁ := by
    rw [hM₁def]; exact le_max_left _ _
  obtain ⟨C₃, hC₃def⟩ : ∃ x : ℝ, x = coarseGradConstant d := ⟨_, rfl⟩
  have hC₃ : 0 < C₃ := by rw [hC₃def]; exact coarseGradConstant_pos hd0
  obtain ⟨κ, hκdef⟩ : ∃ x : ℝ, x = (lam : ℝ) / (2 * d ^ 2 * C₃ ^ 2 * M₁) := ⟨_, rfl⟩
  have hκ : 0 < κ := by rw [hκdef]; positivity
  have hκM : κ * (2 * d ^ 2 * C₃ ^ 2 * M₁) = (lam : ℝ) := by
    rw [hκdef]; exact div_mul_cancel₀ _ (by positivity)
  obtain ⟨C₅, hC₅def⟩ : ∃ x : ℝ, x = (Nat.factorial 1 : ℝ) / (c₄ / 2) ^ 1 := ⟨_, rfl⟩
  have hC₅ : 0 ≤ C₅ := by rw [hC₅def]; positivity
  refine ⟨κ / 2, κ * (1 + C₂ + 3 ^ d * (4 * d * C₃') / 2 + 2 * d * (lam : ℝ)⁻¹ + C₄' * C₅),
    by positivity, by positivity, fun P₀ h hp U p => ?_⟩
  subst hp
  set μ := latticeBondLaw d (openProbability P₀)
  set ν := environmentLaw d lam P₀ h.carried
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_environmentLaw (d := d) h.carried
  obtain ⟨P, hPdef⟩ : ∃ x : ℝ, x = ∑ i, |p i| := ⟨_, rfl⟩
  obtain ⟨S, hSdef⟩ : ∃ x : ℝ, x = ∑ i, p i ^ 2 := ⟨_, rfl⟩
  obtain ⟨L, hLdef⟩ : ∃ x : ℝ, x = (3 : ℝ) ^ U.scale := ⟨_, rfl⟩
  rw [← hPdef, ← hSdef, ← hLdef]
  have hS0 : 0 ≤ S := by rw [hSdef]; positivity
  have hP0 : 0 ≤ P := by rw [hPdef]; positivity
  have hSP : S ≤ P ^ 2 := by rw [hSdef, hPdef]; exact sum_sq_le_sq_sum_abs p
  have hPS : P ^ 2 ≤ d * S := by rw [hSdef, hPdef]; exact sq_sum_abs_le_mul_sum_sq p
  have hνint := integrable_envCubeNu h.carried U p
  have hν0 : 0 ≤ ∫ a, envCubeNu a U p ∂ν := integral_nonneg fun a => envCubeNu_nonneg a U p
  have hL1 : 1 ≤ L := by rw [hLdef]; exact one_le_pow₀ (by norm_num)
  have hL0 : 0 < L := by linarith
  have hsL : 0 < √L := Real.sqrt_pos.2 hL0
  have hsq : √L * √L = L := Real.mul_self_sqrt hL0.le
  have h1s : 1 ≤ √L := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_le_sqrt hL1
  have hsLL : √L ≤ L :=
    calc √L = √L * 1 := (mul_one _).symm
      _ ≤ √L * √L := mul_le_mul_of_nonneg_left h1s (Real.sqrt_nonneg _)
      _ = L := hsq
  by_cases hp : P = 0
  · have hS : S = 0 := le_antisymm (by rw [hp] at hSP; simpa using hSP) hS0
    rw [hS, hp]
    simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      add_zero]
    exact hν0
  have hPpos : 0 < P := lt_of_le_of_ne hP0 (Ne.symm hp)
  have hvolL : U.latticeVolume = L ^ d := by rw [hLdef]; rfl
  have hvol : 0 < U.latticeVolume := U.latticeVolume_pos
  have hLd : L ^ d = L ^ (d - 1) * L := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
  -- the random terms
  obtain ⟨f₁, hf₁⟩ : ∃ f : Configuration d → ℝ, f = fun ω => ∑ z ∈ U.toIntegerCube.vertices,
      TriadicCube.stoppingSize (TriadicCube.goodCubes ω) z ^ (2 * (d - 1)) := ⟨_, rfl⟩
  obtain ⟨f₂, hf₂⟩ : ∃ f : Configuration d → ℝ, f = fun ω => ∑ i : Fin d,
      (∑ x ∈ U.toIntegerCube.upperFace i, TriadicCube.stoppingSize (TriadicCube.goodCubes ω) x +
        ∑ x ∈ U.toIntegerCube.lowerFace i,
          TriadicCube.stoppingSize (TriadicCube.goodCubes ω) x) := ⟨_, rfl⟩
  obtain ⟨f₃, hf₃⟩ : ∃ f : Configuration d → ℝ, f = fun ω => ∑ z ∈ U.toIntegerCube.vertices,
      ∑ i : Fin d, TriadicCube.stoppingSize (TriadicCube.goodCubes ω) z ^ (2 * (d - 1)) *
        (if (U.margin z i : ℝ) < TriadicCube.stoppingSize (TriadicCube.goodCubes ω) z
          then 1 else 0) := ⟨_, rfl⟩
  obtain ⟨A, hAdef⟩ : ∃ A : Set (Configuration d), A = {ω | ∃ z ∈ U.toIntegerCube.vertices,
      L < TriadicCube.stoppingSize (TriadicCube.goodCubes ω) z} := ⟨_, rfl⟩
  have hA : MeasurableSet A := by
    rw [hAdef]
    exact measurableSet_setOf.2 (Measurable.exists fun z =>
      measurable_const.and (measurableSet_setOf.1 (measurableSet_lt measurable_const
        (measurable_stoppingSize_goodCubes z))))
  have hi₁ : Integrable f₁ μ := by rw [hf₁]; exact (hmom (2 * (d - 1)) _).1
  have hi₂ : Integrable f₂ μ := by rw [hf₂]; exact (hfac U).1
  have hi₃ : Integrable f₃ μ := by rw [hf₃]; exact (hmar U).1
  have hi₄ : Integrable (A.indicator (1 : Configuration d → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hA
  have hb₁ : ∫ ω, f₁ ω ∂μ ≤ M₁ * U.latticeVolume := by
    rw [hf₁]
    refine ((hmom (2 * (d - 1)) _).2).trans ?_
    rw [U.card_toIntegerCube_vertices]
    exact mul_le_mul_of_nonneg_right hM₁le hvol.le
  have hb₂ : ∫ ω, f₂ ω ∂μ ≤ C₂ * L ^ (d - 1) := by
    rw [hf₂, hLdef]; exact (hfac U).2
  have hb₃ : ∫ ω, f₃ ω ∂μ ≤ C₃' * L ^ (d - 1) := by
    rw [hf₃, hLdef]; exact (hmar U).2
  have hb₄ : ∫ ω, A.indicator (1 : Configuration d → ℝ) ω ∂μ ≤ C₄' * Real.exp (-c₄ * L) := by
    rw [integral_indicator_one hA]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    refine (measure_mono_ae ?_).trans ((hres U).trans (ENNReal.ofReal_le_ofReal ?_))
    · rw [hAdef]
      filter_upwards [ae_partitionEvent hd hpc] with ω hP
      rintro ⟨z, hz, hlt⟩
      refine ⟨z, (U.mem_toIntegerCube_vertices z).1 hz, ?_⟩
      rw [stoppingSize_goodCubes_eq hP z, hLdef] at hlt
      exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 hlt
    · rw [← hLdef]
      exact mul_le_mul_of_nonneg_right hC₄le (Real.exp_pos _).le
  -- transfer to the environment law
  have hj₁ := integrable_comp_openEdges h hi₁
  have hj₂ := integrable_comp_openEdges h hi₂
  have hj₃ := integrable_comp_openEdges h hi₃
  have hj₄ := integrable_comp_openEdges h hi₄
  have hq₁ := integral_comp_openEdges h hi₁
  have hq₂ := integral_comp_openEdges h hi₂
  have hq₃ := integral_comp_openEdges h hi₃
  have hq₄ := integral_comp_openEdges h hi₄
  -- the pointwise inequality
  have hpoint : ∀ᵐ a ∂ν, κ * S - κ * S / L ≤ envCubeNu a U p +
      (d * C₃ ^ 2 * (lam : ℝ)⁻¹ * κ ^ 2 * P ^ 2 / U.latticeVolume * f₁ (openEdges a) +
        κ * P ^ 2 / U.latticeVolume * f₂ (openEdges a) +
        κ * P ^ 2 * 3 ^ d * (4 * d) * √L / (2 * U.latticeVolume) * f₃ (openEdges a) +
        κ * S * A.indicator (1 : Configuration d → ℝ) (openEdges a) +
        κ * P ^ 2 * (2 * d * (lam : ℝ)⁻¹) / √L) := by
    filter_upwards [ae_partitionEvent_environmentLaw h] with a hP
    have h' := le_envCubeNu_add_indicator hd0 hP U p (by rw [← hPdef]; exact hPpos) hκ
    rw [← hPdef, ← hSdef, ← hLdef, ← hC₃def, ← hAdef] at h'
    have e1 : ∑ z ∈ U.toIntegerCube.vertices,
        TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) z ^ (2 * (d - 1)) =
          f₁ (openEdges a) := by
      rw [hf₁]
    have e2 : ∑ i : Fin d,
        (∑ x ∈ U.toIntegerCube.upperFace i,
            TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) x +
          ∑ x ∈ U.toIntegerCube.lowerFace i,
            TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) x) =
          f₂ (openEdges a) := by
      rw [hf₂]
    have e3 : ∑ z ∈ U.toIntegerCube.vertices, ∑ i : Fin d,
        TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) z ^ (2 * (d - 1)) *
          (if (U.margin z i : ℝ) <
              TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) z
            then 1 else 0) = f₃ (openEdges a) := by
      rw [hf₃]
    rw [e1, e2, e3] at h'
    have e : d * C₃ ^ 2 * (lam : ℝ)⁻¹ * κ ^ 2 * P ^ 2 * f₁ (openEdges a) / U.latticeVolume +
        κ * S / L + κ * P ^ 2 * (f₂ (openEdges a) / U.latticeVolume +
          3 ^ d * (4 * d * f₃ (openEdges a) * √L / U.latticeVolume) / 2 +
            2 * d * (lam : ℝ)⁻¹ / √L) +
        κ * S * A.indicator (1 : Configuration d → ℝ) (openEdges a) =
        (d * C₃ ^ 2 * (lam : ℝ)⁻¹ * κ ^ 2 * P ^ 2 / U.latticeVolume * f₁ (openEdges a) +
          κ * P ^ 2 / U.latticeVolume * f₂ (openEdges a) +
          κ * P ^ 2 * 3 ^ d * (4 * d) * √L / (2 * U.latticeVolume) * f₃ (openEdges a) +
          κ * S * A.indicator (1 : Configuration d → ℝ) (openEdges a) +
          κ * P ^ 2 * (2 * d * (lam : ℝ)⁻¹) / √L) + κ * S / L := by
      ring
    linarith only [h', e]
  have hm := le_integral_add_of_ae_le hνint hj₁ hj₂ hj₃ hj₄ _ _ _ _ _ hpoint
  rw [hq₁, hq₂, hq₃, hq₄] at hm
  -- the bounds
  have hT1 : d * C₃ ^ 2 * (lam : ℝ)⁻¹ * κ ^ 2 * P ^ 2 / U.latticeVolume * ∫ ω, f₁ ω ∂μ ≤
      κ * S / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hb₁
      (by positivity : 0 ≤ d * C₃ ^ 2 * (lam : ℝ)⁻¹ * κ ^ 2 * P ^ 2 / U.latticeVolume)
    have e : d * C₃ ^ 2 * (lam : ℝ)⁻¹ * κ ^ 2 * P ^ 2 / U.latticeVolume *
        (M₁ * U.latticeVolume) = d * C₃ ^ 2 * (lam : ℝ)⁻¹ * κ ^ 2 * P ^ 2 * M₁ := by
      field_simp
    have e2 : (d : ℝ) * C₃ ^ 2 * (lam : ℝ)⁻¹ * κ ^ 2 * (d * S) * M₁ = κ * S / 2 := by
      calc (d : ℝ) * C₃ ^ 2 * (lam : ℝ)⁻¹ * κ ^ 2 * (d * S) * M₁
          = (κ * S / 2) * ((lam : ℝ)⁻¹ * (κ * (2 * d ^ 2 * C₃ ^ 2 * M₁))) := by ring
        _ = κ * S / 2 := by rw [hκM, inv_mul_cancel₀ hlam.ne', mul_one]
    have h0 : 0 ≤ (d : ℝ) * C₃ ^ 2 * (lam : ℝ)⁻¹ * κ ^ 2 := by positivity
    have h3 : (d : ℝ) * C₃ ^ 2 * (lam : ℝ)⁻¹ * κ ^ 2 * P ^ 2 * M₁ ≤
        d * C₃ ^ 2 * (lam : ℝ)⁻¹ * κ ^ 2 * (d * S) * M₁ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPS h0) hM₁.le
    linarith only [h1, e, e2, h3]
  have hT2 : κ * P ^ 2 / U.latticeVolume * ∫ ω, f₂ ω ∂μ ≤ κ * P ^ 2 * C₂ / √L := by
    have h1 := mul_le_mul_of_nonneg_left hb₂ (by positivity : 0 ≤ κ * P ^ 2 / U.latticeVolume)
    have e : κ * P ^ 2 / U.latticeVolume * (C₂ * L ^ (d - 1)) = κ * P ^ 2 * C₂ / L := by
      rw [hvolL, hLd]
      field_simp
    have h2 : κ * P ^ 2 * C₂ / L ≤ κ * P ^ 2 * C₂ / √L :=
      div_le_div_of_nonneg_left (by positivity) hsL hsLL
    linarith only [h1, e, h2]
  have hT3 : κ * P ^ 2 * 3 ^ d * (4 * d) * √L / (2 * U.latticeVolume) * ∫ ω, f₃ ω ∂μ ≤
      κ * P ^ 2 * 3 ^ d * (4 * d) * C₃' / (2 * √L) := by
    have h1 := mul_le_mul_of_nonneg_left hb₃
      (by positivity : 0 ≤ κ * P ^ 2 * 3 ^ d * (4 * d) * √L / (2 * U.latticeVolume))
    have e : κ * P ^ 2 * 3 ^ d * (4 * d) * √L / (2 * U.latticeVolume) * (C₃' * L ^ (d - 1)) =
        κ * P ^ 2 * 3 ^ d * (4 * d) * C₃' / (2 * √L) := by
      rw [hvolL, hLd, div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
      calc _ = κ * P ^ 2 * 3 ^ d * (4 * d) * C₃' * (2 * (L ^ (d - 1) * (√L * √L))) := by ring
        _ = _ := by rw [hsq]
    linarith only [h1, e]
  have hexp : L * Real.exp (-c₄ * L) ≤ C₅ := by
    have h1 := pow_mul_exp_neg_le 1 hc₄ hL0.le
    rw [pow_one, ← hC₅def] at h1
    have h2 : Real.exp (-(c₄ / 2) * L) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 < c₄ / 2 * L := by positivity
      linarith)
    calc L * Real.exp (-c₄ * L) ≤ C₅ * Real.exp (-(c₄ / 2) * L) := h1
      _ ≤ C₅ * 1 := mul_le_mul_of_nonneg_left h2 hC₅
      _ = C₅ := mul_one _
  have hT4 : κ * S * ∫ ω, A.indicator (1 : Configuration d → ℝ) ω ∂μ ≤
      κ * P ^ 2 * (C₄' * C₅) / √L := by
    have h1 := mul_le_mul_of_nonneg_left hb₄ (by positivity : 0 ≤ κ * S)
    have hexp' : Real.exp (-c₄ * L) ≤ C₅ / √L := by
      rw [le_div_iff₀ hsL]
      have : √L * Real.exp (-c₄ * L) ≤ L * Real.exp (-c₄ * L) :=
        mul_le_mul_of_nonneg_right hsLL (Real.exp_pos _).le
      linarith only [this, hexp]
    have h2 : κ * S * (C₄' * Real.exp (-c₄ * L)) ≤ κ * P ^ 2 * (C₄' * Real.exp (-c₄ * L)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSP hκ.le)
        (mul_nonneg hC₄'0 (Real.exp_pos _).le)
    have h3 : κ * P ^ 2 * (C₄' * Real.exp (-c₄ * L)) ≤ κ * P ^ 2 * (C₄' * (C₅ / √L)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp' hC₄'0) (by positivity)
    have e : κ * P ^ 2 * (C₄' * (C₅ / √L)) = κ * P ^ 2 * (C₄' * C₅) / √L := by ring
    linarith only [h1, h2, h3, e]
  have hT0 : κ * S / L ≤ κ * P ^ 2 / √L := by
    have h1 : κ * S / L ≤ κ * P ^ 2 / L :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSP hκ.le) hL0.le
    have h2 : κ * P ^ 2 / L ≤ κ * P ^ 2 / √L := div_le_div_of_nonneg_left (by positivity) hsL hsLL
    linarith only [h1, h2]
  have e : κ * (1 + C₂ + 3 ^ d * (4 * d * C₃') / 2 + 2 * d * (lam : ℝ)⁻¹ + C₄' * C₅) * P ^ 2 /
        √L = κ * P ^ 2 / √L + κ * P ^ 2 * C₂ / √L +
          κ * P ^ 2 * 3 ^ d * (4 * d) * C₃' / (2 * √L) +
          κ * P ^ 2 * (2 * d * (lam : ℝ)⁻¹) / √L + κ * P ^ 2 * (C₄' * C₅) / √L := by
    ring
  rw [e]
  linarith only [hm, hT0, hT1, hT2, hT3, hT4]

/-- **Uniform lower bound on `ā`** (display (5.1), lower bound), with `c` chosen before `P₀`. -/
theorem exists_envCubeAhom_lower_bound_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ ξ : Fin d → ℝ,
      c * ∑ i, ξ i ^ 2 ≤ 1 / 2 * ∑ i, ∑ j, ξ i * envCubeAhom h i j * ξ j := by
  obtain ⟨c, C, hc, hC, hlow⟩ := exists_le_integral_envCubeNu_unif hd hpc
  refine ⟨c, hc, fun P₀ h hp ξ => ?_⟩
  have hlow := hlow P₀ h hp
  rw [← envCubeNuLimit_eq_envCubeAhom h]
  have hm : ∀ m : ℕ, c * ∑ i, ξ i ^ 2 ≤
      envCubeNuMean h m ξ + C * (∑ i, |ξ i|) ^ 2 * (1 / √((3 : ℝ) ^ m)) := by
    intro m
    have := hlow ⟨m, 0⟩ ξ
    unfold envCubeNuMean
    calc _ ≤ _ := this
      _ = _ := by ring
  have ht : Tendsto (fun m : ℕ => envCubeNuMean h m ξ +
      C * (∑ i, |ξ i|) ^ 2 * (1 / √((3 : ℝ) ^ m))) atTop (𝓝 (envCubeNuLimit h ξ)) := by
    have := (tendsto_envCubeNuLimit h ξ).add
      (tendsto_one_div_sqrt_three_pow_atTop.const_mul (C * (∑ i, |ξ i|) ^ 2))
    simpa only [mul_zero, add_zero] using this
  exact ge_of_tendsto' ht hm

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

/-- **The bounds of `ā` with conductances, uniformly** (Armstrong and Dario, (5.1) and the remark
after (5.22)): there are `0 < σ_lo` and `σ_hi`, chosen before `P₀`, such that every `σ` with
`ā = σ I` (`exists_envCubeAhom_eq_smul_one`) satisfies `σ_lo ≤ σ ≤ σ_hi`. -/
theorem envCubeAhom_bounds_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ σlo σhi : ℝ, 0 < σlo ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ σ : ℝ,
      envCubeAhom h = σ • (1 : Matrix (Fin d) (Fin d) ℝ) → σlo ≤ σ ∧ σ ≤ σhi := by
  obtain ⟨c, hc, hlow⟩ := exists_envCubeAhom_lower_bound_unif hd hpc
  refine ⟨2 * c, 2 * d, by positivity, fun P₀ h hp σ hσ => ?_⟩
  have h1 := hlow P₀ h hp (Pi.single 0 1)
  have h2 := (envCubeAhom_bounds h (Pi.single 0 1)).2
  have e1 : ∑ i : Fin d, (Pi.single 0 1 : Fin d → ℝ) i ^ 2 = 1 := sum_sq_single_eq 0
  have e2 : ∑ i : Fin d, |(Pi.single 0 1 : Fin d → ℝ) i| = 1 := sum_abs_single_eq 0
  have e3 : ∑ i : Fin d, ∑ j : Fin d, (Pi.single 0 1 : Fin d → ℝ) i * envCubeAhom h i j *
      (Pi.single 0 1 : Fin d → ℝ) j = σ := by
    simp [hσ, Pi.single_apply, Matrix.one_apply]
  rw [e1, e3] at h1
  rw [e3, e2] at h2
  constructor <;> linarith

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
