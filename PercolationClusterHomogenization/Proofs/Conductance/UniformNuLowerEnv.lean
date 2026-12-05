import PercolationClusterHomogenization.Proofs.Conductance.CubeNuLowerBoundMean
import PercolationClusterHomogenization.Proofs.Conductance.AhomIsotropic
import PercolationClusterHomogenization.Proofs.Conductance.CubeNuLimit
import PercolationClusterHomogenization.Proofs.Cluster.GeneralOmegaRate

/-!
# Uniform lower bound for `E[ν]` and uniform bounds on `σ` with conductances

The constants are chosen from `d`, `λ`, a fixed `prob : unitInterval` with
`criticalProbability d < prob` and `2 ≤ d`, before the law `P₀` (carried by `{0} ∪ [λ, 1]`, with
`openProbability P₀ = prob`) is given.

* `exists_le_integral_envCubeNu_unif`, `exists_envCubeAhom_lower_bound_unif`: the lower bounds of
  (4.31) in expectation and of (5.1) (proofs of the originals with the unit lemmas applied at `prob`
  first).
* `envCubeAhom_bounds_unif`: `σ_lo ≤ σ ≤ σ_hi` for every `σ` with `ā = σ I`, with `σ_lo = 2 c` and
  `σ_hi = 2 d` (the upper bound is `envCubeAhom_bounds`).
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

end Rigidity.Conductance
