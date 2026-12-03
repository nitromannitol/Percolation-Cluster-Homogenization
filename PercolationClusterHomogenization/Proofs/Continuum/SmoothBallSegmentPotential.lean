import PercolationClusterHomogenization.Proofs.Continuum.SmoothBallSegmentChangeVariables
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Segment potential estimates

The radial integral arising from a change of variables along a segment is bounded by a power.
-/

open Set MeasureTheory MeasureTheory.Measure AffineMap
open scoped ENNReal Interval

namespace PercolationClusterHomogenization

/-- The integral of the singular scale factor from a positive cutoff to one. -/
theorem lintegral_rpow_neg_nat_sub_one_le (d : ℕ) (hd : 0 < d) {a : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) :
    (∫⁻ t in Ioc a 1, ENNReal.ofReal (t ^ (-(d : ℝ) - 1))) ≤
      ENNReal.ofReal (a ^ (-(d : ℝ)) / d) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hzero : (0 : ℝ) ∉ [[a, (1 : ℝ)]] := by
    rw [uIcc_of_le ha1]
    intro h
    linarith [h.1]
  have hi : IntegrableOn (fun t : ℝ => t ^ (-(d : ℝ) - 1)) (Ioc a 1) := by
    exact (intervalIntegral.intervalIntegrable_rpow (Or.inr hzero)).1
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
      Real.rpow_nonneg (le_of_lt (lt_trans ha ht.1)) _)]
  rw [← intervalIntegral.integral_of_le ha1]
  rw [integral_rpow (Or.inr ⟨by linarith, hzero⟩)]
  have he : -(d : ℝ) - 1 + 1 = -(d : ℝ) := by ring
  rw [he, Real.one_rpow]
  apply ENNReal.ofReal_le_ofReal
  have hp : 0 ≤ a ^ (-(d : ℝ)) := Real.rpow_nonneg ha.le _
  have hdne : (d : ℝ) ≠ 0 := ne_of_gt hd'
  field_simp
  nlinarith

/-- The scale integral with the cutoff written as an indicator. -/
theorem lintegral_indicator_rpow_neg_nat_sub_one_le (d : ℕ) (hd : 0 < d) {a : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) :
    (∫⁻ t in Ioc (0 : ℝ) 1,
      (Ioi a).indicator (fun t => ENNReal.ofReal (t ^ (-(d : ℝ) - 1))) t) ≤
      ENNReal.ofReal (a ^ (-(d : ℝ)) / d) := by
  rw [setLIntegral_indicator measurableSet_Ioi]
  have hset : Ioi a ∩ Ioc (0 : ℝ) 1 = Ioc a 1 := by
    ext t
    simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
    constructor
    · rintro ⟨hat, _, ht1⟩
      exact ⟨hat, ht1⟩
    · rintro ⟨hat, ht1⟩
      exact ⟨hat, lt_trans ha hat, ht1⟩
  rw [hset]
  exact lintegral_rpow_neg_nat_sub_one_le d hd ha ha1

/-- The cutoff scale estimate remains valid with an arbitrary nonnegative weight. -/
theorem lintegral_indicator_rpow_neg_nat_sub_one_mul_le (d : ℕ) (hd : 0 < d)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (b : ℝ≥0∞) :
    (∫⁻ t in Ioc (0 : ℝ) 1,
      (Ioi a).indicator (fun t => ENNReal.ofReal (t ^ (-(d : ℝ) - 1)) * b) t) ≤
      ENNReal.ofReal (a ^ (-(d : ℝ)) / d) * b := by
  rw [setLIntegral_indicator measurableSet_Ioi]
  have hset : Ioi a ∩ Ioc (0 : ℝ) 1 = Ioc a 1 := by
    ext t
    simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
    constructor
    · rintro ⟨hat, _, ht1⟩
      exact ⟨hat, ht1⟩
    · rintro ⟨hat, ht1⟩
      exact ⟨hat, lt_trans ha hat, ht1⟩
  rw [hset]
  have hzero : (0 : ℝ) ∉ [[a, (1 : ℝ)]] := notMem_uIcc_of_lt ha zero_lt_one
  have hi : IntegrableOn (fun t : ℝ => t ^ (-(d : ℝ) - 1)) (Ioc a 1) :=
    (intervalIntegral.intervalIntegrable_rpow (Or.inr hzero)).1
  rw [lintegral_mul_const'' b hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal]
  simpa only [mul_comm] using mul_le_mul_right
    (lintegral_rpow_neg_nat_sub_one_le d hd ha ha1) b

/-- The weighted cutoff scale estimate in terms of the radial potential. -/
theorem lintegral_indicator_rpow_potential_le (d : ℕ) (hd : 0 < d)
    {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) (hρR : ρ ≤ R) (b : ℝ≥0∞) :
    (∫⁻ t in Ioc (0 : ℝ) 1,
      (Ioi (ρ / R)).indicator
        (fun t => ENNReal.ofReal (t ^ (-(d : ℝ) - 1)) * (ENNReal.ofReal ρ * b)) t) ≤
      ENNReal.ofReal (R ^ d / d) * (ENNReal.ofReal (ρ ^ (1 - (d : ℝ))) * b) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have ha : 0 < ρ / R := div_pos hρ hR
  have ha1 : ρ / R ≤ 1 := (div_le_one hR).2 hρR
  have heq : ((ρ / R) ^ (-(d : ℝ)) / d) * ρ =
      (R ^ d / d) * ρ ^ (1 - (d : ℝ)) := by
    rw [Real.div_rpow hρ.le hR.le, Real.rpow_neg hρ.le, Real.rpow_neg hR.le,
      Real.rpow_natCast, Real.rpow_natCast, Real.rpow_sub hρ, Real.rpow_one,
      Real.rpow_natCast]
    have hρd : ρ ^ d ≠ 0 := ne_of_gt (pow_pos hρ _)
    have hRd : R ^ d ≠ 0 := ne_of_gt (pow_pos hR _)
    have hdne : (d : ℝ) ≠ 0 := ne_of_gt hd'
    field_simp
  calc
    _ ≤ ENNReal.ofReal ((ρ / R) ^ (-(d : ℝ)) / d) * (ENNReal.ofReal ρ * b) :=
      lintegral_indicator_rpow_neg_nat_sub_one_mul_le d hd ha ha1 _
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg ha.le _) hd'.le),
        heq, ENNReal.ofReal_mul (div_nonneg (pow_nonneg hR.le _) hd'.le), mul_assoc]

/-- The radial potential controls the cutoff integral, including at zero distance. -/
theorem lintegral_scale_cutoff_le_potential (d : ℕ) (hd : 0 < d)
    {ρ R : ℝ} (hρ : 0 ≤ ρ) (hR : 0 < R) (hρR : ρ ≤ R) (b : ℝ≥0∞) :
    (∫⁻ t in Ioc (0 : ℝ) 1,
      {t | ρ < R * t}.indicator
        (fun t => ENNReal.ofReal (t ^ (-(d : ℝ) - 1)) * (ENNReal.ofReal ρ * b)) t) ≤
      ENNReal.ofReal (R ^ d / d) * (ENNReal.ofReal (ρ ^ (1 - (d : ℝ))) * b) := by
  by_cases hz : ρ = 0
  · subst ρ
    simp only [ENNReal.ofReal_zero, zero_mul, mul_zero, indicator_zero, lintegral_zero, zero_le]
  · have hρ' : 0 < ρ := lt_of_le_of_ne hρ (Ne.symm hz)
    have hset : {t : ℝ | ρ < R * t} = Ioi (ρ / R) := by
      ext t
      simp only [mem_setOf_eq, mem_Ioi, div_lt_iff₀ hR, mul_comm]
    rw [hset]
    exact lintegral_indicator_rpow_potential_le d hd hρ' hR hρR b

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- The transformed segment integral is supported in the ball and within the scale cutoff. -/
theorem lintegral_norm_mul_lineMap_right_le (μ : Measure E) [IsAddHaarMeasure μ]
    {c x : E} {r t : ℝ} (hx : x ∈ Metric.ball c r) (ht : 0 < t) (ht1 : t ≤ 1)
    (G : E → ℝ≥0∞) :
    (∫⁻ y in Metric.ball c r, ENNReal.ofReal ‖y - x‖ * G (lineMap x y t) ∂μ) ≤
      ENNReal.ofReal (t⁻¹ ^ Module.finrank ℝ E) *
        ∫⁻ v in Metric.ball c r ∩ {v | ‖v - x‖ < 2 * r * t},
          ENNReal.ofReal (‖v - x‖ / t) * G v ∂μ := by
  rw [lintegral_norm_mul_lineMap_right μ x t ht]
  gcongr
  intro v hv
  exact ⟨image_lineMap_ball_subset hx ht.le ht1 hv,
    norm_sub_lt_of_mem_image_lineMap_ball hx ht hv⟩

/-- The Jacobian and segment length give the singular scale power. -/
theorem ofReal_inv_pow_mul_div (d : ℕ) {t a : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (t⁻¹ ^ d) * ENNReal.ofReal (a / t) =
      ENNReal.ofReal (t ^ (-(d : ℝ) - 1)) * ENNReal.ofReal a := by
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]
  congr 1
  rw [Real.rpow_sub ht, Real.rpow_neg ht.le, Real.rpow_natCast, Real.rpow_one, inv_pow]
  ring

/-- Pointwise transformed segment bound with the Jacobian combined with the distance factor. -/
theorem lintegral_norm_mul_lineMap_right_le_rpow (μ : Measure E) [IsAddHaarMeasure μ]
    {c x : E} {r t : ℝ} (hx : x ∈ Metric.ball c r) (ht : 0 < t) (ht1 : t ≤ 1)
    (G : E → ℝ≥0∞) :
    (∫⁻ y in Metric.ball c r, ENNReal.ofReal ‖y - x‖ * G (lineMap x y t) ∂μ) ≤
      ∫⁻ v in Metric.ball c r ∩ {v | ‖v - x‖ < 2 * r * t},
        ENNReal.ofReal (t ^ (-(Module.finrank ℝ E : ℝ) - 1)) *
          (ENNReal.ofReal ‖v - x‖ * G v) ∂μ := by
  refine (lintegral_norm_mul_lineMap_right_le μ hx ht ht1 G).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro v
  dsimp only
  rw [← mul_assoc, ofReal_inv_pow_mul_div _ ht, mul_assoc]


/-- Integrating segment lengths over a ball is controlled by the radial potential. -/
theorem lintegral_ball_segment_le_potential (μ : Measure E) [IsAddHaarMeasure μ]
    {c x : E} {r : ℝ} (hx : x ∈ Metric.ball c r)
    (hd : 0 < Module.finrank ℝ E) (G : E → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ y in Metric.ball c r, ∫⁻ t in Ioc (0 : ℝ) 1,
      ENNReal.ofReal ‖y - x‖ * G (lineMap x y t) ∂volume ∂μ) ≤
    ENNReal.ofReal ((2 * r) ^ Module.finrank ℝ E / Module.finrank ℝ E) *
      ∫⁻ v in Metric.ball c r,
        ENNReal.ofReal (‖v - x‖ ^ (1 - (Module.finrank ℝ E : ℝ))) * G v ∂μ := by
  let d := Module.finrank ℝ E
  let S : Set (ℝ × E) := {p | ‖p.2 - x‖ < 2 * r * p.1}
  let F : ℝ × E → ℝ≥0∞ := fun p => S.indicator
    (fun p => ENNReal.ofReal (p.1⁻¹ ^ (d + 1)) * (ENNReal.ofReal ‖p.2 - x‖ * G p.2)) p
  have hS : MeasurableSet S := by
    dsimp [S]
    exact measurableSet_lt (by fun_prop) (by fun_prop)
  have hF : Measurable F := by
    dsimp [F]
    exact ((by fun_prop : Measurable (fun p : ℝ × E =>
      ENNReal.ofReal (p.1⁻¹ ^ (d + 1)) * (ENNReal.ofReal ‖p.2 - x‖ * G p.2)))).indicator hS
  have hseg : Measurable (fun p : E × ℝ =>
      ENNReal.ofReal ‖p.1 - x‖ * G (lineMap x p.1 p.2)) := by
    rw [show (fun p : E × ℝ => ENNReal.ofReal ‖p.1 - x‖ * G (lineMap x p.1 p.2)) =
      (fun p : E × ℝ => ENNReal.ofReal ‖p.1 - x‖ * G ((1 - p.2) • x + p.2 • p.1)) by
        funext p; rw [lineMap_apply_module] ]
    fun_prop
  have hr : 0 < r := Metric.nonempty_ball.mp ⟨x, hx⟩
  have hpow (t : ℝ) (ht : 0 < t) : t⁻¹ ^ (d + 1) = t ^ (-(d : ℝ) - 1) := by
    rw [Real.rpow_sub ht, Real.rpow_neg ht.le, Real.rpow_natCast, Real.rpow_one, inv_pow, pow_succ]
    ring
  calc
    _ = ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ y in Metric.ball c r,
        ENNReal.ofReal ‖y - x‖ * G (lineMap x y t) ∂μ ∂volume :=
      lintegral_lintegral_swap hseg.aemeasurable
    _ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ v in Metric.ball c r, F (t, v) ∂μ ∂volume := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      calc
        _ ≤ ∫⁻ v in Metric.ball c r ∩ {v | ‖v - x‖ < 2 * r * t},
            ENNReal.ofReal (t ^ (-(d : ℝ) - 1)) *
              (ENNReal.ofReal ‖v - x‖ * G v) ∂μ :=
          lintegral_norm_mul_lineMap_right_le_rpow μ hx ht.1 ht.2 G
        _ = _ := by
          rw [inter_comm, ← setLIntegral_indicator (measurableSet_lt (by fun_prop) (by fun_prop))]
          apply lintegral_congr
          intro v
          simp only [F, S, indicator_apply, mem_setOf_eq, hpow t ht.1]
    _ = ∫⁻ v in Metric.ball c r, ∫⁻ t in Ioc (0 : ℝ) 1, F (t, v) ∂volume ∂μ :=
      lintegral_lintegral_swap hF.aemeasurable
    _ ≤ ∫⁻ v in Metric.ball c r,
        ENNReal.ofReal ((2 * r) ^ d / d) *
          (ENNReal.ofReal (‖v - x‖ ^ (1 - (d : ℝ))) * G v) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_ball] with v hv
      have hvx : ‖v - x‖ ≤ 2 * r := by
        have hv' : dist v c < r := hv
        have hx' : dist x c < r := hx
        have ht := dist_triangle v c x
        rw [dist_comm c x, dist_eq_norm] at ht
        linarith
      calc
        _ = ∫⁻ t in Ioc (0 : ℝ) 1,
            {t | ‖v - x‖ < 2 * r * t}.indicator
              (fun t => ENNReal.ofReal (t ^ (-(d : ℝ) - 1)) *
                (ENNReal.ofReal ‖v - x‖ * G v)) t ∂volume := by
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          simp only [F, S, indicator_apply, mem_setOf_eq, hpow t ht.1]
        _ ≤ _ := lintegral_scale_cutoff_le_potential d hd (norm_nonneg _) (by linarith) hvx (G v)
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end PercolationClusterHomogenization
