import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import PercolationClusterHomogenization.Proofs.Continuum.SmoothBallSegment

/-!
# Change of variables along a segment

Positive dilations along a segment transform Haar measure by the reciprocal power of the scale.
-/

open Set MeasureTheory MeasureTheory.Measure AffineMap
open scoped ENNReal

namespace PercolationClusterHomogenization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- Change variables along segments in a set with respect to Haar measure. -/
theorem lintegral_lineMap_right (μ : Measure E) [IsAddHaarMeasure μ]
    (x : E) (t : ℝ) (ht : 0 < t) (s : Set E) (F : E → ℝ≥0∞) :
    (∫⁻ y in s, F (lineMap x y t) ∂μ) =
      ENNReal.ofReal (t⁻¹ ^ Module.finrank ℝ E) *
        ∫⁻ v in (fun y => lineMap x y t) '' s, F v ∂μ := by
  let a : E := (1 - t) • x
  let h : E ≃ₜ E := (Homeomorph.smulOfNeZero t ht.ne').trans (Homeomorph.addLeft a)
  let e : E ≃ᵐ E := h.toMeasurableEquiv
  have he (y : E) : e y = lineMap x y t := by
    simp [e, h, a, lineMap_apply_module]
  have hmap : μ.map e = ENNReal.ofReal (t⁻¹ ^ Module.finrank ℝ E) • μ := by
    have heq : (e : E → E) = (fun y : E => a + y) ∘ (fun y : E => t • y) := by
      funext y
      simp [e, h]
    rw [heq, ← Measure.map_map (by fun_prop) (by fun_prop), map_addHaar_smul μ ht.ne',
      Measure.map_smul, map_add_left_eq_self]
    congr 2
    rw [abs_of_pos (inv_pos.mpr (pow_pos ht _)), inv_pow]
  have hpre : e ⁻¹' (e '' s) = s := preimage_image_eq s e.injective
  calc
    (∫⁻ y in s, F (lineMap x y t) ∂μ) = ∫⁻ y in s, F (e y) ∂μ := by simp only [he]
    _ = ∫⁻ v, F v ∂((μ.restrict s).map e) := (lintegral_map_equiv F e).symm
    _ = ∫⁻ v in e '' s, F v ∂(μ.map e) := by rw [e.restrict_map, hpre]
    _ = ENNReal.ofReal (t⁻¹ ^ Module.finrank ℝ E) * ∫⁻ v in e '' s, F v ∂μ := by
      rw [hmap, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
    _ = _ := by simp only [he]

/-- Weighted change of variables along a positive segment dilation. -/
theorem lintegral_norm_mul_lineMap_right (μ : Measure E) [IsAddHaarMeasure μ]
    (x : E) (t : ℝ) (ht : 0 < t) (s : Set E) (G : E → ℝ≥0∞) :
    (∫⁻ y in s, ENNReal.ofReal ‖y - x‖ * G (lineMap x y t) ∂μ) =
      ENNReal.ofReal (t⁻¹ ^ Module.finrank ℝ E) *
        ∫⁻ v in (fun y => lineMap x y t) '' s,
          ENNReal.ofReal (‖v - x‖ / t) * G v ∂μ := by
  calc
    _ = ∫⁻ y in s, ENNReal.ofReal (‖lineMap x y t - x‖ / t) *
        G (lineMap x y t) ∂μ := by
      apply lintegral_congr
      intro y
      rw [lineMap_apply_module', add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht, mul_div_cancel_left₀ _ ht.ne']
    _ = _ := lintegral_lineMap_right μ x t ht s (fun v => ENNReal.ofReal (‖v - x‖ / t) * G v)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- A segment dilation of a ball about a point in the ball remains in the ball. -/
theorem image_lineMap_ball_subset {c x : E} {r t : ℝ} (hx : x ∈ Metric.ball c r)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    (fun y => lineMap x y t) '' Metric.ball c r ⊆ Metric.ball c r := by
  rintro v ⟨y, hy, rfl⟩
  exact (convex_iff_segment_subset.mp (convex_ball c r) hx hy)
    (lineMap_mem_segment ℝ x y ⟨ht₀, ht₁⟩)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- Every point in the dilated ball has distance less than `2 * r * t` from its center. -/
theorem norm_sub_lt_of_mem_image_lineMap_ball {c x v : E} {r t : ℝ}
    (hx : x ∈ Metric.ball c r) (ht : 0 < t)
    (hv : v ∈ (fun y => lineMap x y t) '' Metric.ball c r) :
    ‖v - x‖ < 2 * r * t := by
  obtain ⟨y, hy, rfl⟩ := hv
  simpa only [dist_eq_norm, norm_sub_rev] using
    (dist_left_lineMap_lt_two_mul_radius_mul hx hy ht)

end PercolationClusterHomogenization
