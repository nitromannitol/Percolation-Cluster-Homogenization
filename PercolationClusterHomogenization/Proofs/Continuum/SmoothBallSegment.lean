import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

/-!
# Smooth estimates along ball segments

The oscillation of a continuously differentiable function along a segment is bounded by
its length times the integral of the norm of the derivative along that segment.
-/

open Set MeasureTheory Metric AffineMap
open scoped Interval

namespace PercolationClusterHomogenization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuously differentiable function on an open ball satisfies the line segment estimate. -/
theorem abs_sub_le_norm_sub_mul_integral_fderiv_of_mem_ball
    {f : E → ℝ} {c x y : E} {r : ℝ}
    (hf : ContDiffOn ℝ 1 f (ball c r)) (hx : x ∈ ball c r) (hy : y ∈ ball c r) :
    IntervalIntegrable (fun t : ℝ => ‖fderiv ℝ f (lineMap x y t)‖) volume 0 1 ∧
    |f x - f y| ≤ ‖x - y‖ * ∫ t in (0 : ℝ)..1, ‖fderiv ℝ f (lineMap x y t)‖ := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, lineMap x y t ∈ ball c r := by
    intro t ht
    exact (convex_iff_segment_subset.mp (convex_ball c r) hx hy)
      (lineMap_mem_segment ℝ x y ht)
  have hline : ContinuousOn (lineMap x y) (Icc (0 : ℝ) 1) :=
    lineMap_continuous.continuousOn
  have hnorm : ContinuousOn (fun t : ℝ => ‖fderiv ℝ f (lineMap x y t)‖) (Icc 0 1) :=
    ((hf.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).comp hline hmem).norm
  refine ⟨hnorm.intervalIntegrable_of_Icc zero_le_one, ?_⟩
  have hcont : ContinuousOn (fun t : ℝ => f (lineMap x y t)) (Icc 0 1) :=
    hf.continuousOn.comp hline hmem
  have hderiv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun t : ℝ => f (lineMap x y t))
        (fderiv ℝ f (lineMap x y t) (y - x)) t := by
    exact ((hf.differentiableOn (by norm_num)).differentiableAt (isOpen_ball.mem_nhds (hmem t ht))).hasFDerivAt.comp_hasDerivAt t
      hasDerivAt_lineMap
  have hbound : ‖(fun t : ℝ => f (lineMap x y t)) 1 -
      (fun t : ℝ => f (lineMap x y t)) 0‖ ≤
      ∫ t in (0 : ℝ)..1, ‖x - y‖ * ‖fderiv ℝ f (lineMap x y t)‖ := by
    apply norm_sub_le_integral_of_norm_deriv_le_of_le zero_le_one hcont
    · intro t ht
      exact (hderiv t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    · filter_upwards with t ht
      rw [(hderiv t (Ioo_subset_Icc_self ht)).deriv]
      simpa only [norm_sub_rev, mul_comm] using (fderiv ℝ f (lineMap x y t)).le_opNorm (y - x)
    · exact (continuousOn_const.mul hnorm).intervalIntegrable_of_Icc zero_le_one
  rw [intervalIntegral.integral_const_mul] at hbound
  simpa only [lineMap_apply_one, lineMap_apply_zero, Real.norm_eq_abs, abs_sub_comm] using hbound

/-- A point on a positive dilation of a ball segment lies within distance `2 * r * t`
of its initial point. -/
theorem dist_left_lineMap_lt_two_mul_radius_mul {c x y : E} {r t : ℝ}
    (hx : x ∈ ball c r) (hy : y ∈ ball c r) (ht : 0 < t) :
    dist x (lineMap x y t) < 2 * r * t := by
  have hxy : dist x y < 2 * r := by
    have hx' : dist x c < r := hx
    have hy' : dist y c < r := hy
    have htri := dist_triangle x c y
    rw [dist_comm c y] at htri
    linarith
  rw [dist_left_lineMap, Real.norm_eq_abs, abs_of_pos ht]
  nlinarith

end PercolationClusterHomogenization
