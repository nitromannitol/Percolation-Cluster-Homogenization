import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Smooth Euclidean cutoffs

A fixed smooth cutoff has bounded derivative independently of its argument.
-/

namespace PercolationClusterHomogenization.Continuum

open Set
open scoped ContDiff

/-- A unit-scale Euclidean cutoff with a uniform bound on its derivative. -/
theorem exists_euclidean_unit_cutoff (d : ℕ) :
    ∃ (C : ℝ) (η : EuclideanSpace ℝ (Fin d) → ℝ),
      0 ≤ C ∧ ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
      (∀ x ∈ Metric.ball 0 (1 / 2 : ℝ), η x = 1) ∧
      tsupport η ⊆ Metric.closedBall 0 (3 / 4 : ℝ) ∧
      ∀ x, ‖fderiv ℝ η x‖ ≤ C := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  have hs : ContDiff ℝ ∞ b := b.contDiff
  obtain ⟨C, hC⟩ := (hs.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (b.hasCompactSupport.fderiv ℝ)
  refine ⟨max C 0, b, le_max_right _ _, hs, b.hasCompactSupport, ?_, ?_, ?_, ?_⟩
  · intro x
    exact ⟨b.nonneg, b.le_one⟩
  · intro x hx
    apply b.one_of_mem_closedBall
    exact Metric.ball_subset_closedBall hx
  · exact (b.tsupport_eq).subset
  · intro x
    exact (hC x).trans (le_max_left _ _)

end PercolationClusterHomogenization.Continuum
