import PercolationClusterHomogenization.Proofs.Continuum.CubeExteriorDensity

/-!
# Euclidean balls near a coordinate ball

A small Euclidean ball is either inside a set, or can be enlarged about a point outside it
while staying in a larger coordinate ball.
-/

namespace PercolationClusterHomogenization.Continuum

open Set

noncomputable section

private theorem norm_sub_le_euclidean {d : ℕ} (x y : Point d) :
    ‖x - y‖ ≤ ‖(WithLp.toLp 2 (x - y) : EuclideanSpace ℝ (Fin d))‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro i
  simpa only [Real.norm_eq_abs, Pi.sub_apply] using
    (PiLp.norm_apply_le (WithLp.toLp 2 (x - y) : EuclideanSpace ℝ (Fin d)) i)

private theorem euclideanBall_half_subset_ball_two_mul {d : ℕ} {z c y : Point d}
    {r : ℝ} (hr : 0 < r) (hc : c ∈ Metric.closedBall z r)
    (hy : y ∈ euclideanBall c (r / 8)) :
    euclideanBall y (r / 2) ⊆ Metric.ball z (2 * r) := by
  intro x hx
  have hx' : ‖(WithLp.toLp 2 (x - y) : EuclideanSpace ℝ (Fin d))‖ < r / 2 := by
    simpa [euclideanBall, Metric.mem_ball, dist_eq_norm, ← WithLp.toLp_sub] using hx
  have hy' : ‖(WithLp.toLp 2 (y - c) : EuclideanSpace ℝ (Fin d))‖ < r / 8 := by
    simpa [euclideanBall, Metric.mem_ball, dist_eq_norm, ← WithLp.toLp_sub] using hy
  have hc' : ‖c - z‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hc
  have hxy := norm_sub_le_euclidean x y
  have hyc := norm_sub_le_euclidean y c
  have ht₁ := norm_add_le (x - y) (y - c)
  have ht₂ := norm_add_le (x - c) (c - z)
  have he₁ : x - y + (y - c) = x - c := by abel
  have he₂ : x - c + (c - z) = x - z := by abel
  rw [he₁] at ht₁
  rw [he₂] at ht₂
  simp only [Metric.mem_ball, dist_eq_norm]
  linarith

/-- A cover ball either has its eighth-radius enlargement inside `U`, or is contained in a
quarter-radius ball centered outside `U`. In both cases the corresponding half-radius ball
is contained in the coordinate ball of twice the original radius. -/
theorem euclideanBall_subset_or_exists_not_mem {d : ℕ} {z c : Point d} {r : ℝ}
    (hr : 0 < r) (hc : c ∈ Metric.closedBall z r) (U : Set (Point d)) :
    (euclideanBall c (r / 8) ⊆ U ∧
      euclideanBall c (r / 2) ⊆ Metric.ball z (2 * r)) ∨
    ∃ y ∉ U, y ∈ euclideanBall c (r / 8) ∧
      euclideanBall c (r / 16) ⊆ euclideanBall y (r / 4) ∧
      euclideanBall y (r / 2) ⊆ Metric.ball z (2 * r) := by
  classical
  by_cases h : euclideanBall c (r / 8) ⊆ U
  · left
    refine ⟨h, euclideanBall_half_subset_ball_two_mul hr hc ?_⟩
    simpa [euclideanBall] using (show 0 < r / 8 by positivity)
  · right
    obtain ⟨y, hy, hyU⟩ := Set.not_subset.mp h
    refine ⟨y, hyU, hy, ?_, euclideanBall_half_subset_ball_two_mul hr hc hy⟩
    intro x hx
    have hx' : dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 c) <
        r / 16 := hx
    have hy' : dist (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 c) <
        r / 8 := hy
    change dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 y) < r / 4
    have ht := dist_triangle_right (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))
      (WithLp.toLp 2 y) (WithLp.toLp 2 c)
    linarith

end
end PercolationClusterHomogenization.Continuum
