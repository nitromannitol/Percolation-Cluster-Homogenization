import PercolationClusterHomogenization.Proofs.Continuum.CubeExteriorDensity
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Finite Euclidean ball covers of coordinate balls

A coordinate ball has a dimensionally bounded cover by small Euclidean balls whose centers lie
in its closure.
-/

namespace PercolationClusterHomogenization.Continuum

open Set

noncomputable section

/-- A Euclidean half-radius ball at a point of the closed coordinate ball lies in the
coordinate ball of twice the radius. -/
theorem euclideanBall_subset_ball_two_mul {d : ℕ} {z c : Point d} {r : ℝ}
    (hr : 0 < r) (hc : c ∈ Metric.closedBall z r) :
    euclideanBall c (r / 2) ⊆ Metric.ball z (2 * r) := by
  intro x hx
  have hxe : ‖(WithLp.toLp 2 (x - c) : EuclideanSpace ℝ (Fin d))‖ < r / 2 := by
    simpa [euclideanBall, Metric.mem_ball, dist_eq_norm, ← WithLp.toLp_sub] using hx
  have hxs : ‖x - c‖ ≤ ‖(WithLp.toLp 2 (x - c) : EuclideanSpace ℝ (Fin d))‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro i
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using
      (PiLp.norm_apply_le (WithLp.toLp 2 (x - c) : EuclideanSpace ℝ (Fin d)) i)
  have hc' : ‖c - z‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hc
  have htri := norm_add_le (x - c) (c - z)
  have heq : x - c + (c - z) = x - z := by abel
  rw [heq] at htri
  simp only [Metric.mem_ball, dist_eq_norm]
  linarith

/-- A dimension-dependent number of Euclidean balls covers every coordinate ball. -/
theorem exists_finite_euclideanBall_cover (d : ℕ) :
    ∃ N : ℕ, ∀ (z : Point d) (r : ℝ), 0 < r →
      ∃ centers : Finset (Point d), centers.card ≤ N ∧
        (∀ c ∈ centers, c ∈ Metric.closedBall z r) ∧
        (∀ x ∈ Metric.ball z r, ∃ c ∈ centers, x ∈ euclideanBall c (r / 16)) ∧
        (∀ c ∈ centers, euclideanBall c (r / 2) ⊆ Metric.ball z (2 * r)) := by
  classical
  let K : Set (Point d) := Metric.closedBall 0 1
  have hK : IsCompact K := isCompact_closedBall _ _
  have hopen (c : K) : IsOpen (euclideanBall c.1 (1 / 16)) := by
    exact Metric.isOpen_ball.preimage (PiLp.continuous_toLp 2 _)
  have hcover : K ⊆ ⋃ c : K, euclideanBall c.1 (1 / 16) := by
    intro x hx
    refine mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
    simp [euclideanBall]
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun c : K => euclideanBall c.1 (1 / 16)) hopen hcover
  refine ⟨s.card, ?_⟩
  intro z r hr
  let f : K → Point d := fun c => z + r • c.1
  have hcenter (c : Point d) (hc : c ∈ s.image f) : c ∈ Metric.closedBall z r := by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hc
    have ha : ‖a.1‖ ≤ 1 := by
      have hdist : dist a.1 (0 : Point d) ≤ 1 := a.2
      simpa only [dist_zero_right] using hdist
    simp only [f, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos hr]
    nlinarith [norm_nonneg a.1]
  refine ⟨s.image f, Finset.card_image_le, hcenter, ?_, ?_⟩
  · intro x hx
    let y : Point d := r⁻¹ • (x - z)
    have hy : y ∈ K := by
      have hx' : ‖x - z‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      simp only [K, Metric.mem_closedBall, dist_zero_right, y, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr)]
      exact le_of_lt ((inv_mul_lt_iff₀ hr).2 (by simpa using hx'))
    obtain ⟨a, ha, hya⟩ := mem_iUnion₂.mp (hs hy)
    refine ⟨f a, Finset.mem_image.mpr ⟨a, ha, rfl⟩, ?_⟩
    have hya' : ‖(WithLp.toLp 2 (y - a.1) : EuclideanSpace ℝ (Fin d))‖ < 1 / 16 := by
      simpa [euclideanBall, Metric.mem_ball, dist_eq_norm, ← WithLp.toLp_sub] using hya
    have heq : x - f a = r • (y - a.1) := by
      dsimp [f, y]
      rw [smul_sub, smul_smul, mul_inv_cancel₀ (ne_of_gt hr), one_smul]
      abel
    have hn : ‖(WithLp.toLp 2 (x - f a) : EuclideanSpace ℝ (Fin d))‖ < r / 16 := by
      rw [heq, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      nlinarith
    simpa [euclideanBall, Metric.mem_ball, dist_eq_norm, ← WithLp.toLp_sub] using hn
  · intro c hc
    exact euclideanBall_subset_ball_two_mul hr (hcenter c hc)

end
end PercolationClusterHomogenization.Continuum
