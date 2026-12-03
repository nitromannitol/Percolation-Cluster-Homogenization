import PercolationClusterHomogenization.Proofs.Continuum.CubeMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Exterior density of a cube

A Euclidean ball centred outside a cube contains a half-radius ball outside the cube.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The Euclidean ball on the coordinate space. -/
def euclideanBall {d : ℕ} (z : Point d) (r : ℝ) : Set (Point d) :=
  (WithLp.toLp 2) ⁻¹' Metric.ball (WithLp.toLp 2 z : EuclideanSpace ℝ (Fin d)) r

/-- The coordinate formula for the Euclidean ball. -/
theorem euclideanBall_eq_sqrt_sum {d : ℕ} (z : Point d) (r : ℝ) :
    euclideanBall z r = {x | Real.sqrt (∑ i, (x i - z i) ^ 2) < r} := by
  ext x
  simp only [euclideanBall, mem_preimage, Metric.mem_ball, dist_eq_norm,
    ← WithLp.toLp_sub, EuclideanSpace.norm_eq, Pi.sub_apply, Real.norm_eq_abs, sq_abs,
    mem_setOf_eq]

/-- Every Euclidean ball centred outside a cube contains a half-radius ball in its exterior. -/
theorem exists_euclideanBall_subset_sdiff_triadicOpenCube {d : ℕ} {m : ℕ}
    {a z : Point d} (hz : z ∉ triadicOpenCube m a) {r : ℝ} (hr : 0 < r) :
    ∃ c : Point d, euclideanBall c (r / 2) ⊆ euclideanBall z r \ triadicOpenCube m a := by
  classical
  have hi : ∃ i, z i ≤ a i ∨ a i + ((3 : ℝ) ^ m - 1) ≤ z i := by
    simpa only [triadicOpenCube, mem_setOf_eq, not_forall, not_and_or, not_lt] using hz
  obtain ⟨i, hi⟩ := hi
  rcases hi with hi | hi
  · let c : Point d := z - Pi.single i (r / 2)
    refine ⟨c, ?_⟩
    intro x hx
    have hdist : ‖(WithLp.toLp 2 (x - c) : EuclideanSpace ℝ (Fin d))‖ < r / 2 := by
      simpa [euclideanBall, Metric.mem_ball, dist_eq_norm, ← WithLp.toLp_sub] using hx
    have hsingle : ‖(WithLp.toLp 2 (Pi.single i (r / 2)) : EuclideanSpace ℝ (Fin d))‖ = r / 2 := by
      change ‖(PiLp.single 2 i (r / 2) : EuclideanSpace ℝ (Fin d))‖ = r / 2
      rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    have hcoord : |x i - c i| < r / 2 := by
      have h := PiLp.norm_apply_le (WithLp.toLp 2 (x - c) : EuclideanSpace ℝ (Fin d)) i
      simp only [Pi.sub_apply, Real.norm_eq_abs] at h
      exact lt_of_le_of_lt h hdist
    constructor
    · change ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) - WithLp.toLp 2 z‖ < r
      have heq : x - z = (x - c) - Pi.single i (r / 2) := by dsimp [c]; abel
      rw [← WithLp.toLp_sub, heq, WithLp.toLp_sub]
      have ht := norm_sub_le (WithLp.toLp 2 (x - c) : EuclideanSpace ℝ (Fin d))
        (WithLp.toLp 2 (Pi.single i (r / 2)))
      linarith
    · intro hxU
      have hxi := hxU i
      have hc : c i = z i - r / 2 := by simp [c]
      have := (abs_lt.mp hcoord).2
      linarith
  · let c : Point d := z + Pi.single i (r / 2)
    refine ⟨c, ?_⟩
    intro x hx
    have hdist : ‖(WithLp.toLp 2 (x - c) : EuclideanSpace ℝ (Fin d))‖ < r / 2 := by
      simpa [euclideanBall, Metric.mem_ball, dist_eq_norm, ← WithLp.toLp_sub] using hx
    have hsingle : ‖(WithLp.toLp 2 (Pi.single i (r / 2)) : EuclideanSpace ℝ (Fin d))‖ = r / 2 := by
      change ‖(PiLp.single 2 i (r / 2) : EuclideanSpace ℝ (Fin d))‖ = r / 2
      rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    have hcoord : |x i - c i| < r / 2 := by
      have h := PiLp.norm_apply_le (WithLp.toLp 2 (x - c) : EuclideanSpace ℝ (Fin d)) i
      simp only [Pi.sub_apply, Real.norm_eq_abs] at h
      exact lt_of_le_of_lt h hdist
    constructor
    · change ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) - WithLp.toLp 2 z‖ < r
      have heq : x - z = (x - c) + Pi.single i (r / 2) := by dsimp [c]; abel
      rw [← WithLp.toLp_sub, heq, WithLp.toLp_add]
      have ht := norm_add_le (WithLp.toLp 2 (x - c) : EuclideanSpace ℝ (Fin d))
        (WithLp.toLp 2 (Pi.single i (r / 2)))
      linarith
    · intro hxU
      have hxi := hxU i
      have hc : c i = z i + r / 2 := by simp [c]
      have := (abs_lt.mp hcoord).1
      linarith

/-- Euclidean balls have the usual translation-invariant volume. -/
theorem volume_euclideanBall {d : ℕ} (hd : 0 < d) (z : Point d) (r : ℝ) :
    volume (euclideanBall z r) = ENNReal.ofReal r ^ d *
      ENNReal.ofReal (Real.sqrt Real.pi ^ d / Real.Gamma (d / 2 + 1)) := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [euclideanBall,
    (PiLp.volume_preserving_toLp (Fin d)).measure_preimage measurableSet_ball.nullMeasurableSet,
    EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin]

/-- Euclidean balls are finite for every centre and radius. -/
theorem volume_euclideanBall_ne_top {d : ℕ} (hd : 0 < d) (z : Point d) (r : ℝ) :
    volume (euclideanBall z r) ≠ ⊤ := by
  rw [volume_euclideanBall hd]
  finiteness

/-- The cube exterior occupies at least the fraction `2⁻ᵈ` of a Euclidean ball
centred at any point outside the cube. -/
theorem volume_euclideanBall_sdiff_triadicOpenCube {d : ℕ} (hd : 0 < d) {m : ℕ}
    {a z : Point d} (hz : z ∉ triadicOpenCube m a) {r : ℝ} (hr : 0 < r) :
    (1 / 2 : ℝ) ^ d * volume.real (euclideanBall z r) ≤
      volume.real (euclideanBall z r \ triadicOpenCube m a) := by
  obtain ⟨c, hc⟩ := exists_euclideanBall_subset_sdiff_triadicOpenCube hz hr
  have h := measureReal_mono hc (measure_ne_top_of_subset sdiff_subset
    (volume_euclideanBall_ne_top hd z r))
  have hv : volume (euclideanBall c (r / 2)) =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ d) * volume (euclideanBall z r) := by
    have hscale : r / 2 = (1 / 2 : ℝ) * r := by ring
    rw [volume_euclideanBall hd, volume_euclideanBall hd, hscale,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow,
      ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_assoc]
  rw [Measure.real, hv, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)] at h
  exact h

/-- The exterior density bound holds at every point of the cube boundary. -/
theorem volume_euclideanBall_sdiff_triadicOpenCube_of_mem_frontier {d : ℕ} (hd : 0 < d)
    {m : ℕ} {a z : Point d} (hz : z ∈ frontier (triadicOpenCube m a)) {r : ℝ}
    (hr : 0 < r) :
    (1 / 2 : ℝ) ^ d * volume.real (euclideanBall z r) ≤
      volume.real (euclideanBall z r \ triadicOpenCube m a) := by
  rw [(isOpen_triadicOpenCube m a).frontier_eq] at hz
  exact volume_euclideanBall_sdiff_triadicOpenCube hd hz.2 hr

end
end PercolationClusterHomogenization.Continuum
