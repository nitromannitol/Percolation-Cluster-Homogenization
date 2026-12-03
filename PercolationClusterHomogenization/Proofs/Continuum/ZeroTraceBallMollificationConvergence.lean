import PercolationClusterHomogenization.Proofs.Continuum.ZeroTraceWeakDerivative
import PercolationClusterHomogenization.Proofs.Continuum.InteriorMollificationPairing

/-!
# Convergence of mollified zero extensions on balls

Scalar mollifications of a zero extension converge almost everywhere and in L¹ on
coordinate Euclidean balls.
-/

namespace PercolationClusterHomogenization.Continuum

open Filter MeasureTheory
open scoped ENNReal Topology

noncomputable section

private theorem euclidean_ball_subset_sup_ball {d : ℕ} (z : Point d) (r : ℝ) :
    {x : Point d | ‖(WithLp.toLp 2 (x - z) : EuclideanSpace ℝ (Fin d))‖ < r} ⊆
      Metric.ball z (r + 1) := by
  intro x hx
  have hnorm : ‖x - z‖ < r := by
    apply lt_of_le_of_lt _ hx
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro i
    exact PiLp.norm_apply_le (WithLp.toLp 2 (x - z) : EuclideanSpace ℝ (Fin d)) i
  rw [Metric.mem_ball, dist_eq_norm]
  linarith

/-- The mollified zero extension converges almost everywhere on the Euclidean ball. -/
theorem WeakW1.ae_tendsto_zeroExtension_ballMollification {d : ℕ} {U : Set (Point d)}
    (hU : MeasurableSet U) (u : WeakW1 U 2) (hu : HasZeroTrace u)
    (z : Point d) (r : ℝ) :
    ∀ᵐ x ∂volume.restrict {x : Point d |
        ‖(WithLp.toLp 2 (x - z) : EuclideanSpace ℝ (Fin d))‖ < r},
      Tendsto (fun n => interiorMollification (Metric.ball z (r + 1))
        (u.zeroExtension hU hu).value ((shrinkingBump d n).normed volume) x)
        atTop (𝓝 ((u.zeroExtension hU hu).value x)) := by
  let v := (u.zeroExtension hU hu).restrict (Set.subset_univ (Metric.ball z (r + 1)))
  have h := ae_tendsto_interiorMollification Metric.isOpen_ball.measurableSet
    measure_ball_lt_top.ne v.value_memLp (shrinkingBump d) (tendsto_shrinkingBump_rOut d)
    (Filter.Eventually.of_forall fun n => (shrinkingBump_rOut_eq d n).le)
  exact ae_mono (Measure.restrict_mono_set volume (euclidean_ball_subset_sup_ball z r)) h

/-- The mollified zero extension converges strongly in L¹ on the Euclidean ball. -/
theorem WeakW1.tendsto_eLpNorm_zeroExtension_ballMollification_sub_one
    {d : ℕ} {U : Set (Point d)} (hU : MeasurableSet U) (u : WeakW1 U 2)
    (hu : HasZeroTrace u) (z : Point d) (r : ℝ) :
    Tendsto (fun n => eLpNorm
      (interiorMollification (Metric.ball z (r + 1)) (u.zeroExtension hU hu).value
        ((shrinkingBump d n).normed volume) - (u.zeroExtension hU hu).value)
      1 (volume.restrict {x : Point d |
        ‖(WithLp.toLp 2 (x - z) : EuclideanSpace ℝ (Fin d))‖ < r})) atTop (𝓝 0) := by
  let v := (u.zeroExtension hU hu).restrict (Set.subset_univ (Metric.ball z (r + 1)))
  have h := tendsto_eLpNorm_interiorMollification_sub_one Metric.isOpen_ball.measurableSet
    measure_ball_lt_top.ne v.value_memLp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
  · intro n
    exact bot_le
  · intro n
    exact eLpNorm_mono_measure _
      (Measure.restrict_mono_set volume (euclidean_ball_subset_sup_ball z r))

/-- The zero extension is integrable on the Euclidean ball. -/
theorem WeakW1.integrable_zeroExtension_euclideanBall {d : ℕ} {U : Set (Point d)}
    (hU : MeasurableSet U) (u : WeakW1 U 2) (hu : HasZeroTrace u)
    (z : Point d) (r : ℝ) :
    Integrable (u.zeroExtension hU hu).value (volume.restrict {x : Point d |
      ‖(WithLp.toLp 2 (x - z) : EuclideanSpace ℝ (Fin d))‖ < r}) := by
  let μ := volume.restrict {x : Point d |
    ‖(WithLp.toLp 2 (x - z) : EuclideanSpace ℝ (Fin d))‖ < r}
  have hμ : μ ≤ volume.restrict (Metric.ball z (r + 1)) :=
    Measure.restrict_mono_set volume (euclidean_ball_subset_sup_ball z r)
  letI : IsFiniteMeasure (volume.restrict (Metric.ball z (r + 1))) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  haveI : IsFiniteMeasure μ := ⟨lt_of_le_of_lt (hμ Set.univ)
    (measure_lt_top (volume.restrict (Metric.ball z (r + 1))) Set.univ)⟩
  let v := (u.zeroExtension hU hu).restrict (Set.subset_univ (Metric.ball z (r + 1)))
  exact (v.value_memLp.mono_measure hμ).integrable (by norm_num)

/-- Every mollified zero extension is integrable on the Euclidean ball. -/
theorem WeakW1.integrable_zeroExtension_ballMollification {d : ℕ} {U : Set (Point d)}
    (hU : MeasurableSet U) (u : WeakW1 U 2) (hu : HasZeroTrace u)
    (z : Point d) (r : ℝ) (n : ℕ) :
    Integrable (interiorMollification (Metric.ball z (r + 1))
      (u.zeroExtension hU hu).value ((shrinkingBump d n).normed volume))
      (volume.restrict {x : Point d |
        ‖(WithLp.toLp 2 (x - z) : EuclideanSpace ℝ (Fin d))‖ < r}) := by
  let μ := volume.restrict {x : Point d |
    ‖(WithLp.toLp 2 (x - z) : EuclideanSpace ℝ (Fin d))‖ < r}
  have hμ : μ ≤ volume.restrict (Metric.ball z (r + 1)) :=
    Measure.restrict_mono_set volume (euclidean_ball_subset_sup_ball z r)
  letI : IsFiniteMeasure (volume.restrict (Metric.ball z (r + 1))) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  haveI : IsFiniteMeasure μ := ⟨lt_of_le_of_lt (hμ Set.univ)
    (measure_lt_top (volume.restrict (Metric.ball z (r + 1))) Set.univ)⟩
  let v := (u.zeroExtension hU hu).restrict (Set.subset_univ (Metric.ball z (r + 1)))
  have hs := contDiff_interiorMollification Metric.isOpen_ball.measurableSet
    measure_ball_lt_top.ne v.value_memLp ((shrinkingBump d n).contDiff_normed (μ := volume))
    ((shrinkingBump d n).hasCompactSupport_normed (μ := volume))
  have hb := eLpNorm_interiorMollification_le Metric.isOpen_ball.measurableSet v.value_memLp
    ((shrinkingBump d n).contDiff_normed (n := ⊤)).continuous.measurable
    (shrinkingBump d n).nonneg_normed (lintegral_shrinkingBump_normed d n)
  have hm : MemLp (interiorMollification (Metric.ball z (r + 1))
      (u.zeroExtension hU hu).value ((shrinkingBump d n).normed volume)) 2 volume :=
    ⟨hs.continuous.aestronglyMeasurable, lt_of_le_of_lt hb v.value_memLp.2⟩
  exact (hm.mono_measure Measure.restrict_le_self).integrable (by norm_num)

end
end PercolationClusterHomogenization.Continuum
