import PercolationClusterHomogenization.Proofs.Continuum.InteriorMollificationLimit
import PercolationClusterHomogenization.Proofs.Continuum.WeakDilation

/-!
# Smooth approximation inside a domain

Shrinking mollifications approximate a weak Sobolev graph on a set where their
supports eventually fit inside the domain.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise

/-- Shrinking mollifiers around a smaller centered box fit in a larger box. -/
theorem eventually_shrinkingBump_fits_centeredBox {d : ℕ} {r R : ℝ} (hrR : r < R) :
    ∀ᶠ n in atTop, ∀ x ∈ {x : Point d | ∀ i, |x i| < r}, ∀ y,
      x - y ∈ tsupport ((shrinkingBump d n).normed volume) →
        y ∈ {x : Point d | ∀ i, |x i| < R} := by
  have hsmall := (tendsto_shrinkingBump_rOut d).eventually
    (gt_mem_nhds (sub_pos.mpr hrR))
  filter_upwards [hsmall] with n hn x hx y hy i
  rw [tsupport_shrinkingBump_normed] at hy
  have hy' : ‖x - y‖ ≤ (shrinkingBump d n).rOut := by
    simpa [Metric.mem_closedBall, dist_zero_right, shrinkingBump] using hy
  have hcoord : |x i - y i| ≤ (shrinkingBump d n).rOut := by
    have hcoord' : |x i - y i| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - y) i
    exact hcoord'.trans hy'
  have habs : |y i| ≤ |x i| + |x i - y i| := by
    calc
      |y i| = |x i - (x i - y i)| := by congr 1; ring
      _ ≤ |x i| + |x i - y i| := abs_sub _ _
  calc
    |y i| ≤ |x i| + |x i - y i| := habs
    _ ≤ |x i| + (shrinkingBump d n).rOut := add_le_add_right hcoord _
    _ < R := by linarith [hx i]

/-- A weak Sobolev graph admits smooth approximations on every set with an eventual mollifier collar. -/
theorem WeakW1.exists_smooth_approximation_of_eventually_fit {d : ℕ}
    {U V : Set (Point d)} (hU : MeasurableSet U) (hfinite : volume U ≠ ⊤)
    (hV : MeasurableSet V) (hVU : V ⊆ U) (v : WeakW1 U 2)
    (hfit : ∀ᶠ n in atTop, ∀ x ∈ V, ∀ y,
      x - y ∈ tsupport ((shrinkingBump d n).normed volume) → y ∈ U)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ g : Point d → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧
      eLpNorm (g - v.value) 2 (volume.restrict V) < ε ∧
      ∀ i, eLpNorm (partialDeriv i g - v.grad i) 2 (volume.restrict V) < ε := by
  have hv := v.tendsto_eLpNorm_interiorMollification_sub hU hfinite
  have hvalue := hv.1.eventually (gt_mem_nhds hε)
  have hgrad : ∀ᶠ n in atTop, ∀ i : Fin d,
      eLpNorm (interiorMollification U (v.grad i) ((shrinkingBump d n).normed volume) - v.grad i)
        2 (volume.restrict U) < ε := by
    exact Filter.eventually_all.mpr (fun i => (hv.2 i).eventually (gt_mem_nhds hε))
  obtain ⟨n, hnfit, hnval, hngrad⟩ := (hfit.and (hvalue.and hgrad)).exists
  let ρ := (shrinkingBump d n).normed volume
  let g := interiorMollification U v.value ρ
  refine ⟨g, contDiff_interiorMollification hU hfinite v.value_memLp
    (shrinkingBump d n).contDiff_normed (shrinkingBump d n).hasCompactSupport_normed, ?_, ?_⟩
  · exact (eLpNorm_mono_measure _ (Measure.restrict_mono hVU le_rfl)).trans_lt hnval
  · intro i
    have heq : (partialDeriv i g - v.grad i) =ᵐ[volume.restrict V]
        (interiorMollification U (v.grad i) ρ - v.grad i) := by
      filter_upwards [MeasureTheory.ae_restrict_mem hV] with x hx
      simp only [Pi.sub_apply]
      rw [v.partialDeriv_interiorMollification hU hfinite ρ
        (shrinkingBump d n).contDiff_normed (shrinkingBump d n).hasCompactSupport_normed i x
        (hnfit x hx)]
    rw [eLpNorm_congr_ae heq]
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono hVU le_rfl)).trans_lt (hngrad i)

/-- Smooth approximation of the actual value and gradient of a positively dilated graph. -/
theorem WeakW1.exists_smooth_approximation_comp_smul {d : ℕ}
    {U V : Set (Point d)} (hU : MeasurableSet U) (hfinite : volume U ≠ ⊤)
    (hV : MeasurableSet V) (hVU : V ⊆ U) {a : ℝ} (ha : 0 < a)
    (u : WeakW1 (a • U) 2)
    (hfit : ∀ᶠ n in atTop, ∀ x ∈ V, ∀ y,
      x - y ∈ tsupport ((shrinkingBump d n).normed volume) → y ∈ U)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ g : Point d → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧
      eLpNorm (fun x => g x - u.value (a • x)) 2 (volume.restrict V) < ε ∧
      ∀ i, eLpNorm (fun x => partialDeriv i g x - a * u.grad i (a • x))
        2 (volume.restrict V) < ε := by
  exact (u.comp_smul hU ha).exists_smooth_approximation_of_eventually_fit
    hU hfinite hV hVU hfit hε

end PercolationClusterHomogenization.Continuum
