import PercolationClusterHomogenization.Proofs.Continuum.InteriorMollificationBounded
import PercolationClusterHomogenization.Proofs.Continuum.InteriorMollificationContraction
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Square-mean convergence of interior mollification

Shrinking normalized bump mollifications converge in `L²` on finite-measure domains.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Set Filter ContinuousLinearMap
open scoped ENNReal Topology Convolution

/-- Interior mollification commutes with subtraction of square-integrable representatives. -/
theorem interiorMollification_sub {d : ℕ} {U : Set (Point d)}
    (hU : MeasurableSet U) (hfinite : volume U ≠ ⊤) {f g ρ : Point d → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) (hg : MemLp g 2 (volume.restrict U))
    (hρ : Continuous ρ) (hc : HasCompactSupport ρ) :
    interiorMollification U (f - g) ρ =
      interiorMollification U f ρ - interiorMollification U g ρ := by
  have hfi := hc.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ)
    (integrable_indicator_of_memLp hU hfinite hf).locallyIntegrable hρ
  have hgi := hc.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ)
    (integrable_indicator_of_memLp hU hfinite hg).locallyIntegrable hρ
  ext x
  have hfint : Integrable (fun y => U.indicator f y * ρ (x - y)) := hfi x
  have hgint : Integrable (fun y => U.indicator g y * ρ (x - y)) := hgi x
  simpa [interiorMollification, convolution_mul, Set.indicator_sub', sub_mul] using
    (integral_sub hfint hgint)

/-- Normalized shrinking mollifications converge in `L²` to the original representative. -/
theorem tendsto_eLpNorm_interiorMollification_sub_two {d : ℕ} {U : Set (Point d)}
    (hU : MeasurableSet U) (hfinite : volume U ≠ ⊤) {f : Point d → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) :
    Tendsto (fun n => eLpNorm
      (interiorMollification U f ((shrinkingBump d n).normed volume) - f)
      2 (volume.restrict U)) atTop (𝓝 0) := by
  letI : Measure.WeaklyRegular (volume.restrict U : Measure (Point d)) :=
    Measure.WeaklyRegular.restrict_of_measure_ne_top hfinite
  rw [tendsto_order]
  constructor
  · intro b hb
    exact Filter.Eventually.of_forall (fun _ => lt_of_lt_of_le hb bot_le)
  · intro ε hε
    obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := 3) (by simp) (ne_of_gt hε)
    obtain ⟨g, hg, hgm⟩ := hf.exists_boundedContinuous_eLpNorm_sub_le (by norm_num)
      (show (δ : ℝ≥0∞) ≠ 0 by exact ne_of_gt (by exact_mod_cast hδ))
    have hcont := tendsto_eLpNorm_interiorMollification_sub_of_bounded hU hfinite hgm
      g.continuous.aestronglyMeasurable (norm_nonneg g) g.norm_coe_le_norm
    have hsmall : ∀ᶠ n in atTop,
        eLpNorm (interiorMollification U g ((shrinkingBump d n).normed volume) - (g : Point d → ℝ))
          2 (volume.restrict U) < δ :=
      hcont.eventually (gt_mem_nhds (by exact_mod_cast hδ))
    filter_upwards [hsmall] with n hsmall
    let ρ := (shrinkingBump d n).normed volume
    have hρc : Continuous ρ := ((shrinkingBump d n).contDiff_normed (n := ⊤)).continuous
    have hρs : HasCompactSupport ρ := (shrinkingBump d n).hasCompactSupport_normed
    have hρm : Measurable ρ := hρc.measurable
    have hmoll (v : Point d → ℝ) (hv : MemLp v 2 (volume.restrict U)) :
        MemLp (interiorMollification U v ρ) 2 (volume.restrict U) := by
      have hs := contDiff_interiorMollification hU hfinite hv
        (shrinkingBump d n).contDiff_normed hρs
      have hc := eLpNorm_interiorMollification_le hU hv hρm
        (shrinkingBump d n).nonneg_normed (lintegral_shrinkingBump_normed d n)
      apply MemLp.mono_measure Measure.restrict_le_self
      exact ⟨hs.continuous.aestronglyMeasurable, lt_of_le_of_lt hc hv.2⟩
    have hdiff : eLpNorm (interiorMollification U f ρ - interiorMollification U g ρ)
        2 (volume.restrict U) ≤ δ := by
      rw [← interiorMollification_sub hU hfinite hf hgm hρc hρs]
      exact (eLpNorm_restrict_le _ _ _ _).trans
        ((eLpNorm_interiorMollification_le hU (hf.sub hgm) hρm
          (shrinkingBump d n).nonneg_normed (lintegral_shrinkingBump_normed d n)).trans hg)
    have hlast : eLpNorm ((g : Point d → ℝ) - f) 2 (volume.restrict U) ≤ δ := by
      have heq : (g : Point d → ℝ) - f = -(f - (g : Point d → ℝ)) := by ext x; simp
      rw [heq, eLpNorm_neg]
      exact hg
    have hsum := eLpNorm_add_le ((hmoll f hf).sub (hmoll g hgm)).aestronglyMeasurable
      (((hmoll g hgm).sub hgm).add (hgm.sub hf)).aestronglyMeasurable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hsum' := eLpNorm_add_le ((hmoll g hgm).sub hgm).aestronglyMeasurable
      (hgm.sub hf).aestronglyMeasurable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have heq : interiorMollification U f ρ - f =
        (interiorMollification U f ρ - interiorMollification U g ρ) +
          ((interiorMollification U g ρ - (g : Point d → ℝ)) + ((g : Point d → ℝ) - f)) := by
      ext x
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    change eLpNorm (interiorMollification U f ρ - f) 2 (volume.restrict U) < ε
    rw [heq]
    calc
      _ ≤ eLpNorm (interiorMollification U f ρ - interiorMollification U g ρ) 2 (volume.restrict U) +
          (eLpNorm (interiorMollification U g ρ - (g : Point d → ℝ)) 2 (volume.restrict U) +
            eLpNorm ((g : Point d → ℝ) - f) 2 (volume.restrict U)) :=
        hsum.trans (add_le_add le_rfl hsum')
      _ ≤ δ + (δ + δ) := add_le_add hdiff (add_le_add hsmall.le hlast)
      _ = δ * 3 := by ring
      _ < ε := hδε


/-- Interior mollifications converge in `L²` for the value and each weak gradient coordinate. -/
theorem WeakW1.tendsto_eLpNorm_interiorMollification_sub {d : ℕ} {U : Set (Point d)}
    (hU : MeasurableSet U) (hfinite : volume U ≠ ⊤) (v : WeakW1 U 2) :
    Tendsto (fun n => eLpNorm
      (interiorMollification U v.value ((shrinkingBump d n).normed volume) - v.value)
      2 (volume.restrict U)) atTop (𝓝 0) ∧
    ∀ i, Tendsto (fun n => eLpNorm
      (interiorMollification U (v.grad i) ((shrinkingBump d n).normed volume) - v.grad i)
      2 (volume.restrict U)) atTop (𝓝 0) :=
  ⟨tendsto_eLpNorm_interiorMollification_sub_two hU hfinite v.value_memLp,
    fun i => tendsto_eLpNorm_interiorMollification_sub_two hU hfinite (v.grad_memLp i)⟩

end PercolationClusterHomogenization.Continuum
