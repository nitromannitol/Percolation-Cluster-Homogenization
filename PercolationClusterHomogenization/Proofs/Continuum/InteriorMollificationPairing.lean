import PercolationClusterHomogenization.Proofs.Continuum.InteriorMollificationApproximation
import PercolationClusterHomogenization.Proofs.Continuum.InteriorMollificationContraction
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-!
# Convergence of interior mollification pairings

On finite domains the mollifications of a square-integrable representative converge in L¹.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section

private theorem unifIntegrable_one_of_bounded_two {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : ℕ → α → ℝ} {C : ℝ} (hC : 0 < C)
    (hF : ∀ n, AEStronglyMeasurable (F n) μ)
    (hbound : ∀ n, eLpNorm (F n) 2 μ ≤ ENNReal.ofReal C) :
    UnifIntegrable F 1 μ := by
  intro ε hε
  refine ⟨(ε / C) ^ 2, sq_pos_of_pos (div_pos hε hC), ?_⟩
  intro n s hs hsmall
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hs]
  calc
    eLpNorm (F n) 1 (μ.restrict s) ≤ eLpNorm (F n) 2 (μ.restrict s) *
        (μ.restrict s) Set.univ ^ (1 / 2 : ℝ) := by
      convert eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (μ := μ.restrict s) (f := F n) (p := 1) (q := 2)
        (by norm_num) ((hF n).restrict) using 1; norm_num
    _ ≤ ENNReal.ofReal C * (ENNReal.ofReal ((ε / C) ^ 2)) ^ (1 / 2 : ℝ) := by
      gcongr
      · exact (eLpNorm_restrict_le _ _ _ _).trans (hbound n)
      · simpa [Measure.restrict_apply hs] using hsmall
    _ = ENNReal.ofReal ε := by
      rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num)]
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs, abs_of_nonneg (div_nonneg hε.le hC.le)]
      rw [← ENNReal.ofReal_mul hC.le, mul_div_cancel₀ ε hC.ne']

/-- Normalized shrinking mollifications converge in L¹ to the given representative. -/
theorem tendsto_eLpNorm_interiorMollification_sub_one {d : ℕ} {U : Set (Point d)}
    (hU : MeasurableSet U) (hfinite : volume U ≠ ⊤) {f : Point d → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) :
    Tendsto (fun n => eLpNorm
      (interiorMollification U f ((shrinkingBump d n).normed volume) - f)
      1 (volume.restrict U)) atTop (𝓝 0) := by
  letI : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hfinite
  let F : ℕ → Point d → ℝ := fun n =>
    interiorMollification U f ((shrinkingBump d n).normed volume)
  have hF (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (F n) :=
    contDiff_interiorMollification hU hfinite hf (shrinkingBump d n).contDiff_normed
      (shrinkingBump d n).hasCompactSupport_normed
  have hb (n : ℕ) : eLpNorm (F n) 2 (volume.restrict U) ≤ eLpNorm f 2 (volume.restrict U) :=
    (eLpNorm_restrict_le _ _ _ _).trans
      (eLpNorm_interiorMollification_le hU hf ((shrinkingBump d n).contDiff_normed (n := ⊤)).continuous.measurable
        (shrinkingBump d n).nonneg_normed (lintegral_shrinkingBump_normed d n))
  let C : ℝ := (eLpNorm f 2 (volume.restrict U)).toReal + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hbound (n : ℕ) : eLpNorm (F n) 2 (volume.restrict U) ≤ ENNReal.ofReal C := by
    calc
      _ ≤ eLpNorm f 2 (volume.restrict U) := hb n
      _ = ENNReal.ofReal (eLpNorm f 2 (volume.restrict U)).toReal :=
        (ENNReal.ofReal_toReal hf.2.ne).symm
      _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (by dsimp [C]; linarith)
  apply tendsto_Lp_finite_of_tendsto_ae (by norm_num) (by norm_num)
    (fun n => (hF n).continuous.aestronglyMeasurable.restrict)
    (hf.mono_exponent (by norm_num))
    (unifIntegrable_one_of_bounded_two hC
      (fun n => (hF n).continuous.aestronglyMeasurable.restrict) hbound)
  exact ae_tendsto_interiorMollification hU hfinite hf (shrinkingBump d)
    (tendsto_shrinkingBump_rOut d)
    (Filter.Eventually.of_forall fun n => (shrinkingBump_rOut_eq d n).le)

/-- Pairing mollifications with a bounded measurable function on an inner set converges to the
pairing with the original representative. -/
theorem tendsto_integral_interiorMollification_mul {d : ℕ} {U V : Set (Point d)}
    (hU : MeasurableSet U) (hfinite : volume U ≠ ⊤) (hVU : V ⊆ U)
    {f g : Point d → ℝ} (hf : MemLp f 2 (volume.restrict U))
    (hg : AEStronglyMeasurable g (volume.restrict V)) {C : ℝ}
    (hg_bound : ∀ᵐ x ∂volume.restrict V, ‖g x‖ ≤ C) :
    Tendsto (fun n => ∫ x in V,
      interiorMollification U f ((shrinkingBump d n).normed volume) x * g x)
      atTop (𝓝 (∫ x in V, f x * g x)) := by
  let μ := volume.restrict V
  let F : ℕ → Point d → ℝ := fun n =>
    interiorMollification U f ((shrinkingBump d n).normed volume)
  letI : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hfinite
  have hμ : μ ≤ volume.restrict U := Measure.restrict_mono_set volume hVU
  haveI : IsFiniteMeasure μ := ⟨lt_of_le_of_lt (hμ Set.univ)
    (measure_lt_top (volume.restrict U) Set.univ)⟩
  have hfV : MemLp f 2 μ := hf.mono_measure hμ
  have hF (n : ℕ) : MemLp (F n) 2 μ := by
    have hs : ContDiff ℝ (⊤ : ℕ∞) (F n) :=
      contDiff_interiorMollification hU hfinite hf (shrinkingBump d n).contDiff_normed
        (shrinkingBump d n).hasCompactSupport_normed
    have hb := eLpNorm_interiorMollification_le hU hf
      ((shrinkingBump d n).contDiff_normed (n := ⊤)).continuous.measurable
      (shrinkingBump d n).nonneg_normed (lintegral_shrinkingBump_normed d n)
    apply MemLp.mono_measure Measure.restrict_le_self
    exact ⟨hs.continuous.aestronglyMeasurable, lt_of_le_of_lt hb hf.2⟩
  have hf_int : Integrable (fun x => f x * g x) μ :=
    (hfV.integrable (by norm_num)).mul_bdd hg hg_bound
  have hF_int (n : ℕ) : Integrable (fun x => F n x * g x) μ :=
    ((hF n).integrable (by norm_num)).mul_bdd hg hg_bound
  have hL1 := tendsto_eLpNorm_interiorMollification_sub_one hU hfinite hf
  have hlim : Tendsto (fun n => eLpNorm (fun x => F n x * g x - f x * g x) 1 μ)
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n => ENNReal.ofReal C *
        eLpNorm (F n - f) 1 (volume.restrict U)) atTop (𝓝 0) by
        simpa using ENNReal.Tendsto.const_mul hL1 (Or.inr ENNReal.ofReal_ne_top))
    · intro n
      exact bot_le
    · intro n
      calc
        _ ≤ ENNReal.ofReal C * eLpNorm (F n - f) 1 μ := by
          apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul _ 1
          filter_upwards [hg_bound] with x hx
          rw [← sub_mul, norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
        _ ≤ ENNReal.ofReal C * eLpNorm (F n - f) 1 (volume.restrict U) :=
          mul_le_mul_right (eLpNorm_mono_measure (F n - f) hμ) _
  apply tendsto_integral_of_L1' (fun x => f x * g x) hf_int.aestronglyMeasurable
    (Filter.Eventually.of_forall hF_int)
  exact hlim

/-- Pairings of mollified weak gradients with test derivatives converge to the pairings of
 the original weak-gradient representatives. -/
theorem WeakW1.tendsto_integral_mollified_grad_mul_test_partial {d : ℕ}
    {U V : Set (Point d)} (hU : MeasurableSet U) (hfinite : volume U ≠ ⊤)
    (hVU : V ⊆ U) (v : WeakW1 U 2) (φ : TestFunction V) (i j : Fin d) :
    Tendsto (fun n => ∫ x in V,
      interiorMollification U (v.grad j) ((shrinkingBump d n).normed volume) x *
        partialDeriv i φ.val x)
      atTop (𝓝 (∫ x in V, v.grad j x * partialDeriv i φ.val x)) := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) (partialDeriv i φ.val) :=
    (φ.smooth.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have hc : HasCompactSupport (partialDeriv i φ.val) :=
    φ.compact.fderiv_apply ℝ (Pi.single i 1)
  obtain ⟨C, hC⟩ := hs.continuous.bounded_above_of_compact_support hc
  exact tendsto_integral_interiorMollification_mul hU hfinite hVU (v.grad_memLp j)
    hs.continuous.aestronglyMeasurable.restrict (Filter.Eventually.of_forall hC)

end
end PercolationClusterHomogenization.Continuum
