import PercolationClusterHomogenization.Proofs.Continuum.InteriorMollificationPairing
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Interpolation for interior mollification

An L¹-convergent sequence with bounded L² seminorm converges in every intermediate Lᵗ.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section

/-- L¹ convergence and a uniform L² bound imply convergence in intermediate Lᵗ. -/
theorem tendsto_eLpNorm_of_tendsto_one_of_bounded_two {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : ℕ → α → ℝ} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hg : ∀ n, AEStronglyMeasurable (g n) μ)
    (hbound : ∀ n, eLpNorm (g n) 2 μ ≤ C)
    (hlim : Tendsto (fun n => eLpNorm (g n) 1 μ) atTop (𝓝 0))
    {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2) :
    Tendsto (fun n => eLpNorm (g n) (ENNReal.ofReal q) μ) atTop (𝓝 0) := by
  have hq0 : 0 < q := by linarith
  have ha : 0 < 2 - q := by linarith
  have hb : 0 ≤ q - 1 := by linarith
  have hqpow : ∀ n, (∫⁻ x, ‖g n x‖ₑ ^ q ∂μ) ≤
      C ^ (2 * (q - 1)) * eLpNorm (g n) 1 μ ^ (2 - q) := by
    intro n
    have h := ENNReal.lintegral_mul_norm_pow_le
      (hg n).enorm ((hg n).enorm.pow_const (2 : ℝ))
      (show 0 ≤ 2 - q by linarith) hb (show 2 - q + (q - 1) = 1 by ring)
    have heq : (∫⁻ x, ‖g n x‖ₑ ^ (2 - q) * (‖g n x‖ₑ ^ (2 : ℝ)) ^ (q - 1) ∂μ) =
        ∫⁻ x, ‖g n x‖ₑ ^ q ∂μ := by
      congr 1
      funext x
      rw [← ENNReal.rpow_mul, ← ENNReal.rpow_add_of_nonneg _ _ ha.le
        (mul_nonneg (by norm_num) hb)]
      congr 1
      ring
    rw [heq, ← eLpNorm_one_eq_lintegral_enorm] at h
    have htwo : (∫⁻ x, ‖g n x‖ₑ ^ (2 : ℝ) ∂μ) = eLpNorm (g n) 2 μ ^ (2 : ℝ) := by
      rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num)]
      norm_num only [ENNReal.toReal_ofNat]
      exact lintegral_rpow_enorm_eq_rpow_eLpNorm' (by norm_num)
    rw [htwo, ← ENNReal.rpow_mul] at h
    calc
      _ ≤ eLpNorm (g n) 1 μ ^ (2 - q) * eLpNorm (g n) 2 μ ^ (2 * (q - 1)) := h
      _ ≤ eLpNorm (g n) 1 μ ^ (2 - q) * C ^ (2 * (q - 1)) := by
        have hpow : 0 ≤ (2 : ℝ) * (q - 1) := mul_nonneg (by norm_num) hb
        exact mul_le_mul_right (ENNReal.rpow_le_rpow (hbound n) hpow) _
      _ = _ := mul_comm _ _
  have hupper : Tendsto
      (fun n => C ^ (2 * (q - 1)) * eLpNorm (g n) 1 μ ^ (2 - q)) atTop (𝓝 0) :=
    (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos
      (c := C ^ (2 * (q - 1))) (y := 2 - q)
      (ENNReal.rpow_ne_top_of_nonneg (mul_nonneg (by norm_num) hb) hC) ha).comp hlim
  have hzero : Tendsto (fun n => ∫⁻ x, ‖g n x‖ₑ ^ q ∂μ) atTop (𝓝 0) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun _ => bot_le) hqpow
  have hp : ENNReal.ofReal q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hq0
  simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal hp ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq0.le]
  simpa only [one_div, ENNReal.zero_rpow_of_pos (inv_pos.mpr hq0)] using
    hzero.ennrpow_const q⁻¹

/-- Normalized interior mollifications converge in Lᵗ for every `1 < t < 2`. -/
theorem tendsto_eLpNorm_interiorMollification_sub_of_one_lt_of_lt_two {d : ℕ}
    {U : Set (Point d)} (hU : MeasurableSet U) (hfinite : volume U ≠ ⊤)
    {f : Point d → ℝ} (hf : MemLp f 2 (volume.restrict U))
    {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2) :
    Tendsto (fun n => eLpNorm
      (interiorMollification U f ((shrinkingBump d n).normed volume) - f)
      (ENNReal.ofReal q) (volume.restrict U)) atTop (𝓝 0) := by
  let F : ℕ → Point d → ℝ := fun n =>
    interiorMollification U f ((shrinkingBump d n).normed volume)
  have hF (n : ℕ) : AEStronglyMeasurable (F n) (volume.restrict U) :=
    (contDiff_interiorMollification hU hfinite hf (shrinkingBump d n).contDiff_normed
      (shrinkingBump d n).hasCompactSupport_normed).continuous.aestronglyMeasurable.restrict
  have hb (n : ℕ) : eLpNorm (F n) 2 (volume.restrict U) ≤
      eLpNorm f 2 (volume.restrict U) := by
    have hc : eLpNorm (F n) 2 volume ≤ eLpNorm f 2 (volume.restrict U) :=
      eLpNorm_interiorMollification_le hU hf
        ((shrinkingBump d n).contDiff_normed (n := ⊤)).continuous.measurable
        (shrinkingBump d n).nonneg_normed (lintegral_shrinkingBump_normed d n)
    exact (eLpNorm_restrict_le (F n) 2 volume U).trans hc
  have hbound (n : ℕ) : eLpNorm (F n - f) 2 (volume.restrict U) ≤
      eLpNorm f 2 (volume.restrict U) + eLpNorm f 2 (volume.restrict U) :=
    (eLpNorm_sub_le (hF n) hf.1 (by norm_num)).trans (add_le_add (hb n) le_rfl)
  have hlim : Tendsto (fun n => eLpNorm (F n - f) 1 (volume.restrict U))
      atTop (𝓝 0) := tendsto_eLpNorm_interiorMollification_sub_one hU hfinite hf
  exact tendsto_eLpNorm_of_tendsto_one_of_bounded_two
    (g := fun n => F n - f) (q := q)
    (C := eLpNorm f 2 (volume.restrict U) + eLpNorm f 2 (volume.restrict U))
    (ENNReal.add_ne_top.mpr ⟨hf.2.ne, hf.2.ne⟩) (fun n => (hF n).sub hf.1)
    hbound hlim hq1 hq2

/-- The mollified weak-gradient representative converges to that representative in Lᵗ. -/
theorem WeakW1.tendsto_eLpNorm_mollified_grad_sub_of_one_lt_of_lt_two {d : ℕ}
    {U : Set (Point d)} (hU : MeasurableSet U) (hfinite : volume U ≠ ⊤)
    (v : WeakW1 U 2) (j : Fin d) {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2) :
    Tendsto (fun n => eLpNorm
      (interiorMollification U (v.grad j) ((shrinkingBump d n).normed volume) - v.grad j)
      (ENNReal.ofReal q) (volume.restrict U)) atTop (𝓝 0) :=
  tendsto_eLpNorm_interiorMollification_sub_of_one_lt_of_lt_two hU hfinite
    (v.grad_memLp j) hq1 hq2

end
end PercolationClusterHomogenization.Continuum
