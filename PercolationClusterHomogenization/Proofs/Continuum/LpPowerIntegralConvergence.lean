import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Convergence of power integrals

Convergence in `Lp` entails convergence of the integrals of the corresponding powers of norms.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Filter
open scoped ENNReal Topology

/-- Convergence in `Lp` implies convergence of the extended `Lp` norms. -/
theorem tendsto_eLpNorm_of_tendsto_eLpNorm_sub
    {α E ι : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {p : ℝ≥0∞} (hp : 1 ≤ p) {l : Filter ι}
    {G : ι → α → E} {g : α → E} (hG : ∀ n, MemLp (G n) p μ)
    (hg : MemLp g p μ)
    (h : Tendsto (fun n => eLpNorm (G n - g) p μ) l (𝓝 0)) :
    Tendsto (fun n => eLpNorm (G n) p μ) l (𝓝 (eLpNorm g p μ)) := by
  letI : Fact (1 ≤ p) := ⟨hp⟩
  have hLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' G hG g hg).2 h
  have hn : Tendsto (fun n => ‖(hG n).toLp (G n)‖ₑ) l (𝓝 ‖hg.toLp g‖ₑ) :=
    (continuous_enorm.tendsto (hg.toLp g)).comp hLp
  have heq (n : ι) : ‖(hG n).toLp (G n)‖ₑ = eLpNorm (G n) p μ := by
    rw [Lp.enorm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp (hG n))]
  have heqg : ‖hg.toLp g‖ₑ = eLpNorm g p μ := by
    rw [Lp.enorm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp hg)]
  simpa only [heq, heqg] using hn

/-- The integrals of the `q`th powers of extended norms converge under `Lq` convergence. -/
theorem tendsto_lintegral_rpow_enorm_of_tendsto_eLpNorm_sub
    {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {q : ℝ} (hq : 1 ≤ q)
    {l : Filter ι} {G : ι → α → ℝ} {g : α → ℝ}
    (hG : ∀ n, MemLp (G n) (ENNReal.ofReal q) μ)
    (hg : MemLp g (ENNReal.ofReal q) μ)
    (h : Tendsto (fun n => eLpNorm (G n - g) (ENNReal.ofReal q) μ) l (𝓝 0)) :
    Tendsto (fun n => ∫⁻ x, ‖G n x‖ₑ ^ q ∂μ) l (𝓝 (∫⁻ x, ‖g x‖ₑ ^ q ∂μ)) := by
  have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hp : 1 ≤ ENNReal.ofReal q := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq
  have hn := tendsto_eLpNorm_of_tendsto_eLpNorm_sub hp hG hg h
  have hpow := Filter.Tendsto.ennrpow_const q hn
  have heq (f : α → ℝ) : (∫⁻ x, ‖f x‖ₑ ^ q ∂μ) = eLpNorm f (ENNReal.ofReal q) μ ^ q := by
    rw [lintegral_rpow_enorm_eq_rpow_eLpNorm' hqpos,
      eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hqpos).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hqpos.le]
  simpa only [heq] using hpow

end PercolationClusterHomogenization.Continuum
