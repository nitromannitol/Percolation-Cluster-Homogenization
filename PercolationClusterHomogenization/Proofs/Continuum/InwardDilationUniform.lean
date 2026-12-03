import PercolationClusterHomogenization.Proofs.Continuum.InwardDilationFactor

/-!
# Uniform convergence on finite-volume sets

Uniform convergence on a finite-volume set implies convergence in `Lᵖ`.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- Uniform convergence on a measurable set of finite measure gives `Lᵖ` convergence. -/
theorem tendsto_eLpNorm_sub_of_tendstoUniformlyOn {d : ℕ} {ι : Type*}
    {l : Filter ι} {U : Set (Point d)} (hU : MeasurableSet U)
    (hfin : volume U ≠ ∞) {p : ℝ≥0∞} {F : ι → Point d → ℝ} {f : Point d → ℝ}
    (h : TendstoUniformlyOn F f l U) :
    Tendsto (fun a => eLpNorm (fun x => F a x - f x) p (volume.restrict U)) l (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    exact Filter.Eventually.of_forall (fun _ => lt_of_lt_of_le hb bot_le)
  · intro ε hε
    have hmass : (volume.restrict U Set.univ) ^ p.toReal⁻¹ ≠ ∞ := by
      apply ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
      simpa using hfin
    obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_nnreal_pos_mul_lt hmass (ne_of_gt hε)
    have hu := (Metric.tendstoUniformlyOn_iff.mp h) δ hδ
    filter_upwards [hu] with a ha
    have hb : ∀ᵐ x ∂volume.restrict U, ‖F a x - f x‖ ≤ (δ : ℝ) := by
      filter_upwards [ae_restrict_mem hU] with x hx
      have hx' := (ha x hx).le
      simpa [Real.dist_eq, dist_comm] using hx'
    have he := eLpNorm_le_of_ae_bound (p := p) hb
    apply lt_of_le_of_lt he
    simpa [mul_comm] using hδε

end PercolationClusterHomogenization.Continuum
