import PercolationClusterHomogenization.Proofs.Continuum.AppendixACube

/-!
# Coordinate difference quotients

Forward coordinate differences of a smooth function converge uniformly on bounded cubes to
its partial derivatives.
-/

namespace PercolationClusterHomogenization.Continuum

open Set Filter
open scoped Topology

noncomputable section

/-- Forward coordinate differences converge uniformly on every closed ball. -/
theorem uniform_coordinate_difference (d : ℕ) (i : Fin d) (f : Point d → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (R : ℝ) :
    ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ →
      ∀ x ∈ Metric.closedBall (0 : Point d) R,
        |(f (x + h • Pi.single i 1) - f x) / h - partialDeriv i f x| < ε := by
  intro ε hε
  have hc : Continuous (partialDeriv i f) :=
    ((hf.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous
  have hu := (isCompact_closedBall (0 : Point d) (R + 1)).uniformContinuousOn_of_continuous
    hc.continuousOn
  obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨min δ 1, lt_min hδ zero_lt_one, ?_⟩
  intro h hh hsmall x hx
  have hd : h < δ := lt_of_lt_of_le hsmall (min_le_left _ _)
  have h1 : h < 1 := lt_of_lt_of_le hsmall (min_le_right _ _)
  let v : Point d := Pi.single i 1
  let g : ℝ → ℝ := fun t => f (x + t • v)
  have hg (t : ℝ) : HasDerivAt g (partialDeriv i f (x + t • v)) t := by
    have ht : HasDerivAt (fun t : ℝ => x + t • v) v t := by
      simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const v).const_add x
    simpa only [g, partialDeriv, v, Function.comp_def] using (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t ht
  obtain ⟨t, ht, heq⟩ := exists_hasDerivAt_eq_slope g
    (fun t => partialDeriv i f (x + t • v)) hh
    (fun t ht => (hg t).continuousAt.continuousWithinAt) (fun t ht => hg t)
  have hv : ‖v‖ ≤ 1 := by
    dsimp [v]
    simp only [Pi.norm_single, norm_one, le_refl]
  have ht0 : 0 ≤ t := le_of_lt ht.1
  have htn : ‖t • v‖ ≤ t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
    nlinarith
  have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hx' : x ∈ Metric.closedBall (0 : Point d) (R + 1) := by
    simp only [Metric.mem_closedBall, dist_zero_right]
    linarith
  have hxt : x + t • v ∈ Metric.closedBall (0 : Point d) (R + 1) := by
    simp only [Metric.mem_closedBall, dist_zero_right]
    calc
      ‖x + t • v‖ ≤ ‖x‖ + ‖t • v‖ := norm_add_le _ _
      _ ≤ R + 1 := by linarith [ht.2]
  have hdist : dist (x + t • v) x < δ := by
    rw [dist_eq_norm, add_sub_cancel_left]
    linarith [ht.2]
  have hresult := hδu (x + t • v) hxt x hx' hdist
  rw [Real.dist_eq] at hresult
  simp only [g, sub_zero, zero_smul, add_zero] at heq
  rw [heq] at hresult
  simpa only [v] using hresult


/-- Triadic forward differences converge uniformly to the coordinate derivative on the
closed physical cube. -/
theorem tendstoUniformlyOn_triadic_coordinate_difference (d m : ℕ) (i : Fin d)
    (f : Point d → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    TendstoUniformlyOn
      (fun N x => (f (x + (((3 : ℝ) ^ N)⁻¹) • Pi.single i 1) - f x) /
        ((3 : ℝ) ^ N)⁻¹) (partialDeriv i f) atTop
      {x : Point d | ∀ j, |x j| ≤ (3 : ℝ) ^ m / 2} := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := uniform_coordinate_difference d i f hf ((3 : ℝ) ^ m / 2) ε hε
  have hmesh : Tendsto (fun N : ℕ => ((3 : ℝ) ^ N)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ (3 : ℝ)⁻¹ by positivity)
        (show (3 : ℝ)⁻¹ < 1 by norm_num))
  filter_upwards [hmesh.eventually (Iio_mem_nhds hδ)] with N hN x hx
  have hxball : x ∈ Metric.closedBall (0 : Point d) ((3 : ℝ) ^ m / 2) := by
    simp only [Metric.mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro j
    simpa only [Real.norm_eq_abs] using hx j
  have hh : 0 < ((3 : ℝ) ^ N)⁻¹ := by positivity
  have he := hbound _ hh hN x hxball
  simpa only [Real.dist_eq, abs_sub_comm] using he

end
end PercolationClusterHomogenization.Continuum
