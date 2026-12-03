import PercolationClusterHomogenization.Proofs.Continuum.SmoothBallSobolevPoincareGehring
import PercolationClusterHomogenization.Proofs.Continuum.ZeroTraceBallMollifiedEuclideanGradient
import PercolationClusterHomogenization.Proofs.Continuum.ZeroTraceBallMollificationConvergence
import PercolationClusterHomogenization.Proofs.Continuum.ZeroTraceBallMollifiedGradientLp
import PercolationClusterHomogenization.Proofs.Continuum.GradientMagnitudeLpConvergence
import PercolationClusterHomogenization.Proofs.Continuum.LpPowerIntegralConvergence
import PercolationClusterHomogenization.Proofs.Continuum.BallOscillationLimit

/-!
# Weak Sobolev–Poincaré inequality at the Gehring exponent

The raw ball estimate passes from smooth mollifications to the zero extension.
-/

namespace PercolationClusterHomogenization.Continuum

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

/-- The zero extension satisfies the raw Sobolev–Poincaré estimate on Euclidean balls. -/
theorem lintegral_zeroExtension_euclideanBall_oscillation_sq_le_gehring
    {d : ℕ} (hd : 2 ≤ d) :
    let q : ℝ := 2 * (d : ℝ) / ((d : ℝ) + 1)
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ {U : Set (Point d)} (hU : MeasurableSet U)
      (u : WeakW1 U 2) (hu : HasZeroTrace u) (z : Point d) (r : ℝ), 0 < r →
      IntegrableOn (u.zeroExtension hU hu).value (euclideanBall z r) ∧
      (∫⁻ x in euclideanBall z r,
        ENNReal.ofReal (((u.zeroExtension hU hu).value x -
          (volume.real (euclideanBall z r))⁻¹ *
            ∫ y in euclideanBall z r, (u.zeroExtension hU hu).value y) ^ 2) ∂volume) ≤
      C * ENNReal.ofReal (2 * r) *
        (∫⁻ v in euclideanBall z r,
          (ENNReal.ofReal (gradMagnitude (u.zeroExtension hU hu).grad v)) ^ q ∂volume) ^
            (2 / q) := by
  classical
  dsimp only
  obtain ⟨C, hC, hCbound⟩ := lintegral_smooth_euclideanBall_oscillation_sq_le_gehring hd
  refine ⟨C, hC, ?_⟩
  intro U hU u hu z r hr
  let q : ℝ := 2 * (d : ℝ) / ((d : ℝ) + 1)
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hq1 : 1 < q := by dsimp [q]; apply (lt_div_iff₀ (by positivity)).2; linarith
  have hq2 : q < 2 := by dsimp [q]; apply (div_lt_iff₀ (by positivity)).2; linarith
  let f := (u.zeroExtension hU hu).value
  let g := (u.zeroExtension hU hu).grad
  let F : ℕ → Point d → ℝ := fun n => interiorMollification (Metric.ball z (r + 1)) f
    ((shrinkingBump d n).normed volume)
  let G : ℕ → Fin d → Point d → ℝ := fun n i =>
    interiorMollification (Metric.ball z (r + 1)) (g i) ((shrinkingBump d n).normed volume)
  let μ := volume.restrict (euclideanBall z r)
  have hball : euclideanBall z r = {x : Point d |
      ‖(WithLp.toLp 2 (x - z) : EuclideanSpace ℝ (Fin d))‖ < r} := by
    ext x
    simp only [euclideanBall, mem_preimage, mem_setOf_eq, Metric.mem_ball, dist_eq_norm,
      ← WithLp.toLp_sub]
  have hf : Integrable f μ := by
    simpa only [μ, hball, f] using u.integrable_zeroExtension_euclideanBall hU hu z r
  have hF (n : ℕ) : Integrable (F n) μ := by
    simpa only [μ, hball, F, f] using u.integrable_zeroExtension_ballMollification hU hu z r n
  have hg : MemLp (gradMagnitude g) (ENNReal.ofReal q) μ := by
    apply memLp_gradMagnitude
    intro i
    simpa only [μ, hball, g] using
      u.memLp_zeroExtension_grad_euclideanBall hU hu z r i hq2.le
  have hG (n : ℕ) : MemLp (gradMagnitude (G n)) (ENNReal.ofReal q) μ := by
    apply memLp_gradMagnitude
    intro i
    simpa only [μ, hball, G, g] using
      u.memLp_mollified_zeroExtension_grad_euclideanBall hU hu z r i n hq2.le
  have hconv : Tendsto (fun n => eLpNorm (gradMagnitude (G n) - gradMagnitude g)
      (ENNReal.ofReal q) μ) atTop (𝓝 0) := by
    apply tendsto_eLpNorm_gradMagnitude_sub (by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq1.le) g G
    · intro i
      simpa only [μ, hball, g] using
        u.memLp_zeroExtension_grad_euclideanBall hU hu z r i hq2.le
    · intro n i
      simpa only [μ, hball, G, g] using
        u.memLp_mollified_zeroExtension_grad_euclideanBall hU hu z r i n hq2.le
    · intro i
      simpa only [μ, hball, G, g] using
        u.tendsto_eLpNorm_mollified_zeroExtension_grad_sub_euclideanBall hU hu z r i hq1 hq2
  have hpower : Tendsto (fun n => ∫⁻ x, (ENNReal.ofReal (gradMagnitude (G n) x)) ^ q ∂μ)
      atTop (𝓝 (∫⁻ x, (ENNReal.ofReal (gradMagnitude g x)) ^ q ∂μ)) := by
    have h := tendsto_lintegral_rpow_enorm_of_tendsto_eLpNorm_sub hq1.le hG hg hconv
    simpa only [Real.enorm_eq_ofReal_abs, gradMagnitude_eq_norm, abs_norm] using h
  let A : ℕ → ℝ≥0∞ := fun n => C * ENNReal.ofReal (2 * r) *
    (∫⁻ x, (ENNReal.ofReal (gradMagnitude (G n) x)) ^ q ∂μ) ^ (2 / q)
  let a : ℝ≥0∞ := C * ENNReal.ofReal (2 * r) *
    (∫⁻ x, (ENNReal.ofReal (gradMagnitude g x)) ^ q ∂μ) ^ (2 / q)
  have hA : Tendsto A atTop (𝓝 a) := by
    apply ENNReal.Tendsto.const_mul (Filter.Tendsto.ennrpow_const (2 / q) hpower)
    exact Or.inr (ENNReal.mul_ne_top hC.ne ENNReal.ofReal_ne_top)
  have hbound : ∀ᶠ n in atTop,
      (∫⁻ x, ENNReal.ofReal ((F n x - ⨍ y, F n y ∂μ) ^ 2) ∂μ) ≤ A n := by
    filter_upwards [u.eventually_norm_fderiv_zeroExtension_ballMollification_ofLp hU hu z r] with n hn
    let fn : EuclideanSpace ℝ (Fin d) → ℝ := fun y => F n (WithLp.ofLp y)
    have hb := (hCbound z r hr fn
      (u.contDiff_one_zeroExtension_ballMollification_ofLp hU hu z r n)).2
    have hderiv : (∫⁻ v in euclideanBall z r,
        (ENNReal.ofReal ‖fderiv ℝ fn (WithLp.toLp 2 v)‖) ^ q ∂volume) =
        ∫⁻ v, (ENNReal.ofReal (gradMagnitude (G n) v)) ^ q ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (measurableSet_ball.preimage
        (WithLp.measurable_toLp 2 _))] with x hx
      rw [hn x (by simpa only [hball, mem_setOf_eq] using hx)]
    rw [hderiv] at hb
    simpa only [fn, WithLp.ofLp_toLp, ← ENNReal.ofReal_pow (abs_nonneg _) 2,
      sq_abs, μ, setAverage_eq, smul_eq_mul, A] using hb
  have hlim := lintegral_sq_sub_average_le_of_tendsto hf hF
    (by simpa only [μ, hball, F, f] using u.ae_tendsto_zeroExtension_ballMollification hU hu z r)
    (by simpa only [μ, hball, F, f] using
      u.tendsto_eLpNorm_zeroExtension_ballMollification_sub_one hU hu z r) hA hbound
  refine ⟨hf, ?_⟩
  simpa only [μ, f, g, a, q, setAverage_eq, smul_eq_mul] using hlim

end
end PercolationClusterHomogenization.Continuum
