import PercolationClusterHomogenization.Proofs.Continuum.InteriorBallForcedCaccioppoli
import PercolationClusterHomogenization.Proofs.Continuum.CubeBoundaryGehringBall
import PercolationClusterHomogenization.Proofs.Continuum.FiniteVolumeSobolev
import PercolationClusterHomogenization.Proofs.Continuum.WeakBallSobolevPoincareGehring
import PercolationClusterHomogenization.Proofs.Continuum.RealOscillationPowerBound

/-!
# Interior ball energy estimate

The zero extension of a forced solution satisfies a raw reverse Hölder energy estimate on
balls contained in the cube.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Set
open scoped ENNReal BigOperators

noncomputable section

/-- Interior reverse Hölder energy estimate for the zero extension and indicator forcing. -/
theorem exists_cube_interior_energy_gehring (d : ℕ) (hd : 2 ≤ d) :
    let q : ℝ := 2 * (d : ℝ) / ((d : ℝ) + 1)
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (k : ℕ) (a z : Point d) (r : ℝ), 0 < r →
      euclideanBall z r ⊆ triadicOpenCube k a →
      ∀ (u : WeakW1 (triadicOpenCube k a) 2) (F : Fin d → Point d → ℝ)
        (hF : ∀ i, MemLp (F i) 2 (volume.restrict (triadicOpenCube k a)))
        (htrace : HasZeroTrace u), IsScalarForced 1 u F hF →
      let hU := (isOpen_triadicOpenCube k a).measurableSet
      let v := u.zeroExtension hU htrace
      Integrable (fun x => (gradMagnitude v.grad x) ^ q) (volume.restrict (euclideanBall z r)) ∧
      Integrable (fun x => (gradMagnitude v.grad x) ^ 2)
        (volume.restrict (euclideanBall z (r / 2))) ∧
      Integrable (fun x => (gradMagnitude (fun i => (triadicOpenCube k a).indicator (F i)) x) ^ 2)
        (volume.restrict (euclideanBall z r)) ∧
      (∫ x in euclideanBall z (r / 2), (gradMagnitude v.grad x) ^ 2) ≤
        K / r * (∫ x in euclideanBall z r, (gradMagnitude v.grad x) ^ q) ^ (2 / q) +
          4 * ∫ x in euclideanBall z r,
            (gradMagnitude (fun i => (triadicOpenCube k a).indicator (F i)) x) ^ 2 := by
  classical
  dsimp only
  let q : ℝ := 2 * (d : ℝ) / ((d : ℝ) + 1)
  have hd0 : 0 < d := by omega
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hq2 : q ≤ 2 := by dsimp [q]; apply (div_le_iff₀ (by positivity)).2; linarith
  obtain ⟨C, hC, hs⟩ := lintegral_zeroExtension_euclideanBall_oscillation_sq_le_gehring hd
  obtain ⟨A, hA, he⟩ := exists_euclideanBall_shifted_forced_caccioppoli d
  refine ⟨2 * A * C.toReal, by positivity, ?_⟩
  intro k a z r hr hsubset u F hF htrace hu
  let U := triadicOpenCube k a
  let hU : MeasurableSet U := (isOpen_triadicOpenCube k a).measurableSet
  let v := u.zeroExtension hU htrace
  let μ := volume.restrict (euclideanBall z r)
  let m : ℝ := (volume.real (euclideanBall z r))⁻¹ * ∫ y in euclideanBall z r, v.value y
  let I : ℝ := ∫ x in euclideanBall z r, (gradMagnitude v.grad x) ^ q
  letI : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_triadicOpenCube k a
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (volume_euclideanBall_ne_top hd0 z r)
  have hshift : MemLp (fun x => u.value x - m) 2 (volume.restrict U) :=
    u.value_memLp.sub (memLp_const m)
  obtain ⟨_, hosci, _, henergy⟩ := he z r hr u F hF m hshift hsubset htrace hu
  have hballm : MeasurableSet (euclideanBall z r) :=
    (Metric.isOpen_ball.preimage (PiLp.continuous_toLp 2 _)).measurableSet
  have hval : ∀ᵐ x ∂μ, (v.value x - m) ^ 2 = (u.value x - m) ^ 2 := by
    filter_upwards [ae_restrict_mem hballm] with x hx
    change (U.indicator u.value x - m) ^ 2 = (u.value x - m) ^ 2
    rw [Set.indicator_of_mem (show x ∈ U from hsubset hx)]
  have hosc : Integrable (fun x => (v.value x - m) ^ 2) μ :=
    hosci.congr (by filter_upwards [hval] with x hx; exact hx.symm)
  have hg : MemLp (gradMagnitude v.grad) (ENNReal.ofReal q) μ := by
    apply memLp_gradMagnitude
    intro i
    have hg2 : MemLp (v.grad i) 2 μ := by
      have hv := v.grad_memLp i
      rw [Measure.restrict_univ] at hv
      exact hv.mono_measure Measure.restrict_le_self
    exact hg2.mono_exponent (by simpa using ENNReal.ofReal_le_ofReal hq2)
  have hSob := (hs hU u htrace z r hr).2
  have hreal := integral_sq_sub_le_of_lintegral_rpow_le (G := gradMagnitude v.grad) (q := q) hq0
    (ENNReal.mul_ne_top hC.ne ENNReal.ofReal_ne_top) hosc
    (fun x => Real.sqrt_nonneg _) hg (by
      simpa only [v, μ, m, mul_assoc] using hSob)
  have hosc_le : (∫ x in euclideanBall z r, (u.value x - m) ^ 2) ≤
      (2 * C.toReal * r) * I ^ (2 / q) := by
    calc
      _ = ∫ x in euclideanBall z r, (v.value x - m) ^ 2 :=
        (integral_congr_ae hval).symm
      _ ≤ (C * ENNReal.ofReal (2 * r)).toReal * I ^ (2 / q) := by
        simpa only [μ, I] using hreal.2
      _ = _ := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * r)]
        ring
  have hbsub : euclideanBall z (r / 2) ⊆ U := by
    apply Set.Subset.trans _ hsubset
    exact Set.preimage_mono (Metric.ball_subset_ball (by linarith))
  have hgrad := integral_indicator_gradMagnitude_sq hU u.grad
    (B := euclideanBall z (r / 2))
  have hforce := integral_indicator_gradMagnitude_sq hU F (B := euclideanBall z r)
  rw [Set.inter_eq_right.mpr hbsub] at hgrad
  rw [Set.inter_eq_right.mpr hsubset] at hforce
  refine ⟨?_, ?_, integrable_indicator_gradMagnitude_sq hU F hF, ?_⟩
  · simpa only [μ, I] using hreal.1
  · simpa only [v, WeakW1.zeroExtension] using
      (integrable_indicator_gradMagnitude_sq hU u.grad u.grad_memLp
        (B := euclideanBall z (r / 2)))
  · change (∫ x in euclideanBall z (r / 2),
        (gradMagnitude (fun i => U.indicator (u.grad i)) x) ^ 2) ≤ _
    rw [hgrad, hforce]
    calc
      _ ≤ A / r ^ 2 * (∫ x in euclideanBall z r, (u.value x - m) ^ 2) +
          4 * (∫ x in euclideanBall z r, ∑ i, (F i x) ^ 2) := henergy
      _ ≤ A / r ^ 2 * ((2 * C.toReal * r) * I ^ (2 / q)) +
          4 * (∫ x in euclideanBall z r, ∑ i, (F i x) ^ 2) := by
        gcongr
      _ = _ := by
        change A / r ^ 2 * ((2 * C.toReal * r) * I ^ (2 / q)) +
          4 * (∫ x in euclideanBall z r, ∑ i, (F i x) ^ 2) =
          (2 * A * C.toReal) / r * I ^ (2 / q) +
          4 * (∫ x in euclideanBall z r, ∑ i, (F i x) ^ 2)
        generalize I ^ (2 / q) = t
        field_simp [ne_of_gt hr]

end
end PercolationClusterHomogenization.Continuum
