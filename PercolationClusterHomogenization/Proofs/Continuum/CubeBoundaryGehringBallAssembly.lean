import PercolationClusterHomogenization.Proofs.Continuum.CubeBoundaryGehringBall
import PercolationClusterHomogenization.Proofs.Continuum.WeakBallSobolevPoincareGehring
import PercolationClusterHomogenization.Proofs.Continuum.RealOscillationPowerBound

/-!
# Boundary ball reverse Hölder estimate

The zero-extended gradient satisfies a boundary energy estimate in terms of its
lower power on the full ball and the zero-extended forcing.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Set
open scoped ENNReal BigOperators

noncomputable section

/-- Boundary reverse Hölder energy estimate for the actual zero extension and forcing. -/
theorem exists_cube_boundary_energy_gehring (d : ℕ) (hd : 2 ≤ d) :
    let q : ℝ := 2 * (d : ℝ) / ((d : ℝ) + 1)
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (k : ℕ) (a z : Point d), z ∉ triadicOpenCube k a →
      ∀ (r : ℝ), 0 < r →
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
  obtain ⟨A, hA, he⟩ := exists_cube_boundary_energy_of_oscillation d hd0
  refine ⟨2 * A * C.toReal, by positivity, ?_⟩
  intro k a z hz r hr u F hF htrace hu
  let U := triadicOpenCube k a
  let hU : MeasurableSet U := (isOpen_triadicOpenCube k a).measurableSet
  let v := u.zeroExtension hU htrace
  let μ := volume.restrict (euclideanBall z r)
  let m : ℝ := (volume.real (euclideanBall z r))⁻¹ * ∫ y in euclideanBall z r, v.value y
  let I : ℝ := ∫ x in euclideanBall z r, (gradMagnitude v.grad x) ^ q
  let G : ℝ := (2 * C.toReal / r) * I ^ (2 / q)
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (volume_euclideanBall_ne_top hd0 z r)
  have hg : MemLp (gradMagnitude v.grad) (ENNReal.ofReal q) μ := by
    apply memLp_gradMagnitude
    intro i
    have hg2 : MemLp (v.grad i) 2 μ := by
      have hv := v.grad_memLp i
      rw [Measure.restrict_univ] at hv
      exact hv.mono_measure Measure.restrict_le_self
    exact hg2.mono_exponent (by simpa using ENNReal.ofReal_le_ofReal hq2)
  have hI : 0 ≤ I := integral_nonneg fun x => Real.rpow_nonneg (Real.sqrt_nonneg _) q
  have hG : 0 ≤ G := by dsimp [G]; positivity
  obtain ⟨hosci, hgradi, henergy⟩ := he k a z hz r hr u F hF htrace hu m G hG
  have hosc : Integrable (fun x => (v.value x - m) ^ 2) μ := by
    simpa only [v, WeakW1.zeroExtension, μ, U] using hosci
  have hSob := (hs hU u htrace z r hr).2
  have hreal := integral_sq_sub_le_of_lintegral_rpow_le (G := gradMagnitude v.grad) (q := q) hq0
    (ENNReal.mul_ne_top hC.ne ENNReal.ofReal_ne_top) hosc
    (fun x => Real.sqrt_nonneg _) hg (by
      simpa only [v, μ, m, mul_assoc] using hSob)
  have hosc_le : (∫ x in euclideanBall z r, (U.indicator u.value x - m) ^ 2) ≤ r ^ 2 * G := by
    calc
      _ ≤ (C * ENNReal.ofReal (2 * r)).toReal * I ^ (2 / q) := by
        simpa only [v, WeakW1.zeroExtension, μ, U, I] using hreal.2
      _ = r ^ 2 * G := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * r)]
        dsimp [G]
        field_simp [ne_of_gt hr]
  obtain ⟨_, _, hbound⟩ := henergy hosc_le
  have hgrad_eq : (fun x => (gradMagnitude v.grad x) ^ 2) =
      (fun x => ∑ i, (U.indicator (u.grad i) x) ^ 2) := by
    funext x
    exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (U.indicator (u.grad i) x))
  have hforce := integral_indicator_gradMagnitude_sq hU F (B := euclideanBall z r)
  refine ⟨?_, ?_, integrable_indicator_gradMagnitude_sq hU F hF, ?_⟩
  · simpa only [μ, I] using hreal.1
  · rw [hgrad_eq]
    exact hgradi
  · rw [hgrad_eq, hforce]
    calc
      _ ≤ A * G + 4 * (∫ x in U ∩ euclideanBall z r, ∑ i, (F i x) ^ 2) := hbound
      _ = _ := by dsimp [G, I]; ring

end
end PercolationClusterHomogenization.Continuum
