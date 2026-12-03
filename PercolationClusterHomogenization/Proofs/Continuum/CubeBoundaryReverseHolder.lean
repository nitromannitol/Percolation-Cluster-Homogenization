import PercolationClusterHomogenization.Proofs.Continuum.LocalizedForcedCaccioppoli
import PercolationClusterHomogenization.Proofs.Continuum.CubeBoundaryMeanControl

/-!
# Boundary energy reduction

A ball oscillation estimate for the zero extension yields a boundary energy
estimate for the forced equation on a cube.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Set
open scoped ENNReal BigOperators

/-- The boundary energy estimate with the ball oscillation estimate left explicit.
The bound `G` is intended to be a squared lower-exponent gradient norm. -/
theorem exists_cube_boundary_energy_of_oscillation (d : ℕ) (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (a z : Point d), z ∉ triadicOpenCube k a →
      ∀ (r : ℝ), 0 < r →
      ∀ (u : WeakW1 (triadicOpenCube k a) 2) (F : Fin d → Point d → ℝ)
        (hF : ∀ i, MemLp (F i) 2 (volume.restrict (triadicOpenCube k a))),
      HasZeroTrace u → IsScalarForced 1 u F hF →
      ∀ (m G : ℝ), 0 ≤ G →
      Integrable (fun x => ((triadicOpenCube k a).indicator u.value x - m) ^ 2)
        (volume.restrict (euclideanBall z r)) ∧
      Integrable (fun x => ∑ i, ((triadicOpenCube k a).indicator (u.grad i) x) ^ 2)
        (volume.restrict (euclideanBall z (r / 2))) ∧
      ((∫ x in euclideanBall z r, ((triadicOpenCube k a).indicator u.value x - m) ^ 2) ≤
        r ^ 2 * G →
      Integrable (fun x => ∑ i, (u.grad i x) ^ 2)
        (volume.restrict (triadicOpenCube k a ∩ euclideanBall z (r / 2))) ∧
      Integrable (fun x => ∑ i, (F i x) ^ 2)
        (volume.restrict (triadicOpenCube k a ∩ euclideanBall z r)) ∧
      (∫ x in euclideanBall z (r / 2),
        ∑ i, ((triadicOpenCube k a).indicator (u.grad i) x) ^ 2) ≤
        C * G + 4 * (∫ x in triadicOpenCube k a ∩ euclideanBall z r, ∑ i, (F i x) ^ 2)) := by
  obtain ⟨K, hK, henergy⟩ := exists_euclideanBall_forced_caccioppoli d
  let A : ℝ := 2 * (1 + ((1 / 2 : ℝ) ^ d)⁻¹)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨K * A, mul_nonneg hK hA, ?_⟩
  intro k a z hz r hr u F hF htrace hu m G hG
  let U := triadicOpenCube k a
  have hUm : MeasurableSet U := (isOpen_triadicOpenCube k a).measurableSet
  obtain ⟨hg, hv, hf, he⟩ := henergy z r hr u F hF hUm htrace hu
  have hvalue : (∫ x in euclideanBall z r, U.indicator u.value x ^ 2) =
      ∫ x in U ∩ euclideanBall z r, u.value x ^ 2 := by
    have heq : (fun x => U.indicator u.value x ^ 2) = U.indicator (fun x => u.value x ^ 2) := by
      funext x
      by_cases hx : x ∈ U <;> simp [hx]
    rw [heq, setIntegral_indicator hUm, inter_comm]
  have hgradfun : (fun x => ∑ i, (U.indicator (u.grad i) x) ^ 2) =
      U.indicator (fun x => ∑ i, (u.grad i x) ^ 2) := by
    funext x
    by_cases hx : x ∈ U <;> simp [hx]
  have hgrad : (∫ x in euclideanBall z (r / 2), ∑ i, (U.indicator (u.grad i) x) ^ 2) =
      ∫ x in U ∩ euclideanBall z (r / 2), ∑ i, (u.grad i x) ^ 2 := by
    rw [hgradfun, setIntegral_indicator hUm, inter_comm]
  have hgradint : Integrable (fun x => ∑ i, (U.indicator (u.grad i) x) ^ 2)
      (volume.restrict (euclideanBall z (r / 2))) := by
    rw [hgradfun, integrable_indicator_iff hUm]
    rw [IntegrableOn, Measure.restrict_restrict hUm]
    exact hg
  letI : IsFiniteMeasure (volume.restrict (euclideanBall z r)) :=
    isFiniteMeasure_restrict.mpr (volume_euclideanBall_ne_top hd z r)
  have hvalLp : MemLp (U.indicator u.value) 2 (volume.restrict (euclideanBall z r)) :=
    ((memLp_indicator_iff_restrict hUm).2 u.value_memLp).mono_measure Measure.restrict_le_self
  have hoscint : Integrable (fun x => (U.indicator u.value x - m) ^ 2)
      (volume.restrict (euclideanBall z r)) := (hvalLp.sub (memLp_const m)).integrable_sq
  refine ⟨hoscint, hgradint, ?_⟩
  intro hosc
  have hm := integral_sq_indicator_le_of_not_mem_triadicOpenCube hd hz hr u m
  change (∫ x in euclideanBall z r, U.indicator u.value x ^ 2) ≤ A * _ at hm
  rw [hvalue] at hm
  have hvbound : (∫ x in U ∩ euclideanBall z r, u.value x ^ 2) ≤ A * (r ^ 2 * G) :=
    hm.trans (mul_le_mul_of_nonneg_left hosc hA)
  refine ⟨hg, hf, ?_⟩
  rw [hgrad]
  calc
    _ ≤ K / r ^ 2 * (∫ x in U ∩ euclideanBall z r, u.value x ^ 2) +
        4 * (∫ x in U ∩ euclideanBall z r, ∑ i, (F i x) ^ 2) := he
    _ ≤ K / r ^ 2 * (A * (r ^ 2 * G)) +
        4 * (∫ x in U ∩ euclideanBall z r, ∑ i, (F i x) ^ 2) := by
      gcongr
    _ = _ := by field_simp; ring

end PercolationClusterHomogenization.Continuum
