import PercolationClusterHomogenization.Proofs.Continuum.GradientNorm
import PercolationClusterHomogenization.Proofs.Continuum.MeyersUpgrade

/-!
# Quantitative scalar cube higher integrability

The zero-trace divergence-data estimate is combined with energy and finite-volume bounds.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory
open scoped ENNReal BigOperators

/-- A scalar divergence-data Meyers estimate implies the solution gradient bound, uniformly
in scale and in the datum. -/
theorem solution_gradient_of_cubeMeyers (d : ℕ) (a t : ℝ) (ha : 0 < a) (ht : 2 < t)
    (hm : CubeDivergenceMeyers d a t) :
    ∃ r : ℝ, 2 < r ∧ r < t ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (m : ℕ) (corner : Point d) (v : WeakW1 (triadicOpenCube m corner) 2)
        (f : WeakW1 (triadicOpenCube m corner) (ENNReal.ofReal t)),
        let f2 := weakW1_mono_exponent f (by
          simpa using ENNReal.ofReal_le_ofReal (show (2 : ℝ) ≤ t from ht.le))
        SameTrace v f2 → IsScalarHarmonic a v →
        (∃ w : WeakW1 (triadicOpenCube m corner) (ENNReal.ofReal r),
          w.value = v.value ∧ w.grad = v.grad) ∧
        normalizedPower m (triadicOpenCube m corner) r (gradMagnitude v.grad) ≤
          C * normalizedPower m (triadicOpenCube m corner) t (gradMagnitude f.grad) := by
  obtain ⟨r, hr2, hrt, K, hK, hestimate⟩ := hm
  let C := K * (2 + ENNReal.ofReal a) + 1
  have hC : C < ⊤ := by
    dsimp [C]
    finiteness
  refine ⟨r, hr2, hrt, C, hC, ?_⟩
  intro m corner v f f2 htrace hv
  letI := isFiniteMeasure_triadicOpenCube m corner
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  have hrt' : ENNReal.ofReal r ≤ ENNReal.ofReal t := ENNReal.ofReal_le_ofReal hrt.le
  have hfval : MemLp f.value (ENNReal.ofReal r) (volume.restrict (triadicOpenCube m corner)) :=
    f.value_memLp.mono_exponent hrt'
  have hfgrad (i : Fin d) : MemLp (f.grad i) (ENNReal.ofReal r)
      (volume.restrict (triadicOpenCube m corner)) := (f.grad_memLp i).mono_exponent hrt'
  have hforce : ∀ i, MemLp (datumForce a f2 i) (ENNReal.ofReal r)
      (volume.restrict (triadicOpenCube m corner)) := by
    intro i
    exact (hfgrad i).const_smul (-a)
  obtain ⟨huv, hug, huest⟩ := hestimate m corner (v.sub f2) (datumForce a f2)
    (datumForce_memLp a f2) (hasZeroTrace_sub v f2 htrace) (scalar_forced_sub v f2 hv) hforce
  have hvval : MemLp v.value (ENNReal.ofReal r)
      (volume.restrict (triadicOpenCube m corner)) := by
    have h := huv.add hfval
    change MemLp ((v.value - f.value) + f.value) _ _ at h
    simpa only [sub_add_cancel] using h
  have hvgrad (i : Fin d) : MemLp (v.grad i) (ENNReal.ofReal r)
      (volume.restrict (triadicOpenCube m corner)) := by
    have h := (hug i).add (hfgrad i)
    change MemLp ((v.grad i - f.grad i) + f.grad i) _ _ at h
    simpa only [sub_add_cancel] using h
  refine ⟨⟨⟨v.value, v.grad, hvval, hvgrad, v.weak_grad⟩, rfl, rfl⟩, ?_⟩
  have hfm : AEStronglyMeasurable (gradMagnitude f.grad) (cubeMeasure m corner) := by
    apply aestronglyMeasurable_gradMagnitude
    intro i
    exact (f.grad_memLp i).aestronglyMeasurable.smul_measure _
  have hvm : AEStronglyMeasurable (gradMagnitude v.grad) (cubeMeasure m corner) := by
    apply aestronglyMeasurable_gradMagnitude
    intro i
    exact (v.grad_memLp i).aestronglyMeasurable.smul_measure _
  have hum : AEStronglyMeasurable (gradMagnitude (v.sub f2).grad) (cubeMeasure m corner) := by
    apply aestronglyMeasurable_gradMagnitude
    intro i
    exact ((v.sub f2).grad_memLp i).aestronglyMeasurable.smul_measure _
  have hnfm : AEStronglyMeasurable (gradMagnitude ((-1 : ℝ) • f.grad))
      (cubeMeasure m corner) := by
    have heq : gradMagnitude ((-1 : ℝ) • f.grad) = gradMagnitude f.grad := by
      funext x
      rw [gradMagnitude_smul]
      norm_num
    rw [heq]
    exact hfm
  have hsub : (v.sub f2).grad = v.grad + (-1 : ℝ) • f.grad := by
    funext i x
    change v.grad i x - f.grad i x = v.grad i x + (-1) * f.grad i x
    ring
  have hneg : normalizedPower m (triadicOpenCube m corner) 2
      (gradMagnitude ((-1 : ℝ) • f.grad)) =
      normalizedPower m (triadicOpenCube m corner) 2 (gradMagnitude f.grad) := by
    rw [normalizedPower_grad_smul m corner 2 (by norm_num)]
    simp
  have hu2 := normalizedPower_grad_add_le m corner 2 (by norm_num) v.grad
    ((-1 : ℝ) • f.grad) hvm hnfm
  rw [← hsub, hneg] at hu2
  have hvplus : v.grad = (v.sub f2).grad + f.grad := by
    funext i x
    change v.grad i x = (v.grad i x - f.grad i x) + f.grad i x
    ring
  have hvr := normalizedPower_grad_add_le m corner r hr1 (v.sub f2).grad f.grad hum hfm
  rw [← hvplus] at hvr
  have hforcescale : normalizedPower m (triadicOpenCube m corner) r
      (gradMagnitude (datumForce a f2)) = ENNReal.ofReal a *
        normalizedPower m (triadicOpenCube m corner) r (gradMagnitude f.grad) := by
    change normalizedPower m (triadicOpenCube m corner) r (gradMagnitude ((-a) • f.grad)) = _
    rw [normalizedPower_grad_smul m corner r hr0]
    simp [abs_of_pos ha]
  rw [hforcescale] at huest
  have h2t := normalizedPower_mono m corner (by norm_num : (0 : ℝ) < 2) ht.le hfm
  have hrt_norm := normalizedPower_mono m corner hr0 hrt.le hfm
  have henergy := normalizedEnergy_le m ha v f2 htrace hv
  have hu2' : normalizedPower m (triadicOpenCube m corner) 2 (gradMagnitude (v.sub f2).grad) ≤
      2 * normalizedPower m (triadicOpenCube m corner) t (gradMagnitude f.grad) := by
    calc
      _ ≤ normalizedPower m (triadicOpenCube m corner) 2 (gradMagnitude v.grad) +
          normalizedPower m (triadicOpenCube m corner) 2 (gradMagnitude f.grad) := hu2
      _ ≤ normalizedPower m (triadicOpenCube m corner) 2 (gradMagnitude f.grad) +
          normalizedPower m (triadicOpenCube m corner) 2 (gradMagnitude f.grad) :=
        add_le_add henergy (le_refl _)
      _ ≤ _ + _ := add_le_add h2t h2t
      _ = _ := by simp [two_mul]
  calc
    _ ≤ normalizedPower m (triadicOpenCube m corner) r (gradMagnitude (v.sub f2).grad) +
        normalizedPower m (triadicOpenCube m corner) r (gradMagnitude f.grad) := hvr
    _ ≤ K * (normalizedPower m (triadicOpenCube m corner) 2 (gradMagnitude (v.sub f2).grad) +
        ENNReal.ofReal a * normalizedPower m (triadicOpenCube m corner) r
          (gradMagnitude f.grad)) +
        normalizedPower m (triadicOpenCube m corner) r (gradMagnitude f.grad) :=
      add_le_add huest (le_refl _)
    _ ≤ K * (2 * normalizedPower m (triadicOpenCube m corner) t (gradMagnitude f.grad) +
        ENNReal.ofReal a * normalizedPower m (triadicOpenCube m corner) t
          (gradMagnitude f.grad)) +
        normalizedPower m (triadicOpenCube m corner) t (gradMagnitude f.grad) :=
      add_le_add (mul_le_mul_right (add_le_add hu2' (mul_le_mul_right hrt_norm _)) K) hrt_norm
    _ = _ := by dsimp [C]; ring

end PercolationClusterHomogenization.Continuum
