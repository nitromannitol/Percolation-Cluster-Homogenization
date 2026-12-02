import PercolationClusterHomogenization.Proofs.Continuum.AnalyticEstimates
import PercolationClusterHomogenization.Proofs.Continuum.FiniteVolumeSobolev
import PercolationClusterHomogenization.Proofs.Continuum.NormalizedEnergy

/-!
# Interior Hessian bound from energy

The interior estimate with the solution's outer L² gradient is combined with the scalar
energy estimate and finite-volume comparison to control it by the datum.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory
open scoped ENNReal BigOperators

/-- Coordinatewise measurability implies measurability of the Euclidean magnitude. -/
theorem aestronglyMeasurable_gradMagnitude {d : ℕ} {μ : Measure (Point d)}
    (g : Fin d → Point d → ℝ) (hg : ∀ i, AEStronglyMeasurable (g i) μ) :
    AEStronglyMeasurable (gradMagnitude g) μ := by
  have hsum : AEStronglyMeasurable (fun x => ∑ i, (g i x) ^ 2) μ :=
    Finset.aestronglyMeasurable_fun_sum _ (fun i _ => (hg i).pow 2)
  exact Real.continuous_sqrt.comp_aestronglyMeasurable hsum

/-- The interior Hessian estimate with the outer datum gradient on its right-hand side. -/
theorem datum_hessian_bound (d : ℕ) (a t : ℝ) (ha : 0 < a) (ht : 2 < t)
    (hessian : CubeInteriorHessianEstimate d a) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧
      ∀ (m : ℕ) (corner : Point d) (v : WeakW1 (triadicOpenCube m corner) 2)
        (f : WeakW1 (triadicOpenCube m corner) (ENNReal.ofReal t)),
        let f2 := weakW1_mono_exponent f (by
          simpa using ENNReal.ofReal_le_ofReal (show (2 : ℝ) ≤ t from ht.le))
        SameTrace v f2 → IsScalarHarmonic a v →
        ∀ (innerCorner : Point d) (side : ℝ), 0 < side →
          IsCompact (closure (openCube innerCorner side)) →
          closure (openCube innerCorner side) ⊆ triadicOpenCube m corner →
          ∃ (w : WeakW1 (openCube innerCorner side) 2) (h : WeakH2 _ w),
            w.value =ᵐ[volume.restrict (openCube innerCorner side)] v.value ∧
            (∀ i, w.grad i =ᵐ[volume.restrict (openCube innerCorner side)] v.grad i) ∧
            ENNReal.ofReal (cubeBoundaryDistance (triadicOpenCube m corner)
                (openCube innerCorner side)) *
              normalizedPower m (openCube innerCorner side) 2 (hessMagnitude h.hess) ≤
            K * normalizedPower m (triadicOpenCube m corner) t (gradMagnitude f.grad) := by
  obtain ⟨K, hK, hestimate⟩ := hessian
  refine ⟨K, hK, ?_⟩
  intro m corner v f f2 htrace hv innerCorner side hside hcompact hsubset
  obtain ⟨w, h, hval, hgrad, hbound⟩ :=
    hestimate m corner v hv innerCorner side hside hcompact hsubset
  refine ⟨w, h, hval, hgrad, ?_⟩
  have hmeas : AEStronglyMeasurable (gradMagnitude f.grad) (cubeMeasure m corner) := by
    apply aestronglyMeasurable_gradMagnitude
    intro i
    exact (f.grad_memLp i).aestronglyMeasurable.smul_measure _
  calc
    _ ≤ K * normalizedPower m (triadicOpenCube m corner) 2 (gradMagnitude v.grad) := hbound
    _ ≤ K * normalizedPower m (triadicOpenCube m corner) 2 (gradMagnitude f2.grad) :=
      mul_le_mul_right (normalizedEnergy_le m ha v f2 htrace hv) K
    _ ≤ K * normalizedPower m (triadicOpenCube m corner) t (gradMagnitude f.grad) :=
      mul_le_mul_right (normalizedPower_mono m corner (by norm_num) ht.le hmeas) K

end PercolationClusterHomogenization.Continuum
