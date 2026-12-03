import PercolationClusterHomogenization.Proofs.Continuum.QuantitativeMeyers
import PercolationClusterHomogenization.Proofs.Continuum.InteriorHessianEstimate

/-!
# Scalar constant-coefficient Dirichlet regularity on cubes

The corrected gradient and interior Hessian bounds follow from separate zero-trace
higher-integrability and interior Hessian estimates.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory
open scoped ENNReal

/-- A positive scalar coefficient cancels from the homogeneous weak equation. -/
theorem scalarHarmonic_one_of_pos {d : ℕ} {U : Set (Point d)} {a : ℝ}
    (ha : 0 < a) (v : WeakW1 U 2) (hv : IsScalarHarmonic a v) :
    IsScalarHarmonic 1 v := by
  intro w hw
  have h := hv w hw
  simp only [one_mul]
  exact (mul_eq_zero.mp h).resolve_left (ne_of_gt ha)

/-- Corrected scalar cube regularity, assuming the divergence-data Meyers estimate.
The exponent and constant precede the positive scalar,
scale, domain and functions. -/
theorem scalar_cube_dirichlet_regularity (d : ℕ) (t : ℝ) (ht : 2 < t)
    (meyers : CubeDivergenceMeyers d 1 t) :
    ∃ r : ℝ, 2 < r ∧ r < t ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (a : ℝ), 0 < a →
      ∀ (m : ℕ) (corner : Point d) (v : WeakW1 (triadicOpenCube m corner) 2)
        (f : WeakW1 (triadicOpenCube m corner) (ENNReal.ofReal t)),
        let f2 := weakW1_mono_exponent f (by
          simpa using ENNReal.ofReal_le_ofReal (show (2 : ℝ) ≤ t from ht.le))
        SameTrace v f2 → IsScalarHarmonic a v →
        (∃ w : WeakW1 (triadicOpenCube m corner) (ENNReal.ofReal r),
          w.value = v.value ∧ w.grad = v.grad) ∧
        normalizedPower m (triadicOpenCube m corner) r (gradMagnitude v.grad) ≤
          C * normalizedPower m (triadicOpenCube m corner) t (gradMagnitude f.grad) ∧
        ∀ (innerCorner : Point d) (side : ℝ), 0 < side →
          IsCompact (closure (openCube innerCorner side)) →
          closure (openCube innerCorner side) ⊆ triadicOpenCube m corner →
          ∃ (w : WeakW1 (openCube innerCorner side) 2) (h : WeakH2 _ w),
            w.value =ᵐ[volume.restrict (openCube innerCorner side)] v.value ∧
            (∀ i, w.grad i =ᵐ[volume.restrict (openCube innerCorner side)] v.grad i) ∧
            ENNReal.ofReal (cubeBoundaryDistance (triadicOpenCube m corner)
                (openCube innerCorner side)) *
              normalizedPower m (openCube innerCorner side) 2 (hessMagnitude h.hess) ≤
            C * normalizedPower m (triadicOpenCube m corner) t (gradMagnitude f.grad) := by
  obtain ⟨r, hr2, hrt, CM, hCM, hm⟩ :=
    solution_gradient_of_cubeMeyers d 1 t (by norm_num) ht meyers
  obtain ⟨CH, hCH, hh⟩ := datum_hessian_bound d 1 t (by norm_num) ht (cube_interior_hessian_estimate_one d)
  refine ⟨r, hr2, hrt, CM + CH, ?_, ?_⟩
  · finiteness
  intro a ha m corner v f f2 htrace hv
  have hv1 := scalarHarmonic_one_of_pos ha v hv
  obtain ⟨hw, hgrad⟩ := hm m corner v f htrace hv1
  refine ⟨hw, ?_, ?_⟩
  · have hc : CM ≤ CM + CH := le_add_of_nonneg_right zero_le
    apply hgrad.trans
    simpa only [mul_comm] using mul_le_mul_right hc
      (normalizedPower m (triadicOpenCube m corner) t (gradMagnitude f.grad))
  · intro innerCorner side hside hcompact hsubset
    obtain ⟨w, h, hval, hweak, hbound⟩ :=
      hh m corner v f htrace hv1 innerCorner side hside hcompact hsubset
    refine ⟨w, h, hval, hweak, ?_⟩
    have hc : CH ≤ CM + CH := le_add_of_nonneg_left zero_le
    apply hbound.trans
    simpa only [mul_comm] using mul_le_mul_right hc
      (normalizedPower m (triadicOpenCube m corner) t (gradMagnitude f.grad))

end PercolationClusterHomogenization.Continuum
