import PercolationClusterHomogenization.Proofs.Continuum.Proposition65
import PercolationClusterHomogenization.Proofs.Continuum.HomogenizedDirichlet

/-!
# Continuum Dirichlet estimates for the homogenized matrix

For unit-bond percolation the homogenized matrix is a positive scalar
multiple of the identity, so the scalar estimates apply to its weak equation.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory LatticeProb.Percolation
open scoped ENNReal

/-- The corrected Proposition 6.5 for the homogenized matrix of supercritical
unit-bond percolation, from the two scalar analytic estimates. -/
theorem cubeAhom_dirichlet_regularity (d : ℕ) [NeZero d] (hd : 2 ≤ d)
    (t : ℝ) (ht : 2 < t)
    (meyers : CubeDivergenceMeyers d 1 t) (hessian : CubeInteriorHessianEstimate d 1) :
    ∃ r : ℝ, 2 < r ∧ r < t ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (prob : unitInterval), criticalProbability d < (prob : ℝ) →
      ∀ (m : ℕ) (corner : Point d) (v : WeakW1 (triadicOpenCube m corner) 2)
        (f : WeakW1 (triadicOpenCube m corner) (ENNReal.ofReal t)),
        let f2 := weakW1_mono_exponent f (by
          simpa using ENNReal.ofReal_le_ofReal (show (2 : ℝ) ≤ t from ht.le))
        SameTrace v f2 → IsHomogenizedHarmonic prob v →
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
  obtain ⟨r, hr, hrt, C, hC, hregular⟩ :=
    scalar_cube_dirichlet_regularity d t ht meyers hessian
  refine ⟨r, hr, hrt, C, hC, ?_⟩
  intro prob hpc m corner v f f2 htrace hv
  obtain ⟨a, ha, hvscalar⟩ := isScalarHarmonic_of_isHomogenizedHarmonic hd hpc v hv
  exact hregular a ha m corner v f htrace hvscalar

end PercolationClusterHomogenization.Continuum
