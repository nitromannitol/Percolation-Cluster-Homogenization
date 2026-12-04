import PercolationClusterHomogenization.Proofs.Continuum.MollifiedCubeDatumGraph
import PercolationClusterHomogenization.Proofs.Continuum.HomogenizedDirichlet
import PercolationClusterHomogenization.Proofs.Continuum.Proposition65
import PercolationClusterHomogenization.Proofs.Continuum.HessianEstimate
import PercolationClusterHomogenization.Proofs.Continuum.CubeDivergenceMeyers
import PercolationClusterHomogenization.Proofs.Continuum.InteriorHessianEstimate

/-!
# Homogenized regularity with the mollified boundary datum

The solution and its interior Hessian are controlled by a bound on the coordinate
Sobolev gradient of the actual mollified boundary datum.
-/

open MeasureTheory LatticeProb.Percolation Rigidity.Dirichlet Rigidity.External Rigidity.Percolation
open PercolationClusterHomogenization.Continuum
open scoped ENNReal

namespace Rigidity.Continuum

/-- Applying scalar Meyers and interior Hessian estimates to the homogenized solution
with the mollified boundary datum. -/
theorem mollifiedCubeDatum_homogenized_regularity {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {p : ℝ} (hp : 2 < p) :
    ∃ r : ℝ, 2 < r ∧ r < (p + 2) / 2 ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (prob : unitInterval), criticalProbability d < (prob : ℝ) →
      ∀ (ω : Configuration d) (hP : PartitionEvent ω) (m : ℕ)
        (hU : PartitionResolved ω (originCube d m)) (u : Vertex d → ℝ) (ρ : CellKernel d),
      let corner : Point d := fun _ => -(((3 : ℝ) ^ m - 1) / 2)
      let f := mollifiedCubeDatumGraph (by omega : 0 < d) hP m hU u ρ
        (ENNReal.ofReal ((p + 2) / 2))
      ∀ (v : WeakW1 (triadicOpenCube m corner) 2) (B : ℝ≥0∞),
        SameTrace v (weakW1_mono_exponent f (by
          simpa using ENNReal.ofReal_le_ofReal
            (show (2 : ℝ) ≤ (p + 2) / 2 by linarith))) → IsHomogenizedHarmonic prob v →
        normalizedPower m (triadicOpenCube m corner) ((p + 2) / 2) (gradMagnitude f.grad) ≤ B →
        (∃ w : WeakW1 (triadicOpenCube m corner) (ENNReal.ofReal r),
          w.value = v.value ∧ w.grad = v.grad) ∧
        normalizedPower m (triadicOpenCube m corner) r (gradMagnitude v.grad) ≤ C * B ∧
        ∀ (innerCorner : Point d) (side : ℝ), 0 < side →
          IsCompact (closure (openCube innerCorner side)) →
          closure (openCube innerCorner side) ⊆ triadicOpenCube m corner →
          ∃ (w : WeakW1 (openCube innerCorner side) 2) (h : WeakH2 _ w),
            w.value =ᵐ[volume.restrict (openCube innerCorner side)] v.value ∧
            (∀ i, w.grad i =ᵐ[volume.restrict (openCube innerCorner side)] v.grad i) ∧
            ENNReal.ofReal (cubeBoundaryDistance (triadicOpenCube m corner)
                (openCube innerCorner side)) *
              normalizedPower m (openCube innerCorner side) 2 (hessMagnitude h.hess) ≤ C * B := by
  have ht : 2 < (p + 2) / 2 := by linarith
  obtain ⟨r, hr, hrt, CG, hCG, hg⟩ :=
    solution_gradient_of_cubeMeyers d 1 ((p + 2) / 2) (by norm_num) ht
      (cubeDivergenceMeyers_of_two_le hd ht)
  obtain ⟨CH, hCH, hh⟩ := datum_hessian_bound d 1 ((p + 2) / 2) (by norm_num) ht
    (cube_interior_hessian_estimate_one d)
  refine ⟨r, hr, hrt, CG + CH, by finiteness, ?_⟩
  intro prob hpc ω hP m hU u ρ corner f v B htrace hv hbound
  obtain ⟨a, ha, hv⟩ := isScalarHarmonic_of_isHomogenizedHarmonic hd hpc v hv
  have hv1 := scalarHarmonic_one_of_pos ha v hv
  obtain ⟨hw, hgrad⟩ := hg m corner v f htrace hv1
  refine ⟨hw, ?_, ?_⟩
  · exact hgrad.trans ((mul_le_mul_right hbound CG).trans
      (mul_le_mul_left (le_add_of_nonneg_right zero_le) B))
  · intro innerCorner side hside hcompact hsubset
    obtain ⟨w, h, hval, hweak, hb⟩ := hh m corner v f htrace hv1 innerCorner side hside hcompact hsubset
    refine ⟨w, h, hval, hweak, ?_⟩
    exact hb.trans ((mul_le_mul_right hbound CH).trans
      (mul_le_mul_left (le_add_of_nonneg_left zero_le) B))

end Rigidity.Continuum
