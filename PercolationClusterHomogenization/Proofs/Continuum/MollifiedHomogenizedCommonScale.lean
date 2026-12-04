import PercolationClusterHomogenization.Proofs.Continuum.MollifiedGradientCommonScale
import PercolationClusterHomogenization.Proofs.Continuum.MollifiedDirichletApplication

/-!
# Homogenized regularity above the common partition scale

The common-scale gradient estimate for the mollified boundary datum controls the
homogenized weak solution and its actual interior weak Hessian.
-/

open MeasureTheory LatticeProb.Percolation Rigidity.Dirichlet Rigidity.External Rigidity.Percolation
open Rigidity.Proofs.Cluster Rigidity.Proofs.Cluster.GeneralDim
open PercolationClusterHomogenization.Continuum
open scoped ENNReal

namespace Rigidity.Continuum

/-- The homogenized solution has higher gradient integrability and an interior
Hessian estimate above the common geometric and Meyers scale. -/
theorem exists_mollifiedHomogenized_regularity_geometricMeyers_scale
    {d : ℕ} [NeZero d] (hd : 2 ≤ d) {p : ℝ} (hp : 2 < p) :
    ∃ r : ℝ, 2 < r ∧ r < (p + 2) / 2 ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ (prob : unitInterval), criticalProbability d < (prob : ℝ) → ∀ (ρ : CellKernel d),
    ∃ ε CM K s θ : ℝ, 0 < ε ∧ 0 ≤ CM ∧ 1 ≤ K ∧ 0 < s ∧ 0 < θ ∧
      ∃ M : Configuration d → ℝ, Measurable M ∧ (∀ ω, 0 ≤ M ω) ∧ IsOsBond d prob M s θ ∧
        ∀ᵐ ω ∂latticeBondLaw d prob, ∃ hP : PartitionEvent ω,
          (∀ x : Vertex d, ∃! Q : TriadicCube d,
            x ∈ Q.vertices ∧ Q.IsMaximalStopping (geometricMeyersGood ε CM ω)) ∧
          ∀ m : ℕ, M ω ≤ (3 : ℝ) ^ m →
            ∃ hU : PartitionResolved ω (originCube d m),
            ∀ u : Vertex d → ℝ,
              let corner : Point d := fun _ => -(((3 : ℝ) ^ m - 1) / 2)
              let f := mollifiedCubeDatumGraph (by omega : 0 < d) hP m hU u ρ
                (ENNReal.ofReal ((p + 2) / 2))
              ∀ v : WeakW1 (triadicOpenCube m corner) 2,
                SameTrace v (weakW1_mono_exponent f (by
                  simpa using ENNReal.ofReal_le_ofReal
                    (show (2 : ℝ) ≤ (p + 2) / 2 by linarith))) →
                IsHomogenizedHarmonic prob v →
                (∃ w : WeakW1 (triadicOpenCube m corner) (ENNReal.ofReal r),
                  w.value = v.value ∧ w.grad = v.grad) ∧
                normalizedPower m (triadicOpenCube m corner) r (gradMagnitude v.grad) ≤
                  C * ENNReal.ofReal (K * cubeGradNorm ω m p u) ∧
                ∀ (innerCorner : Point d) (side : ℝ), 0 < side →
                  IsCompact (closure (openCube innerCorner side)) →
                  closure (openCube innerCorner side) ⊆ triadicOpenCube m corner →
                  ∃ (w : WeakW1 (openCube innerCorner side) 2) (h : WeakH2 _ w),
                    w.value =ᵐ[volume.restrict (openCube innerCorner side)] v.value ∧
                    (∀ i, w.grad i =ᵐ[volume.restrict (openCube innerCorner side)] v.grad i) ∧
                    ENNReal.ofReal (cubeBoundaryDistance (triadicOpenCube m corner)
                        (openCube innerCorner side)) *
                      normalizedPower m (openCube innerCorner side) 2 (hessMagnitude h.hess) ≤
                    C * ENNReal.ofReal (K * cubeGradNorm ω m p u) := by
  obtain ⟨r, hr, hrt, C, hC, hreg⟩ :=
    mollifiedCubeDatum_homogenized_regularity hd hp
  refine ⟨r, hr, hrt, C, hC, ?_⟩
  intro prob hpc ρ
  obtain ⟨ε, CM, K, s, θ, hε, hCM, hK, hs, hθ, M, hMm, hM0, hMos, hM⟩ :=
    exists_mollifiedCubeDatumGraph_gradient_geometricMeyers_scale hd hpc hp ρ
  refine ⟨ε, CM, K, s, θ, hε, hCM, hK, hs, hθ, M, hMm, hM0, hMos, ?_⟩
  filter_upwards [hM] with ω hω
  obtain ⟨hP, hQ, hscales⟩ := hω
  refine ⟨hP, hQ, fun m hm => ?_⟩
  obtain ⟨hU, hbound⟩ := hscales m hm
  refine ⟨hU, fun u v htrace hv => ?_⟩
  exact hreg prob hpc ω hP m hU u ρ v _ htrace hv (hbound u)

end Rigidity.Continuum
