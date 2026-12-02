import PercolationClusterHomogenization.Proofs.Continuum.LemmaSixFourLp
import PercolationClusterHomogenization.Proofs.Continuum.PartitionMomentScale

/-!
# Lemma 6.4 (iv) above a partition size scale

The minimal scale of the good-cube partition supplies the local size
moment and resolves the origin cube.
-/

open MeasureTheory LatticeProb LatticeProb.Percolation
open Rigidity.Dirichlet Rigidity.External Rigidity.Percolation

namespace Rigidity.Continuum

/-- For every strictly supercritical unit-bond law, the mollified boundary
datum satisfies the power norm estimate of Lemma 6.4 (iv) above a single
partition size scale. -/
theorem exists_mollifiedBoundaryDatum_scale {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {prob : unitInterval} (hpc : criticalProbability d < (prob : ℝ)) {p : ℝ} (hp : 2 < p) :
    ∃ K θ β : ℝ, 1 ≤ K ∧ 1 ≤ θ ∧ 0 < β ∧
      ∃ M : Configuration d → ℝ, Measurable M ∧ (∀ ω, 1 ≤ M ω) ∧ IsOsBond d prob M β θ ∧
        ∀ᵐ ω ∂latticeBondLaw d prob, ∃ hP : PartitionEvent ω,
          ∀ m : ℕ, M ω ≤ (3 : ℝ) ^ m →
            ∃ hU : PartitionResolved ω (originCube d m),
              ∀ (u : Vertex d → ℝ),
                (∑ x ∈ (originCube d m).toIntegerCube.vertices, u (partitionAnchor ω x) = 0) →
                ∀ (ρ : CellKernel d) {s : ℝ}, 2 ≤ s → s ≤ (p + 2) / 2 →
                let U := originCube d m
                let w := cellMollification U.toIntegerCube.vertices
                  (boundaryInterpolation (partitionCoarseData (by omega : 0 < d) hP U hU)
                    (cubeClusterBoundary ω m) u) ρ.toFun
                IntegrableOn (fun y => |w y| ^ s) (closedCube m) ∧
                  ((∫ y in closedCube m, |w y| ^ s) / (3 : ℝ) ^ (d * m)) ^ (1 / s) ≤
                  K * (3 : ℝ) ^ m *
                    ((∑ z ∈ crossingClusterVertices ω U,
                      gradNormIn (openGraph ω) (crossingClusterVertices ω U) u z ^ p) /
                      (3 : ℝ) ^ (d * m)) ^ (1 / p) := by
  let q := (p + 2) / 2
  let τ := q * d * (p / (p - q)) + d
  have hq : q < p := by dsimp [q]; linarith
  have hτ : 1 ≤ τ := by
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    have hq' : 0 ≤ q := by dsimp [q]; positivity
    have h0 : 0 ≤ q * d * (p / (p - q)) :=
      mul_nonneg (mul_nonneg hq' (Nat.cast_nonneg _))
        (div_nonneg (by linarith) (sub_nonneg.mpr hq.le))
    exact hd'.trans (le_add_of_nonneg_left h0)
  obtain ⟨β, θ, hβ, hθ, M, hMm, hM1, htail, hM⟩ := exists_partitionMomentScale hd hpc hτ
  obtain ⟨K, hK, hbound⟩ := exists_normalized_mollifiedBoundaryDatum_le_of_partitionMoment hd hp hθ
  refine ⟨K, θ, β, hK, hθ, hβ, M, hMm, hM1, htail, ?_⟩
  filter_upwards [hM] with ω hω
  refine ⟨hω.1, fun m hm => ?_⟩
  obtain ⟨hU, hmoment⟩ := hω.2 m hm
  exact ⟨hU, fun u hu ρ s hs hsq => hbound ω hω.1 m hU u hu hmoment ρ hs hsq⟩

end Rigidity.Continuum
