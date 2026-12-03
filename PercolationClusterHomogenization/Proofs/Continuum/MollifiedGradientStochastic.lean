import PercolationClusterHomogenization.Proofs.Continuum.MollifiedGradientUniform
import PercolationClusterHomogenization.Proofs.Continuum.PartitionMomentScale

/-!
# The mollified gradient above a partition scale

The good-cube partition moment scale gives the normalized gradient estimate
for a supercritical bond law.
-/

open MeasureTheory LatticeProb LatticeProb.Percolation
open Rigidity.Dirichlet Rigidity.External Rigidity.Percolation

namespace Rigidity.Continuum

/-- Above a partition moment scale the mollified boundary datum satisfies
    the gradient estimate uniformly over the exponent interval of Lemma 6.4.
    The constant may depend on the fixed kernel. -/
theorem exists_mollifiedBoundaryGradient_scale {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {prob : unitInterval} (hpc : criticalProbability d < (prob : ℝ)) {p : ℝ} (hp : 2 < p)
    (ρ : CellKernel d) :
    ∃ K θ β : ℝ, 1 ≤ K ∧ 1 ≤ θ ∧ 0 < β ∧
      ∃ R : Configuration d → ℝ, Measurable R ∧ (∀ ω, 1 ≤ R ω) ∧ IsOsBond d prob R β θ ∧
        ∀ᵐ ω ∂latticeBondLaw d prob, ∃ hP : PartitionEvent ω,
          ∀ m : ℕ, R ω ≤ (3 : ℝ) ^ m →
            ∃ hU : PartitionResolved ω (originCube d m),
              ∀ (u : Vertex d → ℝ) {s : ℝ}, 2 ≤ s → s ≤ (p + 2) / 2 →
                let D := (originCube d m).toIntegerCube.vertices
                let w := cellMollification D (cubeDatum (by omega : 0 < d) hP m hU u) ρ.toFun
                IntegrableOn (fun y => ‖gradient w y‖ ^ s) (closedCube m) ∧
                  ((∫ y in closedCube m, ‖gradient w y‖ ^ s) / ((3 : ℝ) ^ m) ^ d) ^ (1 / s) ≤
                    K * cubeGradNorm ω m p u := by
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
  obtain ⟨β, θ, hβ, hθ, R, hRm, hR1, htail, hR⟩ := exists_partitionMomentScale hd hpc hτ
  obtain ⟨K, hK, hbound⟩ :=
    exists_normalized_gradient_mollifiedCubeDatum_le_of_partitionMoment (by omega : 0 < d) hp hθ ρ
  refine ⟨K, θ, β, hK, hθ, hβ, R, hRm, hR1, htail, ?_⟩
  filter_upwards [hR] with ω hω
  refine ⟨hω.1, fun m hm => ?_⟩
  obtain ⟨hU, hmoment⟩ := hω.2 m hm
  have hden : ((3 : ℝ) ^ m) ^ d = (3 : ℝ) ^ (d * m) := by rw [← pow_mul, Nat.mul_comm]
  rw [← hden] at hmoment
  exact ⟨hU, fun u s hs hsq => hbound ω hω.1 m hU u hmoment hs hsq⟩

end Rigidity.Continuum
