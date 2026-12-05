import PercolationClusterHomogenization.Proofs.Conductance.Measurability
import PercolationClusterHomogenization.Proofs.Conductance.MuBound
import PercolationClusterHomogenization.Proofs.Partition.AlmostSure

/-!
# Integrability of `ν` and `μ` of Definition 4.1

Almost surely the partition event holds (`ae_partitionEvent`, transported to the environment law
by `ae_openEdges`), so `ν(U, p)` agrees almost everywhere with its indicator-truncated version,
which is measurable (`measurable_envNu_indicator`). It lies in `[0, d (Σ |p_i|)²]`
(`envNu_nonneg`, `envNu_le`), hence is integrable for a probability measure. The same holds for
`μ(U, q)`: it is measurable up to a null set (`measurable_envMu_indicator`) and has an
integrable majorant (`integrable_envMu_of_aestronglyMeasurable`).
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- Under the source assumptions the partition event holds almost surely for the environment
law. -/
theorem ae_partitionEvent_environmentLaw [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∀ᵐ a ∂(environmentLaw d lam P₀ h.carried), PartitionEvent (openEdges a) :=
  ae_openEdges h.carried (ae_partitionEvent h.two_le h.supercritical)

/-- `ν(U, p)` is integrable under the environment law. -/
theorem integrable_envNu [NeZero d] {P₀ : ProbabilityMeasure ℝ} (h : SourceAssumptions d lam P₀)
    (U : TriadicCube d) (p : Fin d → ℝ) :
    Integrable (fun a => envNu a U.toIntegerCube.vertices p)
      (environmentLaw d lam P₀ h.carried) := by
  classical
  have hm : AEStronglyMeasurable (fun a : Environment d lam =>
      envNu a U.toIntegerCube.vertices p) (environmentLaw d lam P₀ h.carried) := by
    refine ((measurable_envNu_indicator U p).aestronglyMeasurable).congr ?_
    filter_upwards [ae_partitionEvent_environmentLaw h] with a ha
    simp only [ha, if_true]
  refine (integrable_const (d * (∑ i, |p i|) ^ 2 : ℝ)).mono' hm ?_
  refine Filter.Eventually.of_forall fun a => ?_
  rw [Real.norm_of_nonneg (envNu_nonneg a _ p)]
  exact envNu_le a _ p

/-- `μ(U, q)` is integrable under the environment law. -/
theorem integrable_envMu [NeZero d] {P₀ : ProbabilityMeasure ℝ} (h : SourceAssumptions d lam P₀)
    (U : TriadicCube d) (q : Fin d → ℝ) :
    Integrable (fun a => envMu a U.toIntegerCube.vertices q)
      (environmentLaw d lam P₀ h.carried) := by
  classical
  refine integrable_envMu_of_aestronglyMeasurable h U q ?_
  refine ((measurable_envMu_indicator U q).aestronglyMeasurable).congr ?_
  filter_upwards [ae_partitionEvent_environmentLaw h] with a ha
  simp only [ha, if_true]

end Rigidity.Conductance
