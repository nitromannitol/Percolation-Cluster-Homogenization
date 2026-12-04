import PercolationClusterHomogenization.Proofs.Cluster.CenteredTripleGood
import PercolationClusterHomogenization.Proofs.Partition.AlmostSure
import PercolationClusterHomogenization.Percolation.TriadicWellConnectedEdgeSigma

/-!
# Centered triple goodness and its failure probability

The centered geometric test is measurable using the open edges in the translated
threefold enlargement of the triple. Its failure has an exponential bound in the
base scale, uniformly over centers, from scale two onward.
-/

namespace Rigidity.Proofs.Cluster

open MeasureTheory LatticeProb.Percolation Rigidity.Percolation

variable {d : ℕ}

/-- The centered triple goodness event depends on edges in the translated threefold
    enlargement of the triple. -/
theorem measurableSet_centeredTripleGood_local (k : ℕ) (y : Vertex d) :
    MeasurableSet[localEdgeSigma ((fun x : Vertex d => x + center k y) ''
      (⟨k + 1, 0⟩ : TriadicCube d).centeredTriple)]
      {ω : Configuration d | centeredTripleGood ω k y} := by
  let U := (fun x : Vertex d => x + center k y) ''
    (⟨k + 1, 0⟩ : TriadicCube d).centeredTriple
  have hU : U.Finite := (TriadicCube.finite_centeredTriple _).image _
  refine localGraphSigma_le_localEdgeSigma U hU _ ?_
  rw [MeasurableSpace.measurableSet_comap]
  refine ⟨{g | ∃ ω' : Configuration d, (openGraph ω').induce U = g ∧
    centeredTripleGood ω' k y}, MeasurableSpace.measurableSet_top, ?_⟩
  ext ω
  simp only [Set.mem_preimage, Set.mem_setOf_eq]
  constructor
  · rintro ⟨ω', hind, hω'⟩
    apply (centeredTripleGood_congr k y ?_).mp hω'
    intro x hx z hz
    have hx' : x + center k y ∈ U := ⟨x, hx, rfl⟩
    have hz' : z + center k y ∈ U := ⟨z, hz, rfl⟩
    have h := congrArg (fun g : SimpleGraph U => g.Adj ⟨_, hx'⟩ ⟨_, hz'⟩) hind
    simpa using h
  · intro hω
    exact ⟨ω, rfl, hω⟩

/-- Centered triple goodness is measurable at every base scale. -/
theorem measurableSet_centeredTripleGood (k : ℕ) (y : Vertex d) :
    MeasurableSet {ω : Configuration d | centeredTripleGood ω k y} := by
  apply (show localEdgeSigma ((fun x : Vertex d => x + center k y) ''
      (⟨k + 1, 0⟩ : TriadicCube d).centeredTriple) ≤
      (inferInstance : MeasurableSpace (Configuration d)) from ?_) _
      (measurableSet_centeredTripleGood_local k y)
  refine MeasurableSpace.generateFrom_le fun E hE => ?_
  obtain ⟨x, _, z, _, rfl⟩ := hE
  exact measurableSet_openGraph_adj x z

/-- Supercritical centered triple goodness fails with exponentially small probability,
    uniformly in the center, for base scale at least two. -/
theorem exists_measure_not_centeredTripleGood_le [NeZero d] (hd : 2 ≤ d)
    {p : unitInterval} (hpc : criticalProbability d < (p : ℝ)) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ (k : ℕ), 2 ≤ k → ∀ y : Vertex d,
      latticeBondLaw d p {ω | ¬ centeredTripleGood ω k y} ≤
        ENNReal.ofReal (C * Real.exp (-c * (3 : ℝ) ^ k)) := by
  obtain ⟨C, c, hC, hc, hbound⟩ := exists_measure_not_mem_goodCubes_le hd hpc
  refine ⟨C, 3 * c, hC, by positivity, fun k hk y => ?_⟩
  have heq : {ω : Configuration d | ¬ centeredTripleGood ω k y} =
      configurationTranslation (-center k y) ⁻¹'
        {ω | (⟨k + 1, 0⟩ : TriadicCube d) ∉ TriadicCube.goodCubes ω} := by
    ext ω
    exact not_congr (centeredTripleGood_iff_mem_goodCubes ω hk y)
  rw [heq, (measurePreserving_configurationTranslation p (-center k y)).measure_preimage_emb
    (configurationTranslationMeasurableEquiv (-center k y)).measurableEmbedding]
  convert hbound (⟨k + 1, 0⟩ : TriadicCube d) using 1
  simp only [pow_succ]
  ring_nf

end Rigidity.Proofs.Cluster
