import PercolationClusterHomogenization.Proofs.Partition.LambdaOs
import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuSubadditiveMoments

/-!
# Stochastic averages of partition sizes

Powers of the partition stopping sizes have uniform stretched-exponential
bounds when averaged over nonempty finite sets.
-/

namespace Rigidity.Percolation

open LatticeProb LatticeProb.Percolation MeasureTheory
open scoped ENNReal

variable {d : ℕ}

/-- The average of the `k`-th powers of partition sizes on any nonempty finite
set has a uniform stochastic bound with exponent `1 / k`. -/
theorem exists_osBound_partitionSizeSum_finset_average [NeZero d] (hd : 2 ≤ d)
    {p : unitInterval} (hpc : criticalProbability d < (p : ℝ)) {k : ℕ} (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ U : Finset (Vertex d), U.Nonempty →
      OsBound (latticeBondLaw d p) (1 / (k : ℝ)) C
        (fun ω => partitionSizeSum ω U k / U.card) := by
  obtain ⟨C, c, hC, hc, hgood⟩ := exists_measure_not_mem_goodCubes_le hd hpc
  have hprob : ∀ R : TriadicCube d,
      latticeBondLaw d p {ω | R ∉ TriadicCube.goodCubes ω} ≤
        ENNReal.ofReal C * ENNReal.ofReal (Real.exp (-c * ((3 : ℝ) ^ R.scale) ^ (1 : ℝ))) := by
    intro R
    simpa only [Real.rpow_one, ← ENNReal.ofReal_mul hC] using hgood R
  obtain ⟨C', hC', havg⟩ := exists_osBound_avg_stoppingSize_general (latticeBondLaw d p)
    TriadicCube.goodCubes TriadicCube.measurableSet_mem_goodCubes (ENNReal.ofReal C)
    (by simp) (s := 1) (by norm_num) (by norm_num) hc hprob hk
  exact ⟨C', hC', fun U hU => by simpa only [partitionSizeSum] using havg U hU⟩

/-- The average of the `k`-th powers of partition sizes on any triadic cube has a
uniform stochastic bound with exponent `1 / k`. -/
theorem exists_osBound_partitionSizeSum_average [NeZero d] (hd : 2 ≤ d)
    {p : unitInterval} (hpc : criticalProbability d < (p : ℝ)) {k : ℕ} (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ U : TriadicCube d,
      OsBound (latticeBondLaw d p) (1 / (k : ℝ)) C
        (fun ω => partitionSizeSum ω U.toIntegerCube.vertices k / U.latticeVolume) := by
  obtain ⟨C, hC, havg⟩ := exists_osBound_partitionSizeSum_finset_average hd hpc hk
  refine ⟨C, hC, fun U => ?_⟩
  have hU : U.toIntegerCube.vertices.Nonempty := by
    refine ⟨U.center, (U.mem_toIntegerCube_vertices _).2 ?_⟩
    intro i
    change |2 * (U.side * U.index i - U.side * U.index i)| < U.side
    simp [U.side_pos]
  simpa only [U.card_toIntegerCube_vertices] using
    havg U.toIntegerCube.vertices hU

end Rigidity.Percolation
