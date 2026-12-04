import PercolationClusterHomogenization.Proofs.Cluster.CenteredFiniteMeyersPartition
import PercolationClusterHomogenization.Proofs.Cluster.GeneralRegularityScales

/-!
# Minimal scales for the centered finite Meyers partition

The stopping partition associated with the centered test on the central child has a
stretched-exponential minimal scale controlling its moments and cell sizes.
-/

namespace Rigidity.Proofs.Cluster.GeneralDim

open MeasureTheory LatticeProb.Percolation Rigidity.Percolation Rigidity.External GeneralDim
open scoped BigOperators Classical ENNReal

variable {d : ℕ}

/-- The centered finite Meyers partition has a measurable minimal scale controlling real
moments and cell sizes, and its cells contain the geometric cells almost surely. -/
theorem exists_centeredFiniteMeyersMinimalScales [NeZero d] (hd : 2 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < (p : ℝ)) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 ≤ K ∧ ∀ t : ℝ, 1 ≤ t →
      ∃ A r θ : ℝ, 0 ≤ A ∧ 0 < r ∧ 0 < θ ∧
        ∃ M : Configuration d → ℝ, Measurable M ∧ (∀ ω, 0 ≤ M ω) ∧
          IsOsBond d p M r θ ∧
          ∀ᵐ ω ∂(latticeBondLaw d p),
            PartitionEvent ω ∧
            (∀ x : Vertex d, ∃! Q : TriadicCube d,
              x ∈ Q.vertices ∧ Q.IsMaximalStopping (centeredFiniteMeyersGood ε K ω)) ∧
            (∀ x : Vertex d, (partitionCube ω x).vertices ⊆
              (⟨stoppingScale (centeredFiniteMeyersGood ε K ω) x,
                idx (stoppingScale (centeredFiniteMeyersGood ε K ω) x) x⟩ : TriadicCube d).vertices) ∧
            ∀ m : ℕ, M ω ≤ 3 ^ m →
              (∑ x ∈ cube m (0 : Vertex d),
                ((3 : ℝ) ^ stoppingScale (centeredFiniteMeyersGood ε K ω) x) ^ t) ≤
                  A * (cube m (0 : Vertex d)).card ∧
              ∀ x ∈ cube m (0 : Vertex d),
                (3 : ℝ) ^ stoppingScale (centeredFiniteMeyersGood ε K ω) x ≤
                  ((3 : ℝ) ^ m) ^ ((d : ℝ) / (d + t)) := by
  obtain ⟨ε, K, hε, hK, C, c, s, hC, hc, hs, hs1, hfail, hpart⟩ :=
    exists_centeredFiniteMeyersGood_partition hd hpc
  have hlocal (T : TriadicCube d) : MeasurableSet[localEdgeSigma T.centeredTriple]
      {ω : Configuration d | T ∈ centeredFiniteMeyersGood ε K ω} :=
    measurableSet_centeredFiniteMeyersGood_local (by omega) ε K T
  have hm (T : TriadicCube d) : MeasurableSet {ω : Configuration d |
      T ∈ centeredFiniteMeyersGood ε K ω} := localEdgeSigma_le _ _ (hlocal T)
  have hloc (T : TriadicCube d) : MeasurableSet[localEdgeSigma T.centeredTriple]
      {ω : Configuration d | T ∉ centeredFiniteMeyersGood ε K ω} := (hlocal T).compl
  refine ⟨ε, K, hε, hK, fun t ht => ?_⟩
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le zero_lt_one ht
  have hα : (0 : ℝ) < (d : ℝ) / (d + t) := by positivity
  obtain ⟨A, r, θ, hA, hr, hθ, M, hMm, hM0, hMos, hM⟩ :=
    exists_cube_minimalScaleLocal (by omega) p (centeredFiniteMeyersGood ε K) hm hloc
      hC hc hs hs1 hfail ⌈t⌉₊ hα
  refine ⟨A, r, θ, hA, hr, hθ, M, hMm, hM0, hMos, ?_⟩
  filter_upwards [hpart, hM] with ω hp hbound
  refine ⟨hp.1, hp.2.1, hp.2.2, ?_⟩
  intro m hscale
  obtain ⟨hsum, hsize⟩ := hbound m hscale
  have hbase (x : Vertex d) : (1 : ℝ) ≤
      (3 : ℝ) ^ stoppingScale (centeredFiniteMeyersGood ε K ω) x :=
    one_le_pow₀ (by norm_num)
  constructor
  · refine (show (∑ x ∈ cube m (0 : Vertex d),
        ((3 : ℝ) ^ stoppingScale (centeredFiniteMeyersGood ε K ω) x) ^ t) ≤
        ∑ x ∈ cube m (0 : Vertex d),
          TriadicCube.stoppingSize (centeredFiniteMeyersGood ε K ω) x ^ ⌈t⌉₊ from ?_).trans hsum
    refine Finset.sum_le_sum fun x _ => ?_
    rw [stoppingSize_eq_stoppingScale hp.2.1,
      ← Real.rpow_natCast ((3 : ℝ) ^ stoppingScale (centeredFiniteMeyersGood ε K ω) x) ⌈t⌉₊]
    exact Real.rpow_le_rpow_of_exponent_le (hbase x) (Nat.le_ceil t)
  · intro x hx
    simpa only [stoppingSize_eq_stoppingScale hp.2.1] using hsize x hx

end Rigidity.Proofs.Cluster.GeneralDim
