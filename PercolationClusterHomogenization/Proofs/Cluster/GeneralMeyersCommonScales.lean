import PercolationClusterHomogenization.Proofs.Cluster.GeneralMeyersRefinementTail
import PercolationClusterHomogenization.Proofs.Cluster.GeneralRegularityScales

/-!
# Minimal scales for the common geometric and Meyers partition

The intersection of the geometric and Meyers good families yields a common coarsening. Its
minimal scale controls both real moments and the largest cell on a large cube. This scale is
associated with the common coarsening, and is not identified with the scale of the Meyers
partition alone.
-/

namespace Rigidity.Proofs.Cluster.GeneralDim

open MeasureTheory LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped BigOperators Classical ENNReal

variable {d : ℕ}

/-- The common geometric and Meyers partition has a stretched-exponential minimal scale for
real moments, and its cells contain the geometric cells almost surely. -/
theorem exists_geometricMeyersMinimalScales [NeZero d] (hd : 2 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < (p : ℝ)) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t →
      ∃ K r θ : ℝ, 0 ≤ K ∧ 0 < r ∧ 0 < θ ∧
        ∃ M : Configuration d → ℝ, Measurable M ∧ (∀ ω, 0 ≤ M ω) ∧
          IsOsBond d p M r θ ∧
          ∀ᵐ ω ∂(latticeBondLaw d p),
            PartitionEvent ω ∧
            (∀ x : Vertex d, ∃! Q : TriadicCube d,
              x ∈ Q.vertices ∧ Q.IsMaximalStopping (geometricMeyersGood ε C ω)) ∧
            (∀ x : Vertex d, (partitionCube ω x).vertices ⊆
              (⟨stoppingScale (geometricMeyersGood ε C ω) x,
                idx (stoppingScale (geometricMeyersGood ε C ω) x) x⟩ : TriadicCube d).vertices) ∧
            ∀ m : ℕ, M ω ≤ 3 ^ m →
              (∑ x ∈ cube m (0 : Vertex d),
                ((3 : ℝ) ^ stoppingScale (geometricMeyersGood ε C ω) x) ^ t) ≤
                  K * (cube m (0 : Vertex d)).card ∧
              ∀ x ∈ cube m (0 : Vertex d),
                (3 : ℝ) ^ stoppingScale (geometricMeyersGood ε C ω) x ≤
                  ((3 : ℝ) ^ m) ^ ((d : ℝ) / (d + t)) := by
  obtain ⟨ε, C, hε, hC, C1, c, s, hC1, hc, hs, hs1, hfail⟩ :=
    exists_geometricMeyersFailureBound hd hpc
  have hm (T : TriadicCube d) : MeasurableSet {ω : Configuration d |
      T ∈ geometricMeyersGood ε C ω} := by
    have h := localEdgeSigma_le _ _ (measurableSet_not_mem_geometricMeyersGood_local ε C T)
    simpa only [Set.compl_setOf, not_not] using h.compl
  have hpart := (partition_estimates_general (by omega) (latticeBondLaw d p)
    (geometricMeyersGood ε C) hm hC1 hc hs hfail).1
  refine ⟨ε, C, hε, hC, fun t ht => ?_⟩
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le zero_lt_one ht
  have hα : (0 : ℝ) < (d : ℝ) / (d + t) := by positivity
  obtain ⟨K, r, θ, hK, hr, hθ, M, hMm, hM0, hMos, hM⟩ :=
    exists_cube_minimalScaleLocal (by omega) p (geometricMeyersGood ε C) hm
      (measurableSet_not_mem_geometricMeyersGood_local ε C) hC1 hc hs hs1 hfail ⌈t⌉₊ hα
  refine ⟨K, r, θ, hK, hr, hθ, M, hMm, hM0, hMos, ?_⟩
  filter_upwards [(partition_estimates hd hpc).1, hpart, hM] with ω hP hQ hbound
  refine ⟨hP, hQ, fun x => partitionCube_subset_geometricMeyers ε C hP hQ x, ?_⟩
  intro m hscale
  obtain ⟨hsum, hsize⟩ := hbound m hscale
  have hbase (x : Vertex d) : (1 : ℝ) ≤ (3 : ℝ) ^ stoppingScale (geometricMeyersGood ε C ω) x :=
    one_le_pow₀ (by norm_num)
  constructor
  · refine (show (∑ x ∈ cube m (0 : Vertex d),
        ((3 : ℝ) ^ stoppingScale (geometricMeyersGood ε C ω) x) ^ t) ≤
        ∑ x ∈ cube m (0 : Vertex d),
          TriadicCube.stoppingSize (geometricMeyersGood ε C ω) x ^ ⌈t⌉₊ from ?_).trans hsum
    refine Finset.sum_le_sum fun x _ => ?_
    rw [stoppingSize_eq_stoppingScale hQ,
      ← Real.rpow_natCast ((3 : ℝ) ^ stoppingScale (geometricMeyersGood ε C ω) x) ⌈t⌉₊]
    exact Real.rpow_le_rpow_of_exponent_le (hbase x) (Nat.le_ceil t)
  · intro x hx
    simpa only [stoppingSize_eq_stoppingScale hQ] using hsize x hx

end Rigidity.Proofs.Cluster.GeneralDim
