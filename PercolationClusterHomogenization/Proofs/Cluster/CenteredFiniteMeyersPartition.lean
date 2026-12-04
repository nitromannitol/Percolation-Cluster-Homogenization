import PercolationClusterHomogenization.Proofs.Cluster.CenteredFiniteMeyersCube
import PercolationClusterHomogenization.Proofs.Cluster.GeneralMeyersRefinementTail

/-!
# Stopping cubes for centered finite Meyers tests

The centered test on the central child gives a locally determined good-cube family.
Its stopping partition coarsens the geometric partition almost surely.
-/

namespace Rigidity.Proofs.Cluster

open MeasureTheory LatticeProb.Percolation Rigidity.Percolation Rigidity.External GeneralDim
open scoped Classical ENNReal

variable {d : ℕ}

/-- Cubes whose central child satisfies the centered finite Meyers test. -/
def centeredFiniteMeyersGood (ε K : ℝ) (ω : Configuration d) : Set (TriadicCube d) :=
  {T | 3 ≤ T.scale ∧ centeredFiniteMeyers ε K ω (T.scale - 1) T.center}

/-- The test for a good cube is determined by edges in its centered triple. -/
theorem measurableSet_centeredFiniteMeyersGood_local (hd : 0 < d) (ε K : ℝ)
    (T : TriadicCube d) :
    MeasurableSet[localEdgeSigma T.centeredTriple]
      {ω : Configuration d | T ∈ centeredFiniteMeyersGood ε K ω} := by
  by_cases hT : 3 ≤ T.scale
  · have heq : T.scale = (T.scale - 1) + 1 := by omega
    simpa only [centeredFiniteMeyersGood, Set.mem_setOf_eq, hT, true_and] using
      measurableSet_centeredFiniteMeyers_cube_local hd T heq (by omega) ε K
  · have heq : {ω : Configuration d | T ∈ centeredFiniteMeyersGood ε K ω} = ∅ := by
      ext ω
      simp [centeredFiniteMeyersGood, hT]
    rw [heq]
    exact @MeasurableSet.empty _ (localEdgeSigma T.centeredTriple)

/-- Every cube passing the centered test is geometrically good. -/
theorem centeredFiniteMeyersGood_subset_goodCubes (ε K : ℝ) (ω : Configuration d) :
    centeredFiniteMeyersGood ε K ω ⊆ TriadicCube.goodCubes ω := by
  intro T hT
  change 3 ≤ T.scale ∧ centeredFiniteMeyers ε K ω (T.scale - 1) T.center at hT
  exact mem_goodCubes_of_centeredFiniteMeyers T (by omega) (by omega) hT.2

/-- The centered finite Meyers family has a uniform failure bound at every scale. -/
theorem exists_centeredFiniteMeyersGood_failure_bound [NeZero d] (hd : 2 ≤ d)
    {p : unitInterval} (hpc : criticalProbability d < (p : ℝ)) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 ≤ K ∧ ∃ C c s : ℝ, 0 ≤ C ∧ 0 < c ∧ 0 < s ∧ s ≤ 1 ∧
      ∀ T : TriadicCube d, latticeBondLaw d p {ω | T ∉ centeredFiniteMeyersGood ε K ω} ≤
        ENNReal.ofReal (C * Real.exp (-c * ((3 : ℝ) ^ T.scale) ^ s)) := by
  obtain ⟨ε, K, hε, hK, C, c, s, hC, hc, hs, hs1, htail⟩ :=
    exists_measure_not_centeredFiniteMeyers_cube_le hd hpc
  refine ⟨ε, K, hε, hK, C + Real.exp (c * 27), c, s,
    add_nonneg hC (Real.exp_pos _).le, hc, hs, hs1, fun T => ?_⟩
  by_cases hT : 3 ≤ T.scale
  · have heq : T.scale = (T.scale - 1) + 1 := by omega
    have h := htail T (T.scale - 1) heq (by omega)
    have hevent : {ω : Configuration d | T ∉ centeredFiniteMeyersGood ε K ω} =
        {ω | ¬ centeredFiniteMeyers ε K ω (T.scale - 1) T.center} := by
      ext ω
      simp [centeredFiniteMeyersGood, hT]
    rw [hevent]
    exact h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (Real.exp_pos _).le) (Real.exp_pos _).le))
  · have hpow : (3 : ℝ) ^ T.scale ≤ 27 := by
      have hn : T.scale ≤ 3 := by omega
      calc
        (3 : ℝ) ^ T.scale ≤ (3 : ℝ) ^ 3 := pow_le_pow_right₀ (by norm_num) hn
        _ = 27 := by norm_num
    have hr : ((3 : ℝ) ^ T.scale) ^ s ≤ 27 := by
      calc
        ((3 : ℝ) ^ T.scale) ^ s ≤ (3 : ℝ) ^ T.scale := by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
            (one_le_pow₀ (by norm_num)) hs1
        _ ≤ 27 := hpow
    have hexp : 1 ≤ Real.exp (c * 27) * Real.exp (-c * ((3 : ℝ) ^ T.scale) ^ s) := by
      rw [← Real.exp_add, ← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      nlinarith
    have hlarge : 1 ≤ (C + Real.exp (c * 27)) *
        Real.exp (-c * ((3 : ℝ) ^ T.scale) ^ s) := by
      nlinarith [Real.exp_pos (-c * ((3 : ℝ) ^ T.scale) ^ s)]
    calc
      latticeBondLaw d p {ω | T ∉ centeredFiniteMeyersGood ε K ω} ≤ 1 := by
        simpa only [measure_univ] using
          (measure_mono (Set.subset_univ {ω | T ∉ centeredFiniteMeyersGood ε K ω}) :
            latticeBondLaw d p {ω | T ∉ centeredFiniteMeyersGood ε K ω} ≤
              latticeBondLaw d p Set.univ)
      _ = ENNReal.ofReal 1 := by simp
      _ ≤ _ := ENNReal.ofReal_le_ofReal hlarge

/-- The centered family has an almost-sure stopping partition containing the geometric cells. -/
theorem exists_centeredFiniteMeyersGood_partition [NeZero d] (hd : 2 ≤ d)
    {p : unitInterval} (hpc : criticalProbability d < (p : ℝ)) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 ≤ K ∧
      ∃ C c s : ℝ, 0 ≤ C ∧ 0 < c ∧ 0 < s ∧ s ≤ 1 ∧
      (∀ T : TriadicCube d, latticeBondLaw d p {ω | T ∉ centeredFiniteMeyersGood ε K ω} ≤
        ENNReal.ofReal (C * Real.exp (-c * ((3 : ℝ) ^ T.scale) ^ s))) ∧
      ∀ᵐ ω ∂(latticeBondLaw d p),
        PartitionEvent ω ∧
        (∀ x : Vertex d, ∃! Q : TriadicCube d,
          x ∈ Q.vertices ∧ Q.IsMaximalStopping (centeredFiniteMeyersGood ε K ω)) ∧
        ∀ x : Vertex d, (partitionCube ω x).vertices ⊆
          (⟨stoppingScale (centeredFiniteMeyersGood ε K ω) x,
            idx (stoppingScale (centeredFiniteMeyersGood ε K ω) x) x⟩ : TriadicCube d).vertices := by
  obtain ⟨ε, K, hε, hK, C, c, s, hC, hc, hs, hs1, hfail⟩ :=
    exists_centeredFiniteMeyersGood_failure_bound hd hpc
  have hm (T : TriadicCube d) : MeasurableSet {ω : Configuration d |
      T ∈ centeredFiniteMeyersGood ε K ω} :=
    localEdgeSigma_le _ _ (measurableSet_centeredFiniteMeyersGood_local (by omega) ε K T)
  have hpart := (partition_estimates_general (by omega) (latticeBondLaw d p)
    (centeredFiniteMeyersGood ε K) hm hC hc hs hfail).1
  refine ⟨ε, K, hε, hK, C, c, s, hC, hc, hs, hs1, hfail, ?_⟩
  filter_upwards [(partition_estimates hd hpc).1, hpart] with ω hP hQ
  refine ⟨hP, hQ, fun x => ?_⟩
  have hx := mem_triadicCube_idx_iff.2
    (mem_cube_self (stoppingScale (centeredFiniteMeyersGood ε K ω) x) x)
  exact TriadicCube.IsMaximalStopping.vertices_subset_of_subset
    (centeredFiniteMeyersGood_subset_goodCubes ε K ω)
    (stoppingScale_spec hQ x).1 hx (partitionCube_spec hP x).2 (mem_partitionCube hP x)

end Rigidity.Proofs.Cluster
