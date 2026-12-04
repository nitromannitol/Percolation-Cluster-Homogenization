import PercolationClusterHomogenization.Proofs.Cluster.CenteredFiniteMeyersPartition

/-!
# Stopping cubes for the unshifted centered finite Meyers test

The test uses the cube itself as its base. Its determining region has side nine
times the base side. The central-child family tests the central child at the
same center; comparison of the associated minimal scales remains separate.
The identification with the source's dilation and bare family remains open.
-/

namespace Rigidity.Proofs.Cluster

open MeasureTheory LatticeProb.Percolation Rigidity.Percolation Rigidity.External GeneralDim
open scoped Classical ENNReal

variable {d : ℕ}

/-- Cubes of scale at least two satisfying the centered test on the cube itself. -/
def unshiftedCenteredFiniteMeyersGood (ε K : ℝ) (ω : Configuration d) : Set (TriadicCube d) :=
  {T | 2 ≤ T.scale ∧ centeredFiniteMeyers ε K ω T.scale T.center}

/-- The test is determined by edges in the translated enlarged region. -/
theorem measurableSet_unshiftedCenteredFiniteMeyersGood_local (hd : 0 < d) (ε K : ℝ)
    (T : TriadicCube d) :
    MeasurableSet[localEdgeSigma ((fun x : Vertex d => x + center T.scale T.center) ''
      (⟨T.scale + 1, 0⟩ : TriadicCube d).centeredTriple)]
      {ω : Configuration d | T ∈ unshiftedCenteredFiniteMeyersGood ε K ω} := by
  by_cases hT : 2 ≤ T.scale
  · simpa only [unshiftedCenteredFiniteMeyersGood, Set.mem_setOf_eq, hT, true_and] using
      measurableSet_centeredFiniteMeyers_local hd (show 1 ≤ T.scale by omega) ε K T.center
  · have heq : {ω : Configuration d | T ∈ unshiftedCenteredFiniteMeyersGood ε K ω} = ∅ := by
      ext ω
      simp [unshiftedCenteredFiniteMeyersGood, hT]
    rw [heq]
    exact @MeasurableSet.empty _ (localEdgeSigma ((fun x : Vertex d => x + center T.scale T.center) ''
      (⟨T.scale + 1, 0⟩ : TriadicCube d).centeredTriple))

/-- The unshifted test is measurable in the configuration sigma-algebra. -/
theorem measurableSet_unshiftedCenteredFiniteMeyersGood (hd : 0 < d) (ε K : ℝ)
    (T : TriadicCube d) :
    MeasurableSet {ω : Configuration d | T ∈ unshiftedCenteredFiniteMeyersGood ε K ω} := by
  by_cases hT : 2 ≤ T.scale
  · simpa only [unshiftedCenteredFiniteMeyersGood, Set.mem_setOf_eq, hT, true_and] using
      measurableSet_centeredFiniteMeyers hd (show 1 ≤ T.scale by omega) ε K T.center
  · have heq : {ω : Configuration d | T ∈ unshiftedCenteredFiniteMeyersGood ε K ω} = ∅ := by
      ext ω
      simp [unshiftedCenteredFiniteMeyersGood, hT]
    rw [heq]
    exact MeasurableSet.empty

/-- At scale at least three, testing a cube's central child is the same test
as the unshifted test on that child. -/
theorem centralChild_mem_unshiftedCenteredFiniteMeyersGood_iff (ε K : ℝ)
    (ω : Configuration d) (T : TriadicCube d) (hT : 3 ≤ T.scale) :
    T.child (fun _ => 1) ∈ unshiftedCenteredFiniteMeyersGood ε K ω ↔
      T ∈ centeredFiniteMeyersGood ε K ω := by
  have heq : T.scale = (T.scale - 1) + 1 := by omega
  have hc : (T.child (fun _ => 1)).center = T.center := by
    rw [← base_cube_eq_center_child T heq]
    change center (T.scale - 1) T.center = T.center
    exact center_center_of_scale_succ T heq
  change (2 ≤ T.scale - 1 ∧ centeredFiniteMeyers ε K ω (T.scale - 1)
    (T.child (fun _ => 1)).center) ↔
      (3 ≤ T.scale ∧ centeredFiniteMeyers ε K ω (T.scale - 1) T.center)
  rw [hc]
  simp only [hT, show 2 ≤ T.scale - 1 by omega, true_and]

/-- The unshifted family has a uniform failure bound at every scale. -/
theorem exists_unshiftedCenteredFiniteMeyersGood_failure_bound [NeZero d] (hd : 2 ≤ d)
    {p : unitInterval} (hpc : criticalProbability d < (p : ℝ)) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 ≤ K ∧ ∃ C c s : ℝ, 0 ≤ C ∧ 0 < c ∧ 0 < s ∧ s ≤ 1 ∧
      ∀ T : TriadicCube d,
        latticeBondLaw d p {ω | T ∉ unshiftedCenteredFiniteMeyersGood ε K ω} ≤
          ENNReal.ofReal (C * Real.exp (-c * ((3 : ℝ) ^ T.scale) ^ s)) := by
  obtain ⟨ε, K, hε, hK, C, c, s, hC, hc, hs, hs1, htail⟩ :=
    exists_measure_not_centeredFiniteMeyers_le hd hpc
  refine ⟨ε, K, hε, hK, C + Real.exp (c * 27), c, s,
    add_nonneg hC (Real.exp_pos _).le, hc, hs, hs1, fun T => ?_⟩
  by_cases hT : 2 ≤ T.scale
  · have h := htail T.scale hT T.center
    have hevent : {ω : Configuration d | T ∉ unshiftedCenteredFiniteMeyersGood ε K ω} =
        {ω | ¬ centeredFiniteMeyers ε K ω T.scale T.center} := by
      ext ω
      simp [unshiftedCenteredFiniteMeyersGood, hT]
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
      latticeBondLaw d p {ω | T ∉ unshiftedCenteredFiniteMeyersGood ε K ω} ≤ 1 := by
        simpa only [measure_univ] using
          (measure_mono (Set.subset_univ {ω | T ∉ unshiftedCenteredFiniteMeyersGood ε K ω}) :
            latticeBondLaw d p {ω | T ∉ unshiftedCenteredFiniteMeyersGood ε K ω} ≤
              latticeBondLaw d p Set.univ)
      _ = ENNReal.ofReal 1 := by simp
      _ ≤ _ := ENNReal.ofReal_le_ofReal hlarge

/-- The unshifted family has almost surely unique maximal stopping cubes. -/
theorem exists_unshiftedCenteredFiniteMeyersGood_partition [NeZero d] (hd : 2 ≤ d)
    {p : unitInterval} (hpc : criticalProbability d < (p : ℝ)) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 ≤ K ∧
      ∃ C c s : ℝ, 0 ≤ C ∧ 0 < c ∧ 0 < s ∧ s ≤ 1 ∧
      (∀ T : TriadicCube d,
        latticeBondLaw d p {ω | T ∉ unshiftedCenteredFiniteMeyersGood ε K ω} ≤
          ENNReal.ofReal (C * Real.exp (-c * ((3 : ℝ) ^ T.scale) ^ s))) ∧
      ∀ᵐ ω ∂(latticeBondLaw d p), ∀ x : Vertex d, ∃! Q : TriadicCube d,
        x ∈ Q.vertices ∧ Q.IsMaximalStopping (unshiftedCenteredFiniteMeyersGood ε K ω) := by
  obtain ⟨ε, K, hε, hK, C, c, s, hC, hc, hs, hs1, hfail⟩ :=
    exists_unshiftedCenteredFiniteMeyersGood_failure_bound hd hpc
  exact ⟨ε, K, hε, hK, C, c, s, hC, hc, hs, hs1, hfail,
    (partition_estimates_general (by omega) (latticeBondLaw d p)
      (unshiftedCenteredFiniteMeyersGood ε K)
      (measurableSet_unshiftedCenteredFiniteMeyersGood (by omega) ε K)
      hC hc hs hfail).1⟩

end Rigidity.Proofs.Cluster
