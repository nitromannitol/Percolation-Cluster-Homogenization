import PercolationClusterHomogenization.Proofs.Cluster.GeneralMeyersRefinement
import PercolationClusterHomogenization.Proofs.Partition.AlmostSure

/-!
# Failure bounds for the common partition

The intersection of the geometric and Meyers good families retains a stretched-exponential
failure bound. The resulting maximal stopping cubes therefore form a partition almost surely.
-/

namespace Rigidity.Proofs.Cluster.GeneralDim

open MeasureTheory LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped Classical ENNReal

variable {d : ℕ}

/-- The common geometric and Meyers good family has a stretched-exponential failure bound. -/
theorem exists_geometricMeyersFailureBound [NeZero d] (hd : 2 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < (p : ℝ)) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∃ C1 c s : ℝ, 0 ≤ C1 ∧ 0 < c ∧ 0 < s ∧ s ≤ 1 ∧
      ∀ T : TriadicCube d, latticeBondLaw d p {ω | T ∉ geometricMeyersGood ε C ω} ≤
        ENNReal.ofReal (C1 * Real.exp (-c * ((3 : ℝ) ^ T.scale) ^ s)) := by
  obtain ⟨ε, C, hε, hC, CM, cM, s, hCM, hcM, hs, hs1, hM⟩ :=
    exists_meyersFailureBound hd hpc
  obtain ⟨CG, cG, hCG, hcG, hG⟩ := exists_measure_not_mem_goodCubes_le hd hpc
  refine ⟨ε, C, hε, hC, CG + CM, min cG cM, s, add_nonneg hCG hCM,
    lt_min hcG hcM, hs, hs1, fun T => ?_⟩
  have hx : (1 : ℝ) ≤ (3 : ℝ) ^ T.scale := one_le_pow₀ (by norm_num)
  have hr : ((3 : ℝ) ^ T.scale) ^ s ≤ (3 : ℝ) ^ T.scale := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx hs1
  have hgeom : Real.exp (-cG * (3 : ℝ) ^ T.scale) ≤
      Real.exp (-(min cG cM) * ((3 : ℝ) ^ T.scale) ^ s) := by
    apply Real.exp_le_exp.mpr
    have hm := mul_le_mul (min_le_left cG cM) hr (by positivity) hcG.le
    linarith
  have hmey : Real.exp (-cM * ((3 : ℝ) ^ T.scale) ^ s) ≤
      Real.exp (-(min cG cM) * ((3 : ℝ) ^ T.scale) ^ s) := by
    apply Real.exp_le_exp.mpr
    have hm := mul_le_mul_of_nonneg_right (min_le_right cG cM)
      (show 0 ≤ ((3 : ℝ) ^ T.scale) ^ s by positivity)
    linarith
  calc
    latticeBondLaw d p {ω | T ∉ geometricMeyersGood ε C ω} ≤
        latticeBondLaw d p {ω | T ∉ TriadicCube.goodCubes ω} +
          latticeBondLaw d p {ω | T ∉ meyersGood ε C ω} :=
      measure_not_mem_geometricMeyersGood_le ε C p T
    _ ≤ ENNReal.ofReal (CG * Real.exp (-cG * (3 : ℝ) ^ T.scale)) +
        ENNReal.ofReal (CM * Real.exp (-cM * ((3 : ℝ) ^ T.scale) ^ s)) :=
      add_le_add (hG T) (hM T)
    _ ≤ ENNReal.ofReal (CG * Real.exp (-(min cG cM) * ((3 : ℝ) ^ T.scale) ^ s)) +
        ENNReal.ofReal (CM * Real.exp (-(min cG cM) * ((3 : ℝ) ^ T.scale) ^ s)) :=
      add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hgeom hCG))
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hmey hCM))
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]

/-- The common family produces a partition almost surely. -/
theorem exists_geometricMeyersPartition [NeZero d] (hd : 2 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < (p : ℝ)) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧
      ∀ᵐ ω ∂(latticeBondLaw d p), ∀ x : Vertex d,
        ∃! Q : TriadicCube d, x ∈ Q.vertices ∧ Q.IsMaximalStopping (geometricMeyersGood ε C ω) := by
  obtain ⟨ε, C, hε, hC, C1, c, s, hC1, hc, hs, _, hfail⟩ :=
    exists_geometricMeyersFailureBound hd hpc
  have hm (T : TriadicCube d) : MeasurableSet {ω : Configuration d | T ∈ geometricMeyersGood ε C ω} := by
    have h := localEdgeSigma_le _ _ (measurableSet_not_mem_geometricMeyersGood_local ε C T)
    simpa only [Set.compl_setOf, not_not] using h.compl
  exact ⟨ε, C, hε, hC,
    (partition_estimates_general (by omega) (latticeBondLaw d p) (geometricMeyersGood ε C)
      hm hC1 hc hs hfail).1⟩

end Rigidity.Proofs.Cluster.GeneralDim
