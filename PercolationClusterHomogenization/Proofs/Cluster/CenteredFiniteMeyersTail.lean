import PercolationClusterHomogenization.Proofs.Cluster.CenteredComponentIdentification
import PercolationClusterHomogenization.Proofs.Cluster.FiniteClusterMeyersBridge
import PercolationClusterHomogenization.Proofs.Cluster.CenteredTripleGoodTail

/-!
# Finite Meyers estimates on centered components

The centered geometric convention and a Meyers cube estimate imply a finite
root estimate on the actual open component. Its failure has a uniform
stretched-exponential bound at scales at least two.
-/

namespace Rigidity.Proofs.Cluster

open MeasureTheory LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped BigOperators Classical ENNReal

variable {d : ℕ}

/-- The centered geometric test and the finite root estimate on its component. -/
def centeredFiniteMeyers (ε K : ℝ) (ω : Configuration d) (k : ℕ) (y : Vertex d) : Prop :=
  centeredTripleGood ω k y ∧
    ∃ r, (⟨k + 1, 0⟩ : TriadicCube d).IsWellConnectedRoot
      (configurationTranslation (-center k y) ω) r ∧
      let U := centeredTripleComponent ω k y (r + center k y)
      let B := crossingClusterVertices ω ⟨k, idx k y⟩
      B.Nonempty ∧ B ⊆ U ∧
      (∀ x ∈ B, (↑U : Set (Vertex d)) =
        {z | (openIn ω (↑(enlSquare k y).vertices : Set (Vertex d))).Reachable x z}) ∧
      ∀ u : FiniteClusterFun U, u ∈ finiteClusterHarmonicOn ω U (openInterior ω U) →
        let g := gradNormIn (openGraph ω) U (fun x => finiteClusterEval U x u)
        ((∑ z ∈ B, g z ^ (2 + ε)) / (cube k y).card) ^ (1 / (2 + ε)) ≤
          K * ((∑ z ∈ U, g z ^ 2) / (enl 1 k y).card) ^ (1 / 2 : ℝ)

/-- Centered goodness and the Meyers cube estimate give the finite component test. -/
theorem centeredFiniteMeyers_of_good_of_meyersCube (hd : 0 < d) {ω : Configuration d}
    {k : ℕ} (hk : 1 ≤ k) {y : Vertex d} {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C)
    (hgood : centeredTripleGood ω k y) (hM : GeneralDim.MeyersCube ε C ω k y) :
    centeredFiniteMeyers ε (C ^ (1 / (2 + ε))) ω k y := by
  have hK : 0 ≤ C ^ (1 / (2 + ε)) := Real.rpow_nonneg hC _
  have hpow : (C ^ (1 / (2 + ε))) ^ (2 + ε) = C := by
    rw [← Real.rpow_mul hC]
    have h : (1 / (2 + ε)) * (2 + ε) = 1 := by field_simp
    rw [h, Real.rpow_one]
  obtain ⟨r, hr⟩ := CenteredTripleGood.exists_root hgood
  refine ⟨hgood, r, hr, CenteredTripleGood.base_crossingClusterVertices_nonempty hgood,
    crossingClusterVertices_subset_centeredTripleComponent hd hk y r hr, ?_, ?_⟩
  · intro x hx
    exact centeredTripleComponent_eq_reachable_of_mem_base_crossingCluster hd hk y r x hr hx
  · intro u hu
    apply (meyersCube_base_crossingCluster_finite ω y r hd hk hr hε hK ?_ u hu).1
    rwa [hpow]

/-- The centered finite test fails with uniformly stretched-exponential probability. -/
theorem exists_measure_not_centeredFiniteMeyers_le [NeZero d] (hd : 2 ≤ d)
    {p : unitInterval} (hpc : criticalProbability d < (p : ℝ)) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 ≤ K ∧ ∃ C c s : ℝ, 0 ≤ C ∧ 0 < c ∧ 0 < s ∧ s ≤ 1 ∧
      ∀ k : ℕ, 2 ≤ k → ∀ y : Vertex d,
        latticeBondLaw d p {ω | ¬ centeredFiniteMeyers ε K ω k y} ≤
          ENNReal.ofReal (C * Real.exp (-c * ((3 : ℝ) ^ k) ^ s)) := by
  obtain ⟨ε, C, hε, hC, CM, cM, s, hCM, hcM, hs, hs1, hM⟩ :=
    GeneralDim.exists_meyersFailureBound hd hpc
  obtain ⟨CG, cG, hCG, hcG, hG⟩ := exists_measure_not_centeredTripleGood_le hd hpc
  refine ⟨ε, C ^ (1 / (2 + ε)), hε, Real.rpow_nonneg hC _, CG + CM, min cG cM,
    s, add_nonneg hCG hCM, lt_min hcG hcM, hs, hs1, fun k hk y => ?_⟩
  let T : TriadicCube d := ⟨k + 1, idx (k + 1) y⟩
  have hy : y ∈ T.vertices := mem_triadicCube_idx_iff.2 (mem_cube_self (k + 1) y)
  have hsub : {ω : Configuration d | ¬ centeredFiniteMeyers ε (C ^ (1 / (2 + ε))) ω k y} ⊆
      {ω | ¬ centeredTripleGood ω k y} ∪ {ω | T ∉ GeneralDim.meyersGood ε C ω} := by
    intro ω hω
    by_contra hn
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hn
    exact hω (centeredFiniteMeyers_of_good_of_meyersCube (by omega) (by omega) hε hC hn.1
      (hn.2 k rfl y hy))
  have hx : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hr : ((3 : ℝ) ^ k) ^ s ≤ (3 : ℝ) ^ k := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx hs1
  have hgeom : Real.exp (-cG * (3 : ℝ) ^ k) ≤
      Real.exp (-(min cG cM) * ((3 : ℝ) ^ k) ^ s) := by
    apply Real.exp_le_exp.mpr
    have hm := mul_le_mul (min_le_left cG cM) hr (by positivity) hcG.le
    linarith
  have hscale : ((3 : ℝ) ^ k) ^ s ≤ ((3 : ℝ) ^ (k + 1)) ^ s := by
    apply Real.rpow_le_rpow (by positivity) _ hs.le
    simp only [pow_succ]
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ 3 by norm_num) k]
  have hmey : Real.exp (-cM * ((3 : ℝ) ^ (k + 1)) ^ s) ≤
      Real.exp (-(min cG cM) * ((3 : ℝ) ^ k) ^ s) := by
    apply Real.exp_le_exp.mpr
    have hm := mul_le_mul (min_le_right cG cM) hscale (by positivity) hcM.le
    linarith
  calc
    latticeBondLaw d p {ω | ¬ centeredFiniteMeyers ε (C ^ (1 / (2 + ε))) ω k y} ≤
        latticeBondLaw d p {ω | ¬ centeredTripleGood ω k y} +
          latticeBondLaw d p {ω | T ∉ GeneralDim.meyersGood ε C ω} :=
      (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (CG * Real.exp (-cG * (3 : ℝ) ^ k)) +
        ENNReal.ofReal (CM * Real.exp (-cM * ((3 : ℝ) ^ (k + 1)) ^ s)) :=
      add_le_add (hG k hk y) (hM T)
    _ ≤ ENNReal.ofReal (CG * Real.exp (-(min cG cM) * ((3 : ℝ) ^ k) ^ s)) +
        ENNReal.ofReal (CM * Real.exp (-(min cG cM) * ((3 : ℝ) ^ k) ^ s)) :=
      add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hgeom hCG))
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hmey hCM))
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]

end Rigidity.Proofs.Cluster
