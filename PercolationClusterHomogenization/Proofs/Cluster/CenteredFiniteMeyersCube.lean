import PercolationClusterHomogenization.Proofs.Cluster.CenteredFiniteMeyersMeasurable
import PercolationClusterHomogenization.Proofs.Cluster.ReverseHolderPartition

/-!
# Centered finite Meyers tests for triadic cubes

For a cube of scale `k + 1`, the centered test at scale `k` uses its central
child as base cube. Its determining region is the cube's centered triple.
-/

namespace Rigidity.Proofs.Cluster

open MeasureTheory LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped ENNReal

variable {d : ℕ}

/-- The base-scale center of the center of a cube is the cube's center. -/
theorem center_center_of_scale_succ (T : TriadicCube d) {k : ℕ}
    (hT : T.scale = k + 1) : center k T.center = T.center := by
  cases T with
  | mk n a =>
    change n = k + 1 at hT
    subst n
    exact center_centralPoint k a

/-- Translating the origin cube by the center recovers the cube. -/
theorem origin_shift_center_of_scale_succ (T : TriadicCube d) {k : ℕ}
    (hT : T.scale = k + 1) :
    (⟨k + 1, 0⟩ : TriadicCube d).shift T.center = T := by
  cases T with
  | mk n a =>
    change n = k + 1 at hT
    subst n
    apply TriadicCube.ext
    · rfl
    · funext i
      simp only [TriadicCube.shift, TriadicCube.center, TriadicCube.side, Pi.zero_apply,
        zero_add]
      exact Int.mul_ediv_cancel_left _ (by positivity)

/-- The centered test's base cube is the central child of the given cube. -/
theorem base_cube_eq_center_child (T : TriadicCube d) {k : ℕ}
    (hT : T.scale = k + 1) :
    (⟨k, idx k T.center⟩ : TriadicCube d) = T.child (fun _ => 1) := by
  have hc : ∀ i, (⟨k + 1, 0⟩ : TriadicCube d).side ∣ T.center i := by
    intro i
    change (3 : ℤ) ^ (k + 1) ∣ T.center i
    simp only [TriadicCube.center, TriadicCube.side, hT]
    exact dvd_mul_right _ _
  calc
    (⟨k, idx k T.center⟩ : TriadicCube d) =
        ((⟨k + 1, 0⟩ : TriadicCube d).child (fun _ => 1)).shift T.center := by
      simpa only [center_center_of_scale_succ T hT] using
        (origin_center_child_shift k T.center).symm
    _ = ((⟨k + 1, 0⟩ : TriadicCube d).shift T.center).child (fun _ => 1) :=
      (TriadicCube.child_shift (by simp) hc _).symm
    _ = T.child (fun _ => 1) := by rw [origin_shift_center_of_scale_succ T hT]

/-- The translated determining region is exactly the centered triple of the cube. -/
theorem translated_centeredTriple_eq (T : TriadicCube d) {k : ℕ}
    (hT : T.scale = k + 1) :
    (fun x : Vertex d => x + center k T.center) ''
      (⟨k + 1, 0⟩ : TriadicCube d).centeredTriple = T.centeredTriple := by
  rw [center_center_of_scale_succ T hT]
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    simp only [TriadicCube.centeredTriple, Set.mem_setOf_eq, TriadicCube.center,
      TriadicCube.side, Pi.zero_apply, mul_zero, sub_zero] at hz
    simp only [TriadicCube.centeredTriple, Set.mem_setOf_eq, Pi.add_apply, add_sub_cancel_right,
      TriadicCube.side, hT]
    exact hz
  · intro hx
    refine ⟨x - T.center, ?_, sub_add_cancel _ _⟩
    simp only [TriadicCube.centeredTriple, Set.mem_setOf_eq, TriadicCube.center,
      TriadicCube.side, Pi.zero_apply, mul_zero, sub_zero, Pi.sub_apply]
    simpa only [TriadicCube.centeredTriple, Set.mem_setOf_eq, TriadicCube.center,
      TriadicCube.side, hT] using hx

/-- The centered finite test implies that the tested cube is geometrically good. -/
theorem mem_goodCubes_of_centeredFiniteMeyers (T : TriadicCube d) {k : ℕ}
    (hT : T.scale = k + 1) (hk : 2 ≤ k) {ε K : ℝ} {ω : Configuration d}
    (h : centeredFiniteMeyers ε K ω k T.center) : T ∈ TriadicCube.goodCubes ω := by
  have hc : ∀ i, (⟨k + 1, 0⟩ : TriadicCube d).side ∣ T.center i := by
    intro i
    change (3 : ℤ) ^ (k + 1) ∣ T.center i
    simp only [TriadicCube.center, TriadicCube.side, hT]
    exact dvd_mul_right _ _
  have hg := (centeredTripleGood_iff_mem_goodCubes ω hk T.center).mp h.1
  rw [center_center_of_scale_succ T hT] at hg
  have ht := (TriadicCube.shift_mem_goodCubes_translation_iff hc
    (configurationTranslation (-T.center) ω)).2 hg
  simpa only [origin_shift_center_of_scale_succ T hT, configurationTranslation_add,
    add_neg_cancel, configurationTranslation_zero] using ht

/-- The finite test is measurable using edges in the cube's centered triple. -/
theorem measurableSet_centeredFiniteMeyers_cube_local (hd : 0 < d)
    (T : TriadicCube d) {k : ℕ} (hT : T.scale = k + 1) (hk : 1 ≤ k) (ε K : ℝ) :
    MeasurableSet[localEdgeSigma T.centeredTriple]
      {ω : Configuration d | centeredFiniteMeyers ε K ω k T.center} := by
  rw [← translated_centeredTriple_eq T hT]
  exact measurableSet_centeredFiniteMeyers_local hd hk ε K T.center

/-- The centered finite test has a stretched-exponential failure bound at the cube scale. -/
theorem exists_measure_not_centeredFiniteMeyers_cube_le [NeZero d] (hd : 2 ≤ d)
    {p : unitInterval} (hpc : criticalProbability d < (p : ℝ)) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 ≤ K ∧ ∃ C c s : ℝ, 0 ≤ C ∧ 0 < c ∧ 0 < s ∧ s ≤ 1 ∧
      ∀ (T : TriadicCube d) (k : ℕ), T.scale = k + 1 → 2 ≤ k →
        latticeBondLaw d p {ω | ¬ centeredFiniteMeyers ε K ω k T.center} ≤
          ENNReal.ofReal (C * Real.exp (-c * ((3 : ℝ) ^ T.scale) ^ s)) := by
  obtain ⟨ε, K, hε, hK, C, c, s, hC, hc, hs, hs1, hbound⟩ :=
    exists_measure_not_centeredFiniteMeyers_le hd hpc
  refine ⟨ε, K, hε, hK, C, c / 3, s, hC, by positivity, hs, hs1, ?_⟩
  intro T k hT hk
  apply (hbound k hk T.center).trans
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ hC
  apply Real.exp_le_exp.mpr
  have hthree : (3 : ℝ) ^ s ≤ 3 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 3 by norm_num) hs1
  have hscale : ((3 : ℝ) ^ T.scale) ^ s ≤ 3 * ((3 : ℝ) ^ k) ^ s := by
    rw [hT, pow_succ, Real.mul_rpow (by positivity) (by positivity)]
    nlinarith [Real.rpow_nonneg (show (0 : ℝ) ≤ (3 : ℝ) ^ k by positivity) s]
  nlinarith [Real.rpow_nonneg (show (0 : ℝ) ≤ (3 : ℝ) ^ k by positivity) s]

end Rigidity.Proofs.Cluster
