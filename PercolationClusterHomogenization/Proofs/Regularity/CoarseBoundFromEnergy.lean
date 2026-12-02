import PercolationClusterHomogenization.Proofs.Regularity.CoarseComparisonFromEnergy
import PercolationClusterHomogenization.Proofs.Regularity.FixedMomentCoarseBound

/-!
# Coarse norm from Caccioppoli and fixed moments
-/

namespace Rigidity.Proofs.Regularity

open Finset LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open Rigidity.Proofs.Cluster Rigidity.Proofs.Cluster.GeneralDim Rigidity.Proofs.S2
open scoped Classical

variable {d : ℕ}

/-- The squared mass on a smaller crossing cluster is bounded by the larger
cluster norm with the volume of the larger cube. -/
theorem sum_sq_sub_const_le_clusterCubeL2_sq {ω : Configuration d}
    (u : Vertex d → ℝ) (a : ℝ) {m n : ℕ}
    (h : crossingClusterVertices ω ⟨m, 0⟩ ⊆ crossingClusterVertices ω ⟨n, 0⟩) :
    ∑ x ∈ crossingClusterVertices ω ⟨m, 0⟩, (u x - a) ^ 2 ≤
      ((3 : ℝ) ^ n) ^ d * (clusterCubeL2 ω n (fun x => u x - a)) ^ 2 := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg h (fun x _ _ => sq_nonneg (u x - a))).trans_eq ?_
  rw [clusterCubeL2, Real.sq_sqrt (by positivity), mul_div_cancel₀ _ (by positivity)]

/-- With fixed reach and anchor moments, Caccioppoli gives the coarse norm
bound on the inner cube, uniformly relative to any reference constant. -/
theorem exists_cubeL2_coarse_le_of_cube_caccioppoli (hd : 2 ≤ d) {B κ P : ℝ}
    (hB : 0 ≤ B) (hκ : 0 < κ) (hP : 0 ≤ P) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ω : Configuration d) (hPart : PartitionEvent ω)
      (C : OpenComponent ω) (u : C → ℝ) (j : ℕ) (a : ℝ),
      let U : TriadicCube d := ⟨j + 2, 0⟩
      let V := U.latticeVolume
      let S := crossingClusterVertices ω U
      let S' := crossingClusterVertices ω ⟨j + 3, 0⟩
      ∀ (hU : PartitionResolved ω U),
      S ⊆ S' → (∀ x ∈ S', x ∈ C.supp) →
      (∀ x, x ∈ C.supp → (∀ i, 2 * |x i| < 17 * 3 ^ j) → x ∈ S') →
      (∀ (x : Vertex d) (hx : x ∈ C.supp), x ∈ triadicCubeFinset d (j + 3) 0 →
        componentLaplacian C u ⟨x, hx⟩ = 0) →
      κ * V ≤ S.card →
      (∑ z ∈ S, ((3 : ℝ) ^ (partitionCoarseData (by omega) hPart U hU).reachScale z) ^ rhReachExp d) ≤ B * V →
      (∑ y ∈ triadicCubeFinset d j 0, ((3 : ℝ) ^ (partitionCube ω y).scale) ^ (2 * d ^ 2 : ℕ)) ≤ P * V →
      cubeL2 d j (fun y => partitionCoarse C u y - a) ≤
        K * clusterCubeL2 ω (j + 3) (fun x => Rigidity.Section3.extend C u x - a) := by
  obtain ⟨K₀, hK₀, h⟩ := exists_cubeL2_partitionCoarse_sub_le_fixed_moments hd hB hκ hP
  let D := √(72 * (d : ℝ) * 3 ^ d)
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨K₀ * D, by positivity, ?_⟩
  intro ω hPart C u j a
  dsimp only
  intro hU hinc h3 hin hharm hdens hreach hmom
  let U : TriadicCube d := ⟨j + 2, 0⟩
  let S := crossingClusterVertices ω U
  let f := Rigidity.Section3.extend C u
  let L := (3 : ℝ) ^ (j + 2)
  let V := L ^ d
  let H₀ := clusterCubeL2 ω (j + 3) (fun x => f x - a)
  let H := D * H₀
  have hL : 0 < L := by dsimp only [L]; positivity
  have hH₀ : 0 ≤ H₀ := clusterCubeL2_nonneg _ _ _
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hvol : ((3 : ℝ) ^ (j + 3)) ^ d = (3 : ℝ) ^ d * V := by
    change ((3 : ℝ) ^ ((j + 2) + 1)) ^ d = _
    rw [pow_succ', mul_pow]
  have hside : (3 : ℝ) ^ (j + 1) = L / 3 := by
    dsimp only [L]
    rw [show j + 2 = (j + 1) + 1 by omega, pow_succ]
    ring
  have hgrad := sum_gradNormIn_sq_le_of_cube_caccioppoli C u le_rfl hinc h3 hin hharm a
  dsimp only at hgrad
  rw [hvol, hside] at hgrad
  have hgrad' : ∑ x ∈ S, gradNormIn (openGraph ω) S f x ^ 2 ≤ V * (H / L) ^ 2 := by
    refine hgrad.trans_eq ?_
    change 8 * (d : ℝ) * ((3 : ℝ) ^ d * V) * (H₀ / (L / 3)) ^ 2 = _
    dsimp only [H, D]
    rw [div_div_eq_mul_div, div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hmass := sum_sq_sub_const_le_clusterCubeL2_sq f a hinc
  rw [hvol] at hmass
  have hmass' : (∑ x ∈ S, (f x - a) ^ 2) ≤ V * H ^ 2 := by
    refine hmass.trans ?_
    dsimp only [H, D]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hco : (3 : ℝ) ^ d ≤ 72 * (d : ℝ) * 3 ^ d :=
      le_mul_of_one_le_left (by positivity) (by linarith)
    linarith only [mul_le_mul_of_nonneg_right hco (show 0 ≤ V * H₀ ^ 2 by positivity)]
  exact (h ω hPart j hU C u a H hH hdens hreach hgrad' hmass' hmom).trans_eq (by dsimp [H]; ring)

end Rigidity.Proofs.Regularity
