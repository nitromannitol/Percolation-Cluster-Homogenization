import PercolationClusterHomogenization.Proofs.Regularity.CenteredReachInterpolation
import PercolationClusterHomogenization.Proofs.Regularity.PartitionMomentCoarsening

/-!
# Coarsening the comparison error using fixed partition moment orders
-/

namespace Rigidity.Proofs.Regularity

open Finset LatticeProb LatticeProb.Percolation Rigidity.External Rigidity.Percolation
open Rigidity.Dirichlet Rigidity.Proofs.S2 Rigidity.Proofs.Cluster.GeneralDim
open scoped Classical

variable {d : ℕ}

/-- The squared error of coarsening a comparison uses partition-size moments of
orders two and `4d²` and the reach moment of order `rhReachExp d`. The
comparison function may be shifted by a constant. -/
theorem exists_sum_sq_coarse_sub_const_le_fixed_moments (hd : 2 ≤ d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ω : Configuration d) (hP : PartitionEvent ω) (C : OpenComponent ω)
      (u : C → ℝ) (w : Vertex d → ℝ) (i : ℕ) (hres : PartitionResolved ω ⟨i + 3, 0⟩)
      {R G : ℝ}, 0 ≤ R →
      (∑ z ∈ crossingClusterVertices ω ⟨i + 3, 0⟩,
        ((3 : ℝ) ^ (partitionCoarseData (by omega) hP ⟨i + 3, 0⟩ hres).reachScale z) ^
          rhReachExp d) ≤ R →
      (∀ y ∈ triadicCubeFinset d (i + 2) 0,
        |w (partitionAnchor ω y) - w y| ≤ G * (3 : ℝ) ^ (partitionCube ω y).scale) →
      ∃ a : ℝ,
        let S := crossingClusterVertices ω ⟨i + 3, 0⟩
        let f := fun z => Rigidity.Section3.extend C u z - w z
        let s := fixedSobolevExponent d
        let q : ℝ := 4 * d + 1
        let r : ℝ := (2 + s) / 4
        ∑ y ∈ triadicCubeFinset d (i + 2) 0, (partitionCoarse C u y - (w y + a)) ^ 2 ≤
          2 * (∑ y ∈ triadicCubeFinset d (i + 2) 0,
            ((3 : ℝ) ^ (partitionCube ω y).scale) ^ (4 * d * d)) ^ (1 / q) *
            ((∑ z ∈ S, f z ^ 2) ^ (1 / 2 : ℝ) *
              (K * R ^ (1 + s / (d : ℝ) - s / 2) *
                (∑ z ∈ S, gradNormIn (openGraph ω) S f z ^ 2) ^ (s / 2)) ^ (1 / 2 : ℝ)) ^ (1 / r) +
          2 * G ^ 2 * ∑ y ∈ triadicCubeFinset d (i + 2) 0,
            ((3 : ℝ) ^ (partitionCube ω y).scale) ^ 2 := by
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  obtain ⟨K, hK, hcenter⟩ := exists_partition_centered_midpoint_le_fixed_reach hd
  refine ⟨K, hK, fun ω hP C u w i hres R G hR hr hw => ?_⟩
  let S := crossingClusterVertices ω ⟨i + 3, 0⟩
  let f := fun z => Rigidity.Section3.extend C u z - w z
  let s := fixedSobolevExponent d
  let q : ℝ := 4 * d + 1
  let r : ℝ := (2 + s) / 4
  have hqr : q.HolderConjugate r := by
    refine Real.holderConjugate_iff.2 ⟨by dsimp [q]; linarith, ?_⟩
    dsimp [q, r, s, fixedSobolevExponent]
    field_simp; ring
  obtain ⟨a, _, ha⟩ := hcenter ω hP ⟨i + 3, 0⟩ hres f hR hr
  refine ⟨a, ?_⟩
  dsimp only
  let wa := fun z => w z + a
  have hwa (z : Vertex d) : Rigidity.Section3.extend C u z - wa z = f z - a := by
    dsimp [wa, f]
    ring
  have hφ (z : Vertex d) : ((f z - a) ^ 2) ^ r = |f z - a| ^ ((2 + s) / 2) := by
    rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    dsimp [r]
    ring
  have hq : (d : ℝ) * (q - 1) = ((4 * d * d : ℕ) : ℝ) := by
    dsimp [q]
    push_cast
    ring
  have hpoint : ∀ y ∈ triadicCubeFinset d (i + 2) 0,
      |wa (partitionAnchor ω y) - wa y| ≤ G * (3 : ℝ) ^ (partitionCube ω y).scale := by
    intro y hy
    simpa only [wa, add_sub_add_right_eq_sub] using hw y hy
  have hb := sum_sq_coarse_sub_le_partition_moment hd0 hP hres hqr C u wa hpoint
  rw [hq] at hb
  simp only [hwa, hφ, Real.rpow_natCast] at hb
  refine hb.trans (add_le_add ?_ le_rfl)
  have hm := Real.rpow_le_rpow
    (show 0 ≤ ∑ z ∈ crossingClusterVertices ω ⟨i + 3, 0⟩, |f z - a| ^ ((2 + s) / 2) from
      Finset.sum_nonneg fun z _ => Real.rpow_nonneg (abs_nonneg _) _) ha
    (one_div_nonneg.mpr hqr.right_pos.le)
  let W := (∑ y ∈ triadicCubeFinset d (i + 2) 0,
    ((3 : ℝ) ^ (partitionCube ω y).scale) ^ (4 * d * d)) ^ (1 / q)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  convert mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hW)
    (show (0 : ℝ) ≤ 2 by norm_num) using 1
  all_goals dsimp only [W, f, q, r, s]; ring

end Rigidity.Proofs.Regularity
