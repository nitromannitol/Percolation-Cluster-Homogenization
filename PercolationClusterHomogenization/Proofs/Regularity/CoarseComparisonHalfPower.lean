import PercolationClusterHomogenization.Proofs.Regularity.GeneralCoarseComparison

/-!
# Coarsening under a small partition cap
-/

namespace Rigidity.Proofs.Regularity

open Finset LatticeProb LatticeHC LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open Rigidity.Dirichlet
open scoped Classical

variable {d : ℕ} {ω : Configuration d}

/-- A dimension-dependent cap and quadratic cluster energy suffice for the
coarsening comparison at the inverse square root rate. -/
theorem exists_clusterCubeL2_sub_partitionCoarse_le_of_cap (hd : 0 < d) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (ω : Configuration d) (hP : PartitionEvent ω)
      (C : OpenComponent ω) (u : C → ℝ) (j k : ℕ)
      (hres : PartitionResolved ω ⟨j, 0⟩) (hk : 2 * d * k ≤ j),
      (∀ x ∈ (⟨j, 0⟩ : TriadicCube d).vertices, (partitionCube ω x).scale ≤ k) →
      ∀ {M : ℝ}, 0 ≤ M →
      (∑ z ∈ crossingClusterVertices ω ⟨j, 0⟩, gradNormIn (openGraph ω)
        (crossingClusterVertices ω ⟨j, 0⟩) (Rigidity.Section3.extend C u) z ^ 2) ≤
        ((3 : ℝ) ^ j) ^ d * M ^ 2 →
      clusterCubeL2 ω j (fun x => Rigidity.Section3.extend C u x - partitionCoarse C u x) ≤
        C₀ * √((3 : ℝ) ^ j) * M := by
  let C₀ := 3 / 2 * (2 * ((3 : ℕ) : ℝ) + 2) ^ d * (2 * ((3 : ℕ) : ℝ) + 1) ^ d *
    (2 * √(d : ℝ))
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  refine ⟨C₀, hC₀, fun ω hP C u j k hres hk hsize M hM hgrad => ?_⟩
  let Q : TriadicCube d := ⟨j, 0⟩
  let f := Rigidity.Section3.extend C u
  let S := crossingClusterVertices ω Q
  let V := ((3 : ℝ) ^ j) ^ d
  let L := (3 : ℝ) ^ j
  have hV : 0 < V := by dsimp [V]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have hreach (z : Vertex d) : ((3 : ℝ) ^ (partitionCoarseData hd hP Q hres).reachScale z) ^
      ((2 : ℝ) * d) ≤ L := by
    have hcast : (2 : ℝ) * d = ((2 * d : ℕ) : ℝ) := by simp only [Nat.cast_mul, Nat.cast_ofNat]
    rw [hcast, Real.rpow_natCast, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) ((Nat.mul_le_mul_right (2 * d)
      (reachScale_partitionCoarseData_le hd hP hres hsize z)).trans (by
        rwa [mul_comm k]))
  have hraw := partition_sum_abs_sub_coarseAnchor_rpow_le hd hP hres f (s := 2) (by norm_num)
  simp only [Real.rpow_two, sq_abs] at hraw
  have hweighted :
      (∑ z ∈ S, ((3 : ℝ) ^ (partitionCoarseData hd hP Q hres).reachScale z) ^ ((2 : ℝ) * d) *
        gradNormIn (openGraph ω) S f z ^ 2) ≤ L * (V * M ^ 2) := by
    refine (show _ ≤ L * ∑ z ∈ S, gradNormIn (openGraph ω) S f z ^ 2 from ?_).trans
      (mul_le_mul_of_nonneg_left hgrad hL.le)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hreach z) (sq_nonneg _)
  have hbound := hraw.trans (mul_le_mul_of_nonneg_left hweighted (show 0 ≤ C₀ ^ 2 by positivity))
  unfold clusterCubeL2
  change √((∑ x ∈ S, (f x - f (partitionAnchor ω x)) ^ 2) / V) ≤ C₀ * √L * M
  apply (Real.sqrt_le_left (by positivity)).2
  rw [div_le_iff₀ hV]
  refine hbound.trans_eq ?_
  rw [show (C₀ * √L * M) ^ 2 = C₀ ^ 2 * (√L) ^ 2 * M ^ 2 by ring, Real.sq_sqrt hL.le]
  dsimp only [C₀]
  ring

end Rigidity.Proofs.Regularity
