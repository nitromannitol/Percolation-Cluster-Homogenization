import PercolationClusterHomogenization.Proofs.Cluster.MesoscopicReachMoment
import PercolationClusterHomogenization.Proofs.Dirichlet.ReachMomentPoincareZero

/-!
# Zero-trace Poincaré constants on mesoscopic cubes
-/

namespace Rigidity.Dirichlet

open Finset LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped Classical ENNReal

variable {d : ℕ}

/-- Reach-moment bounds on all the subcubes imply the same bound on their parent. -/
theorem sum_partitionReach_pow_le_of_subcubesAt (ω : Configuration d)
    {U : TriadicCube d} {k a : ℕ} (hk : k ≤ U.scale) {K : ℝ}
    (hK : 0 ≤ K)
    (h : ∀ T ∈ U.subcubesAt k, ∑ z ∈ T.toIntegerCube.vertices, partitionReach ω z ^ a ≤
      ENNReal.ofReal (K * T.latticeVolume)) :
    ∑ z ∈ U.toIntegerCube.vertices, partitionReach ω z ^ a ≤
      ENNReal.ofReal (K * U.latticeVolume) := by
  calc
    _ = ∑ T ∈ U.subcubesAt k, ∑ z ∈ U.toIntegerCube.vertices with triadicCubeAt k z = T,
        partitionReach ω z ^ a :=
      (Finset.sum_fiberwise_of_maps_to (g := triadicCubeAt k) (t := U.subcubesAt k)
        (fun z hz => Finset.mem_image_of_mem _ hz) _).symm
    _ ≤ ∑ T ∈ U.subcubesAt k, ∑ z ∈ T.toIntegerCube.vertices, partitionReach ω z ^ a := by
      refine Finset.sum_le_sum fun T _ => Finset.sum_le_sum_of_subset fun z hz => ?_
      rw [← (Finset.mem_filter.1 hz).2, TriadicCube.mem_toIntegerCube_vertices]
      exact mem_triadicCubeAt k z
    _ ≤ ∑ T ∈ U.subcubesAt k, ENNReal.ofReal (K * T.latticeVolume) :=
      Finset.sum_le_sum h
    _ = _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun T _ => mul_nonneg hK T.latticeVolume_pos.le), ← Finset.mul_sum]
      congr 2
      rw [Finset.sum_congr rfl (fun T hT => show T.latticeVolume = ((3 : ℝ) ^ k) ^ d by
        simp only [TriadicCube.latticeVolume, TriadicCube.scale_of_mem_subcubesAt hT]),
        Finset.sum_const, nsmul_eq_mul, card_subcubesAt_mul_general U hk]

/-- A normalized reach moment gives the usual squared-side factor in zero-trace Poincaré. -/
theorem exists_cube_sum_sq_le_of_eq_zero_normalized_reach (hd : 2 ≤ d) {K : ℝ} (hK : 0 ≤ K) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ (ω : Configuration d) (hP : PartitionEvent ω)
      (U : TriadicCube d) (hU : PartitionResolved ω U)
      (_ : ∑ z ∈ U.toIntegerCube.vertices, partitionReach ω z ^ (d * d) ≤
        ENNReal.ofReal (K * U.latticeVolume))
      (f : Vertex d → ℝ),
      (∀ x, ¬(x ∈ crossingClusterVertices ω U ∧ U.IsLatticeInterior x) → f x = 0) →
      ∑ x ∈ crossingClusterVertices ω U, f x ^ 2 ≤
        (P * ((3 : ℝ) ^ U.scale) ^ 2) *
          ∑ z ∈ crossingClusterVertices ω U, ∑ j : Fin d,
            (if z + unit j ∈ crossingClusterVertices ω U ∧ (openGraph ω).Adj z (z + unit j) then
              (f (z + unit j) - f z) ^ 2 else 0) := by
  have hd0 : 0 < d := by omega
  obtain ⟨C, hC, hbound⟩ := exists_cube_sum_sq_le_of_eq_zero_reachMoment hd
  refine ⟨C * K ^ (2 / (d : ℝ)), by positivity, fun ω hP U hU hm f hf => ?_⟩
  let ρ := (partitionCoarseData hd0 hP U hU).reachScale
  let S : ℝ := ∑ z ∈ crossingClusterVertices ω U, ((3 : ℝ) ^ ρ z) ^ (d ^ 2 : ℕ)
  have hS : S ≤ K * U.latticeVolume := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK U.latticeVolume_pos.le)).1
    dsimp only [S]
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    refine (Finset.sum_le_sum fun z hz => ?_).trans
      ((Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans hm)
    simp only [pow_two, ENNReal.ofReal_pow (show (0 : ℝ) ≤ (3 : ℝ) ^ ρ z by positivity),
      ENNReal.ofReal_pow (show (0 : ℝ) ≤ 3 by norm_num), ENNReal.ofReal_ofNat]
    exact pow_le_pow_left₀ zero_le (three_pow_reachScale_le_partitionReach hd0 hP hU hz) _
  have hr : 0 ≤ 2 / (d : ℝ) := by positivity
  have hpow := Real.rpow_le_rpow (show 0 ≤ S by dsimp [S]; positivity) hS hr
  have hV : U.latticeVolume ^ (2 / (d : ℝ)) = ((3 : ℝ) ^ U.scale) ^ 2 := by
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd0)
    rw [TriadicCube.latticeVolume, ← Real.rpow_natCast ((3 : ℝ) ^ U.scale) d,
      ← Real.rpow_mul (by positivity), mul_div_cancel₀ _ hdR, Real.rpow_two]
  rw [Real.mul_rpow hK U.latticeVolume_pos.le, hV] at hpow
  refine (hbound ω hP U hU f hf).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
  change C * S ^ (2 / (d : ℝ)) ≤ _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hpow hC

end Rigidity.Dirichlet
