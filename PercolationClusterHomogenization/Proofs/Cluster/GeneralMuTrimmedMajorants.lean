import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuTrimmedCoarsening
import PercolationClusterHomogenization.Proofs.Cluster.GeneralRestrictMajorant
import PercolationClusterHomogenization.Proofs.Cluster.GeneralSwitchLocCompare

/-!
# Partition-size majorants for the trimmed local optimizer

The global partition-size power average controls the energy of the
local optimizer even when the partitions disagree in the trim.
-/

namespace Rigidity.Percolation

open LatticeProb LatticeProb.Percolation Rigidity.External
open scoped Classical

variable {d : ℕ} {ω : Configuration d} {U : TriadicCube d} {n : ℕ}

private theorem localCappedPartitionCube_scale_le_partitionCube (hd : 0 < d)
    (hP : PartitionEvent ω) (x : Vertex d) :
    (localCappedPartitionCube ω U.vertices n x).scale ≤ (partitionCube ω x).scale := by
  let R := localCappedPartitionCube ω U.vertices n x
  let Q := partitionCube ω x
  have hsub : R.toIntegerCube.vertices ⊆ Q.toIntegerCube.vertices := fun y hy =>
    (Q.mem_toIntegerCube_vertices y).2
      (localCappedPartitionCube_vertices_subset_partitionCube hP U.vertices n x
        ((R.mem_toIntegerCube_vertices y).1 hy))
  have hcard := Finset.card_le_card hsub
  rw [IntegerCube.card_vertices_eq, IntegerCube.card_vertices_eq] at hcard
  change (3 ^ R.scale : ℕ) ^ d ≤ (3 ^ Q.scale : ℕ) ^ d at hcard
  by_contra! hlt
  have hpow : (3 : ℕ) ^ Q.scale < 3 ^ R.scale := pow_lt_pow_right₀ (by norm_num) hlt
  exact (pow_lt_pow_left₀ hpow (Nat.zero_le _) (Nat.ne_of_gt hd)).not_ge hcard

/-- The mean absolute coarsened gradient on the trim is controlled by
the local energy and the global cell-size power sum. -/
theorem sq_sum_gradNormIn_localCubeCoarsen_le (hd : 0 < d) (hn : n < U.scale)
    (hP : PartitionEvent ω) (hA : ω ∈ localCappedStrictEvent U n)
    (u : FiniteClusterFun (localCrossingClusterVertices ω U n)) :
    (∑ x ∈ (innerCube U n).vertices,
      gradNormIn (nearestNeighborGraph d) (innerCube U n).vertices (localCubeCoarsen ω U n u) x) ^ 2 ≤
      coarseGradConstant d ^ 2 *
        partitionSizeSum ω U.toIntegerCube.vertices (2 * (d - 1)) *
        finiteClusterForm ω (localCrossingClusterVertices ω U n) u u := by
  let T := trimmedLocalCluster ω U n
  let S := localCrossingClusterVertices ω U n
  let D := (innerCube U n).vertices
  let k := 2 * (d - 1)
  let f (x : Vertex d) := finiteClusterEval S x u
  let a (z : Vertex d) := ((3 : ℝ) ^ (localCappedPartitionCube ω U.vertices n z).scale) ^ (d - 1)
  let g := gradNormIn (openGraph ω) T f
  let G := gradNormIn (nearestNeighborGraph d) D (localCubeCoarsen ω U n u)
  have hg (x : Vertex d) : 0 ≤ g x := gradNormIn_nonneg _ _ _ _
  have hG (x : Vertex d) : 0 ≤ G x := gradNormIn_nonneg _ _ _ _
  have hR := sum_gradNormIn_localCappedAnchor_rpow_le hd hn hA f (le_refl (1 : ℝ))
  have hexp : (1 : ℝ) * d - 1 = ((d - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ d)]
    norm_num
  simp only [Real.rpow_one, hexp, Real.rpow_natCast] at hR
  have hsum : (∑ x ∈ D, G x) ≤ coarseGradConstant d * ∑ z ∈ T, a z * g z := hR
  have hsq := (sq_le_sq₀ (Finset.sum_nonneg fun x _ => hG x)
    ((Finset.sum_nonneg fun x _ => hG x).trans hsum)).2 hsum
  have hsets : T ⊆ S := trimmedLocalCluster_subset_localCrossingClusterVertices hn hA
  have hTU : T ⊆ U.toIntegerCube.vertices :=
    (Finset.filter_subset _ _).trans (innerCube_subset hn)
  have hE : (∑ z ∈ T, g z ^ 2) ≤ finiteClusterForm ω S u u := by
    rw [← sum_gradNormIn_sq_eq_finiteClusterForm]
    calc
      _ ≤ ∑ z ∈ T, gradNormIn (openGraph ω) S f z ^ 2 :=
        Finset.sum_le_sum fun z _ => gradNormIn_sq_le_of_subset _ hsets f z
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsets fun _ _ _ => sq_nonneg _
  have hsize : (∑ z ∈ T, a z ^ 2) ≤ partitionSizeSum ω U.toIntegerCube.vertices k := by
    calc
      _ ≤ ∑ z ∈ T, TriadicCube.stoppingSize (TriadicCube.goodCubes ω) z ^ k := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [stoppingSize_goodCubes_eq hP]
        dsimp only [a, k]
        rw [← pow_mul, mul_comm (d - 1) 2]
        exact pow_le_pow_left₀ (by positivity)
          (pow_le_pow_right₀ (by norm_num)
            (localCappedPartitionCube_scale_le_partitionCube (U := U) (n := n) hd hP z)) _
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hTU (fun z _ _ =>
        pow_nonneg (TriadicCube.stoppingSize_nonneg _ z) _)
  refine hsq.trans ?_
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((Finset.sum_mul_sq_le_sq_mul_sq T a g).trans
    (mul_le_mul hsize hE (Finset.sum_nonneg fun z _ => sq_nonneg (g z))
      (partitionSizeSum_nonneg _ _))) (sq_nonneg _)

private theorem abs_latticeEdgePairing_const_le_sum_gradNormIn
    (D : Finset (Vertex d)) (q : Fin d → ℝ) (f : Vertex d → ℝ) :
    |latticeEdgePairing D (fun _ => q) f| ≤ (∑ i, |q i|) * √(2 * (d : ℝ)) *
      ∑ x ∈ D, gradNormIn (nearestNeighborGraph d) D f x := by
  rw [latticeEdgePairing, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i : Fin d, (∑ j, |q j|) * (if x + unit i ∈ D then |f (x + unit i) - f x| else 0) := by
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_le_sum_abs q i) (abs_nonneg _)
      · simp
    _ = (∑ i, |q i|) * ∑ i : Fin d, (if x + unit i ∈ D then |f (x + unit i) - f x| else 0) := by
      rw [Finset.mul_sum]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (sum_ite_abs_add_unit_sub_le D f x)
        (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- The normalized energy of the local minimizer is bounded by the
global cell-size power average of order `2(d - 1)`. -/
theorem finiteClusterForm_localCubeMuMinimizer_div_le (hd : 0 < d) (hn : n < U.scale)
    (hP : PartitionEvent ω) (q : Fin d → ℝ) :
    finiteClusterForm ω (localCrossingClusterVertices ω U n)
        (localCubeMuMinimizer ω U n q) (localCubeMuMinimizer ω U n q) / U.latticeVolume ≤
      (2 * (d : ℝ)) * (∑ i, |q i|) ^ 2 * coarseGradConstant d ^ 2 *
        (partitionSizeSum ω U.toIntegerCube.vertices (2 * (d - 1)) / U.latticeVolume) := by
  let v := localCubeMuMinimizer ω U n q
  let S := localCrossingClusterVertices ω U n
  let D := (innerCube U n).vertices
  let E := finiteClusterForm ω S v v
  let M := partitionSizeSum ω U.toIntegerCube.vertices (2 * (d - 1))
  let H := ∑ i, |q i|
  let C := coarseGradConstant d
  have hM : 0 ≤ M := partitionSizeSum_nonneg _ _
  by_cases hA : ω ∈ localCappedStrictEvent U n
  · obtain ⟨hv, heq⟩ := localCubeMuMinimizer_spec hd hn hA q
    have hℓ : E = latticeEdgePairing D (fun _ => q) (localCubeCoarsen ω U n v) :=
      (heq _ hv).trans (localCubeCoarsePairing_apply q v)
    have hE : 0 ≤ E := finiteClusterForm_self_nonneg v
    have hpair := abs_latticeEdgePairing_const_le_sum_gradNormIn D q (localCubeCoarsen ω U n v)
    rw [← hℓ, abs_of_nonneg hE] at hpair
    have hs := (sq_le_sq₀ hE (hE.trans hpair)).2 hpair
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hs
    have hnorm := sq_sum_gradNormIn_localCubeCoarsen_le hd hn hP hA v
    have hbound : E ^ 2 ≤ ((2 * (d : ℝ)) * H ^ 2 * C ^ 2 * M) * E := by
      refine hs.trans ?_
      calc
        _ ≤ (H ^ 2 * (2 * (d : ℝ))) * (C ^ 2 * M * E) :=
          mul_le_mul_of_nonneg_left hnorm (by positivity)
        _ = _ := by ring
    have hE' : E ≤ (2 * (d : ℝ)) * H ^ 2 * C ^ 2 * M := by
      rcases hE.eq_or_lt with he | he
      · rw [← he]
        positivity
      · rw [sq] at hbound
        exact (mul_le_mul_iff_left₀ he).1 hbound
    have hdiv := div_le_div_of_nonneg_right hE' U.latticeVolume_pos.le
    rw [mul_div_assoc] at hdiv
    exact hdiv
  · rw [localCubeMuMinimizer, dif_neg (fun h => hA h.2.2), map_zero, zero_div]
    exact mul_nonneg (by positivity) (div_nonneg hM U.latticeVolume_pos.le)

end Rigidity.Percolation
