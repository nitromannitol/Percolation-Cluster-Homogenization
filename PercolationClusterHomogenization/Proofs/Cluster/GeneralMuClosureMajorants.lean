import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuClosureOptimizer
import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuPairingSupport
import PercolationClusterHomogenization.Proofs.Partition.PartitionClosureGradientFirstMoment
import PercolationClusterHomogenization.Proofs.Partition.LambdaClosure

/-!
# Moment bounds for the closure optimizer

The energy and first coarsened-gradient moment are controlled by the
partition sizes on the closure cluster. The moment can also be bounded
by a higher partition-size moment on the original domain.
-/

namespace Rigidity.Percolation

open LatticeProb LatticeProb.Percolation Rigidity.External
open scoped Classical

variable {d : ℕ} {ω : Configuration d}

theorem le_of_sq_le_mul_self_of_nonneg {E K : ℝ} (hE : 0 ≤ E) (hK : 0 ≤ K)
    (h : E ^ 2 ≤ K * E) : E ≤ K := by
  rcases hE.eq_or_lt with he | he
  · rwa [← he]
  · rw [sq] at h
    exact (mul_le_mul_iff_left₀ he).1 h

/-- The optimizer's energy is bounded by the partition-size sum on
its full closure cluster. -/
theorem finiteClusterForm_partitionClosureMuMinimizer_le (hd : 0 < d)
    (hP : PartitionEvent ω) (U : Finset (Vertex d))
    (hU : LatticeConnected (↑U : Set (Vertex d))) (q : Fin d → ℝ) :
    let S := partitionClosureClusterVertices ω U
    let u := partitionClosureMuMinimizer ω U hd hU q
    finiteClusterForm ω S u u ≤
      (2 * (d : ℝ)) * (∑ i, |q i|) ^ 2 * coarseGradConstant d ^ 2 *
        partitionSizeSum ω S (2 * (d - 1)) := by
  dsimp only
  let S := partitionClosureClusterVertices ω U
  let T := partitionClosure ω U
  let u := partitionClosureMuMinimizer ω U hd hU q
  let f := partitionClosureCoarsen ω U u
  let E := finiteClusterForm ω S u u
  let H := ∑ i, |q i|
  let M := partitionSizeSum ω S (2 * (d - 1))
  let C := coarseGradConstant d
  obtain ⟨hu, huv⟩ := partitionClosureMuMinimizer_spec hd hP hU q
  have hℓ : E = latticeEdgePairing T (fun _ => q) f :=
    (huv _ hu).trans (partitionClosureMuPairing_apply q u)
  have hE : 0 ≤ E := finiteClusterForm_self_nonneg u
  have hH : 0 ≤ H := Finset.sum_nonneg fun i _ => abs_nonneg (q i)
  have hpair := abs_latticeEdgePairing_le_sum_gradNormIn_of_support (S := T) (T := T)
    (fun _ hx => hx) (fun _ => q) hH (fun _ i => abs_le_sum_abs q i)
    (fun _ hx hnot _ _ => (hnot hx).elim) f
  rw [← hℓ, abs_of_nonneg hE] at hpair
  have hsq := (sq_le_sq₀ hE (hE.trans hpair)).2 hpair
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq
  have hnorm := partitionClosure_sq_sum_coarseGradient_le hd hP U hU
    (fun x => finiteClusterEval S x u)
  rw [sum_gradNormIn_sq_eq_finiteClusterForm] at hnorm
  change (∑ x ∈ T, gradNormIn (nearestNeighborGraph d) T f x) ^ 2 ≤ C ^ 2 * M * E at hnorm
  refine le_of_sq_le_mul_self_of_nonneg hE
    (mul_nonneg (by positivity) (partitionSizeSum_nonneg _ _)) (hsq.trans ?_)
  calc
    _ ≤ (H ^ 2 * (2 * (d : ℝ))) * (C ^ 2 * M * E) :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = _ := by ring

/-- The gradient sum on the closure has the same partition-size
majorant as the energy, with its linear dependence on the slope. -/
theorem sum_gradNormIn_partitionClosureCoarsen_minimizer_le (hd : 0 < d)
    (hP : PartitionEvent ω) (U : Finset (Vertex d))
    (hU : LatticeConnected (↑U : Set (Vertex d))) (q : Fin d → ℝ) :
    let S := partitionClosureClusterVertices ω U
    let T := partitionClosure ω U
    let u := partitionClosureMuMinimizer ω U hd hU q
    ∑ x ∈ T, gradNormIn (nearestNeighborGraph d) T (partitionClosureCoarsen ω U u) x ≤
      √(2 * (d : ℝ)) * (∑ i, |q i|) * coarseGradConstant d ^ 2 *
        partitionSizeSum ω S (2 * (d - 1)) := by
  dsimp only
  let S := partitionClosureClusterVertices ω U
  let T := partitionClosure ω U
  let u := partitionClosureMuMinimizer ω U hd hU q
  let G := ∑ x ∈ T, gradNormIn (nearestNeighborGraph d) T (partitionClosureCoarsen ω U u) x
  let H := ∑ i, |q i|
  let C := coarseGradConstant d
  let M := partitionSizeSum ω S (2 * (d - 1))
  have hH : 0 ≤ H := Finset.sum_nonneg fun i _ => abs_nonneg (q i)
  have hM : 0 ≤ M := partitionSizeSum_nonneg _ _
  have hG : 0 ≤ G := Finset.sum_nonneg fun x _ => gradNormIn_nonneg _ _ _ _
  change G ≤ √(2 * (d : ℝ)) * H * C ^ 2 * M
  apply (sq_le_sq₀ hG (by positivity)).1
  have hnorm := partitionClosure_sq_sum_coarseGradient_le hd hP U hU (fun x => finiteClusterEval S x u)
  rw [sum_gradNormIn_sq_eq_finiteClusterForm] at hnorm
  change G ^ 2 ≤ C ^ 2 * M * finiteClusterForm ω S u u at hnorm
  refine hnorm.trans ((mul_le_mul_of_nonneg_left
    (finiteClusterForm_partitionClosureMuMinimizer_le hd hP U hU q)
    (mul_nonneg (sq_nonneg _) hM)).trans_eq ?_)
  change C ^ 2 * M * (2 * (d : ℝ) * H ^ 2 * C ^ 2 * M) = (√(2 * (d : ℝ)) * H * C ^ 2 * M) ^ 2
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  ring

/-- The cluster moment on a closure is controlled by the original-domain
moment with the dimension added to its exponent. -/
theorem partitionSizeSum_partitionClosureClusterVertices_le (hP : PartitionEvent ω)
    (U : Finset (Vertex d)) (k : ℕ) :
    partitionSizeSum ω (partitionClosureClusterVertices ω U) k ≤ partitionSizeSum ω U (k + d) := by
  calc
    _ ≤ partitionSizeSum ω (partitionClosure ω U) k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun x _ _ => pow_nonneg (TriadicCube.stoppingSize_nonneg _ x) _)
    _ ≤ _ := by
      simpa only [partitionSizeSum, stoppingSize_goodCubes_eq hP, ← pow_mul,
        mul_comm _ k, mul_comm _ (k + d)] using sum_partitionClosure_le hP U k

end Rigidity.Percolation
